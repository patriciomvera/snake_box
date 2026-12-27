import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s36422 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 1008923973604081750) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852103) (lf 8634085135074296856634) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401323098192) (lf 7453160227091591118868) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 900799099506311300) (lf 3539297) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228243499) (lf 8486340029205837201436) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 9150621005030519259220) (lf 5436465227) (lf 5436465227)) (node (lf 9076870067985174806694) (lf 7674611229068567592982) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1204243) (lf 900805696709787676) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 1117002666804314152) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307530437) (lf 7453178234893030866952) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941713) (lf 7969786163542802956324) (lf 1941713) (lf 1941713))) (node (node (lf 14832345243) (lf 1008906381418037302) (lf 14832345243) (lf 14832345243)) (node (lf 14161584323) (lf 9150548925446248644652) (lf 14161584323) (lf 14161584323)) (node (lf 8120967257) (lf 6051198665889813790732) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 7969903263730184568880) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204359) (lf 3211583) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 1117015860944044039) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027399365) (lf 8412670170690432434248) (lf 14027399365) (lf 14027399365)) (node (lf 7181492323) (lf 7453250299084138692628) (lf 7181492323) (lf 7181492323))) (node (node (lf 81000833945388945089052676) (lf 3506539) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 8265096193911231774748) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 9150621013826612281444) (lf 16040714443) (lf 16040714443)) (node (lf 61030076604459) (lf 8191210135125922136086) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5704491029) (lf 102263909990440) (lf 5704491029) (lf 5704491029)) (node (lf 33539064422427) (lf 1026943867054456872) (lf 33539064422427) (lf 33539064422427)) (node (lf 48934106488855) (lf 7305658325498614562824) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 7453277330577507614758) (lf 1859763) (lf 1859763))) (node (node (lf 1302679) (lf 1026922978950807610) (lf 1302679) (lf 1302679)) (node (lf 97926090784102505085681668) (lf 7896107283534492270646) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1117015867454570696) (lf 6493929530858903093260) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326221) (lf 1071965575314260038) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 774704900767809564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15772246211) (lf 8265096220299510841420) (lf 15772246211) (lf 15772246211)) (node (lf 13134604257418382426148) (lf 7969876226739257507860) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1187979) (lf 3424633) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 9150620974244193681436) (lf 1499315) (lf 1499315)) (node (lf 12396644407632502259728) (lf 828739306377019400) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1071985919098699946) (lf 828753601236353050) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 963870385950048390) (lf 136348770959400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855786745484361882) (lf 7527109346167288709164) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135804250415255) (lf 882806691161735176) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 7969885243834116915238) (lf 7986667575) (lf 7986667575))) (node (node (lf 2617548835) (lf 1035937874518523976) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 8412679167994082541622) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510321693) (lf 7453223273088327909388) (lf 6510321693) (lf 6510321693)) (node (lf 3195163) (lf 7674737355146901635140) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3424597) (lf 188423) (lf 188423)) (node (lf 130303739125925) (lf 8412490002516081475612) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 8634112166567665778764) (lf 130305886871749) (lf 130305886871749)) (node (lf 13208400242012121219110) (lf 6125057705276382412822) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1140957193) (lf 3408255) (lf 1140957193) (lf 1140957193)) (node (lf 11946721428) (lf 954863182198259752) (lf 11946721428) (lf 11946721428)) (node (lf 14430150867) (lf 7969660047360073564168) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 7969903251635556663322) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537361555) (lf 1035922479140667403) (lf 10537361555) (lf 10537361555)) (node (lf 105015911309487) (lf 7896125292435443646508) (lf 105015911309487) (lf 105015911309487)) (node (lf 66526426882133) (lf 8191237149027105013768) (lf 66526426882133) (lf 66526426882133)) (node (lf 958557) (lf 7674737340853250474026) (lf 958557) (lf 958557))) (node (node (lf 55528357437477) (lf 1117004865827602443) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768159698950) (lf 8633977048683239768122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332690001951) (lf 936849886958714892) (lf 53332690001951) (lf 53332690001951)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3309873) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 1053959969877868630) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 9150611983537613340730) (lf 44535120437257) (lf 44535120437257)) (node (lf 123710025179345) (lf 6125057704176870785044) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1138699) (lf 3457381) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 7822320292945868685340) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 9150593984532266614870) (lf 5302214727) (lf 5302214727)) (node (lf 1892553) (lf 7674638250666331865110) (lf 1892553) (lf 1892553))) (node (node (lf 5570224147) (lf 1008892087766876188) (lf 5570224147) (lf 5570224147)) (node (lf 135801968320663) (lf 1026932871938015272) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237829) (lf 828752500516749320) (lf 121510599237829) (lf 121510599237829)) (node (lf 958563) (lf 7453340379872779288612) (lf 958563) (lf 958563))) (node (node (lf 14832345237) (lf 1035927976698888203) (lf 14832345237) (lf 14832345237)) (node (lf 15235342531) (lf 9150593961442522431532) (lf 15235342531) (lf 15235342531)) (node (lf 136903762043093) (lf 828743704692031500) (lf 136903762043093) (lf 136903762043093)) (node (lf 3514795) (lf 909831590682116158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 1035953267681312868) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490495625) (lf 8412679177889687191624) (lf 13490495625) (lf 13490495625)) (node (lf 15772459235) (lf 7674638249566820237332) (lf 15772459235) (lf 15772459235))) (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215841098488869093392) (lf 9150539909450900865052) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781650092566125297862) (lf 909801899371872264) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13355929156955920744490) (lf 7969876227838769135638) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 14295474325) (lf 116557561364520) (lf 14295474325) (lf 14295474325)) (node (lf 11584834534455804051482) (lf 1053967664244621352) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 52232641372183) (lf 6494019600652427411464) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 891813892429758502) (lf 958565) (lf 958565))) (node (node (lf 12819095707) (lf 1116994970222804999) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 9150485880549023481910) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832722075) (lf 7305586270103599759372) (lf 14832722075) (lf 14832722075)) (node (lf 3260687) (lf 999917876880851032) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 918820090991149084) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 15369789605) (lf 8191246162823429537812) (lf 15369789605) (lf 15369789605))) (node (node (lf 1695889) (lf 3539321) (lf 1695889) (lf 1695889)) (node (lf 12550856883) (lf 900814488306286632) (lf 12550856883) (lf 12550856883)) (node (lf 14027448521) (lf 7674476113383164837896) (lf 14027448521) (lf 14027448521)) (node (lf 7315742765) (lf 828755800259641370) (lf 7315742765) (lf 7315742765))) (node (node (lf 5972877333) (lf 900814492802809900) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 8486340038001930223660) (lf 1564735) (lf 1564735)) (node (lf 135804653068487) (lf 972878683709308936) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 8781623047872106397734) (lf 16577781975) (lf 16577781975))) (node (node (lf 11208532131) (lf 1117002668079775816) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 8486511180285328752694) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1843421) (lf 828755799320117260) (lf 1843421) (lf 1843421)) (node (lf 3326235) (lf 7969930296323065118788) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1237127) (lf 3359063) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 6863008536317934354460) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 8412679184486756958292) (lf 121510062301381) (lf 121510062301381)) (node (lf 15504007335) (lf 7305649325995941199894) (lf 15504007335) (lf 15504007335))) (node (node (lf 5435957257) (lf 3539327) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1116992771199516712) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761491) (lf 6124994647185017716744) (lf 1761491) (lf 1761491)) (node (lf 7449927759) (lf 7010510435711887654948) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627475) (lf 1053936880133685292) (lf 12550627475) (lf 12550627475)) (node (lf 1564857) (lf 8633995055385167888428) (lf 1564857) (lf 1564857)) (node (lf 6510288983) (lf 7969885227341442498568) (lf 6510288983) (lf 6510288983)) (node (lf 1711431637323710524) (lf 8781559999676346351658) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15369281699) (lf 1008922873824018516) (lf 15369281699) (lf 15369281699)) (node (lf 127008023060679) (lf 8412634134196832010298) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321431) (lf 7305793435686459179020) (lf 15101321431) (lf 15101321431)) (lf 3408169)))) (node (node (node (node (lf 548883) (lf 3506487) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 1117010364661170262) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 7822338331533634011208) (lf 119310502125765) (lf 119310502125765)) (node (lf 15101305049) (lf 6494001592850987663380) (lf 15101305049) (lf 15101305049))) (node (node (lf 614411) (lf 3408231) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 8633977032190565351452) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 9150621006130030886998) (lf 7449731143) (lf 7449731143)) (node (lf 16711983305) (lf 891813891356016662) (lf 16711983305) (lf 16711983305))) (node (node (lf 14161191059) (lf 1053928084040663068) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 963886874261880872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990910679573217476) (lf 7453223270889304653832) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 811091) (lf 7969885242734605287460) (lf 811091) (lf 811091))) (node (node (lf 1302559) (lf 1116992772475125814) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8634112148975479734316) (lf 1613893) (lf 1613893)) (node (lf 123709622493385) (lf 7453151215494289850380) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 891820490707484740) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 1117018059967332363) (lf 129205167038635) (lf 129205167038635)) (node (lf 7969930299079227113608) (lf 8486511190180933402696) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15504007363) (lf 909828289731313684) (lf 15504007363) (lf 15504007363))) (node (node (lf 7526974222789667537028) (lf 3359091) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450159) (lf 9150548916650155622428) (lf 1450159) (lf 1450159)) (node (lf 53331750412361) (lf 855766400424722454) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407411962059) (lf 8191246163922941165590) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3691175955) (lf 123154631229480) (lf 3691175955) (lf 3691175955)) (node (lf 105015911276715) (lf 6863008545114027376684) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110882003) (lf 7453250292487068925960) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147495) (lf 999900283486847014) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966841503) (lf 918844284475113544) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 8486421108292781178934) (lf 125907840344261) (lf 125907840344261)) (node (lf 122060556353738) (lf 6051225687487578062860) (lf 122060556353738) (lf 122060556353738)) (node (lf 3211543) (lf 8781532989073698357310) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3539277) (lf 10000375941) (lf 10000375941)) (node (lf 33538393350157) (lf 1035913683047612444) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551661581) (lf 9150548943038434689100) (lf 59928551661581) (lf 59928551661581)) (node (lf 15369543845) (lf 7969930269934786052116) (lf 15369543845) (lf 15369543845))) (node (node (lf 1302663) (lf 3391869) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 1008900880973791272) (lf 12550824083) (lf 12550824083)) (node (lf 15101206733) (lf 6124985639985762959368) (lf 15101206733) (lf 15101206733)) (node (lf 1941739) (lf 7969786158045244817434) (lf 1941739) (lf 1941739))) (node (node (lf 153937533648904) (lf 954857684640038923) (lf 153937533648904) (lf 153937533648904)) (node (lf 4228309039) (lf 7822320301741961707564) (lf 4228309039) (lf 4228309039)) (node (lf 9076798002144061571270) (lf 7305766411889671651336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 855785095679164458) (lf 2039929) (lf 2039929))) (node (node (lf 11476983971) (lf 1008918475777507404) (lf 11476983971) (lf 11476983971)) (node (lf 47834058006599) (lf 8634112154473037873206) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101305045) (lf 7969759128750899150860) (lf 15101305045) (lf 15101305045)) (node (lf 3473693) (lf 7674755370644922777670) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751537157) (lf 3277151) (lf 2751537157) (lf 2751537157)) (node (lf 1062944631225090188) (lf 8264961085922410414108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 8412724220483030745172) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781959) (lf 6272640665065582018582) (lf 16577781959) (lf 16577781959))) (node (node (lf 11879456909) (lf 123154362793995) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 1026922976333217832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728659) (lf 7231799291609604079624) (lf 1728659) (lf 1728659)) (node (lf 16040943823) (lf 6494019616045590200356) (lf 16040943823) (lf 16040943823))) (node (node (lf 33537050976269) (lf 837769595577647158) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 8412670155297269645356) (lf 1597507) (lf 1597507)) (node (lf 53332287332425) (lf 7969903241739952013320) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014640652382) (lf 7231979457584931782704) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15369281669) (lf 1035944471588290644) (lf 15369281669) (lf 15369281669)) (node (lf 8486430125394151096454) (lf 7896161328929044070458) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14967038111) (lf 7453376395475658784780) (lf 14967038111) (lf 14967038111)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 1333091880732508196) (lf 1035951068658057312) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027399367) (lf 8633995070778330677320) (lf 14027399367) (lf 14027399367)) (node (lf 1859683) (lf 7674593213570546450452) (lf 1859683) (lf 1859683))) (node (node (lf 1663115) (lf 3359083) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 8412634117704157593628) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 9150612004428334268512) (lf 14966989007) (lf 14966989007)) (node (lf 61030211084331) (lf 999900282413105174) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 12013756563) (lf 100064618266664) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 1117009263874179112) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573102740) (lf 6272640657369000624136) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023651) (lf 7453250308979743342630) (lf 2023651) (lf 2023651))) (node (node (lf 4228112407) (lf 954865384912748602) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 8412553067204515938358) (lf 55530505183301) (lf 55530505183301)) (node (lf 9150593986187843240136) (lf 8781316788803793485836) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3195149) (lf 1071964475802632260) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 1117019159478976523) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175328513094859710474) (lf 9150611991234194735176) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8634112179769926238370) (lf 7969849205141493235732) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253969) (lf 3539315) (lf 253969) (lf 253969)) (node (lf 1450129) (lf 9150593952646429409308) (lf 1450129) (lf 1450129)) (node (lf 12396644407632502292552) (lf 5534653800828964536328) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1071986469458690250) (lf 6272631660065350516762) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 84023517546408279781031942) (lf 126450682626059) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 8412535047308448284716) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804653084887) (lf 7305703361494888349704) (lf 135804653084887) (lf 135804653084887)) (node (lf 974935) (lf 7305793449980110340134) (lf 974935) (lf 974935))) (node (node (lf 1843357) (lf 963880280748900424) (lf 1843357) (lf 1843357)) (node (lf 117111747289221) (lf 8265096208204882935862) (lf 117111747289221) (lf 117111747289221)) (node (lf 122059885199514) (lf 6125057699778824273932) (lf 122059885199514) (lf 122059885199514)) (node (lf 3424537) (lf 7969903271426765963326) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3260753) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 6862963500321660567580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939107644646129676) (lf 9150593979034708475980) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 56631493189671) (lf 7010456384819777716246) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695903) (lf 3506557) (lf 1695903) (lf 1695903)) (node (lf 12416491669) (lf 1116987273641295912) (lf 12416491669) (lf 12416491669)) (node (lf 15101206673) (lf 7231790284410349322248) (lf 15101206673) (lf 15101206673)) (node (lf 1941733) (lf 7969849208440028119066) (lf 1941733) (lf 1941733))) (node (node (lf 10404098780955983101962) (lf 1008900883859898412) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819325103) (lf 8486403088396713525292) (lf 12819325103) (lf 12819325103)) (node (lf 9076798002144061472918) (lf 7305793433487435923464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 206716307144792) (lf 7453340383171314171946) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 15235113123) (lf 1035940071326973963) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 7822320309438543102010) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14832803997) (lf 7674638245168773726220) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 8781587036667273412678) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899282953) (lf 3408225) (lf 4899282953) (lf 4899282953)) (node (lf 3288719399) (lf 7527109337371195686940) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 8486529211176512684116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 127008828350631) (lf 7674593214670058078230) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14026940553) (lf 774704907143184412) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 963880277192015912) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 7969669054559328321544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958125) (lf 828759099465662500) (lf 1958125) (lf 1958125))) (node (node (lf 85837127663780156267462668) (lf 954863185889493046) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5570617411) (lf 8265105209906579554348) (lf 5570617411) (lf 5570617411)) (node (lf 5973385289) (lf 8191327221019652587528) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 7674728336952530599984) (lf 3187075) (lf 3187075))) (node (node (lf 56628540153895) (lf 1117009264881107028) (lf 56628540153895) (lf 56628540153895)) (node (lf 1646665) (lf 9150539925943575281722) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517712) (lf 7969903243938975268876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375405))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1026938369496236043) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 9150593969139103825978) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025212121) (lf 7674521155976508391444) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 109960357789828) (lf 3375461) (lf 109960357789828) (lf 109960357789828)) (node (lf 7449468971) (lf 8633913981795782049820) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 9150639019429028773972) (lf 5436465223) (lf 5436465223)) (node (lf 1892581) (lf 7969759134248457289750) (lf 1892581) (lf 1892581))) (node (node (lf 1543675923) (lf 918820095219302428) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 954875276826345512) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530389) (lf 6125057697579801018376) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941681) (lf 855785095276511268) (lf 1941681) (lf 1941681))) (node (node (lf 86322065875085) (lf 1026920779659116598) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 8412724198492798189612) (lf 15235326147) (lf 15235326147)) (node (lf 8120901705) (lf 6124985642184786214924) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 7969930285327948841008) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3244351) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1117015861950873696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 8634031099575349706824) (lf 114912455598217) (lf 114912455598217)) (node (lf 6913024067) (lf 7674611227969055965204) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017446539126980612) (lf 3539307) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 8412670146501176623132) (lf 26941189365801) (lf 26941189365801)) (node (lf 14966972615) (lf 9150639028225121796196) (lf 14966972615) (lf 14966972615)) (node (lf 13355938164705535475786) (lf 7305793441184017317910) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10537312403) (lf 109960223064104) (lf 10537312403) (lf 10537312403)) (node (lf 34638576050203) (lf 1053965465221333032) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641470535) (lf 7453232278088559411208) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 7969786164642314584102) (lf 1728691) (lf 1728691))) (node (node (lf 1564831) (lf 1035930175722176523) (lf 1564831) (lf 1564831)) (node (lf 97926681079912863791333380) (lf 8265042165009354391606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117015867454554312) (lf 828744804203675660) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 936859785516154954) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 819740897712603164) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 8412670172889455689804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13134604253569890156580) (lf 7453376399873705295892) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (node (lf 1532083) (lf 9150638988642703196188) (lf 1532083) (lf 1532083)) (node (lf 114912858317001) (lf 7231754255613330292744) (lf 114912858317001) (lf 114912858317001)) (node (lf 1941613) (lf 7453232287984164061210) (lf 1941613) (lf 1941613))) (node (node (lf 963870386419851398) (lf 819749699509993516) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094124077) (lf 7822257251347178405932) (lf 4094124077) (lf 4094124077)) (node (lf 122609976631495) (lf 891813890416492552) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130791) (lf 7969903258232626429990) (lf 16712130791) (lf 16712130791))) (node (node (lf 2885984291) (lf 1035937872303685643) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 8486466144289054965814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6241820749) (lf 7969732107153134878732) (lf 6241820749) (lf 6241820749)) (node (lf 3244315) (lf 7969885260326791331908) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3473749) (lf 319495) (lf 319495)) (node (lf 130303739125901) (lf 8486276978811053899804) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 9150621000632472748108) (lf 112713566560397) (lf 112713566560397)) (node (lf 13208400238163494748198) (lf 6272631657866327261206) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288473613) (lf 3441023) (lf 3288473613) (lf 3288473613)) (node (lf 12349374612) (lf 1008906378532012072) (lf 12349374612) (lf 12349374612)) (node (lf 1745107) (lf 8191020976244990836744) (lf 1745107) (lf 1745107)) (node (lf 15906480301) (lf 8191264180520473935898) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550643867) (lf 1035922481624170540) (lf 12550643867) (lf 12550643867)) (node (lf 105015911309471) (lf 8265060173910305767468) (lf 105015911309471) (lf 105015911309471)) (node (lf 5973401685) (lf 8781532959386884407304) (lf 5973401685) (lf 5973401685)) (node (lf 893021) (lf 7674755355251759988778) (lf 893021) (lf 893021))) (node (node (lf 55528088969221) (lf 1117004867103031372) (lf 55528088969221) (lf 55528088969221)) (node (lf 118210990497987) (lf 9150485882748046737466) (lf 118210990497987) (lf 118210990497987)) (node (lf 6510338127) (lf 7231979437793722482700) (lf 6510338127) (lf 6510338127)) (lf 3260711)))) (node (node (node (node (lf 286731) (lf 3359031) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 1117010363385823239) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166948361) (lf 8634112156672061128762) (lf 48933166948361) (lf 48933166948361)) (node (lf 15101321433) (lf 6493992585651732906004) (lf 15101321433) (lf 15101321433))) (node (node (lf 106507) (lf 3506533) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 7896107269240841109532) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 8634103164865969160278) (lf 6375989323) (lf 6375989323)) (node (lf 16711999689) (lf 7969786155846221561878) (lf 16711999689) (lf 16711999689))) (node (node (lf 10134659219) (lf 1026906483658555403) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1035940071326973992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510599237781) (lf 7010501413119470108680) (lf 121510599237781) (lf 121510599237781)) (node (lf 958515) (lf 7674728330355460833316) (lf 958515) (lf 958515))) (node (node (lf 14832345229) (lf 1053942377691824182) (lf 14832345229) (lf 14832345229)) (node (lf 14161633475) (lf 8486529189186280128556) (lf 14161633475) (lf 14161633475)) (node (lf 123709622509769) (lf 7010429357724455305228) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 972881985465417790) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 129204361732267) (lf 1035953265466703883) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564335817) (lf 8634040106774604464200) (lf 14564335817) (lf 14564335817)) (node (lf 15369789635) (lf 7969786154746709934100) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552868493) (lf 3309935) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369121227842879504) (lf 8265105201110486532124) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1712209) (lf 666609718516678668) (lf 1712209) (lf 1712209)) (node (lf 13355938164155175485482) (lf 7453376400973216923670) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14295408773) (lf 117656804573224) (lf 14295408773) (lf 14295408773)) (node (lf 11584834534455803985946) (lf 1117018059967332392) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 103367511432038939215151174) (lf 828755799051681800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958549) (lf 909828290939273254) (lf 958549) (lf 958549))) (node (node (lf 14966579355) (lf 1116994971229945914) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 7822338321638029361206) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967005387) (lf 7453160222693544607756) (lf 14967005387) (lf 14967005387)) (node (lf 3293455) (lf 7305793463174249873470) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3440973) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898341) (lf 954848888546983964) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336231399437) (lf 8265105227498765598796) (lf 42336231399437) (lf 42336231399437)) (node (lf 125909316706469) (lf 8781541973183208931348) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302667) (lf 3187075) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 918828887084204072) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 7969624018563054534664) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693645) (lf 7010528444612839030810) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972877321) (lf 918828887084204039) (lf 5972877321) (lf 5972877321)) (node (lf 34638576148511) (lf 8633913990591875072044) (lf 34638576148511) (lf 34638576148511)) (node (lf 122609976533143) (lf 999900281473581064) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 828759099868315690) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476967587) (lf 954875280248963148) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9150593966940080570422) (lf 1630279) (lf 1630279)) (node (lf 1810645) (lf 7231889365801174908940) (lf 1810645) (lf 1810645)) (node (lf 3375389) (lf 8191291225207982391364) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1368199) (lf 3408215) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 7379517370382741323804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 8486466160781729382484) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577847527) (lf 7453223278585886048278) (lf 16577847527) (lf 16577847527))) (node (node (lf 5436219409) (lf 9060024331) (lf 5436219409) (lf 5436219409)) (node (lf 65424633159703) (lf 918836583665713192) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134467) (lf 6493929528659879837704) (lf 14430134467) (lf 14430134467)) (node (lf 7449927727) (lf 7305658340891777351716) (lf 7449927727) (lf 7449927727))) (node (node (lf 6862900449933387776138) (lf 1116987274648551468) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564849) (lf 9150503889449974857772) (lf 1564849) (lf 1564849)) (node (lf 66526426882121) (lf 8191246156226359771144) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941725) (lf 909828291610361904) (lf 1941725) (lf 1941725))) (node (node (lf 11611185285) (lf 1008922874092453972) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044291) (lf 8486421110491804434490) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321423) (lf 7453367388276404027404) (lf 15101321423) (lf 15101321423)) (lf 3457321)))) (node (node (node (node (lf 548899) (lf 3522871) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 1026943869403299936) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 7896125307828606435400) (lf 13490512069) (lf 13490512069)) (node (lf 15101305041) (lf 828753600833699860) (lf 15101305041) (lf 15101305041))) (node (node (lf 1155211) (lf 3424615) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 9150485866255372320796) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 9150639020528540401750) (lf 7449862223) (lf 7449862223)) (node (lf 2040009) (lf 909828289865531414) (lf 2040009) (lf 2040009))) (node (node (lf 10403111059) (lf 1116978477548142603) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 1008922871206674472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679573217428) (lf 7674584199774221926408) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 811059) (lf 7969930278730879074340) (lf 811059) (lf 811059))) (node (node (lf 2080595991) (lf 900822189115768890) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 9150620983040286703660) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904298930389) (lf 7674512144379207122956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293449) (lf 909834889216999492) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649251) (lf 1117018061242564708) (lf 102816082649251) (lf 102816082649251)) (node (lf 1663051) (lf 8634085142770878251080) (lf 1663051) (lf 1663051)) (node (lf 15504007331) (lf 936849887495585812) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 3391859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686289) (lf 8412724189696705167388) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 972859990736568342) (lf 53331750395977) (lf 53331750395977)) (node (lf 131407411962027) (lf 7674755344256643710998) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3691241495) (lf 125353386082344) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276699) (lf 7379517379178834346028) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748167) (lf 7674611221371986198536) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 1071957877524906022) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302685) (lf 954873081225707592) (lf 1302685) (lf 1302685)) (node (lf 125908377215173) (lf 8633995060882726027318) (lf 125908377215173) (lf 125908377215173)) (node (lf 122060556353690) (lf 6493947545257412608012) (lf 122060556353690) (lf 122060556353690)) (node (lf 3227927) (lf 7453376422963449479230) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 1053928081825529884) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 8412724216084984234060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497435301) (lf 8191291198819703324692) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433735) (lf 3416479) (lf 1433735) (lf 1433735)) (node (lf 12416606373) (lf 1026915279751708712) (lf 12416606373) (lf 12416606373)) (node (lf 14027432081) (lf 6493920521460625080328) (lf 14027432081) (lf 14027432081)) (node (lf 15906726117) (lf 909828290133966874) (lf 15906726117) (lf 15906726117))) (node (node (lf 153937533632520) (lf 954857688331354156) (lf 153937533632520) (lf 153937533632520)) (node (lf 4228309023) (lf 7896107278036934131756) (lf 4228309023) (lf 4228309023)) (node (lf 8191327264458147414166) (lf 7453340364479616499720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693419988264583256) (lf 882806693443436586) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013854883) (lf 1008918476045942860) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 9150620988537844842550) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101305037) (lf 8781415867995595816972) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 8781560015069509140550) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899020805) (lf 3318163) (lf 4899020805) (lf 4899020805)) (node (lf 1062946280693858444) (lf 8412535038512355262492) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 8486511196778003169364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577781927) (lf 828753600967917590) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940557) (lf 126452897726475) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 1116994970222805032) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 7305586267904576503816) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 7010528450110397169700) (lf 16040943791) (lf 16040943791))) (node (node (lf 10478164980977407000588) (lf 900819990092513334) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4765294659) (lf 8486457131592242069548) (lf 4765294659) (lf 4765294659)) (node (lf 66526963769429) (lf 7969930263337716285448) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014640652350) (lf 7453340386469849055280) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1026915284114751620) (lf 1035944469373550603) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466154191170060422) (lf 8265096210403906191418) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1008928926440472734) (lf 7674737324360576057356) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260715)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 1333088032240467976) (lf 1035951066443415563) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912455614601) (lf 9150503904843137646664) (lf 114912455614601) (lf 114912455614601)) (node (lf 6913040483) (lf 7969741118750436147220) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 8486421093999130017820) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 8634112177562782056544) (lf 16040730831) (lf 16040730831)) (node (lf 59930565173323) (lf 7305766419586253045782) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 14161240211) (lf 100059182333963) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1008923970718318632) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 828753600028393480) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 7969759143044550311974) (lf 2023635) (lf 2023635))) (node (node (lf 6375596055) (lf 963872584167505978) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 9150422830154240180278) (lf 55531042054213) (lf 55531042054213)) (node (lf 1008925627905638600) (lf 6051207673089068548108) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3244301) (lf 936857586492899398) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 1117019160754192486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175328513094792527882) (lf 8634112164368642523208) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1876069) (lf 7305793440084505690132) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 3252619) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 8486529180390187106332) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 6051162634893771505672) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1071986469458690218) (lf 6493992588950267789338) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 118209782145171) (lf 128652189450280) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466155454618) (lf 8486322023603420708908) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610110881943) (lf 7453277314084833198088) (lf 122610110881943) (lf 122610110881943)) (node (lf 974903) (lf 7674728331454972461094) (lf 974903) (lf 974903))) (node (node (lf 1843345) (lf 1008916276754251848) (lf 1843345) (lf 1843345)) (node (lf 125907840311429) (lf 8412670160794827784246) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810525) (lf 828752500785184780) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 8191264200311683235902) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 7379472334386467536924) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724082885) (lf 8486529206778466173004) (lf 114912724082885) (lf 114912724082885)) (node (lf 61029808136231) (lf 7305604289999667413014) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 3539325) (lf 1695919) (lf 1695919)) (node (lf 12349489316) (lf 837769590141796392) (lf 12349489316) (lf 12349489316)) (node (lf 8265082710607389065360) (lf 7305577260705321746440) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1941709) (lf 7305793443383040573466) (lf 1941709) (lf 1941709))) (node (node (lf 10404224882845061103626) (lf 1026915282100977708) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819325087) (lf 8633977040986658373676) (lf 12819325087) (lf 12819325087)) (node (lf 9076798001593970114710) (lf 7453367386077380771848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130777) (lf 7305793452179133595690) (lf 16712130777) (lf 16712130777))) (node (node (lf 8338730055520019054755) (lf 1053954470104891399) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 7896107285733515526202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14832738461) (lf 7969786150348663422988) (lf 14832738461) (lf 14832738461)) (node (lf 3227941) (lf 8191327255104513048646) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 7822257242551085383708) (lf 4228259887) (lf 4228259887)) (node (lf 8707854107422429315212) (lf 8634103163766457532500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805726941383) (lf 7969741119849947774998) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1450129) (lf 819740903416971292) (lf 1450129) (lf 1450129)) (node (lf 101717107859607) (lf 1008916274136809512) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974708232082422267924) (lf 6272586614173472079880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16040960177) (lf 7010555471708161441828) (lf 16040960177) (lf 16040960177))) (node (node (lf 10478164998020038557708) (lf 963870384875814966) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 6644359235) (lf 8412679162496524402732) (lf 6644359235) (lf 6644359235)) (node (lf 8120901717) (lf 8781623031379431981064) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 7969876242132420296752) (lf 3195139) (lf 3195139))) (node (node (lf 88858040197222780681601030) (lf 1117009263874179083) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 8265105217603160948794) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457348696) (lf 828744804740546580) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457325))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 127005338427555) (lf 1035945571099918422) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964745) (lf 8486529196882861523002) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025212113) (lf 7305604288900155785236) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 109960827576454) (lf 3391845) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243495) (lf 9150422815860589019164) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 8412724221582542372950) (lf 6376005711) (lf 6376005711)) (node (lf 15504023753) (lf 7305703369191469744150) (lf 15504023753) (lf 15504023753))) (node (node (lf 1812111379) (lf 954848892238331932) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322663) (lf 963882476215304232) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330785941) (lf 6272631650169745866760) (lf 121510330785941) (lf 121510330785941)) (node (lf 1712305) (lf 882806693040783396) (lf 1712305) (lf 1712305))) (node (node (lf 121506572230805) (lf 1026920777309929483) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624729795) (lf 8486511174787770613804) (lf 13624729795) (lf 13624729795)) (node (lf 123709622509781) (lf 6272559594774731063308) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 8191327243009885143088) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3277119) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 1117015860944044043) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14564270277) (lf 9150539933640156676168) (lf 14564270277) (lf 14564270277)) (node (lf 6913024035) (lf 7305703368091958116372) (lf 6913024035) (lf 6913024035))) (node (node (lf 95117487743109) (lf 3162479) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055115281) (lf 8486457122796149047324) (lf 26941055115281) (lf 26941055115281)) (node (lf 16040714439) (lf 9150639029324633423974) (lf 16040714439) (lf 16040714439)) (node (lf 13355938164705535475754) (lf 7453367393773962166294) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14295408787) (lf 112159246352424) (lf 14295408787) (lf 14295408787)) (node (lf 32439015923739) (lf 1117015860944044072) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232641470487) (lf 7674593206973476683784) (lf 52232641470487) (lf 52232641470487)) (node (lf 135255098540210) (lf 855785095410728998) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1826975) (lf 1035930178205564986) (lf 1826975) (lf 1826975)) (node (lf 112713432342723) (lf 8412616117599299239990) (lf 112713432342723) (lf 112713432342723)) (node (lf 14967087307) (lf 7010438364923710062604) (lf 14967087307) (lf 14967087307)) (node (lf 3211535) (lf 972891881070067792) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 837755296490520604) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 8486457149184428113996) (lf 1679437) (lf 1679437)) (node (lf 107598678076771388835266596) (lf 7674737328758622568468) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302673) (lf 3473785) (lf 1302673) (lf 1302673)) (node (lf 1466531) (lf 819749693805658152) (lf 1466531) (lf 1466531)) (node (lf 14027448525) (lf 7305541231908302716936) (lf 14027448525) (lf 14027448525)) (node (lf 7315742821) (lf 7969741122048971030554) (lf 7315742821) (lf 7315742821))) (node (node (lf 7896026205551422750854) (lf 837764098019508268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124061) (lf 7896044227642150830124) (lf 4094124061) (lf 4094124061)) (node (lf 122609976631447) (lf 909828288926007304) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 7969930279830390702118) (lf 16712130775) (lf 16712130775))) (node (node (lf 2886000675) (lf 1053952273028038728) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 9150548930943806783542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241820701) (lf 828753600296828940) (lf 6241820701) (lf 6241820701)) (node (lf 3277083) (lf 8191246189211708604484) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3490133) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 8633850931400998748188) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793849485) (lf 9150639015030982262860) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911075) (lf 6493992586751244533782) (lf 16040911075) (lf 16040911075))) (node (node (lf 5435957261) (lf 3473791) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1026920777309929512) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 8781316786604770230280) (lf 14295916739) (lf 14295916739)) (node (lf 1957999) (lf 6272640672762163413028) (lf 1957999) (lf 1957999))) (node (node (lf 10671579283) (lf 1053936879865249836) (lf 10671579283) (lf 10671579283)) (node (lf 860289795624386718) (lf 8412634126500250615852) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332287348809) (lf 7453376393276635529224) (lf 53332287348809) (lf 53332287348809)) (node (lf 892989) (lf 7969903260431649685546) (lf 892989) (lf 892989))) (node (node (lf 10773096719422698307588) (lf 963886877550231636) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 118211393167559) (lf 7822338323837052616762) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510338079) (lf 7453340366678639755276) (lf 6510338079) (lf 6510338079)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3408183) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 1117010364392734806) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852041) (lf 9150620990736868098106) (lf 48933703852041) (lf 48933703852041)) (node (lf 15101321425) (lf 7305649324896429572116) (lf 15101321425) (lf 15101321425))) (node (node (lf 221195) (lf 3539301) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 8265042150715703230492) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 9150611998930776129622) (lf 7449731147) (lf 7449731147)) (node (lf 2040037) (lf 855785094336987158) (lf 2040037) (lf 2040037))) (node (node (lf 10403094675) (lf 1026906486276390940) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1053954470104891432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 7231862342004387381256) (lf 119311307415701) (lf 119311307415701)) (node (lf 974947) (lf 7969876235535350530084) (lf 974947) (lf 974947))) (node (node (lf 121506572181645) (lf 1116992771199516679) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 8634103141776224976940) (lf 15235375299) (lf 15235375299)) (node (lf 136904298930391) (lf 7231790286609372577804) (lf 136904298930391) (lf 136904298930391)) (node (lf 3383707) (lf 999903583229689918) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 102815948431523) (lf 1053967664244621323) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027399305) (lf 9150548940839411433544) (lf 14027399305) (lf 14027399305)) (node (lf 15369789603) (lf 882806691967041556) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369121227842846736) (lf 8412679153700431380508) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 44535523156041) (lf 765688910319009804) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407546245291) (lf 7674737329858134196246) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 954848892909928580) (lf 117657073008680) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584825526706189451290) (lf 1117019159478976552) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 103367511432038939215151126) (lf 7231889363602151653384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 936849888703545382) (lf 2023543) (lf 2023543))) (node (node (lf 12819095703) (lf 1116994970222805003) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 8265060179407863906358) (lf 125908377182403) (lf 125908377182403)) (node (lf 14966939803) (lf 7674521151578461880332) (lf 14966939803) (lf 14966939803)) (node (lf 3326223) (lf 7674728344649111994430) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3457357) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1008892084880736284) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 8412679180088710447180) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676933) (lf 7674755343157132083220) (lf 15906676933) (lf 15906676933))) (node (node (lf 1433739) (lf 3219847) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 954857684640038952) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 5534689829625983565832) (lf 14027432137) (lf 14027432137)) (node (lf 7315693613) (lf 7453250302382673575962) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972860937) (lf 918828887084204043) (lf 5972860937) (lf 5972860937)) (node (lf 4228341815) (lf 9150422824656682041388) (lf 4228341815) (lf 4228341815)) (node (lf 135804653068439) (lf 1071957875511640072) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577650871) (lf 7453277332776530870314) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013838499) (lf 954875280517398604) (lf 12013838499) (lf 12013838499)) (node (lf 43435608825923) (lf 8486529194683838267446) (lf 43435608825923) (lf 43435608825923)) (node (lf 1810637) (lf 7453250294686092181516) (lf 1810637) (lf 1810637)) (node (lf 3391773) (lf 8191327254005001420868) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1630343) (lf 3490135) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 7527091322972686172188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510062301325) (lf 8634040113371674230868) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911047) (lf 7674584207470803320854) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940489) (lf 100064618266635) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 954865381221548072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134419) (lf 828744803935240200) (lf 14430134419) (lf 14430134419)) (node (lf 13503516619794991923246) (lf 7453232293481722200100) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1286173) (lf 1116987273641295883) (lf 1286173) (lf 1286173)) (node (lf 1515697) (lf 7896161321232462676012) (lf 1515697) (lf 1515697)) (node (lf 5973401673) (lf 8781541966586139164680) (lf 5973401673) (lf 5973401673)) (node (lf 1933532) (lf 972878686393663536) (lf 1933532) (lf 1933532))) (node (node (lf 15369347237) (lf 1026937269984591883) (lf 15369347237) (lf 15369347237)) (node (lf 127008023109831) (lf 8633995063081749282874) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025162959) (lf 7674728317161321299980) (lf 123710025162959) (lf 123710025162959)) (lf 3162411)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1026943867054456843) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 8265060189303468556360) (lf 110514274869385) (lf 110514274869385)) (node (lf 15101272273) (lf 7305658332095684329492) (lf 15101272273) (lf 15101272273))) (node (node (lf 1269899) (lf 3457383) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 7822338307344378200092) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 8486529217773582450784) (lf 14027448523) (lf 14027448523)) (node (lf 136354878750920) (lf 936849887629803542) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 12013723795) (lf 1116978478823964700) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1026937269984591912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 972894631594852500) (lf 7969732104954111623176) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 679987) (lf 6494019617145101828134) (lf 679987) (lf 679987))) (node (node (lf 4228112411) (lf 918836587893719098) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 9150638997438796218412) (lf 55531042021443) (lf 55531042021443)) (node (lf 136903762026697) (lf 7969660049559096819724) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326217) (lf 936856486981271620) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 129205167055019) (lf 1053968763756265483) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175202411205714526218) (lf 9150593976835685220424) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15772442819) (lf 972878684514615316) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046286980976582794) (lf 3473779) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450157) (lf 8486511165991677591580) (lf 1450157) (lf 1450157)) (node (lf 53331750395921) (lf 765696606900404250) (lf 53331750395921) (lf 53331750395921)) (node (lf 131407411765419) (lf 7969903249436533407766) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5838725143) (lf 125353654517800) (lf 5838725143) (lf 5838725143)) (node (lf 105015911211163) (lf 7527091331768779194412) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441748119) (lf 828759097586614280) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 7453340380972290916390) (lf 8121147447) (lf 8121147447))) (node (node (lf 1843359) (lf 954873081494143048) (lf 1843359) (lf 1843359)) (node (lf 117111478853765) (lf 9150503894947532996662) (lf 117111478853765) (lf 117111478853765)) (node (lf 122060556288154) (lf 828747003226963980) (lf 122060556288154) (lf 122060556288154)) (node (lf 3277079) (lf 7969885257028256448574) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 1116978477548240924) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344237589254090412032012) (lf 8486511192379956658252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1062975421309026468) (lf 8191327227616722354196) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1695879) (lf 3441021) (lf 1695879) (lf 1695879)) (node (lf 12416606357) (lf 1035922479140667432) (lf 12416606357) (lf 12416606357)) (node (lf 15101206729) (lf 828743704423596040) (lf 15101206729) (lf 15101206729)) (node (lf 15906726093) (lf 936849887898239002) (lf 15906726093) (lf 15906726093))) (node (node (lf 1269787) (lf 963864887586111532) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 8265042159511796252716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9076798002144061571222) (lf 7674701293364533772296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 206716307161204) (lf 909828291207708714) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 15235080355) (lf 1026932871938015243) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 9150639002936354357302) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101304989) (lf 7010555458514021908492) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 7969930297422576746566) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2751602697) (lf 3342687) (lf 2751602697) (lf 2751602697)) (node (lf 1433647) (lf 9150404801462079504412) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 8634085149367948017748) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15503777959) (lf 7305658333195195957270) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187977) (lf 85770966990876) (lf 1187977) (lf 1187977)) (node (lf 101717107957911) (lf 918844280247222312) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 7453160220494521352200) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040911023) (lf 7453250307880231714852) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164998020038606868) (lf 918834388870463542) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 5033730115) (lf 8634031084182186917932) (lf 5033730115) (lf 5033730115)) (node (lf 6510288981) (lf 8191291192222633558024) (lf 6510288981) (lf 6510288981)) (node (lf 210014640521278) (lf 7969849220534656024624) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1368103) (lf 1053958868151468043) (lf 1368103) (lf 1368103)) (node (lf 8486466157489772093574) (lf 8412670162993851039802) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1843297) (lf 7969885229540465754124) (lf 1843297) (lf 1843297)) (lf 3309867)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1053965467167572064) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 7896161336625625464904) (lf 14564270279) (lf 14564270279)) (node (lf 7181475939) (lf 828755799856988180) (lf 7181475939) (lf 7181475939))) (node (node (lf 42334217805837) (lf 3441003) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 8633995046589074866204) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 9150621011627589025888) (lf 13893198023) (lf 13893198023)) (node (lf 59930565173291) (lf 7453340372176197894166) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 7748434236364146507923) (lf 100064886702120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039993) (lf 1026938369496236072) (lf 2039993) (lf 2039993)) (node (lf 52232775721031) (lf 7010510420318724866056) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 828759099599880230) (lf 2023603) (lf 2023603))) (node (node (lf 6375858207) (lf 1008908580441292858) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 7527172402059630149686) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117015867454570708) (lf 6124994649384040972300) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260685) (lf 972886383511928902) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 1117021358502264843) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129206375243971) (lf 9150639012831959007304) (lf 129206375243971) (lf 129206375243971)) (node (lf 59930162274341) (lf 7453367392674450538516) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 647199) (lf 3375481) (lf 647199) (lf 647199)) (node (lf 3959873587) (lf 8634103132980131954716) (lf 3959873587) (lf 3959873587)) (node (lf 12396576851988690042896) (lf 6272523563778688778248) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1071986469458493610) (lf 7453223280784909303834) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 819742003734659206) (lf 136348502523944) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104466155389082) (lf 9150404810258172526636) (lf 104466155389082) (lf 104466155389082)) (node (lf 135804250415303) (lf 7674638242969750470664) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 7969876236634862157862) (lf 7986798679) (lf 7986798679))) (node (node (lf 123155906789520) (lf 1008916277022687304) (lf 123155906789520) (lf 123155906789520)) (node (lf 125908377182341) (lf 8486457137089800208438) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510321749) (lf 7010501415318493364236) (lf 6510321749) (lf 6510321749)) (node (lf 3522841) (lf 8191327250706466537534) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (node (lf 130304007577771) (lf 7527046286976412385308) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301387) (lf 8634103159368411021388) (lf 121510062301387) (lf 121510062301387)) (node (lf 65427854647335) (lf 7453178242589612261398) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7600842271574581133446) (lf 3359103) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349489300) (lf 900819985864507432) (lf 12349489300) (lf 12349489300)) (node (lf 1728595) (lf 7453151213295266594824) (lf 1728595) (lf 1728595)) (node (lf 1941677) (lf 7674728324857902694426) (lf 1941677) (lf 1941677))) (node (node (lf 102815008792731) (lf 1026915279751708683) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819292335) (lf 9150485875051465343020) (lf 12819292335) (lf 12819292335)) (node (lf 1777753) (lf 7674728314962298044424) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 7453367404769078444074) (lf 16711884985) (lf 16711884985))) (node (node (lf 1351717) (lf 1053954470104891403) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8265042167208377647162) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1826911) (lf 882806691430170636) (lf 1826911) (lf 1826911)) (lf 3162407))) (node (node (node (lf 79174032212100) (lf 3490145) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449485359) (lf 8264979100320919928860) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898083468) (lf 9150611997831264501844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407143297191) (lf 6494019608349008805910) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1712273) (lf 837755301926486044) (lf 1712273) (lf 1712273)) (node (lf 135802102669479) (lf 1026930672914726952) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 828747002958528520) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1958097) (lf 7305703376888051138596) (lf 1958097) (lf 1958097))) (node (node (lf 10537361557) (lf 963870385144250422) (lf 10537361557) (lf 10537361557)) (node (lf 13356277955) (lf 8486466138791496826924) (lf 13356277955) (lf 13356277955)) (node (lf 66526963769417) (lf 5534689831825006821388) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 7674737344151785357360) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 1117009265149542484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 9150548933142830039098) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401457348688) (lf 7010438369321756573716) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506477))))) (node (node (node (node (node (lf 548869) (lf 3260721) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 1035945568885194763) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852101) (lf 8634103149472806371386) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101321437) (lf 7453178241490100633620) (lf 15101321437) (lf 15101321437))) (node (node (lf 109960827576452) (lf 3424613) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 7527172387765978988572) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 8634085150467459645526) (lf 7449747535) (lf 7449747535)) (node (lf 2040039) (lf 7453277321781414592534) (lf 2040039) (lf 2040039))) (node (node (lf 1812127763) (lf 963856091493089308) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 1008918473160097832) (lf 135802505322647) (lf 135802505322647)) (node (lf 117112149942421) (lf 6493992579054663139336) (lf 117112149942421) (lf 117112149942421)) (node (lf 130857723101360) (lf 972878685588357156) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10537312397) (lf 1026920779927552054) (lf 10537312397) (lf 10537312397)) (node (lf 14161600707) (lf 8634085127377715462188) (lf 14161600707) (lf 14161600707)) (node (lf 119311441764553) (lf 6493920523659648335884) (lf 119311441764553) (lf 119311441764553)) (node (lf 3449251) (lf 8781623053369664536624) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3309887) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 1117015862219309152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502109321) (lf 8265105225299742343240) (lf 119310502109321) (lf 119310502109321)) (node (lf 15504023779) (lf 7453277320681902964756) (lf 15504023779) (lf 15504023779))) (node (node (lf 112709673787525) (lf 3244399) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215841098488869093392) (lf 8634031075386093895708) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040845519) (lf 666607519493423112) (lf 16040845519) (lf 16040845519)) (node (lf 13355938164705535279146) (lf 7674728322658879438870) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10537312389) (lf 116557292929064) (lf 10537312389) (lf 10537312389)) (node (lf 11584834534455804051498) (lf 1035953265466703912) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 47834326425623) (lf 7969741112153366380552) (lf 47834326425623) (lf 47834326425623)) (node (lf 991349) (lf 882806693175001126) (lf 991349) (lf 991349))) (node (node (lf 10671579287) (lf 1053944576715079738) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 8633977046484216512566) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967087259) (lf 7231799293808627335180) (lf 14967087259) (lf 14967087259)) (node (lf 3244303) (lf 999913478834339920) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350187) (lf 900805692213231644) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921925) (lf 8634031101774372962380) (lf 44535388921925) (lf 44535388921925)) (node (lf 13134604257418382180388) (lf 7969885233938512265236) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1433745) (lf 3506553) (lf 1433745) (lf 1433745)) (node (lf 1466515) (lf 837764092583575592) (lf 1466515) (lf 1466515)) (node (lf 123709085573321) (lf 7453115184498247565320) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315742797) (lf 6494019610548032061466) (lf 7315742797) (lf 7315742797))) (node (node (lf 1543675913) (lf 900814492534374444) (lf 1543675913) (lf 1543675913)) (node (lf 4094009373) (lf 8412553061706957799468) (lf 4094009373) (lf 4094009373)) (node (lf 118211661586583) (lf 936849886690279432) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 8191327237512327004198) (lf 16712130743) (lf 16712130743))) (node (node (lf 87650737709102135901454371) (lf 1117002667811340360) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8412670172895966150788) (lf 8412724203990356328502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241755165) (lf 7453232280287582666764) (lf 6241755165) (lf 6241755165)) (node (lf 3293467) (lf 8781541999571487998020) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122439) (lf 3539285) (lf 1122439) (lf 1122439)) (node (lf 130304007577741) (lf 9150359765465805717532) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 8265105231896812109908) (lf 130305886871693) (lf 130305886871693)) (node (lf 15504007367) (lf 828752501456273430) (lf 15504007367) (lf 15504007367))) (node (node (lf 3288473609) (lf 3506559) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 1053942375476805672) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 6051207670890045292552) (lf 14295916691) (lf 14295916691)) (node (lf 7449960551) (lf 828753601907441700) (lf 7449960551) (lf 7449960551))) (node (node (lf 12550660251) (lf 1053936877918584843) (lf 12550660251) (lf 12550660251)) (node (lf 12819308721) (lf 8486421102795223040044) (lf 12819308721) (lf 12819308721)) (node (lf 66526963769431) (lf 7674737322161552801800) (lf 66526963769431) (lf 66526963769431)) (node (lf 761917) (lf 8191264189316566958122) (lf 761917) (lf 761917))) (node (node (lf 11611185315) (lf 963886877818667092) (lf 11611185315) (lf 11611185315)) (node (lf 127007486189767) (lf 8265060181606887161914) (lf 127007486189767) (lf 127007486189767)) (node (lf 12913153249393488019486) (lf 7969849200743446724620) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3326247)))) (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 1117010363385823243) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 9150639005135377612858) (lf 114912455614661) (lf 114912455614661)) (node (lf 123709890961617) (lf 7674584206371291693076) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 352267) (lf 3359079) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 8412616103305648078876) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8634112172065223917654) (lf 6375989319) (lf 6375989319)) (node (lf 1876169) (lf 882806692101259286) (lf 1876169) (lf 1876169))) (node (node (lf 12013707411) (lf 1035913683047514123) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1117004865827602472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 7305649318299359805448) (lf 121510330671253) (lf 121510330671253)) (node (lf 974931) (lf 7674737337554715590692) (lf 974931) (lf 974931))) (node (node (lf 990878240020267148) (lf 1116992772206690358) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 9150611975841031946284) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136903762043081) (lf 7305577262904345001996) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178761) (lf 1071961177267748926) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 1053967666459263076) (lf 129204227498147) (lf 129204227498147)) (node (lf 14564270217) (lf 8412724213885960978504) (lf 14564270217) (lf 14564270217)) (node (lf 15772475619) (lf 891813891221798932) (lf 15772475619) (lf 15772475619))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 8486466129995403804700) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412365) (lf 101164465954828) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900137643) (lf 7969885235038023893014) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1237015) (lf 123154362794024) (lf 1237015) (lf 1237015)) (node (lf 11584834533905444192282) (lf 1117021358502264872) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103367511405016791359471638) (lf 7305676339897124077576) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 991351) (lf 972878685722574886) (lf 991351) (lf 991351))) (node (node (lf 14966579351) (lf 918844284206678088) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 8412634131997808754742) (lf 117111747322053) (lf 117111747322053)) (node (lf 14161633435) (lf 7969669056758351577100) (lf 14161633435) (lf 14161633435)) (node (lf 3162391) (lf 7969876249829001691198) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3490125) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1026906483658653724) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 8634040108973627719756) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676901) (lf 7969903248337021779988) (lf 15906676901) (lf 15906676901))) (node (node (lf 1695883) (lf 3375485) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 963864884028997672) (lf 12550824099) (lf 12550824099)) (node (lf 114912724066449) (lf 6051198663690790535176) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315497005) (lf 7453277323980437848090) (lf 7315497005) (lf 7315497005))) (node (node (lf 153937533648916) (lf 918828891312324652) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228341791) (lf 7527172396562072010796) (lf 4228341791) (lf 4228341791)) (node (lf 135804116066455) (lf 7231979435594699227144) (lf 135804116066455) (lf 135804116066455)) (node (lf 1117028512710705334) (lf 7969786166841337839658) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 15235063971) (lf 963882479772155980) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 9150611981338590085174) (lf 56629748359235) (lf 56629748359235)) (node (lf 1810589) (lf 7674611223571009454092) (lf 1810589) (lf 1810589)) (node (lf 3440925) (lf 8781623064364780814404) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907596) (lf 7822239228152575868956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793800333) (lf 9150548947436481200212) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911015) (lf 7969732112650693017622) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187981) (lf 117656804573195) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503578646) (lf 1008908577555300392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728707) (lf 7010438362724686807048) (lf 1728707) (lf 1728707)) (node (lf 16040943847) (lf 7969741127546529169444) (lf 16040943847) (lf 16040943847))) (node (node (lf 15944730714125) (lf 1116987274916986924) (lf 15944730714125) (lf 15944730714125)) (node (lf 12752191664) (lf 8265096202707324796972) (lf 12752191664) (lf 12752191664)) (node (lf 8120901719) (lf 7674755336560062316552) (lf 8120901719) (lf 8120901719)) (node (lf 7449862207) (lf 1071957878195994672) (lf 7449862207) (lf 7449862207))) (node (node (lf 125905692565637) (lf 1026937272601968724) (lf 125905692565637) (lf 125905692565637)) (node (lf 7896134315035445444742) (lf 9150503897146556252218) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967038159) (lf 7969876222341210996748) (lf 14967038159) (lf 14967038159)) (lf 3195179)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 1026943869671735392) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013063) (lf 8412634141893413404744) (lf 119311039013063) (lf 119311039013063)) (node (lf 1013431976714764496) (lf 7453232284685629177876) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1400971) (lf 3539303) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 8265060165114212745244) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 8634103170363527299168) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 972878684648833046) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 94567328481320) (lf 14161207443) (lf 14161207443)) (node (lf 1515703) (lf 1035944469373550632) (lf 1515703) (lf 1515703)) (node (lf 990909030104334484) (lf 8781388844198808289288) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13651122103079349665842) (lf 828755801064947750) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6375596059) (lf 954865384644313146) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 7379535399074901999670) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904298930377) (lf 8191020978444014092300) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 972885284000301124) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 129205167022243) (lf 1117019160485757030) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291179273090748661770) (lf 8634103157169387765832) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15772442787) (lf 7453340371076686266388) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980775231620) (lf 3506547) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686289) (lf 8634085118581622439964) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 5460866824533992112136) (lf 53331750363153) (lf 53331750363153)) (node (lf 129207851638955) (lf 7969930271034297679894) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5838921751) (lf 126452897726504) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 7822239236948668891180) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610110881991) (lf 7231916385199915925512) (lf 122610110881991) (lf 122610110881991)) (node (lf 974951) (lf 7969849215037097885734) (lf 974951) (lf 974951))) (node (node (lf 1286289) (lf 963880280480464968) (lf 1286289) (lf 1286289)) (node (lf 125908377247941) (lf 7896161326730020814902) (lf 125908377247941) (lf 125908377247941)) (node (lf 120960373571738) (lf 7453178237092054122508) (lf 120960373571738) (lf 120960373571738)) (node (lf 3326231) (lf 8191246185913173721150) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 6715389547731715719196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 8634085144969901506636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 6272586621870053474326) (lf 1892455) (lf 1892455))) (node (node (lf 1433759) (lf 3473789) (lf 1433759) (lf 1433759)) (node (lf 12013838485) (lf 1053936877918584872) (lf 12013838485) (lf 12013838485)) (node (lf 14027399313) (lf 7010429355525432049672) (lf 14027399313) (lf 14027399313)) (node (lf 15906726061) (lf 7453340374375221149722) (lf 15906726061) (lf 15906726061))) (node (node (lf 85231410240267290920763402) (lf 1008900883591462956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 8412616112101741101100) (lf 12819325111) (lf 12819325111)) (node (lf 9076770979996205891734) (lf 7969849198544423469064) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583256) (lf 936849888971980842) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013887651) (lf 1026932874555457612) (lf 12013887651) (lf 12013887651)) (node (lf 56630151012419) (lf 7527172404258653405242) (lf 56630151012419) (lf 56630151012419)) (node (lf 14832804045) (lf 7453277316283856453644) (lf 14832804045) (lf 14832804045)) (node (lf 3359011) (lf 8191291226307494019142) (lf 3359011) (lf 3359011)))) (node (node (node (lf 4899086345) (lf 3375457) (lf 4899086345) (lf 4899086345)) (node (lf 3288719403) (lf 7379535384781250838556) (lf 3288719403) (lf 3288719403)) (node (lf 8707800064226900869260) (lf 9150593983432754987092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407143526599) (lf 7453232285785140805654) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456905) (lf 85771235426332) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 954873077803057192) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400632900) (lf 7674521149379438624776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1076488969238724782) (lf 7969759141945038684196) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10478164998020038606860) (lf 954863185621057590) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 5033746499) (lf 9150539918246993887276) (lf 5033746499) (lf 5033746499)) (node (lf 66526426865737) (lf 8781587002582412951560) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 7305793455477668479024) (lf 3162371) (lf 3162371))) (node (node (lf 30239321546787) (lf 1053958870366240852) (lf 30239321546787) (lf 30239321546787)) (node (lf 8486466157489704943750) (lf 8486457139288823463994) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332690018385) (lf 7674755338759085572108) (lf 53332690018385) (lf 53332690018385)) (lf 3326251)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 1053965467436007520) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512009) (lf 8265096218100487585864) (lf 13490512009) (lf 13490512009)) (node (lf 6778806339) (lf 7305676346494193844244) (lf 6778806339) (lf 6778806339))) (node (node (lf 80999653353768227677749252) (lf 3457387) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 9150503880653881835548) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 9150639026026098540640) (lf 14966972619) (lf 14966972619)) (node (lf 59930564976683) (lf 7969849206241004863510) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1220629) (lf 102263641554984) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1117010363385823272) (lf 1531963) (lf 1531963)) (node (lf 52232775720983) (lf 7231871349203642138632) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 7305703377987562766374) (lf 1859795) (lf 1859795))) (node (node (lf 1302683) (lf 1026922976333217803) (lf 1302683) (lf 1302683)) (node (lf 55531042021381) (lf 7822320307239519846454) (lf 55531042021381) (lf 55531042021381)) (node (lf 1117012018962530504) (lf 6272568601973985820684) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3293453) (lf 999907981276201030) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 1117021359777448042) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772262603) (lf 7896161338824648720460) (lf 15772262603) (lf 15772262603)) (node (lf 13134604257418382426180) (lf 7674728321559367811092) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 81605370723245044590002182) (lf 3408249) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 9150611967044938924060) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502292496) (lf 6493884492663606050824) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1062978719843958954) (lf 6272640667264605274138) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 963857191810515078) (lf 136347495235595) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 102816283967642) (lf 7379535393577343860780) (lf 102816283967642) (lf 102816283967642)) (node (lf 119311441649815) (lf 7969786148149640167432) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 7674737338654227218470) (lf 7986798647) (lf 7986798647))) (node (node (lf 1335331) (lf 1026930675263766600) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 9150539923744552026166) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510321741) (lf 7231862344203410636812) (lf 6510321741) (lf 6510321741)) (node (lf 3162395) (lf 7453376426261984362564) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73735) (lf 3391829) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 7822194192156302082076) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 9150611993433217990732) (lf 114912724082829) (lf 114912724082829)) (node (lf 13208400242012121219142) (lf 7969687076654419230742) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 101167016476820) (lf 918834384642424872) (lf 101167016476820) (lf 101167016476820)) (node (lf 5839167571) (lf 7674512142180183867400) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 7453376403172240179226) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671595675) (lf 1026915282369413164) (lf 10671595675) (lf 10671595675)) (node (lf 12819292319) (lf 7822338316140471222316) (lf 12819292319) (lf 12819292319)) (node (lf 53332287348821) (lf 7969876220142187741192) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905708208312) (lf 7453376411968333201450) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 55528088969251) (lf 1053954472319729740) (lf 55528088969251) (lf 55528088969251)) (node (lf 98531217821735768226848774) (lf 8412616119798322495546) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510338135) (lf 909828289194442764) (lf 6510338135) (lf 6510338135)) (lf 3211559))) (node (node (node (lf 900799099506311300) (lf 3514795) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 8412553052910864777244) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 8634112170965712289876) (lf 1695823) (lf 1695823)) (node (lf 135805189808295) (lf 7453250300183650320406) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027202705) (lf 900805696441352220) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 1053952271081603112) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400518164) (lf 7305604282303086018568) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1958065) (lf 7453277329477995986980) (lf 1958065) (lf 1958065))) (node (node (lf 10537361549) (lf 1008906381149601846) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 8634040091381441675308) (lf 13624713411) (lf 13624713411)) (node (lf 6510288969) (lf 5682263784414951669772) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 7969885249331675054128) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120682653817520134) (lf 1008923973335646294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 8412724206189379584058) (lf 40136939708425) (lf 40136939708425)) (node (lf 1585320401457315920) (lf 7305586274501646270484) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522861))))))
set_option maxRecDepth 524288 in
private def p36422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac8ab5171834203728b7c1c903e545b61f48556a1db43b4113516b852e1bda8b4c067009a02023d4c7a9017d459e024806700f94596026900ca06f013481b5163883e02028b0c0ff22bf126406e515da17a028a843d0870279456e034813f210f006c8434087809e021a8acc60b0aad455e3378208a2ab20cc3c75135817e44d43d1478380be02443c19138a26f017c89b515380d6106433a83f4a2a30ddc898514f8e4e3fa2860d0c1017d453613f909a9feb171c7fa514b906a21064668840a293017c05f87a311961e3c03d800522510ade15b80dca28f03ec0de514580d60a3406e5143881212ea8a0c195011a041c89fc2e9218544f601b80a2a26f085489b51398902017c1bb9138a277017c89cc40307b544de818909a8f4f1e9c05f51359196214c25e47a78f4e439403d47ad8f5a02fa899c50d0b4544c6350843aa25f439442b43ab87561952896c7a3017d44ae12182a8a25342740fe5031a0620ab2893c1290a2d22ce46988b30e2d44961918354a247439440250c1a1820802412c8a9104942a600a80bf21521dea890c10b05b9447e43987f4a15f025c857511d80d206bc29d813ea2370654046911a906322ec418483d905220f288dc35502ae4466413911790e61f1a85ed0bd017d44563d280bea1570c8c05f90ab02ad42e60e490b8a22743943cd422186460882846c06b2119444687e82190fd6231287ec72721f9205e4698816a21f22a43f9510d80ce442e0259086a213216c41487a0a20f088c04f879f8fea21cc3cf5105851a081a881c75522031da445f88d311a11fae45787eaa1ff0fa42ad47898f122192846c28d211943f639787549183230c46047ab8f5602fa87dc11f05b943e6436887f11cd217e469885ea1b7071486d909aa1ef1ce42ef8774a1eb06a41b250f3857a0d3419450f181de42ea877c49b01b91e160768784a12b03140659094a13f01a40d6909ea1db02fc85487eea1d7232c3f64083809a020a874c1c50cb6080a873c8bb0fc1439645d879080fb03b403e50c380c202fc8618138902b237c40a50e381b20d92863c7ef218e0aa23ccc8cd0f313fd638b87691fea22c2870c8dd0ee9437e393907b11bb1da47fa88dca1471c5c8518882a1bb014c05750db844643663ef90d7919a1fba860d0c10fc1435603190cca17b1e8c46587968f0b024c02480ae8f0720f405f87850f591de63ee87e50ef21e0c3c7883b2179434e3d380bea17b42f403d50d186e602fc1ed87a7106f22ec41b50cf8fca21cc41d50cd838a07f2865c3770a520f82802c04d2009432604f82a70f32431e4668802a18b026424a80dc8f6722ec3d950c38f66430645d87a6a17f02fc3d582ab10131e0c40450bd800e0f6a85dc093030e42523d7c8cb0f5d42e614c806b05ee081a85bc8a90f89429685287dca16b0a6418850b391961f72858c8cd0f8142be0e582409067232c41950ad817e42ae3e090a9919a1e923bec0bf0f4a1df43e08158a14f042c09e47b58f6a22a43f150a591961e3a851c8df116142863c187e49137234c44d509f85f204f284ec7e5017e1e0c3d5509b838a07ea84cc2a7212f02fc40088cb0f45425602880aea1270314848c0c706c9423e0358299211b0724103508b80d60a640e48208a1131cbc3b98fe70ea5108e0278422a10f03d403e4fe98e5e3fa2409c3af0bae14423c5c78b102542162c4875ea107074c0ea8724a10304dc0fc8e7a8f131e24463507f8b8217ea83ec8bd0f1b1e3446e907b8e5e1dd283cc2c105b90c6e3a3831b0ebd41de80c8032a0eb17ec39584df10f6218427c50738396014c0f9506d89c2162483650718e761dd2837c4e10bb241b609485129017237c405506b81b617ca834c85f11a621e2833c5cd0ed9419609b82eea0c7176c830c6db0ed9417e3e788619186218282ec137029d1eee3c487baa0b7015c0f947878f0e203c177505990ba21a646f8868a0af0ae415880dca0ab1be43b65053805a00bc31c50518e8215a409b852ca09f0a5411c504d852608ea825c6d50b9a10fc23950498ea6411e2fc90459182230c43d5043803600bc1e050419bde093c7bd503f80b20f2281ec1cd03960cfa81dc33b067e025c0e58295047540e62a58543023940de03380f700f9020e033842f010540d62e981bd03460dba819c2a920631f744658800a05f0324816c0d9037940ae03683f10e920fba03fc06701ea01fa41cc839205322a43da502780da1274812c3f12047199c3388724a0430b0c16d501f819e0354019501d8e52191c80dc769110e230c46a5019839a073c39245538e92154c036849d07e1405e036849d07dd40563ae85a2a027129c06e50118e321c7c2aa500f834206f2806c0f52017019c03e442781ea019c213807ea013042c09650078ba611f2802c067085a0202801c6e30ed9400603380f7010110a60338429010115662ac871b0aa53ffe309876c9ffb06940de86070ed9103e2aa85530e92125c036840f06fa0fc2211c06701f2108c03f4ffb89d613b439182db1ff307c40f480328eaf1cd42c087569fef176c3b64ff591be233a7f9c7270eaa19047f8c8bf110b234c4424fef8dc63fb62e9876c9fd71c9c39786810dca3fa63aa87731fcf22f47f2c8df11b93f8e39387330ade1d5a7f0c7270e6a1d5a7efc4e509ce00ca7eec1d10526083a3a9c7270ea5) (ReplayFast.packedGroup 6 0x5aa1f9c06d07e50fd603683f487df01b41f74791870a405a213c04d20010f5e07c9004854f013c21340bf80d63f7203ec29d21dd000e00180bf1e6a3d640e28ed7011a3dcc13c8ee31c6e01f46f280e3049200fc0b7910680fb3b8c71b8ed700fa354c7b981a11eb201a40a182a7032e3eec29d814d1f710a9e01c821501ce04140e2808d04f2018c0a68fb90a7e14ec7d983d71f7502fe00190d90f8202fc7678f211e9a375c0468195050a0c8c0e282270fea21cc3e3911682af0b6477f40bf82ae3b3478c8d31042a039c0318195011a3b8c71081a104f601a409e8143005a006c08b81150f22070477a814d1eca14fc2a0853b1ebe1c947b3848f017e19243d181f31196090c40082a68f2308540738063032a023401c810504f605347b2853f0a763d7c7b383d7891e02fc89487a30f4a232c466878f0ef601ec1e7801482af09ec04781571d86340486d8db682af3b8c0d0827b00d206541918157027a09ec0478323038a089c3f788cd0f4a1fc445d87e10f221dfc0318195005e04047438eed01ce085405f90cd08fe195c7ae816f0072005403d83d707f20fc46f84f5d8cae11fc6c88037002a01ec1eb83f907e2390a776ccdd02de331a0abc08f1b8e385c124810502de089488781569dc706843fdc069214d1f0600187c11d9e3c847a68285038a01a40d0813d003604043e247c1a1b2000c3e08ecd0ff634c2770c63500653b7e16c8ef48ff73c640d08069027a042c71080390036050c077821500c60654046827b0ff6348e0a68f648ff7039c049853f0a763d7c7b3848f017e42643d18243119602cc3c7807b08060ffc7b1846b1eb91fb645787fa8fbb085415647c1a1b2000c3e081c5034209ec034813d028600b400d802f0202042c3e28d011c0e039c10a80391a460714031808f033a3b8c2a5853b1dbe3b84202807b0f1e232c3ee87ed21360d2c1134d238342464c0c58d010072085407381c501de023c13d809300d2348c1118243048a02cc8ca8ebc9a470714031808f0fe21fbc45d88cd0efe1e443f087a5002a01ec86680bf079e0fe432b847f07e23b7a3e2c0ef01263a1c0b691908f8343640018d231d860684034813d0202006c0168323032a03bc047827b01261f0410b8eed232605b40c581570f8a22a43f98225048602cc8cac1f30dbe1db23e0c10100360c8c0ca80e7011e09ec8c9816d02ae1f0446688030559464e0778093232302c4057918f9fde06f288bd117224b01a40d0813ca22f0234080810b02ae05bc71350d98fca000a843c249048a3702743c08f032a0c8c86c815680fb0124034807c8fcb01a40d090868007000c3f28f351ee63b5c7ac8e6ba2ce379473591651e1139ae13c808d038a092411187ef119a200c071821105511f963f28ecf1e423d3474381950646041c14281c5222d1f9613d91670fca39ac73f8dcd05d242ee85d910ba2ca3bd285dc0e300c60704108824f206607ea735c27b011e071485d8e5d1b560c8c11387f111761f6c12481c522ca39ac108804103c942ee0e2808f04f642ec6db80e30492088c155c7ef119a200c15550bb8332071413d83231cef041c88b47e584f6019c78c8ec31cee371c04781950646041c12482250fea21cc3e3815702de442c70b40038fca000c79a8f731dae3d646a990bb1d3912fe42984bea177039c0e2808d042a09e407781471c6e42ec1218ffca22f023488b40038fca000c7908f191a463b0c8928e76a1bb023c0498227044a070c12190dd1dd9449608381950646023c13d815b011e1f1445487f3044a051c12190f11c2d000e3f28285224a46041748e5d1d0e33d473f808d032a085419181c5044e1fc43fa88bb10e61f6c3e3808d02b6000c0828e0105b239ac12281e4a24b0a1403191251a023b3c7668e5d042a023c0e2909b0fc2051c45d8e070fe243c41218222a24b0a140468195231e0c8c0e282270fde23344109124a31f39fc69880ef1eaa052c0a38f651c42061c88c918ea30f18443b65119834a182c0de47e58fca44621fbc06d07ed46160e0824f03c9446679a8f731dae3d646a98de504f2023486dc1c5042a039c1248ffda18e088a3f2d1850fca3b0c6808ecf1b6e3b340318285042a022c12490da8fcb46143f2808d032a461c0ca808d050a3ff47a68e8706460714083911782b6436688782269ffb0a140ca808d22320854073911721b2052c0a38f651c42463c8c8860b034a3ff48c6519180c611fc25184a721823d7c32d8f689ffb182c0d282850ed606247fe902f01fa17cc7b1851b0a6e45042418f5ea31f3d942dc85b509d2138c308831d0b3944660ca808d1a6233d41919125020e44640ad518d8be6462e27485b6a1b30a14031808d1cfe36ac191909b0492436411251898dae09ba8c2d1851d860ba472e5185811a06548c291879e423c6473b8dc704f60c8c083824902b60894887d10f0f894616046828505d23a1c67a8e7f1b5608540738323038a092486382268fcb3b4c7c491810fca3caa413c873104d445e1428063032a4494411909a8fcb0a140318195011a3d5474991830646041c84d815b222e1f92411c7e11176208a8c1cf6b042a35128c0cf2b22ff0ba47494845905221128bec7970f7f232c3df517b8116038c1278041013d45e601783c6a2ef02540d59160a2eb01ac0d082fb027945ce0e4829b22af)) (q (ReplayFast.packedGroup 6 0xfc3cf4dc186d2459c8c14d3b85860cfa00ac225038a00540018db71a760da46ef4db781ce389a69dc01501ce08940e2808f00060da470b8e31028e3a4c0d1804706020b72211d0e500f5011e69d813c802b08947358db701d6038c6638df7084637ac0e2827722ca421c6e08223008e00526dbc1c51b6e389c6634db781ea36dc73bc04d201536de0e290871b6d39ae001916706d2351225fc87f097d39761b983da9c6f1b5c1364e27849236da710c1ad0ff5385e87882431ec9375e1be84130789373636a876c9b6f09dc86382229aa7406c3224d3b822a0b72698c65107891efe3df87968f3f027c3cf8222870703f40de438187060e0439248d580a609a423880b2895b065c43f43cd8db602ca112cf2b02af0da400140158fe21f6c0f24003800608941e680151d9e3d346eb8f73038a0c4c713828106460b9411387f121ce07ec88691831a76084c0ab431382de0c4a1e8c2790422038c020824f1eb9005611288d5002a084410a8ef522ca34c200ac003044a235476683cd1b9a00547ac82e507a234c42568f549a4703f426d477d8ef604fa256c03701c60654046827900c61df43ef90a10f321e4c3d5807b08fe0fe46918ef51b6e028422284ad1ec603f426d860d1ece124c37e8f689a4700dc3ef87d923091df60ca827905ca07ec100800f03823bd46db8d5301c6023413c80631a461df26f2d0b102b1348e01b80e31a461e3c3dfc7bf02b1348e03d8e171a4536de0b78d5385b238821e8d10b01c609e40e0824f206607ea00acf5905ca0c2c73f8d531a62085417280e304f2065404681071aa634c40a38e21006e397403181fb0fc6428481487930f5604e423f851b00f600541fc83d106e20fbc7af4d5384f242ea46ac22504f20f3400182e5038a23546db824904461fc487381fb0422085475e91651a0123560e2827911aa1fc43f990e7104a07ec10a8eed1cd6354a46ac22704460c8c1248de4879b089400183cd05ca3dcc7678f4d06460a040e288d4879b000c1e68e369cbb070476f4e37862e3d5270bc47f0cae0fe41e98f5f0a7e0fd2703c051030e464a1e6c22522ce0f3400148d59dda208611390d710411dee3a6830c879b0714047827900c60b9407788d51aa63b5c10a80e71be21f7c85090e721ae1e4c1118243048a43c47848e3700a6041401c80b3015e1dec03d8147029a176c74e8fb9079a434c0cb8fbb1c0e44721e6c3f906e211fc1e68fb30a7e0fba46ac1c504f20b9446a81a11c2e084410a8d111a02014c8c981870f8a041466e4e17838a09e46f887df2166435c40082270646340407382ac9c0f00b48ca48d5838a09e446a82151a0233d419181951ced23560e282791be21f7c86b822704460c8c1218d011cba43c40a38e068627041446a430b86161c741894dc7a19e0f6a112c00305ca3b0c79a8f191e420c8c1408e171b8e092411287f3104a3bb270bcf351e32000c1728ec3032a0c8c7fe8fdd030e385a7eecec3064606547ee8ffd81de0a0486e87f3104a0d527eecec3020a0a04191816d22353d9613b8ffc9ebb022c8644eff81164572743c0632251237e03190c091b701b4812478389121e0a46cc279226d1de603287788aa7154c2aa48d7870a409a46ac2811d0d0886047822091a703a48a148cf812244c2466c09122a1232e14291409187019487448bb8916432a457c5db206922b603691629157120c89d48a9811644f203dc05f00f5190e39486428c8b1ca432241fb80c607ea051c08b0145088e047822282b302340ac415b811a056a1eec06507b90f6e03283da813f022c04f4437812210da1ecc06507b10f8603283e087bf01941ef41ff80c607fa101c063040507f603181fc8403018c100413980c204e221ac091086910e604884388143022c05044fb8e5613ea27fc72b09fd13f639584fc89f31cac27c4227811e089a21dc09108751d5639387548eb31c9c3ac44f78e5613da112c08f0449191e39486468c7f1ca431f46418e521902449c8c31125203e461880e8f73230c3dc48879186221a452c8d3119d212646988488f9b234c3e6477f91761dfa3edc8bb0fb521fe465912c8eef232c3bb483f91962292415c8cb107d207e415881e8fff20ac3ff47d590561f523dec82b0f7921f643f887c90db21fc436486590fe2192427c87f109d1f4e43f87d2913f22bc44f4895915e2252426c8af1099222645788888f03237c3c041c791be071a44cc8df1131223e46f888e905320a44564875905221d242dc82910b521ce43988aa90e322a4438477b919a1dea417c8cd105d1f6646687d88ed3236c3b448d191b21da2467c8d10ed122e64678768916f235c3b448b591aa1da238bc8b90e2d22c645b87168faf22d438b478191621c5a0e3c7d7038d00563c080148eff1dfc00a477b8ef600523bbc77700293bb6191819505020d526f8c06322991fd624b91528fdf01ac88247e18bb241b23e0c74521091e9604b904c8f47025c82740b7812602da059c0930165081e035820688870264221420f80d6083a105c06b041508260358208841b01ac1064241812e090211cc097047108ee04b823a847b025c11e423f812e08fa1f8c06d07e104f6034813c828701a40a1414580d20512042c067010902c604980b0815f024c05740b5812602d20a0c069028104fe034813e8103019c040416b812a) (q (ReplayFast.packedGroup 6 0x1b6405691a29ba707b417040ada28222fc4248dd3236227cc8df80ad13b20e5c8de40ada37e0e448a088bf1ba621248d889f30b7a1b642b988c710fa1734825915d12c202b44878345134607b423ec2c305c102b6056847ca2bb0d1c1a1890f13460b0c0b182dd06d20cea825d1bf0722450445f8dd3109246c44f985bd0db21c9c452915d12c21b2451a8629209610fc37e86b8a2bb450445f808d1ba621248d889f30b9a16f436c88c710fa217c40b87cd011e470c48780ad238245744d187150659470e2de808d011605da8dfc6d9237e419c4ec51c18b9a02b40b1818ea37f374c8a088bf109246c44f985bd0122022c22a84b3237b1a3c4e151b18122022c8d884e30b96145c1c883b3076e270c4ec84b308a946c62dd85bf13b2138c1db8516a28345044e1872f2362286c2be8752a3771d342ad51b98e9a0c3a8a0c72f228246c450d8dd30e5e1d4c2b9856713e6281c8dbc3b3236b138428a51b19ba646c48db91b9236a0ecc28c51b98e5e45028dbc5d1236b27cc2bd8758a3631cbc4e191b10ea546ce45b889f0d5146c66e9855d0aee15ac4f98a070ba246a627085129ba7374c8d489f30b8a243c2de81b9143546be36f919ea3531cbc09487551ba6243c2e389d90b761d8c45f889b234b44343b64dd38e4e024404591a51ba61b6487786db0dba28ac450889f13b2258442791a9116d46b6118833ea35717742d951a988b20d1c1ce890f234f04a44f951a58d86374e6e991a3a33e286a8d0c6290d71467e2e4876ca33b173421f85b0a337173c8cb51998fa623428cbc1630b65374e2c0872f0ea622fc6e989f30f9a047c046808b02e64656094890e9ba71cbc2b98dd321eb43d443d519390ca46464638752a30b218427c51838dae1db28a9c6a91469374e2b9811f011a022c04785fb0bba177c50384e91ba6460c45f87cd102e217c0bc84f9121e1c542e7832d22a616ca8c1c5730eb1460641788549ba7177c50385730e5e374c8bfc8bf0ea5374e3b284e90bba047c046808b0f9a205c44d8173121e173c2d981631ba6268a8b8c87910f6217c8b1c8c109f21c3c3a9515f8c5a18ac019515d8ae613dc1c8847d88fa45562558600a2a7058c4d1515189c616c28a6c39d13e50ade15782b6a28723047f051418aba1d4a89ec12905c144ee3b690ef8d8643ba89bc6c30ed944a611886ba88af024404585cb0b9a27cc4ec845708b212cc1ce9128a26344043a9512d84620ce2894c9c30d1e28aa88dc231222f0b0c19c510f839608ea886c6d50dbe442e51a8a2b220f024404790eca20b1b0c048808b011e1d9c2df89d90dc61b5436f8961146a28ac30e86a911461ffc49cc25703c224e287ac8c10ea543be048808f0db21b445158a3521db18743544dd3868a243c0b085cf09d2023c0aa85dd0b62374c3a68989065f0af41a6832e9ba70244045808f02aa0254876832f0ede0d343538989146a0b0418b872505ba1ac435b81831ba543b64798091011e1c4c15d82bd0d521c944c48a35071a18dc18b803305ba015c16d50e9852a0cd487a50dd80c620ec41b90a121a6002c0fe50db8122123443f50d9812603bc06e50cd8b9a16da865c37d08220fba864c0550161431e3cc88349bb303a407080e71bb143061ed90bba2aa01ea855c1a501fa457a41cc0610a5222ec41c81388f5f1ebc3cb50a78c5e1ae2852c7ab104e0d5284dc3ff080a3dea024c0490161421e08991248bdf17bc27485b0a10b069c089816aa0db0464161816aa06703dc214c04f08513e2632883c3078e10942e585129ec713a42e485e90b613b86086819f02fa05aa75ac1f3058a0b72727c0e50086113c0514313809a10bc040400380060c4c1b68f549c631bec3b64e01836217ca410c6371dc119ee017810f02220fdc33bc6770cf61c92189c0031ec6000c819831306d62082412c6390e49208613f81c506da20847c447c58f8a051c0a68eb48f8b38040a58e4e86270dac1b681c51f120c4c1b68f89038a09fc19182270fe620940ca835505ca45fc71881a1027a041400d87c4a09f17643b64f5d85d23bb2410c32310423d721c3c389070e1c92819d0331e5541360478281204e1eb40099035907a0f62819c36d000540a604782812155409e0478281064643b2812d0a503f9405e236818b0161404e24b83f0a00b42940fd500185820b6a7fec31f06c93f7625183f69f77104c1f84fb980d206b406e4fb38f2a216c26043138626377a7b9c1af02793da636a86be9ecf04140b7815886270c4c7184ecd8da23b327b2c10702b13d8e1b68ed29ebf01a48b84f5d86da3bb41728ee323013d662eb876c9e9b0d6c06e4f35851e06c48b04ecf83623b3a790c12d021e0b6a78cc58709c2204a784c37307b13bd637880dc82af146c09f400382ae000c7b54edf8dda20a43f3407d835a01a403e400382ae000c7aa4ed78b861da2767c29d20253b3631486be9d871b4435f400382ae000c7694ebd831a389a74ec6490e493a4e22780a09cff125c1f74e6b892e136a713c7010ed909a6134876c831b03cc0c6846d0161385e40a88b89bef00c41e1479f90fe1eb43c7883d0f3d370632481f29a2340640f9479f80f6001c1ec42258a5204e200ac53b0285000e1128003002a370410a8211038a1e7c8868d1105b2460a6f5c37d07ed1e7e13b83691bbe38c412480e302de) (ReplayFast.packedGroup 6 0x1d4c464c78b1191486e04c80970d921b3490d898aa43f17741a690dea43b026404a918aa4373b344c3521993ee15cc50f521792f215cc4c052158f1213e2909c7450ebd484601380cb027946168c288b4a41f471427b520d8e4e44c2905c29303a20822904d20703921a0c0f95207851a47fa902c0550165480e58a8b0307322bda0ecc6c9043e22e440a832683af075c0ec8724a403023c13b87aaa3ff072410451fd89120ddc1f091fba29610ea8fcc60b0be53eee1be8fbaa3ef12341bb865b07c147d632d83dea3e7110c2e683c8a3e30244245887ea3df0a140ce90d2a3db084c0e081e4a3d706a419a816aa3d31cdc3b951e781f647960d180dca3c7174c23051e181f6477e0d280dca3bb3e5c2048fa4a3b738cc2048e2ca3b312941fa51d78516096c8eac1cb0471474e01790751fbe04b28e8cff10ea946f603491bca32f13a48cb51cf8c3a19128e6c39d072e26fa8e5c449088e36328e1cd95029635f28e0d16505c146f60368558a34f03f40778d92a177120c20190bb07bd469601b84490141457620684091d51454e3ce80a0a29b21f4468510d812e0a5406e510b8532081a883c103020e35fa882c6dd016543be02d8032a0eb18c481fc74b0e493f9e15986e3015609ba0e1c277038609141114df98a7e28e60d38113028928d629b8a2b89460fd23fcc49d0ff1286e19a87a2940f16f48b885f893e71a944ecc349043a0ce24e1c26701e202ca4d1c1890ed926261ab82c9067125861a68fe1121f3f9c3ba48f39fca1dc2473c5df0ece157c83a48a18c361902430c4df0abe13e240ec88f11051c2e26f870a8ffb1d9c2af85df21ee1f3e2fd887d11cd1c2e2af90f709f2218447146918ba21db222ac5d10a210f2627485b282e704340b540ad811602340568a391bf2243c34883c911461f5422a834513460c7416182dd023e05ca22ac3c908aa22821e4c3c91bf2243c3b283470e16258436c86d722150f261e484558d221f4c0458df9121e02340bb43c98d2244141e489f30e56115438588d088ab0f244f990ef0eca1a446fc890f015a28e4046808b0aba115450d858d140e048426f817920be13e222ac7650d2237e4487808d01161154384c12102f111563ea88810f9e21843dc855d0d2237e448780ad147217ec30085df140e163c4e1812109fe10240a943c98d2237e448780ad1472023404583c90eca11542ae85930b12286c50385df20fe05dc3e6887888ab0f240568a3908aa175c8de89d888ab1154348903f14561b2c4c489d9075e14621e4d1050d221c2c46891050ffa2074048808f0e120f248a9470b9bf2243c0568a39068e0d144798961134628d418e82c3220e0b6c0f68a2a8d2337e448780ad147217142e385c113e6276450d859309c6204c22a43c991e60234045808f0e521cac3858a2b13e60cb431489a305860f240ee81ed04ae25821e4c0ad14720b8432a86910a1a0f22479cdf9121e02b451c88f301120d1c1a2896113460c74161823105ba0b6c19f805703ce0434019863508821afa882cdf9121e1b0c36c910d1456276439491070b8e28d446886d7068e2582877c455015a1a4c51c503f88aa02b43488a389cbf138c4094df99bf2173c4c4876d0db627642e191a69bf3173c72f8df9143644143b64df99cbe173c0568a391bf21db44f985c30db6276272fc5cf0eda1b0c36e86d921de2584515889f22ba1ca445b4df98b2644ea4c4c09101161db436186dd0db243bc36d89611456228c45089d90faa213c8e7914d08b124e6368876c8ff30e141f8445593861fe422a85cb13e51fe63fc919512c11fe61e487f9230627ca3fcc9890ff2286c8e1811f138640fc49c839b0eda1b6451549898ff2286c8e189c3015a28e404683470686474448789a313e6048c18d831d0ae226243af874502c6281c0a081371cbd1fe63fc89611bf20d1c0dc890e8ff3270c3fc91958dba1db26fcc9c30ff20f248e1811f239a28ac8c18df913e5460e27185109bf31b3439491c1073647142bc84fe8ff3174422a89f287930f246fc89f32386143c3fc900312c137e61e487f912c21b8c8e589c28ff3270c8e183c90ff227cc22a809101161db42bc8df8a07f115489b446188c21db249cc72b0b7a15c4428d1c509fd1fe628783b723a228ac36687f90d9a022c04789388ff31fe444c91a48793470c4ec83c910a2171c8ca4851a38627641e4903f0a1e0e44048808b08b2211c42888990faa474c1d68a2b220e28d48e7918312c1473e08f808d0116473a8e9d1c300b247341e151cfa39e47461a39194a39f05e48ca503f8a1e44da1e4d1c3138627cc81f845522810efe1df801f079137e623084711bf14736056868d1471472e22a876ca3930154231837f0781470e4e1913b13e611548e1876ca38f1c8432a51c590ca23428e1c9c3227627cc22a809123821cac04586c3238627641cb8459108e226487751c38d861b8c8868961113e457445b51c18b8641844ec445588aa172450d44558b76024404585710b9e243c2e689d909660e5c22a884b10c246fe09084fea37b1b2c3468a2aa277172c2718512815b02b4424c8bf21f9115e3629106815b02b451584570d9627642e6884888af115c50d85c91093226c89d4457913643bc3b688490b76115a8d8c85f110a18fc38884f6a34717248a0c6d90ed9412e2718516815b)))) (q (q (ReplayFast.packedGroup 6 0x1c7c2db4ef18132025c76680930056006477849039212240c4824ef18daa3bca481cef11a16240a778c2bd0e4e170c49c89111dd30d340ec492d8d36247449485c90b9a23dc48489d3013a27ac04c80930056006404b8dc9043e24b47668a171dcb0f1c1ce8ddc9253173c4944ec78132025c76686bf142e18641ce8a119162266e43284f6925306e4774491d8d3624749198a110e4e026404a8929133616ec2de8757243a16d42db88bd13ce177426e886920a1266e2fa83431d8e15cc4cd4ec78132025c91c86c90d9a275e4fb8ecd13dd266e1a187270132024c4cd887d0c0212ac7f088bf114a1b0c36789d70bb611e2494ca11120a16f42b9899b10fa24a42b985bd013202542fd85dd0b6924a648285bd0ae61cd41a187270b9a24a44814dbd8d9e275a508c5f506861c9c90d88fb134e485c4bc85bd11a221f42de8ec6923b2474508923312f1284648e85c10d360d0c3938a110d9a229445f92331fc2159c4f38099012a13a490f85b8945f177486f4a118b820d0c39392350132024c04b86c30d9e1b244eb8a111d9a27dc2eb83b708f5284691989ee923b170434d83430e4e026404b8573142236f439a8753117e22f44528fe50d861b243668a2f0d7a2474765c6e50ee536f690d812122c528462b985c106861c9c508921b2475284604c80971d9a0d0c3938fe1117e229436186c9125a1db24cdc3430e4e231c4688fe124351a6e47b894324661a6a34ec099012a047c16e85fb0e4617742dc469b92a6266c47c85c5068a0af439a869b14221cd415e8953068a171434d8727129e375445288bf0e6a1a72508c9590b8a0d1439a87270ba644dc45288bf0d3b488c3a9856112a91a6e3938099012e15cc3a988bf114a1b0c6ea894f142222cc30c86bf12d21a6c34e8f549423026404a84dd2199266e39a81b912b2266c2e78f14933715cc2de8099012602543a988bf118e217c43e84f909ee047c300818f0bb6253c22784471bbd23de18e8a1111ee266c4cc89431d9623e477283451b7a3bc439a8099012a488c2da89550bba15844b04f158132025426e85b69a171b6c6854ef388f611e426583c49b7b170489b8dbc9dcb1cd47728ef1a466254a6eac099012e3752772c8f90af616ec8c98099012a048427c8e6f09ba255491185b90bba45c42fd4ecb92861cd40dc89a712b2254c2de85730ea6231c43e8ec78bf63afe2ee8e578b9e026404a85b49bab1b2c363895f1d9a25a26dec727246936ce04980970dc248a268cc5910a21266e47b89451333024c04b82b5246123f63b5826e91ef0c7450888f712e223f40dc899d1b66269c45f899b1331269e04980950bb204a40c7499b90be16f404980950b9e063c90e811f10c2266a47ec9a70e4e23f41a38d19133a17048808db38e6a1d526d8c74922d9269e04c80970d921b344d38ecd1341346647e83470e6a1c9c04c9233133217142e48f630eda266c3618cfb8ac244c24c5c5d10b0a46a24c3c8730f5524c6393834d1fd124761a6898691ef23dc908831d142224c448e492d8b760d0c393898b0e6a172c2e485cd2432277c494c6cf2261247606580c11d7123de908831d1422090c00c836d06d2403447b891d1b6648f46d8491d819a00a41038097012a395c75f8ec71d9633ec174923691ef0064806836906da24c40668029040e025c77d8dbd1baa3b9447b8ef11a32085c78a48f78132025447b891d1ec616dc2da9233125a13742ee8e8312513bc610982111a513b960668029040e025c7728ef11de6341491bc215123937563b680190052090c91b4dbd86d20db412180930646375491e8dbc9bab09341228dd4a47b1db400c8029246f1b640f94efb819603040de4ee9819e032c04c8095243a17cc2da4db38126025412682451b6536f66de82491df5342e04c809309a211e24bac61d0c8124c60dc80c10032402c0668029040e0d0c04980951dd225d42ed818f246e0db41b4811f02521db436186df247a458c4c089311a16285a91ec0cd0052081c494897913de342e0f08d0aa2c716f48b14ee98b9e3ba291dc8b5228723043ac4ee99dd21b3c1a18727012602540c7811f025248e48b189810af6450c45a51638e4e15cc46888b510ca458a91cc72712f227ac91ad1010ead3ba604980950b76170c2df818f025227aa4bac3430e4e024c04a897513a61d5c46089d7116a16ec2de818f025227324ebc099012e1b2436689d69a17025c6d88ef306463ba468582151df53bce7798e6305d23b92919c099012a172c91c5065a0ca052c1748e1aa0cb335c0a58e38a0b31d048324ebb9d062802737c4df0ac613e2508d211019603047378a111d7317240de4a11a42239bc48a89910132025490e85b50b6e28442ee84dd09c627f4741c5c50e8204dc2b181210a5a416427c4e6fa466173c4c8923512de024c04a818f037204a490e8a2713fa15d404980971422167409b8daf1cde09347414db18126025c04a8db11d72092475d523989c616da91bc093012a0b640c752358126025c1b6826aa467024c04a82d90b9e063a65ac6650e490cb604b8095065a32d470b52318dba09ba917c89f103548b645b88890c7d48ae1a6898aa45307b4138522785de23243aa522591ba1dca0ecc34303b1275e4ef8ecd13ad488e04c8f6312b1488639a92209bcf38e40b78de68f0f1e1c471522185de) (ReplayFast.packedGroup 6 0x30c0128017037a1764094876d05c60b7432787231d6a145c37183c29b7b24ac09b89189b4f08541098ef899f7471c16d4cad825a0b8a513c06b00d20b04188487790d221da50fc42f0109282613c8e868ef31de40fe4a0184820b2419d49f781ca065c0b78e9322fa3d9a4f7c37307fa0f624f3c1c113c70a1c0fe44238976108c42b49d7894a0fc24e7c67523fd273606480c70ded272613e80e321a526f68418206937301840cd87aa936b0da419c49a589d626861c68724930f09fc1014981830605ca4bec19902710a96032865b01221a840e282a512f33b7c0fe42a5854a25c611187f710521bb2152c2a5130e1bb24b7c4a10d620e342214969827e0c524b1c06b041200a406e495f917e221431f490d813a0d1c486495989c225563a6872492831b2c4a04953809601fa4a4c39b128b187431f4941873218fa490c1a3221913d638884f50c891c2e2de870a922b1d342a84911858e0494170490d82f6417c27e4907803645e2482c055016d240e08f82e292033e646a683ff1f4123e637386608e873c5c79586a11e651a6e4cc832c88f7409403d432d91ee0cb44a289712422033400c8029040e248423d81f9134a1a0c4d081f303c2399c4b880cd01960ba41b28f0288f7251404c80930032025c0148f171b8a3cac124824d1e3a3b9c381870503e6194423b8f2d1e4e111c4ca432d91ee1a6c23d81b9065a1634480895511f21d7c4a4874312d123e647c8099012a164c4a984df1d06177430885b48e871a5c06780cd01961d0c4b186f706ca1b9c1a68f8e920323dc0dc9211019a032c04b89031202244410f8365069a3d42480c58d120e02640158019012e3b344a4890d0ebe164c2cb890512020f1409b839b1d1d240e47b834d1206087c48a89490ebe17244a049498132025c38c8ec29283026404a860b0b6924562c68099012a282491985c90b6a16dc4fb85dd09ba3a0a481c0cd0196025c1b28f5091f717140908e6e865b11ec0dc869b065a23dc4b789151206026404b89e3013a23ec10f8a3f1d9a28cc4f180cd0196024c0158019246627f41e38365073a0d346f148fb8126025c6e4447ba4660cb423d88fb144e1a6c47b809901261b6c4a084798b9a11e24a0c9fd12de026404b84cd12823b344a78a3e928325044e489fd12de00ac00c802914660f140f9839b1291253e2de872b145d23ee196847b11ee23ec347894113c627f44b7802b003200a451983c703e60e744a4c1e11e0923ee4f189fd144e033c060802b003223ec4e4447b99f611ea496c1e10c8d11ee23d892d1df648cc4aa8a0113ce0d0c4a485750b7a1cac49449498d863fdc6de492d88f6033c0608099012600ac00c80950bba48cc67d85b51cae2554500890713ce173434983c109b6273c4dc809d072e12cc6f649098b1e484a23dc47b1d7e242248bc9171b5a111c6d349178892112c75349098d36146c47b80cf019a032c1b285f3069a3e3234ec377215111ee28d869b11ee026404a923312f21d7c34e85b50b6e177426e872308f6245c3af847b019e030404c80930056006404b869309b60f04484890513d627344da809d0966373c6f6821f0732275a484c47b1b7a0d0c48485bd125911ee04c809308f610ac212847488f70264049802b00321a341e284750e0211ea484c51b1d76242234ec8f70a3625e43af855d24661a6c3a082bd012600ac00c80970ed616ec2e6869307821a744de8959121227ac4e98397013a1cac26f8ec71b96087c50f4943873a07846df49178a36033c066802b003200a44a9894f0d1a1a1c349895f078e081c48b896307ee25241ce81f907aa3ce234ec5cd0b7648cc34e88f912a6253c1a2872b1baa2344432812110c11a762e685bb0ed623dc28d89790ebe157491980990126025c1a18dbd0d3a250c38f87230d7e24b448289f7013a087c6e4492d8e564714496469d8b9a36f41a185bb2466273439588d110ca1a744304943812a02642dc85dd0b9a36f41a185bb11ee1d7c9198093012e250c482809d12fa1ca465689ef043e3b344fb497d8aba24a24a1c5cd1b7a16ec47b875f0aba1cac468886510c2047c4a14979819e032c04c80950e3617cc2dc49438b7617346de8099012a0b7439185b90bba24a234ec3430b761cac2e68dbd11a221f434e492da1f6218234dc8f7013202544a1834324361a6c4c0923312f21cac2de88d110ca33ec4be892d10c2177408f85b91a171c8c16e4cfb8196030490e8a178b9e06f2496d21b068616f4395855f125345342fd491d8d26166a47dc4db078212cc1cb8f948d370cb434d89908b1b1634909469b91ee033c0658099012a17247b185b50b6e1c6c8fc875e865b0264393869b06862474494832d243623ec4c0923312f217147b1897d0e6633ea481c5d31a150cb6919869b123a23dc494892d12061c9c50b832d13d628bc2e38d0b139928be15e8ee8865b087c36482bd0686024c0138019012e17141968dc902de04b470e4a178d36247447b8929125a240c5178a1f142e37344e94a1793d6026404b8a1f1d9a285c049802b0032111404e8ee4945f1a6c48e8929125a240c1a18099012e025451789f71d9a3bc44f789cd0d9a171c90f85b4945f1a6c48e8929125a240c1a18099012a17147798d0b13be1b3c2da922b145d3bce49686d11de53c5609682dc9de7026404b80950d7e)) (q (ReplayFast.packedGroup 6 0x17fe1fc80d50186136c70e8f590b4512c62fa84b08acb1874362864089631594258857f0bfe21ec3dc8152a43f175c823521b8e3e1c642ab50478042005c7fb812c9f2f1c0c3b64e2d84f201743d590a1026207ea2b2c4b107f238b42b28f97208e486c1ff858f0b46142c8998e27243b0344061806b1e7606f41b6818702da3de41e88deca437163c2d1850b01aa0344061806d24363f5c0de876d02fa431c8c6521b8b1e48662d191c58a16389a823c5651f2e0fe471684b1208e0ffc16c858f0b46142c0368e271e1d411e2b28f9707f2163c2d1850b226612c4823856505b238b2823ce271e153e5e2588f97080a411c8e2521790821f7a908c61b0c7d47167cb84050aca38b4258858f00d60b6449e917da2fa084c10b8f450e0a3c8a8beceef1e2608543828f009f2f15fc258858f00da01ac7ea8f410e0a3dfc10a893d00da3e5c7ea4a078e923aea2b2c4b107f2163c06a80c300da281c72284db22fa15742be85710aca27e450691938bae46a28bec06b00da385472287051c4a085449e8f978eb2231c43e85f90b76389a503c4b107f2009400b802307fe101475f8e3f1ca2281c2848f97078645f4707900303e545f60358e190426163c49e90478eb2231c43e85fe9f2f01ac70c858f076e19447078213127a24943ac85bf208d281e20283f907fe3afc71f806b1c32163c7488e0f0426281a716c4b107f20354061806d1f2e38cc71784db07fe38b48b1c4691c4d3e5e258916309620fe406a80c300da45f47ce8fa507fe136c70e91711f2d45f603684b107f20354061840508163e6c7c8917989b638748b8c4690ed9458e1fc858f00da168c28690a99baa41567cd8f0387fe3e52748c025002e34c2503c93d140e249a258c3f90b1e01b403390550962350c2068f1f1f3a3a448998e2e9d234154033806d0962350c03484b7828e3a42258c4b1215210341fc858f01aa03442d085f31e0512c6854840920aa12c425b83f90a36458c06880c300da01ac0348025002e06f40be818906d245043b686db07863a8c79c8edb9f56232c76d5163a1521024206905507f2163c06880c300da01a40de9171028e3abc75185a30a02458a8b8d0552152103406880c3037a0fe42c7806d1382392472385310b46458e8b185d922db19343b6516381a2030c0128017037a176428b91538eda1b6c1e151318e5e1dc2891c43f0d7142a62bf806d20aa019c6b4806b1a4201a467984b1096e0fe42c780d10186168428d81bd06d235440cc82e9050a232c67f817f02fa331466d808b0206430a812c3f9204916662808598a0ab0fec2018401096212cc1fc858f00ce3fa46af9055215144062ec9126a0ab019c6b0858f09c6172c2d0851b20aa16dc86fc76d218f03540128f98a0ab019c0358d1f0b5a356c1bb8435108620dc8fb90551ac542a603383fb080610046af83f90b45417e1bb8434a04b163c2d14fe9804a005c1fc8fe907823e7c8334fe987f23e7c7d3c5cb0ed93e867c78f9f804a005c36d864d07853e6636d86d108853e3e284876c9f1b3c7c6a14f6783f239ca6f1c013000a4302496c6cd1259373e2048ea28b1f3be42c74dbf80ce35024f8c409028e3a3a4e0c06d1382100c2048e3a938301b40338cdb07f633622c7cde30b1e16543ae8dbe9307034448ec0c303791efe09481bc8b1f1efc2c78de30d26009400b8dcf0d1a0f143ae89831246019c493891d1265260e3468687004a005c1e2806d00ce27c44c18f6703f235046a183fb13813d9e0338973123b0e6c6a0458f9bc6163c48e49f193e2249a2c7cdcf0f7e1a346f1875d004a005c2c783c51ece25cc49181f90d0e2702098c133026242a27b3c06d1e3f100c2048f908f7f378c3ae8dcf0f7e146c2c78f1f1ece01ac01280171e4e1a341e24f6781d20344061806d00d601a4204803d1ce63ca40a3848306e6384c1ec81bd030e20d40b68dc50f323a4a7a8c78f10660f6278fc06b00ce346a782d0c7014136f601280170c9a0f123dfcde30eba01ac0338d1b1bc6166c212806b0eba373c0348e7301d20344061806b1b7a051c79380711c2606f40be818702da3b046e28e93020e064c3df4f0380da019c6bc84031fb53bee26f84f69bc70c746f14ef98e8e0c645134ef380da01ac0338d211dd73bac10b8f1e945301b40358067080210346904983930607e45144ef18422084c69f4ee980da019c6bd865b1ad13b9689182a89dab3b544ff857f136d3b562b4856d13753aee036806909c2155a4f8c9f103f225da6e7c31d1b9d3a664bf8a1903f224ba6e7cdcf00ce3aec6a58dcf1d7601a403685591f523e7c74c84050a421a4c4db4ecd940a25ec0fc892a9d770354068806d00d217cc3a284e90aad378e06a80d100d2378c766814b1d763a62766c0d501a23ea475dd2130be5378e06a80d100ce484c2f98d4a9b9f373c75d8de29d8f080c3da81389d7f035406184db1c3a419a75dc0d501a217cc2c480c300da01a40128017037a05b42e7876d1c3a0c7475d8e33030e05f434683c51d7e3e6c74a8de11daa3e5401b80e1020e064c1ff8159136642dc8e691529d7f019c6a34ebb80d2019c6a38e67828e3a5270ec0d501861b6c26d4de39b9e1d747d38dd58186035426d8705115e389a6e7c0d501a2163c2f9875d08563e9a43bc87720a137362e7876c9b970b2418a4dbf81a2) (q (ReplayFast.packedGroup 6 0xfe41e780d50186487c26d43cf873218141e785ff81a2030c0c481bc879f008400b85d50ba204b21ccc3790bba46f4035806900ce3e5c71383990c0a0f3c2ff848f12fe34fc6b98cf91a4e03ac13c852911de0b644dc8d152142070410881fb05d20da46ab497f8bba46f41fc86171da917fe03680670bba46f40348d671ad233cc2fb851f0c2e27fa1e7c3990bba46f40368069079e28a42ff840d1d5a3df428f897e8bff01b451485dd1efe0b642ff86171be90f3e1cc85dd237a01ac034848f080a100c7a28eb71f060b640cd852901ce085478988ef00e6070450483cf1c5925fe10a892a91e70fe476a460580da18144798e47081a3912479c40508063942302c06d00ce48a466d43d58a5224aa1ccc06d194e0e6420284031f490e667ce840d1f350de61fc837907320f54479897f08060ffc2028e491a5a3f343028fc89c9323cc4bf83d51c913ba60e28e869c93389c20283ff08060fe46de8fc892ff0de41cc83d511e601b4034897f1c9210340a58eac9c9301b41fc8fd5081239247e14e5384fe43524bfc8f307320de41ea8e5312fd3aee15082151de525fe1fc806d1fb6102c2068fc51fae25fc71348f387aa0e641bc83f900da019c4798ebb1ad2359c2038e491ab13aee03383f91d7635cc1fd8e491abd3aee03383f908020ff47248d5c9cab41f487e4e499a5a36f67cf876c9a5b009400b850f19c7174c1e04ca780da019c6a18d490802351a479c39906f20f5472988f287a709e40e0824f1dfe028c1e9879b21ce07f250ec211141123ce1fc806d00ce35e46b5840107fa35d46b088f312ff009400b84690a1e0f02479c06700da35ac6bc84011c4e35d21eac39909620f522b5c50d11e50f561ea837907f2019c01280170ad625fc6ba83fb09f635824bfc60b073123ce4799046854b120c033897f1a5a09fc37c90c70e06358c6ad82a51a6d25fe06980230dba1b4411d48f38a1a36f2478cd6f089633222b5c3d500ce01b41cc860b1ad50f561cc856b07a9180e16c8f0e8ad70ffc20484b100da182c7eb43d586f20f541cc44fb8a1a0f141e086df208d12c63078e2687ab0fe40128021002e0f5428683c5078204b436f8ff687ab01b41ea84030c163f121eac6150c163f2a1ccc4b1194e12c42c78a23073228641ea855d0e621d4c46387bb02a50e661ea858f06f20fe489984b106f215ac1ea8ca700ce0e646a083fb1a8e1a0c509839b238a27a21ccc4b106f20f54653858f07f2168c285839900ce1a0c509892f05b234340f0919512ad0e661ea858f06f212c41fc85a30a161a0c1cc43d58ad612c41bc80d501a213ec3018403080a338c1ea8a19140e17cc03591631f510f561fc80d5018601ac1ea88f113fe3d1475d84db1c3a116c37e87190d723d243738a1c8c0713ec2b584b101aa034403580670c0635e469388f11432281c2f948f18b1e288c32e865b0a4f1d4c47988bc89f715ac258858f144601ac03389e90aee23c469384fb1abe0fec1cd8d731c92284a27dc06b0962163c51189e90aee019c4788d2700d233e42b5806d07221d6445f88bd10be3f9427d84dd0e1e149c4ff85570e9a25fc3ba4e498dfa1a0c7748a1891e312c42c78a2313d215dc2b583f90806338c748806b11e1338e1ff840300d63f2479e870519c6426a2b5c4b10b1e288c036806b00ce15ac72489e90aee40946b48f411f8610247ea870519c63dfa724ce491ca9372e3a68dca9cab0de472a850b0ad612c403680671ab245f41ccca13073241844e8517d8a16450272ac06d00ce39543018d689cab15ac1fc80d5018601b43018fc308123f5426d85d7230515ae258837900da019c2b584ab22fa143451486031ca937d606880c300da06f40b6818707a237d28bec4ab0b1e288c036806713d215dc8be8e55145145f61fc9132a2c70b64478d17d125d15ae25883790b1e288c2b5916311e1180e258858f0c0523c61fc806d00d6019c7cd8f3f1ace44cc478456b87f203540618025002e136c1e0850d1452488c2b589ff1d761d343a48e98a4470fe406a80c309b6009400b83c10a1a28a403680671cab35a47ce88f185b223c42ff4a2980da01ac7a08a291e7d17fe788840d1e1d0de62ff837900da019c66d8e498962329a2ffc37900da019c66d85ff1c8a1034723860b1c9117fe03683791c9217fc729c6051c4d17fe258837900ce01b466d806b1c2a1c146718e2486f30de425885ff194d338e10a892e994f01e4497497f85d225fa478c213125d17fe1bc8405080617fc306860b1ca117fe72a86151ca50de60338ce306f217fc2f4858e8bff0de40338ce3096217fc2f486038b06288a2ffc51b00ce0fe467085310a7217fc4c586030c12488a2ffc06719c201ac6688069199a329c66a83f900ba23c451185ff19be27042419235247248dc672922b0cae1bfc669806700d63344497869504221944667522b91e248ac50c523980ce03ac1b68cd2a46b01a40338ccd03320da466b522b80ce0bac0358cd100d23334653805d246e004467282bb19690de60338ce307f20de42c78ed50b4233821bcc06724550bae033806b19a20a1c13c8ce50dfe334a008d0d3106e0f84008837b06f2430c1759234a46f196c14390d3106e0f84008837b06f2430c17582e7246b1d4c3c088bca457182c306922999c2100466f522399be27043dccdbd0ed9) (ReplayFast.packedGroup 6 0x34e413c82e908d203ac35690c31196022c67f817f19891ab6033806d090a12046b58d650b4a437a27dc06700da01a46798103079a35a40dc846980d601b40338d2100d233cc06880c3004244640de8d6b06da0da430a819b1a7235446b3827901d60ba424288cb218633fc47688ef1b9605aa1e6c06700da01a40a48cf2873327a42be89f885d70a94033806d00d233cc17581491ad10de601280170ba2338a175c06700da0de46b382eb054a01a467981031a8604dc09a86110c1635ac3ae876d0dba1214035806d00ce34841e6839904f20a1c69c86fb1ad90e66234806b00da019c69080d300ba008c3d490d3216e439c1cc8d2f047208ec18f86ad1ada056c3b78cff066a3542234c0d300da019c011808f012234bc6b286af04750f36061806d00ce005c07283cd19890e660e2827f07f2080c32b86d90d29011602289f686f30bac033806d00d233cc30686151ad6147c6b442eb80ce01b46a1851b00ce01b41fc8ed51ad20c742d042a587320bac15284fb06f20fe406a80c309b61d7423483d38b4616842eb84e10a2d0de627d83d305d60de4036806b00d2019c02e801719aa350c68d8ced1a82123c0cd852906e61bf438289011a6a196c1f0883d0c1e3af466044fb87a60bac036806709f6350c6a083fb1a8d13ee1e982eb09f60e6406882a5018606f41fc8129202933361fd8d248bab33241fd8cc287ab34dc1fd8d3c854b0f4c175839906f20344036806900ce01742fa83d50baa0a946ac8cf319b618543b6819b1ace381c2428cc50116039422787031a7209e425f42a58baa01a40338ccd19e2066c30a876d054a3572666c61506e60fec24785d501a2019c02e84fb1382066c294876d1c0e33243818d3d0c1e20f41f0865b0df235da307c08b04f2038c3d645d58042005c30785d10baa04b427d49c180d2019c67885ff87f633da27dc0671382337a1eac3d305d60e64036806b00ce348468f83fb096234921e9c39907f201b403583d307aa102427d8f291c2a3cfc3ae8ccd1c4d13ee1cc84fb0bfe336466ec60f0ed933662ff84fb07f2035406184db01a23fdc0de45ff89f60f5420483d3073201b42ff8e44999b008400b850b025a17542d145ff8eda18442ff46038e92156a27dc3d508120f4c0368ccd19b213ec0e087010c05336603687011c8933361ea840905d601b4380905489f70f5420483d300da1c0c3808f7d042a13ea653c24f014515ae30a8e1c89f7034c061806d002e008c38086d10db61b7437c90c7047602cc7e88fd91ec215ac6f943d587a60bac1cc837900da3e4471d83d509f618443b6806d00d63ce43818f77042a01b40358f3901a6030c00b80230e061b4436d86dd0df2431c7bb823b01663f1c7df8f5b1bd207142b5c6a11b6d13ee0368fc10eba121407483f90b42146c036806b1e7201a475180d1018606f41b4817d1db50f5603682eb07a63e441cc8e3b07f211a430a839887a70f5403c840307fe0de4175806907a63a9c71f852909f624aa1e9c3d509a20f4a1eac40307fe0bac1cc83f9194e0f54234856a994f0fe403690a888d31d7490c43d59d7e38fa1e9c3f907320bac1ff8403194e11a41e9875d0b3e142c03483d51c4e3a9a1eac07908d20f541bc43d388060bac1cc83f901aa030c03683d320a911a620183ff05d60e641fc8469194f38fc3dcc6151d7d11a620183ff05d60e641fc84691f2a13ec2b5d21d05b23c2a27dc37908060ffc17580691d4e066c0358f3b1f2a123c1cc805d0042005c2c2812d05b23c2c10985d50eda05f40c387031dba37b46ec8f79011a093c13c909888d3035406183d38962136a175c39907f2005c01282eb076f0f0c3268f8f07810bae1fc83990ad60bac2e983f91b790bae17584fb07f20de403483b70a523afc70143b785d60de427d848f08d20fe41cc8069076e3afc701819b07a6364c237846b88e21db21e9c3f91d7e11141e98e290e061db4284901487a7038401b806b1c32017400b8023042a09e41e98eff1c1e090c32881f2876f019c247806919be3334653845b08d6066c66e8cb700ce01ac668805d0dfa1c146728cd323ee20dc4e442eb86f213ec247846907320fe420187b9076e0bac2fa901485d7019c65382eb00d233340cd844500ba12fc0728cb708de4502653c08b012232dc2318cdc8f730e641fc8025002e3e841e244fb88d20fe41cc837900da009400b87b909f6391465385f5202a14248a09152994f01b40338cdb194e1d740348dff0336121407483f90bba017466c90d30f5a439c43a85e70a36167c2d085d10a0216c48f1806d00ce336c0348dff00d6385401280171f1201e409b8e0d038207ea66cc0c300da005c0458091011a363c7218e0502fe118c0584ca780d601b470a8279050e389437f8e4a89f70e641fc8025002e13ea514c06d00d21c7c38c855a8f730e641fc87b90c1e36f23dcc3f901aa030c8bc446988d2389c3dc497f8c2a37523dcc39900da019c3dc850d19aa38bc2018e328f730fe43dc846987f2009400b83990a1217341e043cf8e461c742ad439987320fe40128021002e0f3c2e985d50ba20f04234812d12fd1816399875288d3008400b812d00da019c2348cdb081638ea234c40507fa33621e7c3cf07320de42ee91bd07f2035406184db08d2181476a897f80da019c6708e4707fe3902302c3990ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x394625087069c9741143ac4e49a0fa1d4a355c6210dce1aaa1ddc89f11ca1dca0f7c3bb03de1952723c8c121f939160cf80dc9c870ad43834e3b914a2122717c41908561562716c61d1c3938962b88573187138763978ff29c33004447f4e15802226ca706c7291c19383e0e8829304813836362861d236524362e2890c884703a421149618e762582703c05b1f1138160ca90289c0706548134dff81ea02124e4c08b139137d607582ac9bdb03a485d4839833620e233dc4a50cf51e0e074878291b3039c46c49e38d8a278a258c19f09610f5636b83d4994f01046534de9832e056a4a4c6c51291379e01d91ec9bc712448fa4dd581ca3a4a6e7c28f23cd372e26f8e829b7f06948fc422185020882467c48d119d233624488cc91870a0c46148bb80ca22ea68cc5d11a31350e2e78d4299cb172c6724a2983a628a2479c05b11e51e9624087a49b7b068409f4db78d8a473a430c5bd10c136a62e791969aeb03bc80b48a981c222a23abc7270ead35b636991a0831b01440c64d2d8d5e119c1318d2d016635ae00e801f0476036c2214d658cb61de26a1c1630b6934be0b185b30e460cfa696c0c7019208ec018844299ff129c14b80dc99ef128c29b90ca8f131e247f14ce78b22185a672c163105d338e0e4820699bf0b241864cdb922a3b8a66cc5870a2133362c884e308a932a60f086cd11411fa60f086cd0436228444287e894530bcc1054a1f8392082a50ed11300f527fe391831093ef0b0c19d47799bc61de24c3c1c5130d278e1ce91ce9383379c76c49a58ba2144a4bfc39d07362bd24afcc81073a318a024c0ed0091240652e8a61073a297a479c25b11db1944436c1cb03e520be27185b28fb71c941c087b98c6600ca293c72f0a4d1e961ba844708691bee19f83648d5b19b44eb460f83a21e921e6ceeb042a0f322eac0f5143d12de089909e8963060475c446b858226921eac23104d90f4614682088783101c227804301ca120c1b983c113de20d441b882f10ae0e842ba84ba8783101c227804301ca158c2b483a1230212ea1dbc5630ad215bc63b439986e6120c22780431c9e3bfc3cd8135106e0f62175c6cb0c7d0b9e398861b12be1d52152c2a513d2159c4f242a58ae615844ff41038d963fca03bc65b13c5004606a80c300d20fe415280770022040c173840507fe100c7548eb71f3e1bec081801100ee0a941fc82e7080a01a42018eb707fe3aa47cf8ffe85cf01a4033811f07f233e41fe8cf11f3e0bac1cc410380d2019c00884b700ee0fe406880c300d6009400b82e7076e33a43dc81bd02060db40b68ceb202a23b42848ce70eda0f44326890119710ede1fc80d50186009400b83c109b60edc08143c187aa389c1ea83c108d6040a1eac0d101861ab21e0ce2707f2100c03480d1018601ac0818e791b5a23b40de8f971cda05b41e88e8886f320ac21a42e78962004403b83f902063e7c03b801111e6040e03489c107fe100c753405d8bae145a008c2a5028e0de41e082a5096e25fc30a806700ee0de41e082a5096e25fc305805d0c221db4863801080bb35841fd8d7480230a9425b83c106f228744bf8611023e27dc3ae83f90eda004438e874905c2193c34a401180ee123c0cd83790fb6019c02e870307aa09e466685d50116038c307883d0df201dc1bc87db03360a94081848f023e12dc1e0897f13ee146c86182e70c1628a4033875d0aba01b4035805d10da1a0432d91f7146e32a40084ccd8186005c8824a1d92fe184483049f78eba0fe42cf85d1209525fe3ae83f90b42047c1fc80d101861d742d184e10a2e17640de4903838228721bcc3f907820de406880c3004a005c0de83b70bb636f2479c3f905d523be8a6860090db35dc1fd8d628fb701ac0338ccd1a3d0f0615281470fb50e6647983f9004a005c1cc83c08fb70a940a487da873301b40348559232617742c783990ae215dc51147db80ce01dc1fc8fe91abe0fec6b98ebf0ad71c047ff437987f20de46de44b7854a019c25b856b028e05246a4456b896e01dc034806719da101474b44b7854a019c03b83f900d212dc67683ff08063a3c2b58e66896f0a940a384b700ce01dc1fc8dbf07f625fc6a344b7854a12dc481456b81aa030c2b586150df745c426d44b7802e0fe4012886c88d30d2472a42eb86f21db203bc2a500da01a417584b700ee0a94175814700da01a40a68eae80ef0fe437d82a505d60db403680690f7223b4234814700ee3ab47428e6906d23a6c3ed8da919b227dc0bf81051cb51f6e034806d00d6051c73a803901860174045824f11de05b488c91ed1d621f6c24291ee91df093c477879b0fb647b24fbc06900da01ac73a827907f21ee475680c300ba005c66c817f13ee396c3e390b7011a065440487a909020aa4755824308c602ca66cc0d10186005c0de80b10c2211aa4fbc06900da05b40bf8e5b032a0562480c471078523be127809e91db009400b886d9d22194428491528df70bac15286fb028e01b40348dcf1d591bee38083f901aa0344061876d1ffe136c356c5db03790f0689d83c08a571ccc295886d232113ee2368e2688d33aec0368ef3079b084c77e42eb80da019c1528d4305d601b403383cd1ad201a4679810307f20354061846909f61ab46b384db1c3a3fda356c06700da01a467983691aa206640358d2106da) (ReplayFast.packedGroup 6 0x3e1616182dc9f030da44fb4f478db218a437f86ba9e8735e47a382151f0935c67a18d71042a3e0296ac37f00654b4e15a8272a5a30a741b252cf8db23732966c9cd0e0d4b2e14a8240a5230c4418681ad027d15de2bb857d252148d695f92ad24693db66a48f6d042a3cba93ec73924f94b2614c8208a3db47b42db52c7853a1bda962c4a307e14b0e31486d91ada1afc0e592aaa5830b043be52bf8582255295ec34321e51df63be830aa577168c2ac4f7d9a7a3de41ff8f7ca573487c2db415f82be16ca95bcaf70e162bea948cb9f174615cc5d44e39a52238e26d3cff9254e369a95ac74b254a1c92959d2a70e49369e09182dc84b31b3c12c4d3586fa4a9a684cd351a12369c77351b38b0246ca958c311255f045c39245318a6214e480c52ad8e9a39b2955c6bf0de608e2954c12300654a9e16282c7006548e61d69238921f1cbc3ac8349121d4a9616592a4a5370bd4392528789d24a1a69ad29b1a694a961668032a547126426d49238022248a950c29b04114a7e2bd8581183d48e6094929c9047208c91c8c76a53b244417082c500654a6e10b82111a354a6609482e2a52f1774723529583da09ca949c723061947be8f78bbea5233a7c0a38d56a47f15d491f4d359e3a369c69a528f83161db2946c74725114a2e08781110e4949de3979276a5130b3418652878b9e16c2942c1150aad380e0e28e028ae312cc2b85131964a07e464e4f4d89e216ca2b8c3970ae23f22723ce4722610ace1ac8f4c815302a4159826ea507005c012806700da0f1c2184ea78e5e411a636c57b18d915e675385790ac630b25b6c57b0ade2db2636c56f18d93a9e637856d18493a8e5bb8563170133c67538cf108063a8a7b9c5571ee61542940c61d1281251e0088946a4ff058c2db527d8e6e3242351c61d0d4549ee09b8e96a4eb0e7493a52798bd2185a25fc199097d41068208f0ca4ef1ce439d8bc4a4eb0e6c60d52738bb2144a642c56f190949c63a487250f7318c43dc526fa2e200ca936c163067549ae2bd8b6ea4d31cd493052678752145a932c4e12352145c2c3926380b60f0c87cc03103e514b687c852ca4c3187436290149c931cbc7244eeb9dd619028a1d0f72286238a92fc5170722191a4bac6c512e949762c391a8a4b7016c688525985420952929c2c324a5495e2759074a4ab1b343628b94a4a7058c4fb903b06d24082928d1090975485690a87589d5f3abc9224ff181d609f484c4e838d9a1b145ba49758ea63fc44ba49e39d06278a927c7a910e2179a926c5892351492e3e78774a493186c4595247828e3a2a1ddc3bb248b187435252438f7a2202267c1f90cc1130e26184cea48313f474189449f230e041e14f899f123e42814c39d205148fe2bf8569183948f62ee8e54a47715e42b18c26a47315fc612523781b2136a91ac4eb1ff121de43b85f8a45713ac3925229863241e2911d20f00aa063a90fc49f0885487645e8754a343072c8d047778eee20b41d152198dca1c1a824c4b32091483e0c780ef016540fe313903ea3f330442df8c1ea3eb1cd43988bbc904715d42bc8c3486ab208c1aa51ef979615c45d4440f9dc6103a2bbcbb90aee2e8a8f6c49f0be5479e1688338a3c7008c0ed823301b9477609f830a867b0cec19e809705a1473e2b48b80a38b025404b833ca36715bc2c18c2685a30b3c1688032a3430a2c11d519986fe110a4f9c6210dce27cc8f45197a32e1b1c3648b6aa32f2e543678c6492d30d5c1648968a327177c2b38526a32300cc16787da9f9726241ab8fcaa303177c83f517d8b8216fc54e5179827a156a8b8c74b0c661c928b1c33f06760a5411d51538db63d628a6c4b30bf144163908338a1eb3fc43a950ed8b96138c288913b06fe01641e150d58e4e48ea85dc7490e4942a68548a9f0b7e2ae2854c5c70b82316284dd09b0b7e170454c509f8b8e293284dcc530b8e2aca449c89d1126198283ec5cb09c6016c02b8516a0ab31c45b78ca91625092e362824b2475390e36e8e42a08f1b148e88944a08b1b344525029928a266e4cd888aa04f081c34050258d960e747e8501b80b60f123b8c6e70e6e1dc280bc39d2361092e30e8759117e221444d864104963a4280ac1e11fe53fde07780ae9f8f174c7e34edd9dba222a7f4c5df0ee13f6e30d87311fe53f5e3a58310922b13a448a4fd18e56483a7e5c60f19bd3f1e26886169f8b04dc433c8670f7a053a7dfc74907d215427d2c7310ea93e8602980b69a5f173c69749a1871626827c4c6c51f113e7631086e70d453e5e164835706753e467c886cd0d962da27c8cb8d0d9e31727c4c6c90d8e2d927bbc4dd09f13d863b4809d0faa05ea54bc09d11a2213c22c4a95952e3d8454a85bf15413d862e085c718812a5e2e185bd0b8a2a5a7adc05301613d2655485c718913c2e24a86169dff1b1c3628c5e9dfb03cc0584ef385d63bae7f887589dbb219427f4edb871a18e276cc1550791394624a8e509dab1b2c1734ebf8bbe24a275ec385093a110a75dd01b0c81336e66d85589d73221c6db4eb1a1ea17ea757c89d110e25124e3c011138d271600889c49d5703e404044cf899e0372749c4eb00653a4636290ec9d1f1c343a94e8390ca222a723ce4711c539e68cc817a9ceb00cc1688e6d89da1c92734cfe521ed399e07591349cb747746a444c5898a)) (q (ReplayFast.packedGroup 6 0x36429f4c27b0f4d4f9e3408694a7cb257c65053e380b60f1a9f0d3dd09794f7e223934b0d424f7642a8841086d4d2e223934aa7b7442425e53d982ce27da9ebc7210d661bea9eac11902d54f4e3658b4e81ef03dc04253d189d2156a9e7c5c50b8e31129e6c6a10ee54f2e27090baa793137c2b084f8a78f0ecc66c53c58b222692918c24d0492382a34ec4890d39341e0498097246132fe682869a997b32f46838cbb048a32fa683c249049a341a9e1c5f31a7717242db4d298a1a0f12682c097012a34ea65eccbd1a0a093c69453c189d216e29dfc6c70b8e229287ad36f0b61251687a8944a77b4ef411691e6a77b00cc0b4833c94fb16fc2e38a7ca77708c41ea93b984e203c405853b7a0423e1402b939ea76b0d1c2e088a4a7670e744a253b18b1649e20ffc1c1042607fa44bc78b112d4ebe0b18f96a75b08c44c4463fa14618fa416c83310593c16072931f08923c12712cc2f1c4a30829d5c58118e54ea609e802d041d4e9e40588b8a12f03ac84b4355850a0ba41aa8200a74b1d2c18a53a38e760d341a29224a7431b5c31786baa73f08c411b81f2899f1cfc2675285a50a3dca9cec299211e081c0e982daa73707842b253998a6e1e424dec29913794e5e1868311035a4ac44ac813e84ab0d0c12a5395a36245fa6fbc01d1bed4e4e02880b68fdf1fbc8469391858a0b6a956c4091ef538d695680329ba3129c71a4d43887e350a464c34d0e6a405446490fc835706ac6e8501583f240529c7c05f00c20194679452d89be1ce487b85df0abe14b29c6c0590a214e2e1a682bd064d4ba631792e883cb1f7c3ec81e4a713043408885b2a70f176428b4cd989c233629c2c6ef214d4e0e648856319014a4e38d92929acb12446b240e181c201ea9c0c297048114be38a852ea6ff1cac2e288a4a6fb007c0404e85842a39ea675ce8b19d61014742537b80560f0a9bcc1d704714dde0e89156a6eb075c3d153738cd21c928ccc49523314dc636e86db16ba027460d536982d6006c9b44329857a0ca29b7c1ab02d506be0d78142a6db121c2488df2a12f09f484b8df4a6d7314409b8bb4a6d300bc1e14ff1890e093c7f85367811e09dc9b2c24521314d8e0e88293040d4b6608992d898f3325463c857319414d8624e838507ed4d7e8b7935d85820c5c02b82dca6b700340098e86a6b30dfc90f45f98926121c2fc531d8da64c729abc6dd04d94d5621f90cca6a7042c0a05351853608329a7c1ad02853c2e2f58f0b0b614d360738ee500f54d2e24084bca287159c8a153498ba2135467351bf8b8a46fa90ac4df0ac248529a3c12920f10e3638f85b30b6e0e3490f53458e461c742aa5343825244ea935cb770aea2e22751c58124d52db65b68ea28d73394437886b8a6831b94721533f89da155a99ec31720f14cee1a288a4a6731c9c1a285c71c754cde18b9000a66b03ac2429098a667016c6ed533180d20cf408980328f0f1cec3c39070a65f328c3658c64a65b42ac24b8550846b08d41149252a657067c0b5532981d612f23d3c05f0f4d4c9e841820aa64b19d47dd5323890614844f75321812e0a4c06e531f89120ddc1ec42258336089298ec6290d7520be2e5882ea637039c03d53198c5e44a298bc7390f0e43da98ad0a104054c4e38e833aa62316fc452530f802226da986c6b508854c1e8ca9252a02b0af41764e99916620341784a23802228662ef89b69427177c4bd49e98b7a15cc75849d180d601a43908719062126ee40e866292af109428b415181d20542497c92f12ae288c00886931375255e4ab9307143200444dd868f1426186c39882b513a21b943aa914f118a0d2444a836f0cc20c5c74c49d192ae00444dd8e43099a00444dd868f1426274436589570dba4c1c50c861b0e62030c00b82e71fe60e740ee89e90eda4b4c2ec80b092af4c1c50c801113761a3c509861b0e62255c3669014a61701a403684e923754c26392850305c14c1e008868913754c1618b830aa2531b5c89442a58a360a944fc855f144519f633e92a09beb09f46fa52e98da24ba2351c6c50d4549fe2e7927ea48b1b1492241ef8dc607ba4a2c6c51289329e0718ca6a5db17249764f4d8b9e3d328fbc5cb2305474e0858dbca0cb00c48e9439980c20e62098c061026141360ca904c88ef051c832447588ee1dac23a50cf8cb647dc8678200a08b1ca4822504380b2410c0965303910a191a980c2c705b94bfe0ee86469c6b0a448f04d499c6a35240a38e96a5fb04ec2ab92c50aa94bee09d8310a55b4a9495652f98e361c7408e527d8e5e49f28fcd1f90b7a170c60a51ef892a136a2bbc57723dd48e61de9238a5ef13ac1c7522b8e9a48aa97ac27104e60abc12052f383b2324a6d3c1f11b4d4bc61609074a5df160462052e18de64b843834255843e0952976c5e90791473e8e78b88a5d70eb42728516a5d31bbc35d4e6d8e9239b296ac095012e0cfa7e6cfcd18ee16fc6244fcd8b7a170c62c4ef79f9a3eba6edc09925a937460d8833a9b87370c7a78ddb049a3c026e1cdc3048a093c6e84dc39b86092477b4955a54a25528c5d18b0b6a4b9e24c85f2a5cb16f430052e38bba0f227e6cfcd0ede3f3a7a6c1611e9925562748954a5c30a2c14886baa5bf0a2c11c52dd843e0c9a96dc04f00fd48de0629236a5b3069c09f4dd58086375296bc1cb047d) (q (ReplayFast.packedGroup 6 0x6846be4f0987f63c22a2ed4571b26120c33e8d830baa067c0d281a3196e35fc6cb8d8b01d214a4465545b818a0212a2cc1a31b15515ea2194558dfa3662a29c0e70e0a361aa28c1d70481513e073944d8baa32daa25c2f71b15512633a82088cfb19f4a1cd4431b3119f6a2481c903a236140e9867d033e068c6bf83411b160c8c37f91079b0a36046c3826b048a2b1a33ec67d1afa031406b9107196e402c00e85e1040d441e33e8d7d01ae510c6cc8d8928720bec671467d81ae512c17285d5196e510c03c8d992872067c0d281c923fe441c6cb867d0cae363c1128529091e1edc41e83dea897031406b8207003a07248058cb7288650e46cc544981ae455aa1ccd81042e50e2a23c1a1238551162488493090e12346c78d971b26364420b9398a887068c6c581a527f151063828d92a87f4d8c0478d84a87b0b94103543b8b5a1beaa1ad00b196d503625283f6a64703ec7af515b89020dd421b49ef8ede36622ead43b1b1e50346cc9439281a36642ea8d9513de403624186fd1b2527be07a84291b1a40346c1940d1b324ddc8ad89ef264620ec6be90a10fca0b94a1a543b883e37faa1ad435038207ec10894398dfe361aa1bc29d0d5a129401580dca86b45946c054338cae50b46c9829b1b3250c606d80d70ede365ca17c60d0be550b61498d85011e0a346c3829b1b32018413a80eb090e1eb488a882921621bb4350876f1b22365c2d68d7f220e50ae191815aa2d336641f4876f1b2e14dca154ec783320184174800921a6430c873800f04050026004800b1d8d282604781c5120628246c0821522d232daa15c5e9227636543438822a853020465b542784d6091410b8ac8a84b35f41818d8a855309dc12282a8a55f04549575423827a35f2a10c51b0a5205129f4c19b032e4fa2a0fc4191b2550760d886b52785506e2d68d90a8331a5c1205417880610146c986091b290a06047828121a550562418481090e363c6c88d990cda4d82877c38121dd50460cc8d8905f635f29bbc27504ee09e413e8d851b064ddc6cc54098422070413c80eb094e12846cb8d910122120c0328971281220ec41b90a121a607ec0cd819705ca4fa66be90871afd4ea64b880651b0e03ac10b803b00f61e3c41990b32752360c13c81c127fa07ec6cc82e5094e12846cb8d9123e24c7c0cd81970a3635f451c8d7ea75325c46c380eb042e00ec03d879510b61e4c404878f106611fca0886572826366425384a11b2e3644048931f0a3614a46be93a925b20c0c6bf8d8b032a4fa2a09cd87042e03ac13e920b055209146c2541188fe03ac89c8d9109423664123c2470981503e07a91a7196e25c410b803b280905160a28d7ca64740346c1827901ea17542148d951b1a36248b280851b0210b40e082111b264c8c41d90a103f6371e1748dc6a01b50346cc829b0cde082400e900ca81b502c6c380f5201603d42148d8d22b61244033801f009a3604a068d830baa02146ca83f9085a27bc6c98835106e03ac86b8857097a13042228e4d0bee365c0d2849f243e4c8434b81c31b09503610893f70cb620ec85089e6a8170db46c45409a63e456e28d94091afa06848ad54098a3603d429085291b2a365c153842f0c1644642cd94078bb2412aa02c0e900f5480607584c092e3100c20083fb196e36541538d8c914f1ad437b483fa802360c0e480eb107e214c453883710e6124403284030982091c32b920b23fe361414c92011b1606646be820b0bc30bec6c4424788061244455913907be091c6c885e108c2365a155c6a104ee070c12282aa85070a0c4b8441584b60b8217bc2f71b11021e1bb83751b1e363420a80869dd3023c7745403842208546c08cb707af50041eb8d92a8034ff48b28cb6a7ff196c248883721ce0f6c0098076a7fb03ac1438215080635928ccc45b2331286e22d8d8c92f31a5c37647a384f2018c74387ab213206fc0e28873048636143768a1b0f461a5c19891628d5306740ca86a91b2d12de25b8d8888f70004005847a908f105404046a98b5a35fa230c48308c2229c41f883710a60f6c994837100260dcc22286a91b1911860c8827d09061bb434b846107b620dc42b9329088a487c2d6802f1afe06540c98d8b1afa0c0c09e446186e20dcc90f8d8d0b9a1182354c27d0906487c2d685ab0d2e35fc7038195032636046c58d7d0d52360c32d821112f11aa6181837ba0663622123c3771b220dcc6c68007001a0dc413e80eb090601943d687ab226a216c414911f088a130412386ed0cae196c6c1837b1b2e16ac7038d810386482c6c2437b81d6130413e85f70ede36546c582a7053232dc8ff87a7042e3602123c5bf06ee0dcc1bd800d01d6120c0328cab0d8e1164423884d113222dc3548247217d4db614e93d7258d40ce89281131afe06546e3c3691b1503de07b83f92066363420f842d1b1e4db432d83731b8e230c17287e4a7f7152c9fcc76f1b2d4fde32d837309220f828acd1590ab532d63358cb4a7eb104c356529fa53e357c2018fc8a53f0fec1ff8d729047208c2c1929ea7e70b6c83c93f180ae04b29f7c57b0b0231c2935c53d0a661c922a4c5430a92420a331c61b0cc53996732824d048a3682732cd9b04923992751cea324d54fb62a78724a7d74a948dc415f8b9e057a71fd1cb1c7d39369f58e4d0896364a9f5c44f088e) (ReplayFast.packedGroup 6 0x37a40ac8de3263e10ec21a8321064a196432e85229feb500c3f940878d3e50a46c1841505fe361423f80c901f2362c03181131afe02348ab84a3093a12946cb8d911b32065c3d68845119e021c743ccb7042a1fce6c483671b0d1a7e08981170d3e363c251849d0b711a7e3f98d932852360c20a82ff1b0a071423f8063022635fc0469157020232ac8198d99094e12846cb8d91032e25c41bb87a921a61eb474390b7106e211432c865d1bd2056498f843b086a0c8419285238a461a7c7fa5033838a11fc0898d7f22ae006c03b865b0fce3ba441e81971bc6365c1bb849f1b211fce20a82ff1b0a11fc06480f91b1650a46c181131afe455c013849700fa12646c78d991b2e196c0cb8ee8882b4df46c985d528a632da17fc0f91b160bfc6c482f920650bfe23f94291b06018c0898d7f011a04548ab801b0f521eac86987ad216e42844398837108a0bfc6cc87f3093a12546c78d930cb6378c00980772806361c4bc802d082a08ea6f1c47f01920f6c4558de28fe7044c6bf808d22ae11fca148d8300c61ea485b87ad108a0bfc6cc90d3106e0324080801b005a36443f98241063e37a46cb84a30932363c6c9865b06ee44e41ed8de3996e0fe404047f39b2211fc046915700c61eb442286971ada11fc017801b087610e41bb8375088a363c6c6841307850bfe23f8101005a129425384a11b1e365c6c88de906ee506207cd4291b06018c0898d7f011a04548ab8101005a0d240ca82ff140203e485b8de308fe129425384a10f5a363c6cb8d91108a37a41bb83230fe610ea6f1c2ff022e045465a8027004219f406e80f9216e0bfc50081131afe06541a494291b06045c08a8101005e00b426c91611b22378ca25942b1b09458601782ff22c21f746c78a01022635fc0469157032a50a46c18063022a045c01380210cfa037426c87ad108a0ddc37b86970875458617f8a01022635fc0469157032a50a46c18063005e045408b8027004219f406e84d90f5a211407c90b7069204040168d9722c236446f483231b0a512c35986970e4a10ec1bb8d8f0a9e50328b0cd7f1bc6380e22185cd0b65378e03186970d6a380c6c244d989b2365c247848b1b1e3644403d40d23964fb226cc67d0fba363c2418d9309b212246c844d989a613644b787250a9a17ca3eec54b281903e617f8a01022635fc0ca94291b06018c0468117022a455c01787a91bc6365c07c84830902363c6c8854b0cee4d8207cc02f022a045c17f81131afe065404691572852360c0318a010f52009c010867d08fe03746f18d97100e364c8b080f91b0e1f7465b4de3890a123c6c78677283e275a500c021004e19f406f937d01ba126c6c942ff8042009c33e8d9905fe037c9be80dd1b2612649fc47f38d2e512c6c242ff9b32044c6bf81952852360c031808d22ae1fcc73f90d3106e0bfc28d93fb1b1e196c9fb8de307c236341fc80131d0e4b6c03c8cb685ff4fe473f802f1fba363c6c481af2852360c32d8063022635fc0469157032a1eac8508349022e045400d802d05ca0bfc4c3820311be1c946c281c1280628046c08d870c524e7c8eb4e7f822a044c2498491091a365c6c78d9120724d823f9c67d0fe61d243a581428fe736640898d7f032a0d24a148d8300c6023408b811522ae040401687250c5e512c6c281c506461fcc11386a11b2239fca2e87a89cff0454089802f0042009c33e847f0926121c24884431b2e364c6c784c3207239fa3f9c1010fe6517685b815aa8970cec12054298bc250a233fc6790cfe1c92a0cc43b063e50629b9c67d02861d249b95447805a0822a14c02d040d455ea148275005a081ca1491571b320a24a255157a85209d40169156a83b13c4a0e54299b0609e46c3828527bb0dac6c5524f9ffa37a28e5c4a10d6247ca897d12f240112de0cd8197033a35f46bf84b71b15152633e813e87cb017c03685f70aba12149be867d10fe214ca2391c301320e1424e924f0a360fdc1f281430cce006c27892b487cb017c2fb937d0cfa493c28f81d5827e35f20e9d1cb0a92365c0e981d524d636540e88031003a0f941f8841f196e13a4841854f23850f966cc8d85019212741f28d910d821a84a1485f7081a3d8c61951cb80620fdc9b0940d07e611fc2518d911b32365ca2e8d8303a23614350841d083e104c6ca8cb71b1a472c2fb837527ba234aa2ec4a31b2e11fc1fc841d083e104c6ca8cb71b1a472c2fb8375007a234c2118855042621046c0843703961a846c2545b883239faa2cc4870512434aa2bc4910cb60f6a98dc2152635511e9be84ab1b22393424084baa887510c6c187052806361aa21c37309220ff432b83db106e01942ae836d1b0e039c10b8d81238642e417d8d8b26c640cc1408d84a1a30fec8685365811e4d92a1cc85510821e9289ac2c306c919f689a8cb70cfa0fe4a2d51358cfa515c6c9945d1b1e03642048d8d1f7619b4a1c467da8ae364c33e8485034a365a33ed4571b264df489a867d1b0606442ea819f034632dc6bf8d8b011a0a148a482152886361c37f8d98a6fb03a4a2651358cae51746c79135196e107ca2e8d8f01b203149be83f0a26b195ca2e8d8f28ae364c33e8d8300c6064406c9459288e0fc43fc837d1b2202448e59134a8b319f46c1828528b1511ea2f9446a8c33eec6c6545fa8ba10746c7545da8ba)))) (q (q (ReplayFast.packedGroup 6 0x10560ff8d8f002a00b42488d990536083c16682f789e2047207bc02d01ee0a6417b820681ef105407b8341a816361a07bc0151afa195c6c5866f1b3203dc0ff8d8f0922064c8ab808d0202430c28d8341005a0f9c6c2869f063e08e412181ff1b1e124400a8d7d032602340309157217d1a7e00a8d7d011a064c8ab806121490f9e00a8d7d011a064c8ab80610f56209c7764341832650b4a188d9281ef07fc6c78d99092200546be8193011a01848ab810105ca03dc6c3944f26c644546c290b1285507fe1a08d83002a35f41f381fe8cff0a3c14a8d871b0a513c10a8ee8868319d41a04659890e19b46cc40ff802a35f401080270cfa3cd407f8d8b228a0ba46c14341a89a00bc32c834107e119660ff82e5002a35f401680db041e360c1f3c2e91b160f5e1b48d8883ff00546be806122ae040401783d708fe128c24e84971b2e36446c9819b01224df43d690c310b6146c28f8d9503fe0fcc1fc8411269636320ffc3d70946365c00a8d7d08fe066c24b8d9326fa04048ab849d1b220244861851f1b2a146c03087ab2142032400d865707ce020465b8d890cea1d746c185a10b3e261c10081ff0c22139c6c282151b02145c4798d8687af006c1eb86591b2619fc7558cb68cff19646c983d70cfa19fc8d3861509b6418c0de467f802a470a32cc02f07ae0fbc33f8d970baa196465b467fa6fa00bc1eb83f10cae0fbc276851b002a35f48ab810103361214861808d001235fc6c181190cfd0d0600a83408cbb197403d4677842a4c6c32ec00503f5196600a85238a6e470a1ebc0150baa32dc1a0c41d23850c863da8986844303ec06e40f7851a00b4a1e408785ca082a03ec7c7104e3d7200ad157020200bc0898115022e35fc046807d010e00546cc8291053a0a5c14d8d871b1636146c1944f0646018c07b82211b1e1f746cb88071b2237a424590ac844301f400a8d990536360c19082971b0a006c06382911b0e0c946f882e50cfa050c03e80151b320a6c6c182971b0a07148ab801b018e0a446c3832500c6044c6bf829d1b160c8ca2781150682021c0468117020200b4883815b0f8e42dc88f87a90442123c1218d9703e6153474e4325842a50d2190c07d002a36640898d7f053a362c14b8d850646021c08080f981f21f7a07bc0151b32045c08a8cb4802b021c03e81131afe023408b811522ae00546c3828d064203dc19290231b1d0c966c18063092244549be944081ef0c843ef807d002a361c1468d8300c6044c6bf828b1b0a0714043808d22ae39fc88a83251b1e01dc07b8075196d0c9603e80151b0e044c1478d8b022a036c01783f720724fe2190c1131afe01f400a8d87051e362c1458d850646021c08080f9a162056a00ac0151b06362408a8117005a0bec9b9820a802b01f4063801b002a0854a018cb7115a363a00ad44f002a365c24980f928990bfea27865b12060f5c6c040f9810e018c0898d7f011a455c86988370f56428433e80f91b1e196c03b88df00260b941f0851b028503e604381131afe02348ab807d01b6045c08a802f01f20fe446d40f9a2921e9c32b803d28c100560178015090e12446c98d8f0a96516a00ad44f289a021c03181131afe02348ab90d300fa036c017867d01f2363c32d93ff11be101417280151b2903e62a583f707de195c1fc9148810f01f406d80c7022635fc08b811522ae00bc01080270172065c0ca8d971b163b3c2ea8dcf0532366465b8d871b06085407c8d8f1aca4ff41fc83ff282e364c6c692a308b6433203ec1131afe045c08a802f00fa0c946c78087032e365c07cc54b20460fda043c027004219f403e80dd234e021c6cc93231b0e121c17f80df01f2362ca148d83022635fc04687a3064a363c1908d9100fa044c6bf808d022a455c017865726c20fc429f903907f23eec20c841f1b2a365c6c68d9307ca32da192c0871b320bfc01380210cfa01f406e94291b06455c19244d985ca3ff40ad432581be17548d389711aca32da190c0871b32123401380210cfa01f406e80df01f2362ca148d8300c6044c6bf808d022a455c08083211b1e0c9409d903906ca365c18f8197215a37a2192c3211b1e021c6cc848d08660bfc01380210cfa01f406e80df01f2362ca148d83022635fc08b9157020200bc1fb8657064a4f0c6cb4321810e3664a148d830cb6148a043c2ff004e008433e807d01ba03e46c594291b06044c08b8115005e196432e8d910cee021c26c87250d664f5c6c282e5027637c43ef88410641021e03e867d0226045407c8d8b0cb20bfc013802101ba037c6bf915702020c1c0438365063e415c6c382ad100642c46f48d970a9a507233bc67d0226045408b80f91b16196432e8d910cae19dc2918d8e8cbb1ac435a80870e49196603e80f91b16045c08a8cb5258d148e17f8027004219f403e80dd01be50a46c19157091217548d389710ef232da192c063011a065c46f87a905ca42dc92743218d2e18bc21d940d06ee363a17fc07d01f2362ca148d83022e045401782ff1b1e236c20f8e8685ff03e46c594291b060bfc7fa8d9885ff50a46c186ff1b0e0854a264087860e1bea03ec0f91b1650a46c18063022635fc04691570202006c0138cab019211fc20a82ff1b0a1a7c0438d8f1fea366403e84a70942364c6cb8d91032e25c41bb87a921a61eb485b8837108a) (q (ReplayFast.packedGroup 6 0x1224a0d8d9680130084013867d0012365c07b80ff1b32129c06e91a702b603dc07f8d99010e00246cb800d0236020c6c181ff1b1e00546be806122ae008401385d51ba225c465b8d870f3e080c41d883d21421e540998676840707fc6c789710012365c08d80771afe4c7ca0d415b81fe36640418d830012365c01080270baa374465b82151b0d03fe07b80091b2e03fc6c3811b002a35f40418d83001a455c0ff8d8f0cb63b1c9ee40ff83fe363c0418d830012365c07b8021004e17548558cb727fa364a07bc11b0106360c0048d9700ee35fc00a8d7d22ae04042d68d91012203dc07f8d99053a362c0cc913e81ff03dc03b8d7f0012365c2d68d910236020c6c181ff1b1e00546be91570cb63b1c8fe8d8b0d420a546c240f781b6046c0048d97002a35f408080b926fa513c6c98d8701fe0a4414581391b3236143d8884101ed046e0418d830012365c0ff8d8f02364df4a27800d1b26361c06d80ff05220a2c6cc8d850cb6261c90b80f6823707fc6c780151afa14846ca851b0106360c0048d970042009c08d81991b16175417f8cb71b32056c8558d9327fa1fca0adc0db1b7d046e00a8d7d026e07fc6c780151afa14846ca851b0012365c08d82ff1b31046e08d80831b0600246cb80771afe07fc6c780151afa01848ab80210cb6056c86988df106e439ca0182031b0e004c0e0917707b636046c98403206e32da0adc0091b2e01dc0ad8d7e823700246cb80771afe046c0adc0912835046e08d8d87018e020c6c180151afa01848ab801b21a6439c0ad8d99052e36141928df082b707fc6c791570cb6500c100411b8106360c0ff8d8f002a35f4030915705220a2c6cc8d850cb6023c84e8986810700246cb80830526361414d8d99011e455c1468d87289e00546be80610532362c0cc87ad108a03de03b8d7f03fe363c2d688cd1b21020e03b8d7f023600bc00d8021004e00b410382090cd24ad2006c021004e19f406f937d01ba12646c94009805a00246c18083053250f40048d8301060a6400a8d7d033607fc6c7852900ee35fc08d811922ae040401682250f6e20f407b90c3011e02440068d851b220f8419a86571c1e083c35b83050e4903de01680f6810700246c1802d1b16020c0ad944f1b0e0a3407bc0f70cae08220adcd8b03fe363c08080151afa020c11287b30012360c0cd852900c2455c86182811b0a0a4c04389ee810700246c182e5002a35f40cd81ff0bba01dc6bf811b005a082c10386032865002600a8d7d00120ba41478d8a8013020c6c381ff1b1e056c6cc865b044200546be819b0a52455c08080f70012430a147c0830fe508860ff8d8f002a35f4080828b051e36146c582e9064208920adc0831b0e00546be819b03fe363c294915702020a445008087082a430a043c0771afe00b404780911b0a021c6c840838106513207cc6b5270101f632d940300f9020ea2780151afa066c0ff8d8f0a5201dc6bf9157005a085403e865b1b32020c04780911b0a364414b80878d6a05a41204083802a35f48ab819b1b1207fc6c785290202371c861407da1ba4d6c1f0407780ee36640ff8d8f201a056c6c582211b0e01f433e944f002a35f40c9808d00c2455c08091152162136404680871b0600546be81930442361ca2780f90cae240c6c081ff1b1e455c08090c311be148410a8d95010632da0adc2211b0e021c6c180151afa0ba40ad422180ee366401080270cfa0a44500822100ee366400a8d7d032602340ff8d8f00c2455c23f84a1094e126c3d68d911b2e364c41e83e681f301dc6cc80151afa064c04681ff1b1e01848ab8d87289e0f443d6883d01f21284253849b1b22365c6c983e786ee14a44b883d881f300546be867d02aa4be403b8d991b0e01f407c82e5010e360c1748d8b07ce365ca27819322ae023403083d1222a42c4080867d249d0f9e013802101ba00bc00d802d139a4db41b282d11cea507419f43d1802a35f40438d8301f20ba46c582e500fa01dc6cc815503fe363c017801b0042009c33e847f091203746c889cd0d6a0d9416886fa81f301f40ff8d8f0042009c33e80f91b0e513c03b8d99002a35f40c9808d03fe363c8ab81012186146c29485211b2e365417fc4a71b7d056e03e944f00ee366400a8d7d032602340ff8d8f00c2455c016815b222a0f9c34f88411b0a0c7c12086970d6a36441bb843a82b707fc6c78021004e19f407cc47f0906469c06e407d80ee36640438d83002a35f40c98101053a0a5c6c58d85064601f40ad4077810e360c00a8d7d032602340ff8d8f22ae196c248807701f2361ca2782ff07a232dc174867f1b1503e603b81ff1b1e021c6c180151afa064c080828b051e36146c5832305d203e4461407783fe363c0438d830cb600546be8077289e03dc20a8d8680ef07fc6c78491010e360c32d80151afa064c046806122ae1eac3d690a1107a0f442138d87280601dc009813707c1109e00a8d7d010e360c1e884159b120ba41b38d8a87a307fc6c78491002a35f40c99157011a01843d6883d0f5642840438d830cb6237c1019403002607046c383db1b020fe403c8427196d03de0ff8d8f002a35f40808021004e19f406f937d01ba364c24c84951b2e20e46c84087805a03dc043944f07a2361a043c15501ee105401687a305260a646c28d8b010e0f9a3d1c0f7288d) (ReplayFast.packedGroup 6 0x100c1a08279042a513c02f80090cfa434c3cf90e70a3607ec09b81d480ef00d46c181c5011e120c2ea8cb708060d0413c8215289e017c004867d00ee434c3cf90e70a3605140fd40778906175465b8403068200d46c18279042a002433e81991afa01dc0fd87e721661e3c98d8007027e146c81a407783320dea01ac341289e175465b805f001201ac0e880cd04ea0a6c14982991b3236146c5808f040a364c24380771b1e100c1228d81039220fc01a86570ce61bb43b786a11b12365c6c881d308c243446c640358baa32dc1a0944f03a20a6c1498d85040a364c03b8d8f080609146c082a1006a3624043875d0d2a1b643834077806a08146c981d10526361414d8d9901b60d04a2785d5196e4c9433a8d8d0ff20c146c8403583a20a6c6cc8341040a364c1498d85011e0a646c58275289e175465b83f9048a360403b80350442363a01ac3f9090e513c2ea8cb7006a195c50f83e1143e175465b803d1b1a109407b9078806b091c01a40778baa32dc1a0944f03a209d41498d8507f209146c081c9040a364c04780cd00d600246c482211b1e01dc1f2867303a508862ea8cb70cea0bfc1108d9680ef36342ea8cb706823624a2781d1053636641498d8507f209146c082051b26121c06d805f07960dcc2188077143e0bec6be8281106e0f6428d85291b7e365a03bc5d5196e017c004867d0cae19a44558077106e0a046be420583a20a4c6c2829b1b320d04a2785d5196e08141fc82451b02089c6c48419085610846c78d951b1a510c07b422784ea0a6c6cc82931b0a0a646c5826b289e0aac113834f90020ab2113c08f289e175465b805f21d620ac43f819d032a0d3c6cb8d7f044e16b400988cf1b210aae14d8d9909220aa620c8d8e84d7175465b944f07f2023c02f80090d2e1a846c891991b1a00f403d878f1b1245d46be819910fe12446c784cd1d79091601d821700f61e4c40482a8840b07441498d85053636641a082051b1e19d43fa90130ff20e246c886c10d42091450f922b14523622122cd850542175465b8d8104d6085c122420583a20a4c6c2808f0532362c14d8d9904ea0d04a2785d5196e017c24883d3040a36448cc837f08b61a5c98e83c30d52016c3d58d81223e070a102c1d10526361414d8d9907a608141a0944f082a0aac6c044158ca2287c914869487cb01ac2ea8cb70012085c6c08d890392287c17e81d287a7175465b8d8d07fe08140e882931b0a0d0415083d3143e509c6c043d38baa32dc6c683ff007a08140e8829b1b3212441498d85011e0a646c5827501b60d041f282171b02362407b875d0c2a0f4c26d43e5a89e175465b83e1a8221e9a102c1d10536366424882931b0a023c14c8d8b04ea03340358341289e175465b86570ce619a410283e51b220f9c6c6803d06e60ffc1f090c087cf4ba48cc43e59b32361404782a10baa32dc21986a106ee1b041f08aff07fe36341f28d8104d609161228ad687cb00240e98d8887c3195c248944f0baa32dc02f80090cfa085c6c08d8903a636341ff944307b6365441b807721a606646be41d385a643ba0e8c06b0682513c2ea8cb700be19f40e88d93218a364404883e51b1e074c2448377042e1bf46c08d891b3247fc85c8ce305f60bcc17e827d0cae19a46c58d7d0e4a0664869883707b60f8445d83f9080a0ffc28d8d971b2a3634a0b875d0b310f960e88d9300d619f424b80dd005619d420c901283a707446c9806b0cfa10cc0e98d9709324c8406e8d850dfa366435086fd0e021af449d41d383a2364c1a080090cfa1bf46cc81d304fa513c2ea8cb700be436c400822584fa0ab20e9c2250336508a0e8c3410baa32dc0e98d8f03a2195c33786730cd2366413e8247006a085c6c08d892172338c17d8d8b05e635f43b787250332365c3c185ab1b2100d6a2785d5196e0c8401a8007007a00ec4558d8d1b0220ec32881c9101244ac0f942478906175465b8403289e1e3c3ca883310b6091a0e8c1d31b1e0d0415085d5196e19f48ff8d810076085c19087931012504c10481d112c5074e33a81d30cea19f4252896287a3362c174942286f70b941bd8d7c828b0b941748144864b481c846868326bd0c86201940486273ecca024305891a10241ba93de85ff104c6c6841d1b2a0fe42ea8cb7096e0f92147d08304110a36004854882b7120c1fd8e5c801b363c6c1800d1b020a346cc93fd2899003613c806526fa11fc06480090cfa50046cc84a1094e36446cb809106ee25c400687ab10fe434c850878f106e0f64a10851d05ca365432e8313196d0036004867d033635f42ea800d196e4c7c41d883d21421e540ad865c851b0a8406d867d28124ea465b41d19b32129c6cb806526fa11fc0e481d11b02361413b936527d208960cd819d2849074e0e9944884430884251822507ee152c8e14281a6fa0a64149829b1b1636146cc8199011e5162112c2211b2a10349be803106e20df41c28d8d1b22120490592a11b0a4f7c6cc4221883a28d2107c03b01be01ec10b820381f6361a0ffc279001219f487290e70cee470c0adc2e50279046ea2784c081ff085413c944f00be195c23d865910fd03de6ca827d289e10140438d8328063592043ca1f05f6470a041c6290ca901de09f813d0a6a150494d401586fa4fd2006c0090cfa055a004c1ff1b1e01dc6bf8009091e))) (q (ReplayFast.packedGroup 6 0xd46be8d8b0332175465b805f001a037c002887f0f1e01dc6c680c719c600f46c040058002362c01a8d7d001a031c0618009011e02440058d851b2200146c081cb2666363404380770f1e42cc07b8ce31b0503de17481fa810f003406385d5196e08541038d8280ef00342ea8cb701fe469a002c001006a35f46c585d5196e085c0028d8305d2246a002d43f0003362c00080051b0500f600680c900790016002808d1afe02446c8808f1b0a482c6c486690e960bcc2d78724800b00d46be8199001a037c06385d5196e017c43f90d30f1e20dc03e940b000a361c6c680ff042e36044e791ff1b1e195c0ad4005806a35f40cc85d5196e017c00680df10fe1e3c06480c301820024a058d871b120bcc17e80051b0200f6a0793251b1d00160e490ee80030b9401a8d7d1b16066400680df0192175465b91c3234e03ec6c3821500ee00f46c690cb1b1e100c00280010016401498d403d807a03fc20487a70f1e002c85981fa80ef00d40fa874d05820c5201ac00d01f60a3401a8d8f0a7e36542ea8cb700ee103403ec07d1b2501de14680351b1e152c6cb853f1b2a175465b8d8700ee360c00680df03fe215c03e8d93090a17dc260407d81fa003201acd8700ee360c13c85d5196e0854146851b00fa1e3c41990b3006a03dc04381fd00260f7207bc28d0a3601f43c78833006a361c03b8d8304f2175465b8215216600246c9848307b2004c0fd82e5224900d603e878f00ee360c146851b0baa32dc20184051b263654043853b006a365a03ec0090cfa04f42ea8cb71b0e01dc6c18215051a146c00680df0186030400482e50e9a01f46cb85450a763654202820f00f6360401e8133203243bc6c6407d84f2175465b8215001a123c8d38971064219dc00390350fcd01de004867d0bc204f201ac48f106600342ea8cb707be100c8d3400d801a363c09a8035094612dc6cb4035826a00346c7806d006a360c1a085d5196e19f403b8d7d0332362c8868d8501ee236203bc28d026a00346c785d5196e01dc6be819b0a46365a03bc07d1b2601dc0068d8f006a360c1a085d5196e14fc2a58d951b2e10342fb81ff10ae046a09ac07d1b2601dc0068d8f00da0d0401a8d8304f2175465b8215289e002433e81451b0a04d46c6803d081203fc3d3878f0122002c8598d9103f61274172910d07a104d60a28d85012e01dc0068d8f00da0d0401a8d8304f2175465b8215289e017c33e837d026a434c0488d91093a443406e8d8b052e055c32b916908f60fe43c84157801a363c0488d91093a3eea09ac1451b0a025c0068d8f00da19f409a815707e2443406e83ef1b160a5c8b441578baa32dc02f8341289e00d46c18279001a363c24e8d91042a128c6cb91f1069d051603e8d9300ee00346c78341006a360c13c85d5196e0854a27805f011e3ba4869865721ca03fc6c6837d026a275c84b8d98826b175465b8341006a360c10a807d1b26439407f8d8d001a363c1fc841103fd03fe01e8409280901f637e800d1b1e125c03685d5196e0d0401a8d83042a19f40a28135221a361403e884321ce03dc6f8407d81fe00346c7849702ae195c1f8837100fa36446cc867d00da051409a910d1b0a1a8403b8437088a15ac735415780fa36446cc800d1b1e125c33e806d028a04d48868d850d4200d46c18077068209e42ea8cb7042a3b7c7294145868200d46c18279289e01f46c885d5196e017c6cc90db1002085411241359b16125c33e8199033a35f46cb854b285d03fe00682a880fb00346c7807d001a363c32b841901fe362c0068d8f0f2201dc1a0944f006a360c13c851b1d8e35f42a38385092e236c099c0090cfa04f417a8d8881ff00346c78385092e01dc03685d5196e0d0401a8d83042a513c33e910d1b0a1064a2d87f90cae0f9c7298a091b1a42cc01e878f2636102c6ca853f273235f40cd8d9680fb10643fc40778baa32dc03b91c3001a363c036867d288a366403e8d97090a122c6c98d91082e431437a87f880fb51146cc800d1b1e33dc29b8d8d00fa364c20b80bd8cda476203ec5d5196e00f405e800d1b1e0d0401a8d83042a120420494051b221e3c07f936080ef00346c780090cfa04fc2a58d97090a124ca2a8d92801b002433e800d017a01da006c07d001a03de17280090cfa04cca11400d80fa00346c985d5196e0d04a2780351b0609e410a80870dfa36643bc83ff1b1a08043f3882901ee433c6c88979233103de004867d0a3604d40ea407d801219f403bc07702ae01f2043c65b28a901f603e8489091e36440438d9680fb00346c98341006a360c13c944f00fa5152043c00d1b2612642ea8cb7010e0fe41ff94171436136a043c00d1b260d0401a8d8304f2175465b8215289e3594a2a4077801a364ca2a85d5196e0d0401a8d831afa00346c98279042a513c33e8d65092201f4202851b0a5236546cb860925cd00361e58341006a360c13c85d5196e0854a27867d27fa003420184831b3201dc6c28097052e03740348d7d01ee23ac002c05f21a61e9c3cf90e7000a04dc0fd4077806a360c2ea8cb70682085413c8483289e100c3bc865727fa36641e5800d001201dc6c5829d010e03dc6be8fb9012a02646bf8d91032e0ddc6cb911d258e07fc34b8843087503de0c9819b1afe365c37c85a70ed9021e01a8d83038a023c24185d5196e) (q (ReplayFast.packedGroup 6 0x40425acc5c70b862a2254bcc170b8e2a3a51ac71b0e3216cc3b586ba94373d242e285c3153d1b0631a84410d8128461a38b42941328242b1857b178928265db856f177d28062438e6693ff48c400049ef8b9217ac2da420f841e41e416e89d7858e4492107c2e322ca083a4c3c08f04ee434a4bfc51b236615a461a48339066452c98f497d8b860e7476e829a92f346cc616857f1911147628e851f1d3525c64b88c5f0d9e2e3a4b8c6cd0d962daa4b1d255171e1b246514945882a1a024a0ca6d0d9629ca49dc01926f5246e66b814b1bf92436962921a91f3033495288f89207016c3288dd691f31d3485a93ea91e7138422a48eb8cce3eea46fcbe70b8229e2467cfe523d12336390849c918715ec97748bb98e21b1463a48b38bba04bc3c348b18bd23f1a456c5dd1db122ae38e872328a1225e87a85b691270d3487b487b869a41c235bc6cb0d6d17c639b85f090a31ce47f442558d920952331c7310cc520fe2e48f0a9073121c99446b98da21ae2419c48920bd20ae2418f08904f1b8c833480f84be41ca2ebc5d724cd202615a935681c300dc07048078b0e46da401c6dd25a520062e591508feb061c1bd47f38da24e12015c02b20c911ae3a6846a8fbb0b3c8f147d78e562842125c72704950e661fd83988f93019482647c7859a4ac23dbc6d125551ed636e92f487771b141dd47b39f32373223bc6c5205101be03784768bab1b4497045798baa15e23d8c6c51d5d0b2e1659170898b1b6c26247ab81de4322202c05720ed100614b86b5221d0ff638d89fe83ab075494f840508020ff46ae41d583aa1eac20584071acd1eae7e0840d1ab107560ea8fc28f473e347cd479f8b7e0e742b993948afb1604725907e88f715f423d887910f622144608e8f12811e562e793068f271b748274777901e0bb2312c61b0c4a1dda3c7c13705011e0e39f90148d5b1074356477d8bbe0d348704779826e1d761a682bd262d1bf615e90588d7f1cac8c246b78b86405a122c72b04891aa61f4874909c21542352c7271c751a7e30d84ce8d3b15bc93d440f881e115233fc1e1197519f61ce84df0242243233bc1371b4507560ea8fd48cdf138c83e8d1083cb221442f86410ec639ba020c2110382093c02081e48cd31df409e45f18c4223e20afc5f102bd19762e78163241d1966394872b1841182627487248c07167426a859e8bc31b3c9da45d58b0615bc2bd8c1c8b5f48fc91d8c1f0ada319a2ccc0591a51105e20b8e651b3d103e20786168ad7189c85d454983f204dc178420d841a0a6419c44b7846e076a24dc4d909351276187831105320a3a24dc31d05b62b2424e8b5312a61d143468b570d0e1c8c9938d090e06126c3b6449d9666408459f82bd096e2d4408f849d09be1d0416d871d0ebe1574346868716ae2d6430d87d711622224432829b09f22d3c291c5bb20c1136618c9000896f0c7499b84a505b61f0459993530a061c745a9813716661a1c5648b59264e3d9a252c31d05b61c743af449d8e522d5c393868d16b9126e18e875f0aba16ec3e08b510b9e173452d8b4f02420e7427f886311120a6c30d868716b11266160923481071b4c0414497869a2d3224ac2bd1165124618e8908891f120c25e448d8c321c3476586ba801f003c38f9354891716043ac447f90423b0a23dc5bf2299118630d873d0e2d116e337935088770d1c1a28b4c886f01b469a44358e562142213cd5d0892356a1f2c9171d490e5e1f283971611105e04d8e651cc6093c73e4415870e0fba1f3c01d005a04b21cbd20307ca0e5c57e43e592fe480a05ac0ef01690f8619084831ea1063e02b8053031d0f7e048869c87bb0e7492043d782223a4a1e9d015112e133a193c6a5245e0c9a1e8d16b258e0ce21e5c2c125e249ba1dcc6dd1f4d0e260288efc86f703bc058c05101610d3e36a9122868300b400d81f2860b013403f42ff868a483217ec6d7046209c217dc6db1fd9091e093824685e71bbc98c42ab8de63bd2154d2a705c10a6e1ce82ea80bb0ee402e4293a6ba4cda146c2c105b646e40f5813b00650a063ac814f0f76231a135c2c1266e0c5c99e836f061a015c904424783d611f2122c5c502424612110c3b7044215ec2c08c66844f15ec9d542258132127c8ef4221876e32241db857518dd083e74a8e33028e351a104cd49040a37ec0a68cec840b052c0a48cd484073e7431088928403035c10441ff856a0dba0fdcd791af61dbc6ab41d5a53e10246b441d1811609dc124909882b3138c397913b0a2e15741c8894482af0d1c3678a96828b15749a14135869a0af409b856f244104ce10f82bd069a0d0c193411ba57a0d340aa91ab1c9103de2b0807c810f1774417407d89be0e742e184f680ef0ebc2d040738036048c907403d8dae08c435f4035825641f423e400f887e3da2006c1eb02560b82005c6d50dc6494a004c485033a21fa003c29d23c9001624280e5089205643e490b7108a1e7421a800701410006000800d01f64ddc6c34001800201f42428d97000a363c01a85d5196e148ca0a4005801a120c8d3400187ae003410180010baa32dc0028217042a021c6c081c91b05001600680df0baa32dc02f80351afa362c0cc800521a6439c3d9887f0f1e032403b8d8d0012360c17488df0cee03dc03e865700e6003c190897d1b1e146c6f540098002) (ReplayFast.packedGroup 6 0x249c2de8391062a24ac3c482a4862b24bc4938573237a0c542ee848b0ea6231c43e8972875f0e4449783b3075e24cc49286cb0b0223d450389370c363bca47ac92f0b0224ac7f188bf117a231c4428fe510fa191c0ee933711ea24621e7c95b0c0a002c2ae891f062e24647f088bd118e3f9443e83cf0b0e23d248fc605123e0e442ae892f12b6002c4c18587128e249c48c85bd1fc222fc463885f10fa13fc08f82dd0bf6177406949838c0a247c2ce85090766143401182e2923f0f3c4c18129280d23d6495892f01aa03442f988930bbe247c83f8ce511e90f3e2ae800b0b3a249c4ad86050016251c2458753118e21f449783cf09ba263c4b9c94720fe23d44b9890f921e364a4c7c94709161d4c45f85dd0d1e263c49985cd0d6e24924c7c0d5004a16c47cc876c89171cd448c43cf925e16f43ac848b117e177442f80d309f2047c170812111ea173c1e74947862e251a245c5bd091525ce48c8961123d256e005893c928f27444d547578042005c6fe46059246002e00589c70016004430289730eae38542bd8fe1117e217c4a3892f1c2a004417d89af0b8606e470c812109fe468c8e6494780161d5c70a857b002218144b985f50b7a168c7f088c710fa00444ad89b7237a17742fd47578022002c30289730e4e265c4978757117e0ee44a3898f0eda3d642ec89af0bc238624cbc5d10eda46544c7c011001618144b9894700221b6436889bf24d22712302c00b0022263c4db856f0c0a03540688997125e16842f98a19062e3ea24cbc011136e15bc0358069260a1744068802106920d5c72485dd09c620bc0b5876d1f3e449a4c7c00b0c0a01b403484e10e9a155c8dd855d0bba243c034806b2609181603580691c2a1814982857b069239242ee930a862b1d34036806b00d2155c391831507f9181670a857b002226dc30288bf10be35fc70c81b9125e3344430495b80d204dc74b836d1b9d122e24588c710fa17ea005c95b001603440618a1692ef367c17047bf825244f439193868c4b04a489e87230a25002e005895b01aa034406180250eda3e6431287bf24b924761a38c1c8c4b035406885f310010f3e3478023802e008c8ca81f2808b335467e8cc11a8201146a540d380da01a41e7400b92b6034448e895b01a6002c312892f1b5217740b18f9712ee265c4c749ab80d601a418b83fd257d189600580d312b624bc06a80d1044216742f98625275e284a312c62506da3ea2005c0d312b624bc00589f90b7a15d44d58da90e7624bc2ee924b0692364a4d5c92f01aa03442ce85f3141a333c2ef836d0c49002e4ad892f01a61d5c2c088c710fa002c4d5859d00d6019c0b18d931f02272e1b58f6c80171cec49785dd13d217ec2df89cb00161db24d5cda901a5265e39789e881a7034c4ad892f00d601a42c08a37132e26ac724896106924c144bb4a3792b624bc0698a370e5e27a42ee8cd31426437c9434cd38bba01ac0348317267a0ff477085b2862b0da418a4cd1823e4cf251bc95b125e034c39a89e91357256c2ee876d146e16746fd40d392b624bc4fc89ab0aea16f406983170eda263c39d834d249617742ef8a0d146f431c94340d392b601ac0348ccf01a6263c1fe89d1257d034e4d580d301a201ac172834d06ca3c940fc8689146d333e4fc892f0aea0354068859d0be628342ef8fa892d724e492949658ede0bb24adc95b232a135436e86910ba618446ca495b8b92135406980c300da01a40338025002e008c3b682fb12724504059823b03e61a2438186391b1a333c94184310722269416a85070e4a1cb46e3896b12b6411c4b249a5934a0b82667c76d22821c0c00b802303e6009406a8f9900421644667811f03720b8423e8723112d333e00b802303e600846fe806b00ce333c7058cd10422334a705c213042e3842704c57b024225f2667c06b00ce382466782151c1538ee09682e09c6b33e41748d569b9f01a40338dcf19f138ce3e9817a9c57137c3eb4dfd837204b2152c2a51df537ee36d87011b29269639189a49be3172449c4deb8bba41fa6f4c5c92329378e2e5904a9baf491c7154dcf80d601a47428e8a9b8f32f46e1814b082d36ae00082d91b350c4e07484830625367e39185169b331a3c49945218a423a826cbc39123ed1e7e365879e9b2b1a3c9414d93858649b26c8c1291a164e1a6c7d39f222d363603580671a11362e26a870699cf1744673462580d6019c7a146238c4618926c4c2171a4d28e62908e9e92d308dc19f41a7a10a044c51c81a712d10cde392833726f1361e1a1834514cd361602d8eb49b070d0c1a28a5a96630a544554a6996620d1c5344d818bb214626bfc5c502424f226bec449115135e63508f6a905b025472242558ffe09520adc44f00860fec1b9815b105a0e8a6b3c0951a691c2e64c8c8d0e1631f26b2c74d0aae486c3918d489abb1ca43958c7c9ab7120422484bb2212028a6accfdf0a2d35269158e348a431484294851f1f6914867db85211f7934d6392891789e213bc019438b87164bc21f2c91707ca36ac2278eb2963715842b98b1a9a53120c24384811fa533fe24384c099db069430b4cd788de432265bc5bf213d09fe0e2827f044532ae1189188983b1c9c8814c1789424c325dbc09719fd12b604684ac866706a419993d48d831b041f887f90d7a1dac2f7490d921a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd14610937f0aef172489b447981ee046c1f58759117e217c5ef8bd90b8a154c23c8b3e8aa70d1c82244798b8a048427f839d104e2f5a1f5c759117e1cd45448a8f14ee0d3484486e508f21b741f58a8d05d6419c54344799512205c6c18a5b21e64e2c10f904502aa0874548800f0b1d0fae72184d108422a1a08dc0f7174a046c1f58ba30b02154a1f5c0f7174a046c39388490ba229ac5cb8ba507d64cec3628cfc87d729ac2e384271739046e3978a6b172e2e7c2e2811b0aee0bfc36586cd08f22e7208dca6b173e17143978b9716aa0bfc36586cd173a3fbc59940f7837203dc08d855d07d616045ee85d9025246a45a843eb8b022e8a08dc5530daa0fac3ac88bf102e176449c812909c60ee408d815916b51b565ef85d912722f8409481588aa71d6445f8ba5172e2e8c1dc915316662e741a185bf208903de0dc882303722e8407b89e887d71d6445e8fe5117e205c61788931852173c274811b0da903de4b085dd0aa6173c4b085dd0eb222fc1f580f697b712ac7214b51826a309a07bc85f232a1db436d91f91a6a03dc5a845538aa634ba4f4c1b917421cd45ee8bd913d217742ef8bda974306e45d04d35868641125d0c72f17462e7c4f485dd0bbe154c5d04d2f826a30a267ec939174d2f6e5ed85538b9e0fae27483c9250e168c84385590aa60fac3fc4cd5826e0af41a68cd520b1334e1a68fe5102a334c8384ce5826e4c5a66ac80d0f0e205c669c5dd065205544174ccf83ba3a444888433112d331e2bd8a88976f15ec5ec4b558af62e7a4b5c7292459236e1c388da83b307642df8c1a8f271e4c4b54b5380b620824b5c5d912d528368a98a0c946f220c44c9244944f13844d54a23952616045464a19987216046174a1794ee17045ee4a13823a01740194a0d941a171c2e08c14941b2a342df8a86940f145c4bb84e709ca07ac0f3803291e306840a1444b889623c422484471bb923c67c9844f1bbd004600888f1088e113c663444b9bc23e8c2258f94940b15bc5a949f9987215bc61449e59d7220624a2c71f0e4625124e8c24f1591271e1f382e08017002c6ac49c580162eda416c00b105926fe0058d64936f002c6b349b3801634d248bc00b122d26be0058d48880b002c20248f9801623e223fc00b08fd0aa600582a8844b002c112428d80160a321ebc00b07ad1ee600587b89357002c938499b80164aca1e5c00b07950aae00582aa932f002ca1b4993801643124c7c00b21dd074e00581d29307002c99940078016001a4bfc00b277925ee00592b492f3002c8af49738016479a4adc00b265925560058dd0928f002c6ed493d8016255249bc00b1b4d126600584988567002c159493380164a9a497c00b247124ae005929c924f002c95244c38016130a168c00b05a10cf6005833c924b002c8c847db80161f6a490c00b124100ae005802a9247002c8f042b780160ada48fc00b21b1246600590aa9213002c82b48ff80163fe247ac00b1ff5037600580dc8067002c019482180163f7a3d9d2d9061d1e3e03691288f130af48514757886616e236ad19516ad165e36693d28b1f17142e18a8681ef2d745a780f716a5134e2e285bd1519122e17c934e88f3209c5994469904e2d52213c6db20cd0bae2e1839d0f3e1c34387899b05d5108635b917e84ab159412a888c871b0d0c96e424783ba2022053c00b26aa05a48ce843f0da20cd423f86bd1d9e134c0538478845b08c4882803c81ab02dc028805308f9034e253918c81a301b439240c38b9648cc1c6806d80162082033c24700cd01ae4bf897880d31b548334067801634bc8cd822d122d009636d90068047002c09392a88043042c09f4017a55e04fa008c4271985002e005802100220c7417184a50b261d5a008c00b0b1e177400884210042005c17184a505b640842ca87231e423b840c485b280230044005831d00420b6c2c785dd01a62864497402180160c740058021004600942c6930e804b0044005858f0bba008c010806d00d226dc3a293d08047002c77c80210016008c23485970016242406a80d10be6002c484897b0d16281406a80d1018601ac033802512563b343c48d1b037a051c2e78e1302fa1ecc2da446980162424345806b1d9a3cba010c00b0d26002c01080c301a201a40338469041204a40de85d10eda1d7c38d8f9f08a911a6010851b0016164c2ca84688043122c010892f0016177c2c7478980d601a47b340218016008400b85970ebe1c740dc8f148917008c24580111366137c3c489b30042005c0dc8611025a23fc3b68f850d86264c1a282448f1301a40338021002e37f4104448b8a36122a302c3ff1e75122e00584698b1e288c497402380461574005858f0bba46f4210875f0e3a0b7449780d1018615d42b481bd02522792210c31d0015008e005831d0aba002c01080170ebe1c6c38e81b905ba04b42e884550ca2008a1d7c37307410c562b7878e854b137c35f400b8016248c1d7800b127a0a94255842b0842122c18a892f01a2030c2c08753037a231c6c8887d08d1122e8fb831709161d54463887d125e1604234d2e5124d0ebe00582a509aa248a152c60500163664302895b054a1a241d743cf8bba11a21d7c00b126e0bec4928ed500da019c1c8839d0862164449343158e5a289c24542a5925e002c302895b079e01b40338431075e) (ReplayFast.packedGroup 6 0x17616284d300ba24ca6e8c34d0df914be09b852f20b12ade8be8ab70b8e315a6e7c3b5074e134c41093c49843292c1a38acc948b30845228347158d371e55983471705369e6d38a7f068e2d1a6d3c343068a29826cfcb71068e2a8a6cccf770e49125626f8495117d32162c08c84941b17645064d958b822af25dcc58b1771206e40d8b130b7e2c0a6c6d0871ac9309609487bf270e07c46124c698b2247dc72f84e3107e2d6c1d384428d53161c3544bb989d217a47df4b498b022ee2544cb49279e2a225d8cbb1154e170c54e4bb18b8a171c6234733949e171c58445b5975e171c53945198e661cd45e042358b0e46d20d5c3b500ae14620aec9f7222e057411a80dc814b07ac052827282cf059c5d885b50e4606aa5d8c1670b6d1c3e387920c944731a4511470f8e1e1cd439891f5176240945e64bc38e622f0a5dcc57b17712836094925c891b12345068c529b072aec1a38b8a9447288c5514b49a79e2a92540ca8114c60d145a44a81868e0d0c5404bc9979215cc5de4d7f806200bc00f81f31c75359e27483c90b6242146b2cebd0ab1356619981a902e60b726a5c1291b220b746a4c3b5074e24ca697cd2f175a170c5dc4d2f8b7e16f45d5415f82be13a47a6917899fb0e743eb4ccf8e464a12663c2db05c6049c4994cb7804624cc16e4a7194e217042e38bac98d732dc58385c1149131a62e285c3153130ee16d8c3b05b930f62bd8aa0986f035c11d8c3698770d049f849c7858a271a61bc35b222d29c653685bf14e12ade8be8ab697bf3a0c5b886c918f529be5ef8bab0b8e29ba5efc5c50b8629b25eecbdf0b8a2f7261aca510b8e2c2a5e1c7330e6a2f0a617c5e9001d30a68b58b5996b209b2613c0ef04dd30960f4882091ff0ef41d6803289cf176409492eb0c4a144c27388fe96b723cc89d4b4f984a2d3c3638b5a984b1b243678c1898470eb416284d281e703cc7ad4c21868a0d0c5204c1f905a27da005c51500162fc62e885a0973f192c5cf4be3a51604b25d0c4ed17412f86410851091bb16fc46e8850950f2a1c62a85c318e52f7e58185c714952f762e18a48967f1b8494a4807900e04945a84b1b8c562cfa1b1cb1b06c52f662258af4976f2fc42b38bf297431d3497e4b9f8a021c925accf5b04dd2d5609f810b26792d4647f862b09312cfe31684d2921b18ac4864a91a0a64a2a546c56f0af631a2545c57b0ade31aa544c5c315352a1e2de85bf188929de36586c518c129ae1a3817494b71b2c9884a358062007c0f94a238b8e310a50cc4e10ab5285e417849f11e528362e18c7093d3474c185415f89d2057a4d5cde326d220ba4c5c2c1062e4cdc9af830c92e70d7c48ac31703fd23ce27185cb1163225c08685b690934d7c422c2f90621209e94390852781206e2de85c3160d1fde27187248f8f132426b80dc86c72c442b38b1286c30d841b180dc8057007c01547b3a5b227da17cc2c105f2448409f44d38256134a3abc2c90f660cea36ac71f0cf2156a360d38d0a25163e0dd80dc8a4b0c5c9a344eb8bd22452269c1250065091626f8244891b16fc2de8c4288f309ec00443cb922e0f2a234c10b062110e63e3929087d70d7c06e427f94d6171c5ce424789d626aa0ecc10d0259055e1a4848c82370acc4b94003800630e45d48be30e52046c549834503b230d42e081570772334c5ae86cd1171055e0018c3917522f8c08d8a9303b230d4612834d0b820d14394873b048e2d7421c894f0efa22e48708c3d185a20542ee806909d243cc93a8c1b02aa1d5c0ab4247868a1ca4413927518361b2c45c881527160874123901c83b330e45f181d915260ee45ae86cd09c617441a2876d12724dc461e821f2716206c3f6889f199e095a0ecca93184a17241a282fb232a24e460d8b5d187a087c30e938b1032221c14d411b800630e45d48be3037230d415e8729069a046c61285d9127230f41dc915303b22d7208dc5cf1272465461e894f16b903de0d190910379000e07b87270236000c1f5827f08d211e41a28a190772334c21c8a0d117111e62c08bdc88d303dc08d800307d615742e884e32276049417d90ed112d10e636190670b2d09fe07b811b00060fac53b8a23069a48f413f43eb8eb222f41f58439068a334a007c4e10ba2003a21cc3eb0eb222fc5ef8439142e154c1dc8b3e88731d6445f83b9167e154c17d85c717ad103e2c288f287d71d6445e8a770772360c669427f8ba204d454584e1001f262c2c2840e8007046c07b8003198e2edc1f58e2504fe1c9c00787270ae6212469a933b08d21b2c60a43eb998e2edc2ae83eb16b2171460888b10af1003e4248345102e4cec879938b0d961b140aa821d1822003c61143eb8e4e21242bb933a8007046c39a80f70eb222fc45e88171fca202c1f58479069a0af44b083452112488417685dd21e64e2c09781550b1e1b04001827f89a6170460f4003838a08740fa812f0926177439a872705fe34d436586c504fe0a0c3fb86570c36211424a843909ba149400185b30ff2173495d8c128d83205c1a2938b043a43cc0aa86e5184230bc9bf88930d3230a461b84e925d228d4360855a8b1f1d6445f8817068a4e2c10e90f302aa0af445e880b0e6a0d3417681f512c217747f287270b1e17241e485b50b661e4426e871b0e3e12547f5861b0c3a30ec368848c8b1f)) (q (ReplayFast.packedGroup 6 0xa563c0eb0b3e166c18e8611036a182c77c82da94830ac41b3823b06711bd637a8ef11a2a085478046f59e463624777466b80b22f8a24ac49515ae188456a44bf9a2a3c4c2018f10892b2b645678ac7158a2b343938bc3092a1d4a258c05907890e6e5698ad714820e6c566446f9d160fba192c0eb138e202436e880301de0c141b49195064a390c9c084b113ed0c961c18fff1dd90c1640481ff06620b6a075c305064a3bf4237866b0af2304418b82d905a60da46ba86f50ed61b6436d86f9068235fc05a83bf0282386c0ea938f0006398c4da81cb047621b46b582751a2617d457b8dd71ae200446b98d3f19f2355c0488d2901d612fa57bcafd1602291c57f8af715ea18747044e1b87de3acc81746f59aea0c9437a87070eda17248178d130ded375e70d82151bad386e70d81471cf51bd66ba83250e0e304416983171dfa11bc33586830cda1bd488789b520ce000c6fac3bf03a935d638089ef1ffe419c91b4c119dfa11bc6878c110db230ec16b820898233bf4237866b064a0dbc0d189ef0eda1c1c2dd829d18224cf4609cf8506c930462bc811f00ae0f9c0968ecf03e619ec0ea868321163db457c49ef8e020e0a335c31d1de911be77e8325133207b40f381eb0dba27bc34a876d1822390c33586651d3a2f8c23782d3136511be1b78f8508dd30467ff8d7501fa0e0c8178d1311fa136c0cf82411f0222ba4f7c6dd03d607b477e8325063a1a1c18d875f06de422c38e834903461db416e811f025a00bc08683f3078a0e0c72181d5053a4b1c4e686fb094222bc4f7880f089630442b18c1293df3db44f78df487073ffc1c14efd8b3e166c18e868d0c2206d4305919518763be6391906d0b650c9615a836d06d61c0c1928d0f06163bcc77a820900ae0f9c0f986830c921d3c5f14ef58d1a1d7c38e8c3a9de7461c2cd4eed88da48da774d2ad1f0511be36e8003259611bc1378ee903aa19b47214ee989f63bf222ec45d23dd3b7676e8d269dbf015c80c8725080a18ac0f94af995f22bdc90a8b009dbb3cf42048f449d9f19447674d799d160fd2695cd79042a34aa6bccf4b1af23dba76ccf6d1be93b566938f4108063d12664c6dd13320ad4490800704de2d6427d8e428c0b18146644e9d862e3a72767d0f907893b36846908f06dd3ab6017801f02593666161847d22c601640ec4d17823e0b546cc44158ce21052689c0c701ae06f2687ce1905823a1a12dc25b234134361f781d4908b0b043a5830d06be0b043a588449a0719c41c3901f082932ee6878d171976340c6898d0d0cb6056a690cd0f1a260fec6864cc99a4a347c1fd8d2088df0efc801846f11f91816302840908063ce2302c6051e7d331601c80370001330e6618cc907f633126fad2b715f135de20483ff1d5935be02c805b05c534ce07b836e8d4335dc6b786a11a6535ee6b98d3f1bea35ea763c56d17013ae62b68b1e91ef0c5c68288f692a7254c18292db12ed3ace25186169d1f2c3c5b5807919791e8e2e8916c87531e8c7478f031a8d017628683a900b93abe2bf856d191124ae18b892b08fa23da755c953060a0b8a752c953060a4b6c17087230a29212699b82c106be2122750c7210c6218cc74fc4d305b93a7699e8a010e964a2a74dc137163d252609b8bce87371714090839b1dba252274ac13717953a4e10f8b769d1f3c7c1fd8d409d17036c8714e8785b60b7402b90088cf319e418846bf89be239c35f4c1988963062742c1371ce529ee53d82e29b67186c4be4a5f94be171c5af4c4797d2171c53f497b89c639d41bf85b68dc741d43dc897a80ef44ec03b8de287570bec7c442a9988e170c2de8c5684e3025c049827083df07b437182e103de1c841d541ef83da36cc17082a90e4207ba6b3c9310d324e2a6a6c5c90bd2359c9768f630bd205a475e91250ab135169768f630bd23632695cd451a9a1a846954e838b862d8a5f2c5bf17c939fe9b084309cfb079c154463f8c3a18fa02ec05d05b939d627192b9105d39ae10e938a9ccf168c7b949379b22269c1d689369ccb1b6434845f183f217c2731d08f26c6445a6c2d299025236146c84e5783c22d026aec5c121a9311e62385bf18e92a46548812c9a9711f445582e087c71c7466783e31265033e06d80ce80bb1c8c02e490d8c4e243236ac7190da9019e72b806685d715cc1754cff81d633fa192c2b5064924be4978c25934e3092273c9a71a9513464d384e6804b134401246258bb21892598c7271ab90cc61988b308baf13942eb43d38e7e0f4a1efc06507bd0f7636583dc83a3038c0e842038dce080a72ec29d27ad280616093f292b709f450040cf819e256a3eec0290fb90e66072839887c3100c1f044618e521182002c1970009394e36b93ba9c972a2c9c1435583320d52722d1c5266138ee2e1847692ff47144bf4937926e331a712c34716e929ee02c8f20942329ec1a28a1094f729ec1a18a5e9c334d4c9808140950738641a383431505295e1a28a569c332d2c1a28a64925f269c49749458e36251270ac6dd0d21376e39182d51bb5285e479844301b205cc50b4e118702382e02c83c6801b00347c84dfd8e920fa427085871ee5373e8ac8ebd1ec534666e78d189bf7269c6f0c7bf1a9244f26efcd0505863e140928a269bbb077416c925e924b34144924ddb8bae01726cacd95192d) (q (ReplayFast.packedGroup 6 0x9d414a82ad19d60d547ba415b8b9602ba020c025063a02bc0ad8031079a1a5431980410aba01ac2e884550e361a44713827f0cea0752020c0af0772056c01880af004a007449582130a160c742d082fb1272389c16283cd0d2a140c3198657062e24440a083ff261232d4381872d0ce619c40ed86050bfe010410881fd9d362ba2020c6051f12007405b8753117e22140208753117a21a440588bf1136221410e85ff0c0a17d40df8031142e0c7c1aa8e49211217740cd8493050e07f40dd81b50fc61f9c3ee8871105212a437684330bce26f474885290a5d0f3636c862d0ca9084e8fb80ae82b7009447b831d015e21240ad855d08aa01aa0adc025063a02bc47b862b0d2a2124488815b1006084c70a85a084271454288812b05aa063468181d482b7009418e80af0eb6009418e80af11ee18ac34a884912220c5c2e8893912ee04ac16a84d30f720bec0ad86910d2a050438187011a061c941c785ff0ce610cc3028213042308441e6821508063df2109ce9b1485056e2e889391f4e02dc7c486950e5e1d4c45f88850f72195c38186f90e02340c392838f0ce6181434e804182b6084402082130c8d084669082110b5d1a763028433028217fc52182e91c9217741b487ef00821a72315c6d90caa1c8431587f2948f2bd45648b01148e171c53dc3470d4909e64f381fd04f23e1a0adc60502b60f34020821508063de20adc605198632ec1088f7d1a6e056c69c4a6b9f1e02ba4decae525022b7a424c72309ca1fce26982e08a5f14bc58e43ff815e142c3b640418c0a0ffc2048df3079a3df47878fd90082279a3f7c369028217fc4178ee1063e1fbc6a78d610ede358a3f7c7ef00f20d523f7cfab1f623dc49fe8fac8d3b35441fd8d548017208400540259d560092335cf9706ae167e96c830a89f745bc3f94025815e0094182c6d11f4d0096012933705c602bc182832d05b61a74611850d094a13ec2e8876d02560b14335837d0e421c74391859f0e271be49f3469d815e13ec01282db0e46115417190211dc2182c417459f8fde26f41b74495892a346a012c30510920cb4057802500b61a742c9d15324c5009627d88491d9a02bc2e8802508aa1c6c38f84e50ebe1a4413fd1410df21a547138e1b0d01009627d8305015e17442cf90f1004a0b5c092812b023e21241968e1903ba15742c9850314f639940f9886d000640f43b683391dbe05541a4860b0e5a2004219824b169e09fc3a988bf117a22143e6880b0cee19042b2871320b230aa33bca8f16ae2a5c535427f952630b49b88676849709fc5d48b33174e092c5d24a7b8c2a140c2c985d122823b7c34a8671075117fe6788d770bfd290e5728a43158a2b9c5748adf0b8e092a424c0af060a21248a9865124c5212605784fb0ba2450427d8305015e29ec22a871b109209aa53dc0af09f6164c1828845a6be1fce4228694865b341419647b7a116481c1b744fb815e13ec99b902105c61fcc28787b68fe713ec810933705b61fcc25287210e4602bc288876b0caa000c8a986f300d6396a3f9c0af05c64cdc810850b0f6f1db43818d328bff17fc67944fb815e13ec36c8fa689f702bc8a98305146a13ec3d9c05b078513ee27d80af0eb716848fb46f38e0248dc1c144fb860a02bc27d875f0d1a1c7451a915305ba04ac1e191f689f70c1434680af0eb619ba035c4fb00d51a760f483ad0cd516be69c8f7d07f634da182c305015e38542d746838b063ae22d7c5af0cf70ad436e81ff034606f407e92cc8cd724cc74f45af83d6079c05782b513321b740ff88210d22068c36e8d13205e06f448f80fd04de1c1c1988cb48b3f342c28b44fba3663aba22ecd5f1996113c6b9414b9e5e052c739424d9cc239c41268d9c88b70efc72d41ef83de34942058f3a83df10342038d1e815f37fc057893909f64cdc4e385af0cf60c742cf857908ba1b9437986ef08b61a543a786f50c52020c33581ef08fa08e43db91c91b86172456c8ad123262b3a33dd3370da20b6c810836f0e421a722d7c4fb138e02bc36882b506da1bfc7799021094a4b7c34144fb815e16bc18b831d11ee0b4c1b6845d0dde1a543a781e903e219244d9445d92721b4438380fd1ffe13ec22e8d6d0d2916be05786d10b5e4cf47c282dd0e4219ec1b7869d83460e0c2ea83648cf716bc7c280af0da20ad437f91d71de63bd434145af815e1b4408f83e700ae04b4013802f0b5e0dbc1a481a307061c1c37792a10cf60aac0dd859b064a34c40ea45af856a16ba341d2e9263a1a522d7c3e700ae07cc096868d0d0619247a3810d2516475c7cb874e89f71b4437787f308ba1c1a0f7c1ef0f562cfa24acf2908063cb2245cd5f1ae635a40ad8cca8737122c3d943258b5e3b62075c6bb0d7a026403640af9bfe03ac4e38325015e0b0c810847d1b32458c61b89b514820c7408f810d13de08ec307859f0af204b406d8d130dea007c17d83ef17ba075457c40af864a03ac4e39337047e2b1c25285790d3a0db453d86f5015e1b643419141092a370c87880ef05c2335c8e340af8af2000c1cd8dc301de02d405782fb09f6007c02a902f1a1929ee10582070cea1a0c06b8d13000627bc17d8df48d3b03ac56384a50af20c944e3823f266e343c17190f114f6370c1b7910b1eda2b64562869d159d29ee53d84a5266e1c0c3828cfb1cb6) (ReplayFast.packedGroup 6 0x1bc327919e83830acc9654083838a0a0a037c08300d60b4c47b831d0016344c8178d230382168c411806f03e207a4324864f048e0842037c06b03820b6416988f7063a0c5c005869500de056e0f381eb1c861994123406f877e338c1b48341146a02d488791250886056c4da80031dba01bc10a8ee883830b4c00581c10c92193c9e582118dee1c1a0e0c00b09c20b64169831d0d2a1d240e09265001a145a0e0c76b196a1c1a041c06b062e344c671902f1a460da4041831d1046168c34b82d905a623dc005824b0c7607c40f481ed0c521b4c32880b70eda13a44d98275038209e4108854f1bae056e0ad8d268423344c671902f1a46146c2ac9087201e4c4c06f91d504fe0a1410a8ec51e823cdc7a282111e350a167c18f751efe3b441088f4e84ff11742458b9d17ae232460d42798b4e16947c092c284eb075476e854f11ae01bc03c815b88ba338471a8a6d02422eaa037c15b1dba09d4037814703b62b7a13ac45d1c6a2b7a123ce6d048e00ca125c6950e9218bc304408380d6020c16c86511bc5084e1098147000238a41248e22842736b474082491d11084624187c883b7393471f8e3c83832b2452386cf15e9020e035800b05a6020c18e8694810718bc9e5406b80d6020c8d7808300d607043089140810701ac17d8083138e01ac0e0821105c211f4391871d058e23dc18e831700161a541098369037606d4892861122b24654336867507da076a108c1c100d60c7400582110d29084e3688cdd03f508463a483171dc618540fd84e91b9d07ee36886ef0e0d07060358317001607043688d4483b708fc14f80dc8383467c035408380d60c5c617800a80d7109c18e808305c211f4163806b0b464cac6f18509127225ea035c08305c20b14163847d063a0c5c00581c110462a540ed8d13205e449403593450dea17740d2891f167e08e46e18ac515a22b2c56c8ac90e6a41220edc823077e01ac37a9125072e357c72081471d51070689d808391ee0c7400582d50106168c899812b038224440fd4083a05e348c3fa83171dc6344c1b4831d03b6208c4e3904300d61bd41088b3f010608ec6e18acd15a22b2c2b88ac884231bd41cb8d5f1bde41047e48faf1d523dec79e805f01160a140cc82e9266a2b7456f8ae315d211ec57241db91ee002c2708911025608444bc81db0a221dac32a42118256244400582d511ee0c740fdca270d2900962c1857f1649002e012800b036e02120adceb722ba33e202ec207077e24ec6fb81290c4a2d4c289402582b607ec34680250016056c0fd805d20c60efa02ec207063a269c94c805d232a498a103c5d90bb60efa0adc0250016081c9678211025218940ad85128423002c967802520c20efa103c025001617642ed92cf077d0096012800b03f60c746c881b90b3507ee00581b90b4100960128939001607ec3b691950e06494c1b78211040e1a1c18d8d78840f08440fd802500161db4381836f127246549299141040e092c83c8212849708440fd802500161db4381836f1272081c8ca92532282049c27d8213946a11ba108c1fb004a002c6c881b90eda1c0c1b783491c4e46548a0820712720754108868706361d7c50f871d21f60c92108c00b03aa494c422800283f7081c012893900160c5c18e82d9259e360434a85790eda465471387030df21b6c51a92530006075433a83ef1dba128c74581fb1dd208541cb8ef6840f009449c800b0f7e4cdc2528579259e1db48ca8e270e061be436d9253000602be0ea86950cae19d437a8edd072e3c346af8fcf1ef6279c14380e7206100962e7800b815e009418e800b1d4a2fc44a9406b9a26081a020ca450d49002e01288f7063a02bc02082d9001601aa0adc4e500b6454c1e1400b83d219440f8800a80d702bc1dc80af0082164c057802500820b646f14041804a0c7405780410426056c03585d1228202bc2ae8025063a01ac4d2850705aa04ac2e883171222050447b869513f21ee48a9876d232a165c3928905148e1cb41088275175108461c88a0523a224b20adc213015e244401288f702b60ef41d682110065056e1098041015e244401288f7063a0c5c34a800302b6454c161847d127246543b6812b0a0e14345a787030fb6291c33986f4842702bc109855d23ed084e012831d015e23dc0e086951222010418b800308fa04ac3dc811f0586454c0a0815b127246543b68b4f016e291c8c1850326121cb4338824b04261d4c5d48c3904eb2a4c6168b5d26e204dc0f08d9a842722fc46387cd11361eec109424b858626d2109c5a1043a09d473a81550c1619dc40084330426092a13ac00300620e3c8b1843302aa092c33b82139d22417461541c1879a18aa020c0af004a0c7402081c100d617448ca806b0ba21a0c8a09153120a160c76380790ada31445588c8d013a19fa0e0c041015e009418b891111ee0c740e085a10a1a142428087a305c211f438e8721058a376c53582130f22225a109c6f90d2a168481380d70c1626aa0e0c041004a02bc8a9821103821eac4014211a2a600740188df71256076e2879140838301040578911004a23dc47f80af004a23dc42491530082241418b891102820c7434a865702b624e4360876d1c4e144c01987030df20b541be8381097e19cc37a8ed5038209e43ef90e70fb220146bd8dd91bce370c11f823b063e)))) (q (q (ReplayFast.packedGroup 6 0x1c742158419199d000e6ff800d259e0034001933d00ba4cdc1498047001501760c4919480170034001933d0246002c3a682c105264cdc02e806b242645bc76f8535062101ae00580030e9a003499e812305820a4c99b805d03e645bc76f81cf0622151c38989a2808f00a40f94003801a06e4006805d0006465415a81ff0312062c47e81b3052a304a022ccc703ce07ac65b4003801a4b3c022805d06de002c196800d036602bc1b28299036e3a2c003892100061f848318687077e136c38386d1008e0b8c75a8a3500a601aa023c05d06de0cb400681b7001602bc745800709b61c1c368876b0d861f841df8687242606cc1b282991242011c1a4812702fa061c06e82db146a01ae1f883a900d503762ae87230e420b5c49980dd0a6e0f2206ec3bf0e8a0ea42ad92f7093619648fc85dd0866037492589290e760d0c5cb40dd83522e8c6188afb0e7607e410140af9f0a494c0c4893880070174006800b065a000c05782dd0e461c741638d851046168c733815d0b9e389c72d40af80ba003409481891046168c8308e2708b501ae2218bd901ba3062022c00d0e063732012c3431c2e4af2007cb9116ea36cc5b4400d804a0174005800f266e4cf414980450e9a0b047f781ed001a280474384ed22b202bc24e400d801a103a022c02500ba01141b7800b001e1d341608293267a4cdc0358311039206c4964862727962f8a0d8c00f266e002c3a6805d05820094035935f062101ae00593370e9a0b041498e8709c2103c4ac90190c9607ca022c00b001e1d341609337004a01741b581b5008a09ac2078fef03da0032022c74d05820a4c99e933714022f8c74380270622481c31386d5030a17b415b400f804a0174005858d001e0dbc0dd81b5008e06c402286dd19923ffc0358e8a8363450436c86130c22181c38389970ab10116012805d001e06ec17d81b11eb60dbc0da804700161634931840f18760b0c16b8333000627bc02282088363009402e800f06de06c40054045a2320112007c02500ba002c15a832d036a24242f6800f2346011c2c68c3b0e461c748ac83ed0d2906c68108d5925d906a61d48c32830b0b0461d41599b0e10ec54240dd9a561d0a012c4270049030e16b8386815f0b045f18e870cf1009602e800b004a1d143e08687015e0b045008e8709da1272057c02500ba002c3a2868d0d0e1f0405782b518760cb439182c7205e030c00f8a351959030e158890907e2030a057c05d06de344c0d18c1300ba0094343800b0e8a344c1b781a3205e247c34686f30f8202bc1b782db1876015c33d86dd1c8609bc5f190e91cb902be02e836f034644d2012c05d0016009415a80af266e4cf414982c10e9a03742d18e87187624345f140dd8e9a0b04270895920323702057c025057240b40578025056a0cb415c82b100ba002c06e81a102b20b742d1892326890566012805d056a0ac415c832d01ba0684057800b030a06a42d183e7033e248c9a289f718764b7c47a81590b7106a60c2802505620ae415a832d01ba002c15981b103524f04274838502b240ac9ba4185804a0ad419680af00160ac415c80dd0342168c4918558815f40bc057415d9ade10da0accebd25d21fe2061c1a11246156a057c025056a0ac415c832d01ba067c491882e804b01741b781a3001606f406080250b4613840579337267a0a4c160874d12b24064092850b1d4225e40368639232a28d2022c045041e27c48ed4045808a083a057c05d06de03dc02e800b004a168c7c2902100ae142c6ef91410d29009602e836f034606f40608d130016009499b933d05260b043a683571dc202bc804813b0606030c9cb40af8e9a0c440e489cf137d009602e836f0346344c0128364808f3b8c023402580ba0dbc0d181bd018240bc6918d13123e002c1618f8520421fec05788f50db22cfc9ce86510e0e07540c2802502ba05640f782151a8e101c6a04025804a2f620c2cf6d030907560d188d7080250ec2ac41859cb62f62057c05d205e348c057415d8896306c2c08c1482b305640ae840b081a3de20aecd3d080e34da0accee91a7d02be81082c300d61b7461d926323ed01ae8108f8500ae002c38386950cca1d246ef8be280bb01ac831836d00b901e6929833b030a24e202ec06b259e01ac0578207077e002c02e858502ba04a42ae831d062e1e4c8ca89390eda498c91182e1210e1c740db920502b2498c0018df7077e1a5437c807882b314dc75e880080f3195c11f851b143217749ac81d502b23a3c03c8cbd17122e5425986a082b301e465e8159168e258459c415982b22e1c23d8b6883ab07a40ea8ad883d332f420b8213198a37b40a389ff1c3d075656b815915a505760058939233217bc69140af80d602bc18e800b02ba06e42d1415d89c24402057c00b00d641bc18e81e90372208c47b83170d2a1d240fd8369036e06cc0ea867507da19b406e815d1c860a7c00192d7015d07560ea8ccf00060cec9298181232907a603585cf1c4d01ae1b6806a838b0d1c04e825882b72a6454e8a5d153e49a4536406f8cce49aa035c42700d6071418e869500d601bc0f482d311ee002c0ad800b00d60b4c03781e9063a1a540f88749062e0d0489284e922b107c63a4866d0cce1c1c93587250ed6150c30b41e985a6184c0f4864f0ed907a630a831d062e002c1258d4c838b) (ReplayFast.packedGroup 6 0x22e4468887d054a334c11f8bc505322f2a152ca8517fa300c14cc569230102de56986cf161101d6020852700ea011c15d80b705320a945448bdd14de3f6c46481e1072d0a963978c1d14220d2c23642999b4e288c54690d4816f1cbc3b28763041e15dc1108753117e02dc36586cd064a142c5b3825591922cd205bc753118e21f405b8941178246045e340b78ea622f44058fe50ec602dc25281210a1102de5788b1d11262c8203ac0470082149c0018723058a34646a482c70282082c6f182d500ea02dc2368da7148a2a047ed81f903c239cc09b88c9168902de3978c1d14e2056c669921c80eb1b0c7d3404180820a9414c801b05c2042c00185270d1202dc03a874f152225c408f8a1b02b237c411082548533000c34482a5008200bc17081110a4e047c17485bb152a24e414c42e98e9e1cbc392861905d21a94508846d1b4e0d2e5228a8105ce3f6c464839d1cad0ba61078755242a22fc251888516f60a6c5b042a59222010212acb310ed209543c5824c84ab0a9421a847f191909366378dd1177d08fe1748a7482b729f446f407597362a146048bfd169a2fbc579813703c202746cd40418082011e344800280831d3c170811f2726103c2938255138e0504756820b047e18e439284dd0082286c03a849b008e126c27a8f891662392c5b68a090c3609343c48406808f3e24254804708ed01d658f8b1915e6158c03a40418082056c5448a6f1762288c93488c9072d056e7c486a51422369c54183dd02b501067c48bdd00810956170874f081e149c708811f0006271c0968ead0416012c12a86d11be21674110834b097d09564e3820b00061cbc3688df10b3a088412a834b8dea4b7c382834b086109561108753117e217c54a8a4508f6095428782eb1aba0c54251440f82561fdc036840e89b724e428280d089a344f4268866e89170e040e3445b8aba36c2049c0930f69100e24591ce87ff0e042b842fd85fa11f21a5d36106950f7e51b85648697503435e4255959e4f2456641c7a03220920b0c26d26c61552084c18f241d01ce2e7816100e501d65748b0f16562c7c58c8b2f057a0e7422d4071934e04a450383b5074e39f4019404780e22ed45df8bcf17aa011c5e24071966213d415e8071194a32849f28c9109b63202038c2bd166213d40fc84030c420ffc272862103f20af4598821f080e1fa40f08583110601d40388255038e202c44c878105461e0c1788e9102120d2c1ef43ff966231f464683ff09be3a62201cc651946324c2018c828b4b16fc2de8b5e8b472e2c1a18c048b3f32a4751459b962615ec23d450f8a1e2b922cbc3411221164e56d8af10e6a164a268c92f126e134461282d3173d164e5768aef0f3e2baa1aac35521a9163677f932e8b071cfc0fc89bb195115fe40e8ca886ab0d5460e45719c164f8c170456d8b0230f22b0c735057a489a175ca4f149a292c1758a4888db29a41a18a56852b1b7406382af052a2d64137846d0e0d11fe23f8c6e88ef2fe45f784771811056e0ad8347068a2d022aacf6d05a61bd22a7c1e103e1152656b8b23276a294a2a1cbc511f629d2297c8fb1915149e34780028a2b082c50f93908a071604281450f95c22b8c1758ade8a171c9c2108753160a2c2c45f84df2491130e26184748a132aec2a48aac8a0715bc55544fb8f8e390a27ac4f5178a1cf45e944f58e7e1d0464844e596ee2dac59e8b9317022e541ce873f09b7137c31f44bf961e2b6458f8b1914aa19f459544b39702027462844a9990632946d98c64894b1d4c45f885f2792128c5bd86b716c1128e36686cf189912760a787bb102109366068b9b049a2ff224dcca1191a2f3c13c81f9026e39c2245c5810ade2de223fc39d18a1101e0f0840719524f92126c13703f209321b1c363164a2c7c2af8b1888f72c845838421162511be2b78c8688c324446fe445d9586170464f445b8e82137c30e87d688ab320c2e28ac28897299c2e08b8888831e2c23042f7957e170464c416582ca0bda21bcac10b8e318a20bc7291aa509e613c8ca2881f285c4d088f288172ddc624809d1551101e3228db70c363292201c61b09be33f21ffc94919190fb663e857519310f5e6f1913b084a1682156c91102560ab2190c03307ae042c2aa42fd9ca6014417e403b80760c821e6c753117e217c44289751142323c630807d18fd0a6608885c905310cee2cf833a877b00cc220847e84ff04940958033070209fa156d23305590eb638681f08753186c330439794b217145a1438f9cfe11ca1c3cbb70ac215cc5fd43558e621cd45e443258e1e41143658b40863f170c5f942e999aa2ac215cc5f90bc6149a15bc6cb0d9a2d8a158c12115310ab603687f6853f30245e786fd1919076e38e83e9199d00460ed8011028e0f9214cd389243e22c2142c12b040509fe0958be084f3302410f8b8e84eb058c2e784ef088216da135c61b0cbe2074320425999063a4c5fc424b916e10d47e8888909e9084e39d87730eee238a107c20f0d961b345af4211a77209b2107cb710d9e310a103cbfd25e62e02101c8211a3107ee64e85df192107c63948eba83df421c710833a83d31c840d8893283ab2e541a38ac2836310f47b441a9980e0d0c5c6415da3da16ca06ecc810aea3272057caa5068e2dca035c35b13ed011e26f8e3a801b1c7439190fe8017)) (q (ReplayFast.packedGroup 6 0x23249c586e518b6087434c93a118b9077e0ef83b9001d077e03e800f03be003c103c6dd1b9907de40186dd251d077e00185271012200c10e809b009207dc02882070a4e1d9436381df157901464cc8803056a1b74001852708fa3ab402893ef08ee25fa0fbc8030092026c404821d0006149c17e81f7040f081c5278a7314fe2324105c6891575081e4049363056a149c246800321fa231444a88bf10be4ce45cc8bff15e22fd42b986890dea301421581211c8613e43728711099d07de293876503be293c53981f714fd077e293848d21fa22fc40b87cd040e4e2c0ef8bba840f149c24687cd17ea077e090817a80cf0b0c03383cf24d901f66f4800e80eb0eb460e400fa66e003a020ca9905323132007c0030d12003c293807503be000c1968de10ea201041618c6b016e1c9c87e807d117e22f444d8fe5040e0d1c52889f3060a1522103d0fd118e21f445e8fe5117e226c5698ad50b96081a0efc075001e1cbc293875121fa22fc4428003065a378402082c30b9601e40ef820b125a07841c88ff319b218643a787f6841711f416181ef00060cb46f090fd118e21f445e8fe5117e226c1038b8514c615f414c85dd16fa33642c384130ab1081e23e82c30ea20b9c4f9839119b21d3c1568b8714ca0a645bf41df80f243f4462889521361a940ef8347157629cc2f889391579077e59c8b8b0be224e45c6407992723e2203ac00f0ea2000c0dc832d0b2226941428041058a40842e884d519da26d411984e3107e163a007c00f0e5e149c03a859b0b02149c2cd81df016e206c87e88bf065a1c9c10393b51a6a01e417542079596108456641df8a4e206c03e80b721fa22fc196872727de2b4c9da8343149e01e603c859280eb43f445f8885001e149c3a8807527de167c11340758e5e0cb4007807521fa22fc0ef820700f222141058b7317ee2a1c69a420b99522cdc4648b42840f0cb403a90fd117e1adc03c8885040e2a1c5b38d3517d5081e6548255168101e6810807908f9077e293800f091a1cbc196807521fa231444a813106aa081c0ef832d204201e692982c300061b4403c836708ed081e0078527091a1cbc196807502620d5487e88c5112a11f40efc5a303be0d0c5cc85f10352078e3688dcc83bf2ce44648b4682631b0c6e64075a1fa22fc293875100822a544e382c308fa082c0f7811f272601d42b693ef0aa63a8a03aca9521fa231c43e88c5112a22fc442852700ea081c107835508da02bc30d905519523f6c15c8b3716be25440f181df099e0e4c30082810dd612d40984207952a43f4463887d117a202c4628895117e217c29384f90d6e13fc3888715062a3fcc0f08b6312022cd41038b66862b2a5415b86cd03ea18f45b384cf03f236e473086eb0cc60e64300407580ea31c41078aa31b3e357203aca9521fa22fc42f84f909fe1c4438a807506aa371c6c190fd117a202c4628895117e1c9c18a93b514e6133c0fc82ed0ede3ac218ad0fd117a202c462889514c2081c59c4075a1fa231c43e88bd1016231444a80751532316c5d78c53040f07e426789650af901d6367844d0c022e0a007c72f001e06e487e88bf0a4e02dc196875100822f7423e86a518422f7408f9215000615ec5ee885f09f21c5403a840f0a1501d62078b1c801f43f44628895001e000c6f8840f00e9003e0dc8577065a149c3a88041138e408423e811f21fa22f47f288bf1136000c1038df105861cbc20783cd03c2003c4f98b3b062a2df2103cead144643546cf8df1081e18e4103447786920d6c1ac90890f8e486205bc15b016d11b623682e7150d11b644291b12422191c58b81e116e5103e26a84078b924ec21eec4d50b9249e21cbc0e51ab50d2e55b8a9d26762fb219dc71f11990c963a6833a86172d6c89d91f706fe285a174c2c906ae2624307833a853f068418541a7834e4e92141c357259509362e38458847f08cc08d4207a1fa231444a88bf10be1d443a78d1700eb1d445048c6d0be22a2a020c0410a4e01d20fac6cb0d9a2cd20adc6cb0d9a2b2a03ac72f0506000c87e88bd1016081c0ad846d047e01d41a68931057a1d241f48e550ac20bb437285dd025e07d42ad871f0d0108fe87e88bf110a08fc508824d168215ec35b424d868e24b41ce8a78847f1d9487e88bf110a000c2c384611502365c908415b840e43f445f8817110a1cbc11f8c1d02b609345378c2f14e109363978c1d0b7643f445f8817069a43cc4568e5482b7056c12684e90bd2162c6178ca91f7e2a2211fcf890d961b345a08b352716232410e92e916cd081e87e88bd0e5e369c11f8c1d1f12081c0fb8b390d9e2eba0fbc34d03ed0a0e522807d00061d8c2dd8bdd0e6633641c8846105ce30d2126cb410b8e296211fcc471446334c2da41f7a1fa22f440588bf102e453c72a84930e5e1a5c46482bd27160bb410e81f725d20a0c3678c5a840f2fa43678b4680fb1cbc87e8c1d117e02dc82286cb159501d623688c91501010603a8527047e01040ac8b3112e2286c468886505d21c8415d872302b22cc44b88a1b11a221943b4881f0f1649dc1268543069a4e2c87990e1244a0bbc14f821d02aa1774372936b054a16cc110876b00fa1aec10342e9950a2fe447d8bfc854b17242d9423f8a4e01d402082c50e46000c68c897102b208fc3948bcf191a3354604423fa152) (q (ReplayFast.packedGroup 6 0x220a16fc2c108420f3c16f83412522422c8ff830f01ae04fa210c2c1200241e4093812322de4a421e7c3e704030804964846925210806187830d0402008214fc29f06290eee10e83ba87271b9c3b283ad13b20f7a174cfcb0e9a0ba21a7c2cd25f50a0e137827303960a0a1a5d27d0ee90c5694691dc82bb4b640ae42b9993a16fc63142ad8e3e1c8c21c428d93c60d52140c5a51d062dba12ac5cb04a908460eb821084ab138c0ae42459fae042c948422d874a063421e825f0456130a113c6d70716429a0fac74d05820b6c0f390791d5a3a1c146908b062106ae15584fa82b74b2c707830c82a70d5c66f40d382a61c7c069413180a206e402881310aba4d0c0988003084e002c0ee88c30d963f6c34482268263000c028815b09ce37ec3978753117e221409885d909c637720adc05103c60144213800b03ba000c10390fd117e22143978975055218ec7c4925311421a94344815a82cf1074340415b98160d0c5c84157904203420a9c43f24fd034e2ed843f069e350c0b1816701a504e62c0857b17e5029e366854e807b10fc01e822d0e3e029a041c08305d901462138050815f138c03cc34f233a1b9494b405182a6002c0ee81390eca3f6c3b3863b00f207ac0f380af00a21ca439790fd1fe622fc46386190c3a0d2c43e89df18ae31841618247189e177c2b385fa82a701e400581dd02721d947ed87670c76000c05787290e5e43f47f988bf117a3f940ab868904a904e631d800b03ba014409c80750b7624e40ad413980f2090c31d800b03ba02bc02887630d8a04e4586872f13ba276c62b8bb3008e1d5453b88c5118e07e430d87eb112a21f4330821904361b9437486eb01ce390c85f84ab0bca17f209cc0030d1204e41dc80788273054c0fa863b21fa1b0c0018079048602bc02881ab02720a0462288c304890a0687e88c710fa22fc42f87cd0ec60fe412185730572048427f817b0c0203949ed8e4e848b231c43e88c5112a1d8c30d84cf0dca45547214139a1fa231c43e88bf10be1f343b18b491756048483f829902ea0a0427f85e502f6180408381390f5e393a0d5c2b51332000c00581eb0ada29b454d88c9035629e20a9c1f521fa231c43e87bb117e1f3444287630c76000c1fc800b00f2090c0ee80af14922c2c581861b0ae6190c1cf812102f6054c30080e5143a393a0fac6c30c76000c005807903d602bc02889d3160e2eb46208c55056a23245f3857b035711dc122415b801607747168ab680f318ec02380af00a206ac0ad8079001607743528fdb055901e62e580788357002c0ee87651fb606aa0adc051152a02bc0ad800b03ba43f435288c5118e1b3415b81f5041e1fac44a887d14ba252c4a68b670ae61a7c0fc82b90dd6444410d80e7217e179483f415b949231ac565815b14f5080e0ff86891332068c689902f0f8e1bdc72141578dae0b0c896823102ad02be02880af04061b7400586cb03ba1cbc87e8fdb020622fc30e88850c8e0e747d384610005080e49c85bb0d96002c0ee90fd0d4a3f6c45f88850c8e0e742e580030d120ad44cc86dd0006080c11382c308ee44b2057c0af0016000c36580510ea2077439790fd020622fc30c861d110a2adc32386a507220e7454184210586138c39285cb19b21a243a740af927216ec368800b03ba1b2c87e86a51fb622fc4428647073a3e9c0018689015d095654d933b17d506ae5b38347153501466f4800b146a0cb42bb800300a207746f8831500ea16ec12a8591269206ac0dd886d07250c5600581dd0e5e0c547f983470c3a2da212aca6f17622f74934825487270c2c2f5811a84072a941a28bf680a30e4c39a80030d96002c0ee8fdb02061d5430c861d117e22143238391073a01441e78075089a079c4cc81eb040611863448c7e889b000c66684219c4a2a9a1e7cccd176101467ed800309aa1b4449c86890baa1a442dd8aa500ea0d140578bf7056a014465543cd858640ea1d6c8a1119e220a1ccc9991c8607fc37881bb000d0e4e001800b0d12077439783930d96040c7ed861d17a10e4e39786d10d221b2c7ed8755177a22fc1ce93028713426c3524233859e08ca1b3c58723ed0d561ce84fc862b1cbc54e8a4924c2297212bc1e104ad0be62e8893885d7314c3678b8285cf21e46f542ad98aa170454d4285813a36ba12aca5f0b86171452e424583da363a119c637096d07de2e5897a83bf172c73a41b1805e2e82020c1ad0081063631a81b082c31c8c4db415f8bae284a03ec7390ef9019e2b1824480830be49a7400b80160102007c58108dd002e001800f0dba0ad4005807d0e0e1354033407d9006202414b87f51a95019e15a86dd0e0e07dc4018809071211f41708d131155002e00783b90006200c404822b00a20ad41ea89390dba43f445e8fe5266e1cbc293875100ce1c1c215818d085a1a2417082bb001608840b0847b0b26143c28588931621019e401880904561b9437886b51c8e177407787f5105a0b8439185b880a3135472186f1036a247a020d33721fa231c43e88c5112a003c293807d03be2c245d78c53000601446fd804108c2316c46485f117d20bf462e40518006149c6298baf161243f445e8fe5188615cc028806717d22324449896118b631342ee874907d2057a028c527091a2ebc58490fd117e205c3938a9900a22fa499d83451262) (ReplayFast.packedGroup 6 0x3f47968485063a215442082a901fa3cb413e8f330f4a034a18ec01f01fa3cb406f84bb0892371407892011e390c4603d82df81de3712140c01f01fa3cb406f84c080f703f47968f31090a007c06f80c9011601ec7398061033621fc3d6885310ea12ec2278f270bce146c28f8119a1963cba03dc0fd1e5a3cc4242801f01be032406380c101ea4c8c68d8f1d00be00dc0378f2b070a04642568ec1050244bc03d42819a3603046848113210e4b643a6853f0a8e3cbc202826f829a384a08cc01f01fa3cb406f8853097633fc2278f3301a70054793406f9a3600dc02f8f1d011603f47968485003e037c0638449072e12ec21182430492214c6848f17095a00248ea8ec1066a3c9200fc0fd1e5a007c797840d00fd007e13780fd0192007c33680f501a5007e13780c9003e0a047938fbb06fa432c475865700de19c429f85331ce603d408c82a981f63c7208ccf311e66031406380c10232371402a82d1124e0d940e8c76f1e49046607e8f2d1e6609f41508f310336018424380df0192022c4dc876f10e63c94376869706623c5c3a181d123e60464684428181fa3cb4204807f81ea346a00fc0fd1e5a09bc1fc80c919ee14dc79383ef0812007c03f8d1a84df0fe407e8f2d092a3ca41fd92db1e4d09b600a8f288403100478b40a381460284124816d23d63c5a069cd1b1e5a12542048fbb1e4d01ce14080730ea209bc2dd9141091a0c4445f88851272206c9cd82a880e701cc2138fcc80e7034c2dd828122820c74001868b150e1244136826f048601cc0d9813f10361d8424682010c3632a4697851511060af439f81f90f020b7c18f85c309be312a18fc2df1d0a319a16fc5bd0b7e3a1461f4281a0c609b2069c26d01a6418c2dd826d0eda09bc12181b30502126492981631b260b0c1ac831d0da64edc37d40d384de090c1368fcd01a60b7a141c28306dd0c4687e8fcc85bf2fe42de8c0281a7034c929428185020c7c5f342818b7a2f92137c5bb232a09b4831828084db148c54a41fb924e1dea06ec22904dd026e0fd86dd1b9a026c60681fb01ba27dc161912d056a067c1c1870707a240bc2539187096d03760fd809b181a149c3b68ca10586000c51d835906b60ad43e387070dca03740ee81eb03ce0b7c12f826d05720cfa16fc09b181a07ec47e8cab043a0f7c65242b982d20ef2136c1fb0136303406e825f056a28ec1ad800306b21f1c38389cd084e2d6206ec1fb056a149c51d809b181a0d6c00183590f8e1c1c3728349194203745e9873b07aa09b41dd8ca48137149c0fd809b0772320204dc1fb01361b5c8cf8c9d0b7a328439480dd17a601a46e68c6315821b2c1a293a311721b9440a8e6b08bd026e04d82df1902329465081fb0dba0c4440c88e305720d146e68ac0857303745e9834d0e764f349c5409b85be32046508ca50d8a07ec15a86dd0622212c44e8e910d460874372826f1c86026c34a84cd09aa318c4af82b908b10c460fd86dd110e419c9d98c6285bf0ee40fdc46907ba07ec5608311193a17045c983470d9e0274001868f19421ca416f876910f21f5414c817b1922047c2c3913a87bb0c4464e8c810e5607ec56085c117260d1c0908427099e318a1a5c8d1024238ca188c00303f61a3c1ee8ca083f706e464e8b9301ba2f4c00181e3194a494c606894f069a04cc640881f141a23a40fd834a80ef000c0948a0d00ed037618881b9086e320464e85bd01ba4cdc188933d02460c5c6688a3b0b9e1db436186bf19222d4423744378a4a0c462138c63266e10dc0f68ca10d961ca418b800309863034560834514761b740ff843d08c20d7c1ae815b0f8e390c1cc86e5193a0c4446e8c90886f4cf408f8317084e10dc63184c3181a2b041a28b932726027465784cf813a1b3c73c415b9c1e0b0499e8317266e072c0ad92cb0e9a27a2261c3571312130c3a6933d062e482c4f444c393120b241ab831724160c32234c42718c50f7656080031726109c6318469165a07843668347000602742618c810cfa0f7464844c38b8e111417c8ccd194a0e4430e864511161f4c0bb815503ed11a62c8858b190219f4648420186321d1c00184910d1611a410044918922000a25fc1b525a20dba25bc5c90c2d124e2498a38878b14041e24499a4a608de4c4823705924b5425b8339062e12649db432586ae0b241928152896f18bc3a593ad05924b541ab831713161c9447a8756893318a418b9337093219aa1d6c6e70d8a0eb225ac34d0f050c9e1a68326892f125c59e42eb827e24f409e41198e4a406408c8982842b3dd479b82151aad08f6929823c856f0adc175445f8dba0ad413788091c861af422f80f28953157c2ef85bd0f9e2142252c1e115d1128ea1c84a281c7038c4c344a38902111c469448f87f6123a084c2690211126e349800289271474290447f9c72246c0a6814919dd11ee062906c855b1c6c156447792ae144a237d337000611b621e805c86771c6419d44698b2a0c6a19cd20b25920ce2230c36b089b309c5ac434f8e9a0d3a21fc0531fed105e1c88416848b1d2c122443d8d121eda02ed33d0622017499b829303e628d40e7893c86230b043a683110276054c99e800305263a1c26d85871e320c2a21cca55068a2bca16fc72914b5080616082df20f208040f3900088432184834829884971ca412543cf9cd2))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c1d7882b07461cf4279851b0c3604b48e981e502fa39cc4488ec10326256c1d4409f9c26017c017810102160434739814b1d82064c4ad8f330d5a3ca41b9848307b60ebc41583a30e7a188c1d481e5112101fe08f814d028e3cbc739807f1e52107403d853f1b7a00bc08b902307e501fe0d0882b0a3641e40a1406f9b8a004c042842f083e3cbc1e08f28809f121c2428f3312aa3cc2010c0132015007e0098084802f022c11c80f904863ccc04f82892179004e00b80210e4603f47968013003e3b042d9876b0b9a03bc6e2816f1c2603d407d8f1d009e015c02c8d091dce09cc793824f089e2b2a027c0210026007c76080ef1b8a05bc7098017105e05b4390871d17c5007e010801302da11ea009c0fd1e5a005c79884850042007c06f80ef1b8a022c07a80fb1a363c7402f8037009e17dc0098f2f1e5201bc03d8e7301823d94760807f0146027c79284790f2d030601b805f01161f0c85b90e50f3a1ea407082a3013d028e07a8d1b00420ccc0be81471c2501ee08a853f1b7901be00b80131e523cc407e8f2d0bee3cbc0108197033606747608e731e4a0c046fc404f81f603d40778dc5002e3cc402780bb00f601bc79480a31e55013e06f80fd1e5a007c00b8f31090a03bc6e280d3009e3c9c01085e70a36030473981151b79034e43888590981030600b8f310192146c294851f02323ca2027c44f24a2375200bc04f00421c8438e80c9018a03d468d80171b7e052a05ecf2f017a052a03fc0210e421c7439180c70486092403f404f81ea013c79380fd1e5a346c0558f29018214ec79783c105bd03060278f2701fa3cb468d80ab1e52008438e8723019203140638557123e371422780ec815714dc2a5814a809f03f4796804f090e120c1368f3280ff0cdc78b404f809e3cbc29d8e73054e008468d81471c26043c02c850d036e04b2027c07f004215740278d1b029605341808ee31c25013e2ae80210e3a1c8c060804f0156155c1be82d1124e424a055c0210e3a1c8c18081150a963dca03fc0210192031c0608f2501de371407a89231a363c7413d807f1e5e02ac0ca81991d8239cc05ec14d210e384c1648ee08157346c01b808b0042007c06f87a71a12053416b8e1280ff3c9406080c9018e248c78e827b01de371407a8d1b006e017c045851b0042007c06f85370a763ca473981990f5a1e9c0a3883d1a12384c98f81cd021e260c795402185be03d468d80ab1e5e01fc07e8f2d018a02f4793814b029a0f047098f290a96008205ec0bd0182032403f80c7124603d468d80ab1e5e03f479680c5029605347098021021615342a58545070210140718f28817b01fc07e8f2d088a11242278f2b1e4e0dfc9ac80f51a3602ac79780c1029605347098059017a042c03640bd818a030402c810b05d502ae07a80ef1b8a03f479680ab1e5201fc00f80c9018e030449180bd01c603b479380d31e5636fc28d883281db032407e8f2d01be123c42b88371b7e146c41540e39e3a3b9c01d9113194d034e1bf842500b6194480d8599078a0f0c6df85ad0a7614c40af40bd8182032403f80c701563ca407789231b8a03f479684450892113c7958f2706fe02f487280ed007502f6222807f01de371407e8f2d08923cac2278f270b5a3b049ac85ab0182032406380ab1e52248c78e848300ca36fc29c853b0e4a39cc358819313923cca055c07f019214dc20e8415145501fe07e8f2d01923cc403f85f71e5e004c794841d015602f41fa8945204502ae20e853d0a66236a009c0c5018e032407e8f2d1e62247c6e280f51a3600dc07d8f1d0bee3cbc00f80ab1e56034c222844f00263c9c799837f04fa038c9a68d0901db194421287b281c73cb42278f271e3a090c12782491dce3c5c02d88ec81a702ac79580c5018e032407e8f2d123e371404580f51a36017c07d8f1d003e034c121824f04923b9c78b84011e6617944ad40d3818a031c06480fd1e5a247c6e280f51a36121400f80df27b622a2055c0fd1e5a03ec78e80c5018e032448f8dc501ea346c2428377089202ac6be83790f2d02ae07e8f2d0892007c06f80c70486093c1248ee71e2e443c34b93e080ff03f47968f31090a007c03f8f2901de371407a80fb1a363c7401b80a31e56112403783970546108a051c0f51a3600dc07d8f1d014603f47968485003e037c00984bb0846215468487991152090c1248200802703ec78e80f50116019407e8f2d090a007c06f80c9018a0304222844f015625bc7938f1706fe09dc221869700261fc486b911f21ca44544dc803b032e39cc02d8ec102260baa009c24904ee0dfc0328223038606fc0098ee7130613c406980e3032e066c76081131ce5034e41b83d90a3614a470391d31ce502ae222844f182e0dfc79340a39e660aa4045806501fa3cb4242801f01be0314150827d19fe215c42a885321ca1e6443f8009095a03d401d819b1e4a3b0468d806f1ce600dc79581130146113c09e92d91e4e0c1c2749019130500ee68d8d0900763b9a03fc0fd1e5a3cc4242831101a63cac1c2807f1b8a03b40788d1b1e3a09f413b82811e663c5c42b8c1721ca02ac23184011e4e342407f407f9e6203f4796848500fe1e8442d828080ff3cc4188807f01a63cac07e8f2d090a0aa41c2801f04fa09dc1408f331e2e215c60b90e5088a038415188a881a7) (ReplayFast.packedGroup 6 0x19a494980bd05490056001800508563cb2004c0051e5a10b400f4005800a00248b38d1a8013002400a80050026005c0de86110ba63cbc058826e802f00140d181a1002e39ca004c01500123ca424180050956009c2fa8039005a008468d8495017200dc00a8021017202ec002802d00123ca4121876d04d2099c78e8d091dca00ea01cc00522ce068473980051a36051c70987f51fde43c2010c0270bea00540048f290906001425581b5005a346c24a80e9004200de87880b51fee384c222801b00aa051c25d8f271ce6215c1b9813f106e146c1ec4021800a00540168d1b01d20024794848300ca09a43b68ee704c6099c010402d8092400c3c24027800a459c0098015037a068473981a3000a346c00bc1471c2607fc878401580123ca42418065000a12ac0b6818702fe062c7098ec1020a005468d8495028e05347398f2f0342005c01680271e4e0dcc01b803907b2146c0a182ad053e145c2ce40399bca20d201bc18b00721db41b580410a36150429a83e11a12014c32782691a2100b60d081971e62447429d811702b9009e68d80e90eda015400988d508e23b9c90289c304c6008678e8d0926ce3c5a00bc005030e384c00a8d1b029a3cbc074817f1d82062c0048f2909060194009860b1e621db40cb80171e4e015446a8471138602cc01d8f1d04c643944c38f16802f00140c38e13002a346c2fa8039001212ac24a8f290626005c2518f2a802f00140c5876d002a346c07481871c2605fc760810502da0024794848300ca119c69681091e2e3424702836b1e4900568b38004801300148b38003000a002470990f1030e1fd400980150342463a00acd1b083a052a004cd1b029a0304797400580123c9c00b8e73000a032c06c802d1a36052c0a38e1300b2143400a837d0822432c258902b07e214cc313899a802b3714002819f034a3cc4794802d0956125400b8e730a52009c79580091e4e346c0a581471c26143402c81a31e4a0054065804f01b203940108037031238c201bcf251d8204b41f38ead13ee044470180f90d2e1f2478b402d80123c9c0098428804f11244194005802e00247938013000a052c2148d1a80431dbc799400580123c9c00a80171ce60a9c68d81471c26143402c80050c2206e43b6812d1e42194c1328340800b005400b8e730026002479382a71a36051c709836b1e4a06640308dc501ca06f40b6817d13463b0408380211e6212140028e051e563c5c357828b04ba08f2010c0e50116004c67b8f290906381478b828b138a08947998f2b051242f48d24017802a371400981a1002e474c0a1813f25b2384c01381011d8205bc0108d1b029a00b479780370b42182c79880051e56010c799803f060e074201fc36b251100de0d0814306d60c52010c1a1027e006c010402d802e474c70980091e4e05342128f2e802f06840048f27002600dc09e87fb0036384c00b853f1e5e05344238d1a802f37140d080370ff6384c01f90871d8205bc00a813d004e013c00d851b01ca12ac0098f2900ca005c7958f0507f2020424a401783421fec709803f210e3b040b7813d020200bc00d802d06d63c940ca8e051e2e0a2c19e801680870a442508f5e806f0d3c0d0801506d60b04334401580123c9c6e280130852346c01b806f02da0054797814b081a053470991d31dc6010c28d846b06fa3cac7828f28808701bc00980091e4e10a468d80151e5e0534709814b23a63b8c3a6851b00b2042c206816d1b8a00dc02184131e523c147958099124e13a404c8f2900b2154420280d101c611149ac404380fe04a425840158026002479384290956005473981a100860fe424a837d00f614fc1f98143055a408a021c06f02da371400980091e4e10a468d80371e3a010c7738d0922f6444ca024043810a01bc0048f2700863cac04c837f00b619440228eb4808701bc0b68dc50026002479384291a3600dc22484810085021600a8e7300de05b46e2801300123c9c2148d1b006e12ac8e9810b1dc6016428d85410a7e14d480090191e5212544a38f051e550056037816d0026002479384291a36051c709817d1d82064c2868dc51a3600dc2558425002a3ca424a848300fe0efc2228042802b346c02f8f1d011600544818f331dce34247f8407f9e3a3714328864d1dce342413989d080df004c0048f270852346c001842508263cbc0a5814d0342384c0de91d309d63b8a021c0e527b60282004c01300120fe420480851a3500266e2844f072212ac037804300120dac03f4009809e113c072800902da4f6c6ea400986d63c940278d1b00be113c07284bd10a6216c04b81b501ca022c255890901463ccc14480090bd63cc2051c9551c62027e30884b6812f0dac7928d1b00be022c8a381910f5a0a2437f8f3280ff3c9404a8097013247147608f1708ea0c8c4ca404380de346c6e28f1d015620c40378d1b1e3a371405590e501c2085c41b805f089e010c1c8808b0956027c04b8019004e026478b8f2b08ea01fc12483751362028c1cb83a11e5215d420e8f2e8157113c3cd884310ae22a46538839048609247738f331e2e072c200829704763cac34b915a813f3c7468d805f089e010c045883721ca0384684821700fe384c02b809f01463ca40698ee323a61d3405585470a7e4064061832081a7052c060c41d0005028e70983730906)) (q (ReplayFast.packedGroup 6 0x24e4512842713c216fc04989130b9e02440478a3d22821db451886dd0f2a38344b683431359024e512842713c2024c4b680af0b82024404583b90a4e27ec5188b31073a0934425884d110e22dc9d99211068a28f405682f3135902be001842713c21b2c3478a308127024c367842713c1024e1a385c1011a022c04989fb0e561da43ea87088127000c2e0808d0116172c0bb87d511021da414c8729141e4f1c518407584620ae48d64051a66e0a4c4368988804301d40988525004204c487e88bf110a01d402886cd048618ec393800b03ba3f6c323839100064cf418b82c126be02d404983670489024e5408a9b26222ad2010c13105ca1cbc03a80510d9a090c31d8093266e000c99e831705260b040ee935f03e60fe478c8fdb1fe6091400281bf0a062abc55a87110c3e464c2ef80210a55024e098852500eb04c4121863b266e4cf418b829303ba4d7c4368989023e0b0403a80730d9a1cbc87e86a51fe63f6c45f83430e22217c1c384f9048a2fda03ac0730d9a090c31d81310e9a4cdc001933d062e0a4c4c581dd26be047c0a981f30692073c03a8fdb068604e43ac8eeb117e1c4442f84f917ee0fa47f540758e5e01cc3668c1c80a305b402880e302da01441a386cd048618ec03a80930b8e17041608003267a0c5c149935f03e6073c70e80730b7601447ed870d0c3a1d5445f88850c8e0e4466c824518aa02bc64d4093a66e0142035c0fd070620b4035405b86ba0faa017cf630bd23af466d401d8dba0ad4226401b8036016c16080e100060d9c3a684e12032161c2458db1027648cc4c7401b8172283405c802f0b0e0b0402d874d09c2172c28886c1074e006c4ac801d01ca18cc4928092803b016c78c80e105821d3427089590dba0072017c5871e320384160805b0e9a138492e80dd046a2564939876b076a00bc1388a27003902e616082e10dba0b044ac80e904e2038405c84d30c661a52074c2c112b2038405c86310d290396270801b0dc503861608dd30582256437081ed04e22c6a05cc5cb058249342c4874d09b248cc05c401d8c72071c00e821081bb0e9c11a405ba67a138495f86350c6e2664269402fa67a006e00d813b0e9a00bc209933e805f109400dc02f00360494258401b803613b409d82cd005e1d3402d88f9069e15ac147405b89da0b3402d903f0361016e18c91a32265013602d804d0861034e5c0813116f502ce14d8711016502fe05f8a29041902f68b38e7704e501061a683d2801f01043a88221001e17242bc855d21fa22f47f284d50c2e17743b886891c950106001855d227601048fb81f7021a01642719233074e0ecc01980d3190a051405e800b03ce21b40dd883f0235034e2ae91f707223a9c007c0410aba003c63691f700060ecc069856f1915034e87e88bf110a47dc89d805924660e9c0fb810d00660ecc1c8800b03ce0eac97f40418aba037406985cd0aba1d4411085790996038454686df07621a1402040e181c21cbc02886c50c3a3fcc071c1dd266d03863a881b90441034e2ae80d281bb31b4069ce5f0005033e27193c4819b475c9db825a80430a1c01040cb967204c459e40c38ad221da060c2c1062e000c99b874b068210f494840bd89c6204c18540bb83ce09ca05cc4e1203209fa05ac23705d102ce2e1835480e3176403840b1853a0a52055c0cd047d029e16083e281474fbc1f640a18582076a04cc5c102e9004e1a1801280f70b04186830f039201ec7224097869a4e2c3b9821d0dca117a042d13117950206654881d0be101fe15780dc80f70b0c19c83030612495c3ab40798936300c2938bff02624cdc0ee90fd117e22142b28c0110be4cf408f83170006267421e89390da201742dd8bfb27923e9c00b403b868e00ea037c515004d0196405888280ab12cc558404f97fa04dc5cd40499d2a322201cc0391679011611b813080871a7c40e92108083401c8b3838e807f1b24352403b8b8e1b3c45a4039894a2f3a01bc1dd07bd00361f487490ab6003438f8246801340847c2903b021a0022013c1f900090086a2b865b262a20ea00bc0030d26149c6388c77026231dc00b8b6f13d600843b28027275a2fcc1a28aa10a4e0c5c99b82c1267a011463881dd0c6a48ac7ed8c73044e45cc1224027802e2dbc0138bf3005b0d5c48a4027802e2dbc15a86dd068a2a8418b933d030e0a0a010cc7700e61a94010804718e5008663b80210a4e22ea010c7310cae005c5b78527232a000c18b933705264cf4638843d03120774804861b02060ff419d80791881007e28a8004802718843738012802f01cc589852718e21b340f0849b18ee04c4397807524c20d0c63a823717e5005630d80a680271b2410f82bd064d00260968057204100160028f2d0012346c00a8f2f0296053470991d31dc61d3400980170636208c27080cf22a6348a00bc0091a3600540a581a11e5e0534709810b1dc600840be832502d5004e0048d1b002a052c797814d1c263b8c08581a1000a3cb4009801f098e005c013809502fa0d840b540278012346c00a814b003e3cbc0a68e1300434bb48e94017800a3cb400b801f8012346c00a814b03423cbc0a68e131dc6042c96080091a360054797814d1c26004c0a581a1037a05f40c48ee3000a3cb41ae89932315005e30680091a3600540a58f2f029a384c771810b0342) (q (ReplayFast.packedGroup 6 0xc5c9af834103e621b401480270da203ac372805d229e0d244f44027826218ec99b829310da26240138b4b00b62dd4292842714ca3e2499c8b6880b704c499e811f004e43f445f885f110a02cc2138b68804f04c487e88bf110a038c2b24025862e06e46738a00804701844c68a2114161d744d4400d801a32340118bcf004e302415e834d004a339464c4025a33e1b0c0138c09004a2afc1a28cd500ce31f2011c025004e28cc99e8317266e011c01187b713d235641568d3b054a127c0dd805a80474cf408f9337062e00940018027087a27a41a4835f02721c2a006c025157e000c0138c09146613a40118bcf0e9a4afc160933d062e4cdc14981cf024a34440ec8c7d16623a1c0fa802b25da1714006933b1932028c1734023804e30240128abf068a2cac001834d057a01bc04d878303f220343c5881711d2103c194938b1932055410e90710426177437286e7105e328c22f802280df009c60482bd069a1cec2748025157e000c3a483e91772326417b806f0bba3efc354855b0aba31f40978121093a0bba037c73b0f0e492c097845a80af0b940374027804e015a037c06f0135015e0128056804f109c013408d85f625c203bc81f0719015e55f8b8f068e0b0c51980ab00ee109c64c82f718be008c04e8fa7006a165c3688ca300ae047c0bd87d10f961f5444f8fe5110227cc14c809b144e323202bc0ab1932008c2e584e308ee000a013cb2b0586000c07c82db1f0a015c03d8bcf1cc6009c04640f9804a03e423e837b100503e618b8bcf03ce07ac5958a33004a01dc161800300ea03e465140ab946603f4018c4e30006346401a8591107e00c40da858e806300c406380aa81fb31f407e85c9004a2afc8ca8b8f068e000c0128abf081e019c6464105824223ec2b18fc480ef0b0c213858d12e20bf411891ad03ce07ac15c4025840e06e464c802500ee008a012c2071932009460481e324a503f62e49195084e25c2012cc5f0b7e2e3c4b880fd179e00945988003141a1de46464025979e1cec1a68343004a01f487081550b9e4b8c64640fd8a4a008e213897118be31f42de8b31171e008c55f809d068e0d2a011c0230bbe32342ee897118fa16f45988b8f01fa173c9438c09079210cc1a181551172205444c8939194609e4353876f0655008e5c78b3118fa16f42fa80a312e2041455f85cf004630241a188a511c224e40018ca30ee20232082c347125103f62ee85df1b523232011c1631466494c13a8105004603f423e409f8dba181c7ff809e8297079c4e3414584fa0a1c10c41438862000a09dc0d308963afc5c4413982e6095207fc2c901fd04b61608317048904963a6880707721384688411ba66e0c5c00182b51a0e11b203dc31709860d5c3a5807a82234844046410d8dba042e4cc80b081f3023c046403f868600fa036c57b024246fc22880008057266499b81e7052601b41e5933703ce0a4c036803300560c5c36180030986046c0ad83a51fce07fc15a84cd00b61314457847280db00ac18b933d0d86000c0868f9702363fb4101402b862e4cf41498999005618bc036810b067500ae18b8237122a35641ae835f13324cdc0f3933d05260b0400189af0056044415a87c70d72247c72183991c0203e48c4402b93320a4c99b81e7058226bc18b8237122a35641ae835f000600cc116812500564b241fe82b5003a1f1c35c8e430732380407cc0f90b7100ae4cc933703ce0a4c019933d058200aa092c35f13324cdc14981e7058226bc5aa40b1862e000c3b681ff01620d241af914f0f8e4d0208dc15b0039046637281690f1d04561588c42822712248fd931e821f0e74125410982421082083c8790531041616789688207186c3108ca282030a5c72888a681ff1d2c11b8f9706ae26249d7860f034d03f60b1865d0b9e063a022c04510fd03ee022877e81e3011485f40ed98ca2dac10f8bee81cb496c17040cd819a0dba021c6c50dce010a066d021019a445a070c2f513ad037699e8f85212502be8d1858c815b1b443668ca901364ba4377821d24b21c1a049c72b1dad02461a38014811f17c44488895113623944f9408d8d12026a045cd13123102262f186e91c8d011602290fd012501160498089011a022c45f88bd110a217c44d8fe50a4e000c213808f0262115c18b9337267a10f404886d1008a37c46e6802100ba03744f4801d04be35646da4091812604c499e811f266e077414989dd0d9602cc07088a113ea07cc05684e30595023e001889b102e1f34048808f015e267c072898501e203b451640f1a67a047c0019337062e10f4044808d01161b4449c8df11f4e37342dd8a1500ba27b4485817911ce280a057c0930e5e109c4ea889b0e4e0b0c0788a2d0da224e46f88dcd015e285448585e112b903c60018091011e03b63558689015903a64c48d13221d0396046808f065d0386044808d01220a4c18b82c1266e4cf40f381dd1142190405686190e961c9407081611da503863a5928b071600ca06ec63b01260234045808f12ce01141498317266e4cf44368dc91d9226040c1909481730b0c057c2310dae46b489685a906923b2c35e40938936037404980af127e1b0c0708a3d0172244c22b88a30ffe039436e896c81cb022c047834704ad038636880dda33e024a05cc1b9012502be8d18a308127126c04989130b9e) (ReplayFast.packedGroup 6 0xbe1dc800f8a4e002c0178ac3165e003c6078b95001a0784023809b1952220c446880b0ffe12d45ea933705264cf418b815b22de43c48b28005084e319404e81c51b922364660402f80061a3c00581b9193e2cbc0018b95001e303c1a1800d12c607842138c65005a0184641402d8b7e15d4087400fa4a6002c0078c9f147e00c4005802d001a2cbc5ca81d508aa005404d800f193e02346418ac30006019c5dc8c92805b002c00791a3193d003e013800b165e000c00785f524a62b0c22e8b95005a320c347800d0b2e02446fe809a805b002c2fa92531586075422e8b950e5604842138c65232e3d82007c00b0bea494c0ea845d1926002c001868f001a258c2b487291d7d002e00781e30016003c368810b001e1b440058003062e1db42e5868f030a002a015c68f1469008699b933d26be27a2005c527005e0ee4017800f1332002c01e82c3005a052c03a400b801e00ec2fa806901ee003c017803500563e9401d800b03ce1b5c4cc81eb122e00fc2fa805b118e21f4397802103fe007416c880f22ca4fbc30085fb0956177472186b50b724214995890700a200445f440519f4a22fc42f802111920bfc5d7806d177500fe0108a73119229fa01dc035005e00ac7d288bd1fca003c36b872f0042467c5e388c900f202e43b64035805e003c36b8047004200d48cf8c94806b00bc1dc85f50042011c5e68abb005e1cbc3a88c790eb222fc45e88c7102e3f94405887d0042011c2e0800f0dae090c34b876d017230141a28931057a0d349c585f9010500be2138035004200bc023802b0e4e43f445f803b056e00fc0fc8abb1716178462d403f805600ec3618021008e43f445f885f00163e840ee801f22220b647d3820f007e1b3c1298115000100fe0058fa100422d940368a6080770084017804721fa23143f5802b00163e8450f834103ba426c01a86a51b8e360c04481f9003e444410d82d900be039c01d8a610afa16042f280f1028a0d44844403b84a200040a391251b3900d6397802116722ebc53985b50d9e2472017cdf1001d00b60f5800a801f149c0078035005a01bc352400f807e003c270802d007600842dd84270016426c9328585005d003e01f802d084e002c51a81df001e00b401f84270076002c1a080510bba4dbc337907d0e5a21b43a99117117a0d243c64051807e200404a802d007600fc213800b146a0d047c480350042110c06c816b00620e2201ac03f005a00ec01087511b4e341400190fd084e009c45e800b012e3f948438031006a371c4369117069241ec8a185dd10023af402880d3068e2ab2028c5870ab100fe01d80a3005600b403d807f00e600840288abd14c200fc87e8a7f117e22f4161889b1fca27cc0238aba80a301cc0108727015643f445f8051114902ae03980210d4a369c1a382c3171a2ce404780471715028e016806e80ff103c001407b805a00ec010807b014602ac1d5807e8157369c07f84c280ff003c86a802100fd028e0398021001e01bc86a805180a2369a03dc03b005a00ac010807b1b3e2f7c352807f884e288a03dc0210006003c28c8753118a225445f885f00f602c455e407b8042171403d83470d4a1b24297407b91f62dea016c021005a01ec1dc8c7a80f700b40108de9192e00ec6ca8573016e37a403f402d9bd243f446288950056008405180ab005a000c5e385f100f502ae01d80a321fa22fc03c80210e4e2acc1a293bf084e314a051d0fd117e205c01d80210e4e02cc2e0807f015602dc2b983b91776028c5fa40b78dba43f4463887d0eda1734005801d215e180414b8bda80ff109c4cc80030dba00ec00580b70dca390c26484d701e60acc03f8c1e816f00ec001914f0692007411481ff00d71b748178f8100d620b47218689139902ce87e88c5112a00ec01580210156000c058ca730be2082a055c03b0219028e1a28d67267500ee0dc803a812f0f34005407b8d12325201dc207007601be36190671f1100ee01d925300061d44010802b00c201cc9f786a50eb206a446288950d1200843a8806f0686032c4648b8a80df2e642f88c0480c304a450683d6807714943a8802100564fbc99e933705260c5c091935f03e606cc8b292c1005201742ce89ca8057149c010872f084e01840058a4f161224d4015803b0e4e43f445f88bd0bc23f9456982c303d601bc594911b235a0d2408c877280df00ac010842721fa22fc1618b09117a3f9444d80030d8e27cc3448b2680c30184015803b0042243c2ee85df1b522c72030c581007500ae293802b00422bc40308021149e00ec2138b090b7e1cbc2c082ff077202da030c00300422bc45068b1d026a1494572402b807617d401080730056149c5278af1162a109c01d857300c2435410380b680c300841a1820715a500ae010802b068a0182015c021005601862938af0805705b401d85f500e6008439380610ae6149c397875921aa22fc45e88171fca109c58480b7277e00ac594809715c901860108527162900ee03091a3004206e452790fd118200ec6f48ad280c3000c010868f164100ee01087270076109c5844021804204c202dc5bb0ed9008601089990dba4cf43b681890161009e99b829300f50086098863b004e00840019337267a0a4c18b84d526be28d41a081f3004a00a42ee8e55069207ec4f44027826218ec99b933d0526)))) (q (q (ReplayFast.packedGroup 6 0x24075807502160b0c06a83470062000405583e722c605540bc87d50125002634b80a102da172401980030586035400081ef001213a42c58d650b610026019816d01aa0004196803105860f9c8b181d9009601640048a4105b207bc8d1800d011604dc6d08d9b1972085c082803a814305b401985dd0bd206bc001832d0586035400080311d5a00241f3921f05b2458c0ec805923461354006808b1b9604dc1f280f08117017c0698061128603f2026c075013a03aa019c1b90192047c001849b006e033c01a933d015601342c580fd026e022c30888f10eda1b0c050807b00660d146e88cb1274d028608f80c90006126c06781b9267a02ac026858b01fa04dc04588f10c221db430a847d222e072c130843f23460bec49c802b03e64f8c0788d6b07c9022e001849b0192033c08f933d0156013401d933d09360da41b582dd00ae3e1425f939d0e3a1c840b3404d823e0134045836905c64594104408b809a047c99e81ad027a0b1c1b482dc809b0134001849b0192033c08f933d015600ec0da808b06da028406e803301be038489287e505c2045c7df809b143e07e410a814d1a39037e9a291c108fd0376050811f0006013499e89f7210e156420c84b68143047c06480030936033c0dd804d267a02ac01d80fd11e204dc050803308fa398c73b8689013607e473d814d19d10286249847f083612da045d33d015600ec16e80571f0a0b8c16380a10066459409f8f8b040a3a32026c6070bba033c064849b023e4cf4055804d0692022c06e85e901f9037603d82bd026e1e1a045c04d023e0da47c2404d8eda000c24d80c90372047c06780ff0c16022c06e847d222e072c130864f146a07cc02686890bd23f7206ec49b019206e430581b5023e4cf406780350066037423f916722ca0b849ea89c1029236940b78e5881bb126c06480cf023e4cf4055807b057a00cc45940db9be2003a06cc9e50265033e08f80030936033c0dc812101624cf401e80b9234637c4006800f01020042067c49b000d032608f80cf0005031e2e585b0818b0fe425e40bd87f212e2012c025000502ee096933c8117183404540a98b7a1afa052c5c3051901060749336806f029401b804100060be463440a5806e010404fd2330061019e49c800e80a707840354041822a0bec01bc427021900ce055834d00f5008e654809a80231a2404d400780060ee4011800f0022001c115803312e600dc1188939013e06940d08041099a032c04680eb0ef238bc06940418046003c0088007045600cc15a8973006e1a2404d82310a4e003430d86dd0e0e1b940348040806f008c0078df10a4e003436584450046003c344800724160044115803301b208bc1188999056a1b7401b80a503fe20b40d281a1017a014c717860304421d3c03386f50aaa07ac16c8165122e0342033c0b9007604bc033805e814b008c0078011000e08ac0d1803280a71c1c35a85b927821c6c39184ef0b3a0fdc1ff8142806f008c0078011000e08ac0d98033933206aa00ec0a300d600ec365802c800f0ad4011800f1c6e079c00e80d901ae462402980111272266436e8037099a06340f484650e0e00cc761871f000e07fc4168f5f05b2047201bc2b500221b741038b58803b0044011800f13320aac103845e80231b7401b801101520072008c1bb0046003c49c8999056a1b7426b8707014a1a2408086b3045e08c401b86e5018a031c06f8527001a026c30d85bb07f202ec18b83650e6e06dc07a80ef1006077416c82d3077226cc3a7851b00821b2c320826b0192220c4458011111e213c1c883c7120e10941d48371265611fc042811308a61f142578d01119633d2064c54d104d0106075806b0082023205dc023001e0ad436e84d70e0e032434480c524160404118852703fe424c06e811b1dc217cc15685b8806f008c034800e8047109c34b8999056a1b740118e431b16132426b820716b20ee40a581c1037a344c9ec82408047008c1b486dd056a1a5c3728527001a1db404f8203251e23f4401821d006d008e34b8689139a07fc36e82b50d2e1a2401180db01b21db404f81bd0eda4a3c0c088fd01763e041204023856a1b741038c288017002c01140578016015a006c00b0019012600580488277002c09d41038016040a057c00b015d03b600580ec815b002c05641398016102a01cc00b00710216005808480ab002c02a404f8016013a09ac00b092d026e005809a8263002c252412f801610e2094c00b04b1049600589628247002c0ac4119801607f208ac00b143504460058970821f002c21d410d801642a2085c00b132103fe00589fc81fb002c63740f980162f1207bc00b17f903ce0058c8881e3002c62440eb80162ed2073c00b16d5034e0058c508197002c62c40b98016295205bc00b153d02ce0058ab88163002c53340ab80162efa051c00b1649025e0058b76812b002c5c4409180162f2a046c00b17dd02260058b4c8107002c5cd407b80162fe203ac00b167901be0058a8480db002c579406b80162c3a030c00b1701017e0058b1e80b7002c56c405180162ba201fc00b156100f60058a748077002c58c403580162aa2017d243029d003e01a800f000600bc6f482031a2601aa017c00b181e00d45618345005e1154641872b0006149c213800d0b1a31941ce88b71112044201ac207001d) (q (ReplayFast.packedGroup 6 0xd0c03d401990c6222465480bb0135005699e811f03ba004c039800700ce02a40308527001a00841ab80f70686092c1ce842701a5004e00380410a4e004c01480190d3607cc80040138a4e001c009933726be0172009c003003a0b6c17180150d12047c2ae801f010a029c0938012803b000c3448427000e0104293800d03ba0074766800500ce021402b80ab00ea00b4041401d800e016c036834300390056293800d000e010400182e30d12047c04d801f010a004c8318015009600ea00ac09b0c360b8c08f8057015625f407540138136000c00380670026015c05580990079004e001800700ce00ec04c80b8801301fc0008009234600340018007002a008c0dc803718760aec17d8013073a036c17292770c3a01bc2b18e2a8027034c03580e700260232011c001002a468c006800309aa00cc003802300ea014407c8131010606e41a18037187639bc15d886310ba22243f680530125008e17d800723464cdc51a829310da4cf482d8df1001e00049af800500c606fc00184d506820094010834901c6005400683c70046018407b80d3043e0e747a94023801e468c006803309be029426f91a3001a003c30e8b31000613542fa8001000e0f1c90f80e701da02347a98f550e723d5c1cf8395090202f442b80fb057e01dc38b4015800613548d18007002a02ac05a9337052600ac4368341004a37c40948f5705f603c41e3921f1ea6111c7aa401580760046001800b8d12015a004d1a3000e0b0c0048c3a8003000c00383170002025c01d80ab0016468c019800d03c2004407e8137002601ec004839b05f6035409c8daa8027468c0068dd1101a1a2444280228023468c00680ab000e025c020868900f6026c65480650969002e01d8007012e000c039800b008201ec1a1868f001a0054008400b802e01cc18b80ab000e019c07e859d04421de409b807b00120e6c01a8cb31d7d0006005801300020c5c024859d01e60edc0488007012a01cc3958067084e01f403c8343274e374203ec0cb012a00241cd80d5050a02ca000c0030d120002037c05f00c203dc0f080d88003468c0068033062e001c04d861b000201d402880f9141232a44be888b01d621940458e6e8003001c04d91a3001a000402f80610102036a000d1a3001a0c5c00384df1be200040078089057a11046e84013800e0c5c001806f001e103c020809500f20244009801080df0c5c001868901361cdc00380410d1e00346f880698136025403c8091010a028c1a682bd05da0194654400b8e560c5c001800700ce16f403e812100160104034803d0172048c03787690f161a2425a809a80d302bc83180ad00fa047c00380410b7a1cac18b80030c7602840ee803905c20aec344809b0dce0224517834d00d2016a050c00700820c5c0338047013602240508135075902260418089010201b2050c5bd0e5628bc016c343005a03aa005c5f50b3a0c5c03e81210aea16f43958003000e019c050800b007e02dc03a808301f20d0c75f40b7800e011403080f7129e02be0f1800e808b15d42de84df095204dc29685df20a20a241a980c310d621bc243885f0f7a3bec0a8804510a603141ce80ad8b9e4504006403f807a00fc3bc806e8143000c34480ac80fb000c34485bd0e56001c03380a100fa05b4084842700aa01841a38e7880fb15d405085f50b3a02b404d8317084e01f2056c09b062e002405f839b007a02e4840803e80fb16f4395800700ce012c01e812300de01f401f40a1813615d42de872b062e001c03380410142109c025803d024602e403787690f1612d2025c5bd000e019c2e789392282003c0068103009613fc1ce808d01ce253c075404b90c6222402540a1800e026c00180670133010408785750b7a1cac4778769086a24a427487d50bba02640bd8155089e16cc2e6868f01ce01ac00a800c81271cac26f87390f01022e17d807280d307e41094067884e001c2938110808300240204053815a18740074041808e149c020801b00ce01a40294059806e07c2029c09b001a186c01b81110126077432088831116202c4328059013600dc018803509861cdc029839d011613fc27b91bf0e2a02c401e81f90fd2051c1784093801a186c01b847d023e016401a808b12fa014a045c0350aea3a8c1a380b280b30444006861b166222dc444804b00b1019e6f8804080b300ec00a809680a7039c1a380b6806b00d41a380968083006c007804123460bec057800d00061a2404d86e7098601640294041801e006c00180410d1e0034092804701361b9c029842700b31b9c30e80590692445c10e9245113a221c0254059a3d22384442804a80a700ec05580970afe1a7a025c29b0c82014c073401b80061a3c344849b084e0ee4088800d0b0e006c04d906f0096048c1618031060a003c1c9808f007100c6018805a8097126c2c3906f006e003404d861b084e0ee4088896b0b0e13841c885cb0a2100c61a380b88037149c3a6801b09c200c40958d11266d00c63a6801b09c20b0400180e5046900266e680070da2494a000c027000613540048003080e0002004c32d0061000600081b9006e00f401f8035026e00cc737856310cd00062e48067004e0bec34b816d00020134001832d006204e4004810500a900262e485e909d2162c2d88d8d0b65000634b816d006e17243b686c30066) (ReplayFast.packedGroup 4 0x7c6dd811903f200e200ec001000632fc6a48de28033000482d8de2802f00046fd807109ce0b4c26840158002000c34780070b2d004e01b8001003622e44688fe50fa621f40bb829902aa03dc07c808710f50046000801b007e02ca005c00100061a3c21381110016006c02a8011013a15a4065400b8002006c0588403001500460008003084e006c02a80370d1e0034005809d0aa6041c065400b8002000c213801b00aa013409b868f001a1ca404a813b053205c40174009813e0002002c0d720d5000603380010012004c00282e3023e002c01d80a306c602a402f400b802608840018007266e1a3c0069021002638642ce8e971e0e0124027803903c21de4030400580061a3c0008009002e004c039800700ce2cc4002803b00b6028c02f80a91d7e047c1a18f8500d900160008009002a004c00880f9012200040048013002a005c598800b019a0064766800500c601cc001800700ce3afc1a1812300f60114041401980e6001c033809700c204d404a87fd1d7d002e00a8003000e0064005807480330d2400a8ecd000a003400980470136021402b8ca9079e03e200bc01304410056009822100264cf408f8073000e005400b8095014603cc29384df001a4d7c00c84f8802b004c039800700ce005404b80fd0a4e2cc40108ebf06ae))) (q (ReplayFast.packedGroup 3 0x54000801b008e1d3c65f800305c20b6c0958011017e0024002823302ad001600084e30002006c3a780170002006c3a78725001e1a3c2138111013649dc00680130692445c0eb8edb0476001406340138dce00dc3948773244a23840188885011e32a403a40118006000400d80470e9e005409580190d1e003404d8cbf00160e4428380d1001e00443738089043e1ec2008c05b008601d2005c0010006333400180010036011c3a78015002e048c3478427022249dc00687290022002c00980688033000c000801b008e1d3c00a8017028232fc04d868f084e1c8c16182c51a923464008800b003200749c982d51b46) (q (ReplayFast.packedGroup 2 0x6c00184270d1e00340029337062e009c9a381dd000e0304088809b0c36048c02c4005800e000c000801b008e1d3c00a8017084e00140ee868f022200dc006809b0c360024091841700150026002800100061a3c00d80470e9e005465f80091f0a003c0e98de2801f138c80c4009946a138c20240058032) (ReplayFast.packedGroup 0 0x49b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36422 : (runProg 6 (evenMask 217) (s36422,get4 s36422 0) p36422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h84 h90 h94 h96 h109 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36422 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,Z4596,Z942,Z942⟩,⟨Z1823,Z5568,Z1823,Z1823⟩,⟨(R (R Z2480 u16 16) u64 64),Z7047,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3764,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1143 7),Z4974,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z5781,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2665,Z7233,Z2665,Z2665⟩⟩,⟨⟨Z387,Z4076,Z387,Z387⟩,⟨Z1379,(R Z5136 u84 84),Z1379,Z1379⟩,⟨Z2164,Z6773,Z2164,Z2164⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7518,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u80 Z682 80),Z4344,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u12 Z2261 12),Z6887,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3325,Z7719,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3608,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,Z4665,Z1044,Z1044⟩,⟨(R u116 Z1856 116),Z5666,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z2518 57),Z7112,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z269,Z3808,Z269,Z269⟩,⟨Z1182,Z5014,Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z5855,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2735,Z7262,Z2735,Z2735⟩⟩,⟨⟨(R u12 Z453 12),(R Z4136 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1455,(R Z5172 u84 84),Z1455,Z1455⟩,⟨Z2198,Z6811,Z2198,Z2198⟩,⟨(R u121 Z2962 121),Z7582,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4400,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1734,Z5445,Z1734,Z1734⟩,⟨(R Z2293 u76 76),Z6906,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3380,(R Z7753 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,(R Z4904 u84 84),Z1075,Z1075⟩,⟨(R u109 Z1914 109),Z5710,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R Z2582 u52 52),Z7148,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),Z3860,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5049,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2055 u56 56),(R Z6721 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2771 u125 125),(R Z7322 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4184 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1499 u125 125),Z5224,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2225,(R Z6840 u28 28),Z2225,Z2225⟩,⟨(R u57 Z3034 57),Z7614,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z5475,Z1760,Z1760⟩,⟨(R u62 Z2364 62),Z6953,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3443,Z7798,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1109,Z4931,Z1109,Z1109⟩,⟨Z1956,Z5743,Z1956,Z1956⟩,⟨(R Z2635 u52 52),Z7202,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3882,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5092 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u121 Z2112 121),Z6744,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2816 126),Z7384,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u109 Z632 109),Z4235,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1590,Z5259,Z1590,Z1590⟩,⟨Z2245,Z6860,Z2245,Z2245⟩,⟨(R u62 Z3189 62),Z7668,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z877,Z4547,Z877,Z877⟩,⟨Z1791,Z5528,Z1791,Z1791⟩,⟨Z2408,(R Z6996 u28 28),Z2408,Z2408⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z4608,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1831,Z5575,Z1831,Z1831⟩,⟨Z2485,Z7082,Z2485,Z2485⟩⟩,⟨⟨Z194,Z3780,Z194,Z194⟩,⟨(R u7 Z1149 7),Z4992,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7243,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4096,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1387,(R Z5142 u84 84),Z1387,Z1387⟩,⟨Z2173,(R Z6796 u28 28),Z2173,Z2173⟩,⟨(R u57 Z2935 57),Z7533,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u80 Z691 80),Z4351,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u65 Z1701 65),Z5296,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2271,(R Z6891 u28 28),Z2271,Z2271⟩,⟨Z3337,(R Z7735 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,Z4674,Z1051,Z1051⟩,⟨(R u116 Z1860 116),Z5674,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2538 121),Z7123,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z287,Z3823,Z287,Z287⟩,⟨(R Z1205 u56 56),Z5019,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2024,Z6005,Z2024,Z2024⟩,⟨(R Z2744 u61 61),Z7268,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4152 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1470 u61 61),(R Z5179 u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2207,Z6818,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7590 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4413,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z5452,Z1743,Z1743⟩,⟨(R u109 Z2330 109),Z6910,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3386,(R Z7763 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z4910 u84 84),Z1079,Z1079⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨(R u116 Z2590 116),Z7155,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3864,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1274 121),(R Z5061 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2062 120),Z6726,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 Z2781 62),(R Z7333 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u12 Z550 12),Z4208,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1553,Z5230,Z1553,Z1553⟩,⟨Z2232,(R Z6844 u28 28),Z2232,Z2232⟩,⟨(R u121 Z3058 121),Z7629,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4508,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,Z5489,Z1764,Z1764⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6972 u28 28),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3449,Z7808,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3716,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,Z4952,Z1121,Z1121⟩,⟨Z1961,Z5755,Z1961,Z1961⟩,⟨(R u116 Z2643 116),Z7208,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3886,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z5100 u84 84),Z1358,Z1358⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6751,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u63 Z2842 63),Z7492,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u109 Z644 109),Z4240,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5264,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u12 Z2249 12),Z6865,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7677,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 Z899 90),Z4562,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1799,Z5536,Z1799,Z1799⟩,⟨(R u109 Z2428 109),Z7009,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3578,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,Z4616,Z971,Z971⟩,⟨Z1846,Z5653,Z1846,Z1846⟩,⟨(R u80 Z2493 80),Z7096,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z4998,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z5809,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2706 116),(R Z7250 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4108,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R Z5148 u84 84),Z1391,Z1391⟩,⟨(R Z2183 u122 122),Z6800,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2945 57),Z7548,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z705,Z4364,Z705,Z705⟩,⟨Z1712,Z5303,Z1712,Z1712⟩,⟨Z2279,Z6895,Z2279,Z2279⟩,⟨Z3353,(R Z7741 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,Z4687,Z1058,Z1058⟩,⟨Z1866,Z5688,Z1866,Z1866⟩,⟨(R u121 Z2547 121),(R Z7131 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z295,Z3833,Z295,Z295⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5027,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2035,Z6197,Z2035,Z2035⟩,⟨Z2757,Z7275,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z496 12),(R Z4164 u84 84),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1484,Z5208,Z1484,Z1484⟩,⟨Z2216,Z6823,Z2216,Z2216⟩,⟨(R u57 Z3020 57),(R Z7594 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4472,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,Z5459,Z1750,Z1750⟩,⟨(R (R u109 Z2342 109) u125 125),Z6918,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3424,Z7775,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3679,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1090,(R Z4916 u84 84),Z1090,Z1090⟩,⟨Z1943,Z5723,Z1943,Z1943⟩,⟨(R u116 Z2602 116),Z7163,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3874,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z5066 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2070 120),Z6735,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7349,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),Z4215,(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨(R u63 Z1571 63),Z5248,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2236,Z6849,Z2236,Z2236⟩,⟨Z3071,(R Z7643 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z849 65),Z4526,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1770,Z5499,Z1770,Z1770⟩,⟨(R u126 Z2386 126),Z6978,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3455,Z7818,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3754,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1127 u94 94),Z4959,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1969,Z5768,Z1969,Z1969⟩,⟨(R u116 Z2647 116),Z7215,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3947,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R Z5109 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6756,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u120 Z2854 120),Z7501,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z669,Z4316,Z669,Z669⟩,⟨Z1659,Z5271,Z1659,Z1659⟩,⟨Z2253,Z6870,Z2253,Z2253⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7697,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z910 90),Z4570,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1814,Z5542,Z1814,Z1814⟩,⟨(R u109 Z2440 109),Z7016,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4654,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u116 Z1850 116),Z5659,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2507,Z7102,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3801,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z5006,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z5841,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2723,(R Z7254 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u65 Z430 65),(R Z4130 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1424 90),(R Z5155 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2188 u122 122),Z6806,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2955 121),Z7572,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4384,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z5425,Z1724,Z1724⟩,⟨Z2289,Z6900,Z2289,Z2289⟩,⟨Z3373,(R Z7747 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,Z4703,Z1070,Z1070⟩,⟨(R Z1895 u45 45),Z5696,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2556,Z7141,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z304 7),Z3841,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5040,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2051 u56 56),Z6714,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2766 u125 125),Z7308,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z519,(R Z4171 u84 84),Z519,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),Z5216,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2221,Z6832,Z2221,Z2221⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7605,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z4480,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1756,Z5466,Z1756,Z1756⟩,⟨(R (R u109 Z2347 109) u125 125),Z6946,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3434,Z7783,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3692,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,Z4923,Z1102,Z1102⟩,⟨Z1949,Z5736,Z1949,Z1949⟩,⟨Z2629,Z7179,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z331 71),Z3878,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1328 90),(R Z5071 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u120 Z2076 120),Z6740,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7366,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z621 u45 45),Z4228,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u96 Z1581 96),Z5253,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2240,Z6856,Z2240,Z2240⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7654,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),Z4535,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z5522,Z1787,Z1787⟩,⟨(R u126 Z2393 126),Z6987,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3489,Z7826,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3759,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1135 7),Z4968,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1974,Z5774,Z1974,Z1974⟩,⟨Z2655,Z7222,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z367 71),Z4056,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1373,(R Z5129 u84 84),Z1373,Z1373⟩,⟨Z2159,Z6760,Z2159,Z2159⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7512 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z677,Z4332,Z677,Z677⟩,⟨(R u1 Z1674 1),Z5278,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u12 Z2257 12),Z6878,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3318,Z7707,Z3318,Z3318⟩⟩,⟨⟨Z926,Z4582,Z926,Z926⟩,⟨Z1818,Z5549,Z1818,Z1818⟩,⟨(R Z2475 u64 64),Z7023,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,Z4599,Z943,Z943⟩,⟨Z1825,Z5570,Z1825,Z1825⟩,⟨Z2481,Z7048,Z2481,Z2481⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3775,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1145 7),Z4975,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5784,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7234,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4080,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z5138 u84 84),Z1384,Z1384⟩,⟨Z2166,Z6793,Z2166,Z2166⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7522 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z683,Z4346,Z683,Z683⟩,⟨(R u65 Z1695 65),Z5292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u12 Z2262 12),Z6888,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3326,Z7723,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3609,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,Z4666,Z1046,Z1046⟩,⟨Z1857,Z5668,Z1857,Z1857⟩,⟨(R u57 Z2521 57),Z7113,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z270,Z3809,Z270,Z270⟩,⟨Z1183,Z5015,Z1183,Z1183⟩,⟨(R u71 Z2021 71),Z5858,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2740 u61 61),Z7265,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4142 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1461,(R Z5174 u84 84),Z1461,Z1461⟩,⟨Z2200,Z6812,Z2200,Z2200⟩,⟨(R u121 Z2963 121),Z7584,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4403,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1735,Z5447,Z1735,Z1735⟩,⟨(R Z2294 u76 76),(R Z6907 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3382,(R Z7754 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z4906 u84 84),Z1076,Z1076⟩,⟨Z1920,Z5711,Z1920,Z1920⟩,⟨(R Z2584 u52 52),Z7152,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),Z3861,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5052,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2057,Z6723,Z2057,Z2057⟩,⟨Z2772,Z7326,Z2772,Z2772⟩⟩,⟨⟨(R Z544 u76 76),Z4196,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 Z1509 62),Z5225,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2226,(R Z6841 u28 28),Z2226,Z2226⟩,⟨(R u121 Z3046 121),Z7619,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4495,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨(R u62 Z2365 62),Z6955,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3445,Z7799,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,Z4932,Z1112,Z1112⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R Z2637 u52 52),Z7203,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3883,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5095 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6745,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z2818 126),Z7385,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u109 Z635 109),Z4236,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1591,Z5261,Z1591,Z1591⟩,⟨(R u12 Z2246 12),Z6862,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3191 62),Z7673,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z880,Z4548,Z880,Z880⟩,⟨Z1793,Z5530,Z1793,Z1793⟩,⟨(R u63 Z2409 63),Z7001,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z4613,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1833,Z5577,Z1833,Z1833⟩,⟨(R u80 Z2487 80),Z7084,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3782,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z4993,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z5803,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2700 116),Z7244,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4099,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5143 u84 84),Z1388,Z1388⟩,⟨Z2175,Z6797,Z2175,Z2175⟩,⟨(R u57 Z2937 57),Z7541,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u80 Z693 80),Z4356,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u65 Z1703 65),Z5298,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2273,Z6892,Z2273,Z2273⟩,⟨Z3339,(R Z7737 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1053,Z4675,Z1053,Z1053⟩,⟨(R u116 Z1861 116),Z5676,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u121 Z2541 121),Z7124,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z289,Z3824,Z289,Z289⟩,⟨(R (R Z1206 u32 32) u56 56),Z5022,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2030,Z6029,Z2030,Z2030⟩,⟨(R Z2745 u61 61),Z7272,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4154 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1471 u61 61),(R Z5181 u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2210,(R Z6819 u28 28),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7591 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4414,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,Z5454,Z1744,Z1744⟩,⟨(R u109 Z2332 109),Z6911,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3388,Z7769,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3674,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1081,(R Z4911 u84 84),Z1081,Z1081⟩,⟨Z1931,Z5718,Z1931,Z1931⟩,⟨Z2596,Z7157,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z324 71),Z3866,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R Z5062 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,Z6727,Z2067,Z2067⟩,⟨(R u62 Z2789 62),Z7334,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u12 Z555 12),Z4209,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1565,Z5231,Z1565,Z1565⟩,⟨Z2233,(R Z6845 u28 28),Z2233,Z2233⟩,⟨(R u121 Z3059 121),(R Z7633 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4514,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6974,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3451,Z7809,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3718,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),Z4954,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1963,Z5756,Z1963,Z1963⟩,⟨(R u116 Z2644 116),Z7209,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z3903 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1361,(R Z5104 u84 84),Z1361,Z1361⟩,⟨(R u121 Z2123 121),Z6753,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2843 63),Z7494,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z646,Z4246,Z646,Z646⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5266,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2250,Z6866,Z2250,Z2250⟩,⟨(R u126 Z3207 126),(R Z7691 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u90 Z907 90),Z4564,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1805,Z5537,Z1805,Z1805⟩,⟨(R u109 Z2429 109),Z7010,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z4650,Z973,Z973⟩,⟨(R u116 Z1847 116),Z5654,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u80 Z2495 80),(R Z7097 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3787,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z5000,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z5812,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7251 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4115,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R Z5150 u84 84),Z1392,Z1392⟩,⟨(R Z2185 u122 122),Z6801,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2946 57),Z7557,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4374,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,Z5305,Z1718,Z1718⟩,⟨Z2280,Z6896,Z2280,Z2280⟩,⟨Z3357,(R Z7742 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1060,Z4688,Z1060,Z1060⟩,⟨Z1871,Z5689,Z1871,Z1871⟩,⟨(R u121 Z2548 121),(R Z7132 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,Z3835,Z296,Z296⟩,⟨(R u96 Z1222 96),Z5036,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2041,Z6217,Z2041,Z2041⟩,⟨Z2758,Z7278,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z499 12),(R Z4166 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1485,Z5210,Z1485,Z1485⟩,⟨Z2217,Z6824,Z2217,Z2217⟩,⟨(R u57 Z3021 57),(R Z7596 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z4474,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1752,Z5460,Z1752,Z1752⟩,⟨(R (R u109 Z2344 109) u125 125),Z6921,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3425,Z7776,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1092,(R Z4917 u84 84),Z1092,Z1092⟩,⟨Z1945,Z5732,Z1945,Z1945⟩,⟨Z2605,Z7164,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z328 71),Z3875,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1316 90),(R Z5067 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u120 Z2072 120),Z6737,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z2803 126),(R Z7356 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z4216,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u63 Z1572 63),Z5249,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2237,Z6850,Z2237,Z2237⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7644 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4528,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,Z5501,Z1771,Z1771⟩,⟨(R u126 Z2388 126),Z6981,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,Z7822,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3756,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1128 u94 94),Z4960,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1971,Z5769,Z1971,Z1971⟩,⟨(R u116 Z2648 116),(R Z7217 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3955,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,(R Z5113 u84 84),Z1369,Z1369⟩,⟨Z2136,Z6757,Z2136,Z2136⟩,⟨(R u120 Z2855 120),Z7503,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R Z674 u16 16),Z4322,(R Z674 u16 16),(R Z674 u16 16)⟩,⟨(R u1 Z1663 1),Z5272,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2254,Z6874,Z2254,Z2254⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7699,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z913 u84 84),Z4571,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1815,Z5544,Z1815,Z1815⟩,⟨(R Z2452 u127 127),Z7017,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4655,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1851,Z5661,Z1851,Z1851⟩,⟨(R u57 Z2509 57),Z7103,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z247,Z3803,Z247,Z247⟩,⟨(R u71 Z1174 71),Z5007,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z5843,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2725,Z7258,Z2725,Z2725⟩⟩,⟨⟨(R u65 Z431 65),(R Z4131 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1427 96),(R Z5158 u84 84),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2189,(R Z6808 u28 28),Z2189,Z2189⟩,⟨(R u121 Z2956 121),Z7574,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4388,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,Z5429,Z1726,Z1726⟩,⟨(R Z2290 u76 76),Z6903,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3375,(R Z7749 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,Z4704,Z1072,Z1072⟩,⟨(R Z1897 u45 45),Z5698,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2560,Z7145,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3854,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,Z5042,Z1235,Z1235⟩,⟨Z2052,Z6717,Z2052,Z2052⟩,⟨(R Z2767 u125 125),Z7309,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z535,(R Z4176 u84 84),Z535,Z535⟩,⟨(R (R Z1496 u94 94) u125 125),Z5217,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2222,Z6833,Z2222,Z2222⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7607,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4486,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1757,Z5467,Z1757,Z1757⟩,⟨Z2348,(R Z6949 u28 28),Z2348,Z2348⟩,⟨Z3437,Z7784,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,Z4925,Z1103,Z1103⟩,⟨Z1951,Z5738,Z1951,Z1951⟩,⟨Z2632,Z7181,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),Z3879,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5088 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2078,Z6741,Z2078,Z2078⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7370,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z625 u45 45),Z4230,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u96 Z1582 96),Z5254,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2241,Z6857,Z2241,Z2241⟩,⟨(R u116 Z3105 116),Z7660,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z859,Z4537,Z859,Z859⟩,⟨Z1788,Z5523,Z1788,Z1788⟩,⟨(R u126 Z2394 126),Z6988,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3491,Z7827,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z164,Z3760,Z164,Z164⟩,⟨(R u7 Z1137 7),Z4969,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1975,Z5775,Z1975,Z1975⟩,⟨Z2656,Z7223,Z2656,Z2656⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4064,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1375,(R Z5131 u84 84),Z1375,Z1375⟩,⟨Z2160,Z6767,Z2160,Z2160⟩,⟨(R u120 Z2908 120),Z7513,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z678 u16 16),Z4334,(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u1 Z1675 1),Z5279,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u12 Z2258 12),Z6880,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3319,Z7708,Z3319,Z3319⟩⟩,⟨⟨Z938,Z4583,Z938,Z938⟩,⟨Z1819,Z5552,Z1819,Z1819⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7043 u28 28),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z956,Z4602,Z956,Z956⟩,⟨Z1827,Z5572,Z1827,Z1827⟩,⟨Z2482,Z7061,Z2482,Z2482⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3776,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z4977,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z5796,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2695 116),Z7241,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4084,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1385,(R Z5139 u84 84),Z1385,Z1385⟩,⟨Z2169,Z6794,Z2169,Z2169⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7523 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z685,Z4347,Z685,Z685⟩,⟨(R u65 Z1698 65),Z5293,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2269,Z6889,Z2269,Z2269⟩,⟨Z3328,Z7727,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,Z4667,Z1047,Z1047⟩,⟨(R u116 Z1858 116),Z5670,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2522 57),Z7121,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z285,Z3818,Z285,Z285⟩,⟨Z1194,Z5016,Z1194,Z1194⟩,⟨(R u71 Z2022 71),Z5864,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2741 u61 61),Z7266,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4146 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1464,(R Z5176 u84 84),Z1464,Z1464⟩,⟨Z2202,Z6813,Z2202,Z2202⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7588 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4404,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1739,Z5448,Z1739,Z1739⟩,⟨(R u109 Z2323 109),Z6908,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3384,(R Z7759 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z4907 u84 84),Z1077,Z1077⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨Z2585,Z7153,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z320 71),Z3862,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5058 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u120 Z2059 120),Z6724,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u62 Z2777 62),Z7328,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z545,Z4200,Z545,Z545⟩,⟨(R u62 Z1510 62),Z5226,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2228,(R Z6842 u28 28),Z2228,Z2228⟩,⟨(R u121 Z3047 121),Z7623,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4498,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,Z5479,Z1762,Z1762⟩,⟨(R u62 Z2367 62),(R Z6961 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3446,Z7800,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,Z4933,Z1115,Z1115⟩,⟨Z1959,Z5748,Z1959,Z1959⟩,⟨(R u116 Z2640 116),Z7204,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3884,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R Z5096 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z6747,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2825,Z7489,Z2825,Z2825⟩⟩,⟨⟨(R u109 Z638 109),Z4238,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1605 u127 127),Z5262,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2247,Z6863,Z2247,Z2247⟩,⟨(R u62 Z3192 62),Z7674,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z885 u26 26),Z4554,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1796,Z5532,Z1796,Z1796⟩,⟨(R u63 Z2411 63),Z7003,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3574,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z4614,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1836,Z5579,Z1836,Z1836⟩,⟨(R u80 Z2489 80),Z7088,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3783,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z4995,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z5805,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7248 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4100,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R Z5144 u84 84),Z1389,Z1389⟩,⟨Z2177,Z6798,Z2177,Z2177⟩,⟨(R u57 Z2939 57),Z7542,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z696,Z4361,Z696,Z696⟩,⟨(R u65 Z1704 65),Z5299,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2274,Z6893,Z2274,Z2274⟩,⟨Z3341,(R Z7738 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1054,Z4679,Z1054,Z1054⟩,⟨(R u116 Z1863 116),Z5678,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2542 121),(R Z7129 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,⟨(R (R Z1207 u32 32) u56 56),Z5023,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2031,Z6053,Z2031,Z2031⟩,⟨Z2749,Z7273,Z2749,Z2749⟩⟩,⟨⟨(R Z488 u76 76),(R Z4156 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1472 u61 61),(R Z5185 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2212,Z6821,Z2212,Z2212⟩,⟨Z3018,(R Z7592 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z748 71),Z4415,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,Z5457,Z1746,Z1746⟩,⟨(R u109 Z2336 109),Z6912,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3390,Z7771,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3675,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z4914 u84 84),Z1082,Z1082⟩,⟨Z1936,Z5719,Z1936,Z1936⟩,⟨(R u116 Z2598 116),Z7158,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3868,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R Z5063 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2068 120),Z6731,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u62 Z2790 62),Z7337,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u12 Z561 12),Z4211,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u63 Z1566 63),Z5233,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2234,(R Z6847 u28 28),Z2234,Z2234⟩,⟨(R u121 Z3060 121),Z7637,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4516,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1766,Z5494,Z1766,Z1766⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6976,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3452,Z7812,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3722,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u94 94),Z4955,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1965,Z5757,Z1965,Z1965⟩,⟨(R u116 Z2645 116),Z7210,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3915,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),(R Z5105 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2125 121),(R Z6754 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2848 u56 56),Z7495,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z652,Z4247,Z652,Z652⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5268,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u12 Z2251 12),Z6868,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7693 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u90 Z908 90),Z4567,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1808,Z5538,Z1808,Z1808⟩,⟨Z2432,Z7011,Z2432,Z2432⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,Z4651,Z976,Z976⟩,⟨Z1848,Z5656,Z1848,Z1848⟩,⟨(R u80 Z2498 80),Z7100,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3789,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),Z5002,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z5838,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7252 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4116,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5151 u84 84),Z1393,Z1393⟩,⟨(R Z2186 u122 122),Z6802,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2947 57),Z7567,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4380,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,Z5308,Z1720,Z1720⟩,⟨Z2282,Z6897,Z2282,Z2282⟩,⟨Z3359,(R Z7743 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨Z1064,Z4695,Z1064,Z1064⟩,⟨(R Z1893 u45 45),Z5691,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2550 121),(R Z7133 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z297,Z3839,Z297,Z297⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5037,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2045,Z6245,Z2045,Z2045⟩,⟨Z2761,Z7279,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z500 12),(R Z4168 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1487,Z5211,Z1487,Z1487⟩,⟨Z2219,(R Z6829 u28 28),Z2219,Z2219⟩,⟨(R u57 Z3022 57),Z7599,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4476,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1753,Z5462,Z1753,Z1753⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6922 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3427,Z7778,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,(R Z4919 u84 84),Z1098,Z1098⟩,⟨Z1946,Z5733,Z1946,Z1946⟩,⟨(R Z2611 u122 122),Z7167,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z3876,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1317 90),(R Z5068 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u120 Z2073 120),(R Z6738 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z2806 126),(R Z7357 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z599,Z4220,Z599,Z599⟩,⟨(R Z1574 u32 32),Z5251,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2238,Z6851,Z2238,Z2238⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7646 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z853 65),Z4531,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,Z5504,Z1773,Z1773⟩,⟨(R u126 Z2390 126),Z6983,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3458,Z7823,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3757,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1129,Z4964,Z1129,Z1129⟩,⟨Z1972,Z5770,Z1972,Z1972⟩,⟨(R u116 Z2649 116),Z7220,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4050 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1370,(R Z5127 u84 84),Z1370,Z1370⟩,⟨Z2145,Z6758,Z2145,Z2145⟩,⟨(R u120 Z2858 120),Z7506,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z675 u16 16),Z4328,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u1 Z1666 1),Z5273,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u12 Z2255 12),Z6875,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7701,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z917,Z4575,Z917,Z917⟩,⟨Z1816,Z5545,Z1816,Z1816⟩,⟨Z2454,Z7018,Z2454,Z2454⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z4658,Z1023,Z1023⟩,⟨(R u116 Z1852 116),Z5663,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2512 57),(R Z7108 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z267,Z3805,Z267,Z267⟩,⟨(R u71 Z1175 71),Z5008,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5845,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2726,Z7259,Z2726,Z2726⟩⟩,⟨⟨Z436,(R Z4132 u84 84),Z436,Z436⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5159 u84 84),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2194,Z6809,Z2194,Z2194⟩,⟨(R u121 Z2957 121),(R Z7578 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4396,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z5443,Z1729,Z1729⟩,⟨(R Z2291 u76 76),Z6904,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3376,(R Z7750 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,Z4715,Z1073,Z1073⟩,⟨Z1903,Z5703,Z1903,Z1903⟩,⟨Z2579,Z7146,Z2579,Z2579⟩⟩,⟨⟨(R u7 Z315 7),Z3858,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z5043,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2053 u56 56),Z6719,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z2769 u125 125),Z7314,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4182 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5220,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2223,Z6834,Z2223,Z2223⟩,⟨(R u57 Z3032 57),Z7608,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4488,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1758,Z5468,Z1758,Z1758⟩,⟨(R u62 Z2360 62),Z6950,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3439,Z7791,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,⟨Z1106,Z4926,Z1106,Z1106⟩,⟨Z1952,Z5739,Z1952,Z1952⟩,⟨Z2633,Z7182,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z333 71),Z3880,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5090 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7372,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z628,Z4231,Z628,Z628⟩,⟨(R u96 Z1584 96),Z5256,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2242,Z6858,Z2242,Z2242⟩,⟨(R u116 Z3117 116),Z7661,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z864,Z4539,Z864,Z864⟩,⟨Z1789,Z5525,Z1789,Z1789⟩,⟨Z2401,(R Z6993 u28 28),Z2401,Z2401⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3762,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z4972,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1976,Z5777,Z1976,Z1976⟩,⟨Z2658,Z7227,Z2658,Z2658⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4068,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1376,(R Z5132 u84 84),Z1376,Z1376⟩,⟨Z2161,(R Z6769 u28 28),Z2161,Z2161⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7515,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u80 Z679 80),Z4336,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1689 65),Z5280,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2259,Z6884,Z2259,Z2259⟩,⟨Z3320,Z7713,Z3320,Z3320⟩⟩,⟨⟨Z940,Z4584,Z940,Z940⟩,⟨Z1820,Z5557,Z1820,Z1820⟩,⟨(R (R Z2478 u16 16) u64 64),Z7044,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3548,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z4603,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1829,Z5573,Z1829,Z1829⟩,⟨(R u80 Z2484 80),Z7062,(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3778,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z4991,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5798,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7242,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4088,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R Z5141 u84 84),Z1386,Z1386⟩,⟨Z2171,Z6795,Z2171,Z2171⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7527 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u80 Z689 80),Z4348,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1700 65),Z5294,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2270,Z6890,Z2270,Z2270⟩,⟨Z3333,Z7729,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,Z4668,Z1049,Z1049⟩,⟨Z1859,Z5673,Z1859,Z1859⟩,⟨(R u121 Z2535 121),Z7122,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z286,Z3821,Z286,Z286⟩,⟨(R Z1203 u32 32),Z5017,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u71 Z2023 71),Z5957,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2743 u61 61),Z7267,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4150 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1469 u61 61),(R Z5178 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2204,Z6814,Z2204,Z2204⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7589 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4408,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,Z5450,Z1740,Z1740⟩,⟨(R u109 Z2325 109),Z6909,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,(R Z7760 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1078,(R Z4909 u84 84),Z1078,Z1078⟩,⟨Z1925,Z5713,Z1925,Z1925⟩,⟨(R Z2586 u52 52),Z7154,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3863,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5059 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2061,Z6725,Z2061,Z2061⟩,⟨(R u62 Z2780 62),Z7332,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u12 Z548 12),Z4206,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u62 Z1520 62),Z5229,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2230,(R Z6843 u28 28),Z2230,Z2230⟩,⟨(R u121 Z3048 121),Z7627,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z833,Z4506,Z833,Z833⟩,⟨Z1763,Z5488,Z1763,Z1763⟩,⟨(R u62 Z2368 62),Z6965,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3447,Z7802,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,Z4935,Z1118,Z1118⟩,⟨Z1960,Z5754,Z1960,Z1960⟩,⟨(R u116 Z2642 116),(R Z7205 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3885,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,(R Z5098 u84 84),Z1355,Z1355⟩,⟨(R u121 Z2119 121),Z6750,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2836 63),(R Z7491 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u109 Z641 109),Z4239,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u96 Z1637 96),Z5263,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2248,Z6864,Z2248,Z2248⟩,⟨(R u62 Z3193 62),Z7675,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z895 90),Z4556,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1797,Z5535,Z1797,Z1797⟩,⟨(R Z2423 u45 45),Z7005,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z4615,Z969,Z969⟩,⟨Z1845,Z5582,Z1845,Z1845⟩,⟨Z2491,Z7090,Z2491,Z2491⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3784,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z4996,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z5807,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7249 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4103,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R Z5146 u84 84),Z1390,Z1390⟩,⟨Z2180,Z6799,Z2180,Z2180⟩,⟨(R u57 Z2940 57),Z7547,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4362,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1706,Z5301,Z1706,Z1706⟩,⟨Z2276,Z6894,Z2276,Z2276⟩,⟨Z3351,(R Z7740 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,Z4680,Z1056,Z1056⟩,⟨(R u116 Z1864 116),Z5687,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2544 121),(R Z7130 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z294,Z3830,Z294,Z294⟩,⟨(R u120 Z1212 120),Z5024,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2032,(R Z6061 u28 28),Z2032,Z2032⟩,⟨Z2755,Z7274,Z2755,Z2755⟩⟩,⟨⟨Z493,(R Z4162 u84 84),Z493,Z493⟩,⟨(R Z1473 u61 61),(R Z5188 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2213,Z6822,Z2213,Z2213⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7593 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z749 71),Z4470,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1749,Z5458,Z1749,Z1749⟩,⟨(R u109 Z2339 109),Z6913,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3422,Z7772,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3677,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z4915 u84 84),Z1088,Z1088⟩,⟨Z1937,Z5721,Z1937,Z1937⟩,⟨(R u116 Z2599 116),Z7159,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3873,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R Z5064 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2069,Z6734,Z2069,Z2069⟩,⟨(R u62 Z2792 62),Z7347,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z4212,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R u63 Z1569 63),Z5247,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2235,Z6848,Z2235,Z2235⟩,⟨(R Z3069 u127 127),Z7639,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z847 65),Z4520,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z5497,Z1768,Z1768⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6977,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3454,Z7814,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,⟨(R Z1126 u94 94),Z4956,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1968,Z5759,Z1968,Z1968⟩,⟨(R u116 Z2646 116),Z7211,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3939,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1364 u28 28),(R Z5108 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6755,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u120 Z2852 120),Z7497,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z657,Z4248,Z657,Z657⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5270,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R u12 Z2252 12),Z6869,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 Z3231 63),(R Z7696 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z909,Z4568,Z909,Z909⟩,⟨Z1813,Z5540,Z1813,Z1813⟩,⟨(R u109 Z2438 109),Z7012,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,Z4652,Z982,Z982⟩,⟨Z1849,Z5657,Z1849,Z1849⟩,⟨(R Z2501 u128 128),Z7101,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3792,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),Z5005,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z5839,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,(R Z7253 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z428 65),(R Z4124 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5152 u84 84),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R Z2187 u122 122),Z6805,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7568 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z720 7),Z4382,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5419,Z1723,Z1723⟩,⟨Z2285,Z6898,Z2285,Z2285⟩,⟨Z3372,(R Z7744 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1067,Z4702,Z1067,Z1067⟩,⟨Z1894,Z5694,Z1894,Z1894⟩,⟨(R u121 Z2551 121),Z7139,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z298,Z3840,Z298,Z298⟩,⟨(R u120 Z1224 120),Z5038,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2048,Z6713,Z2048,Z2048⟩,⟨Z2764,Z7283,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z503 12),(R Z4170 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1490,Z5212,Z1490,Z1490⟩,⟨Z2220,Z6831,Z2220,Z2220⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7601,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),Z4478,(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1755,Z5464,Z1755,Z1755⟩,⟨(R (R u109 Z2346 109) u125 125),Z6926,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3430,Z7779,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,Z4922,Z1101,Z1101⟩,⟨Z1948,Z5734,Z1948,Z1948⟩,⟨Z2613,Z7176,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z330 71),Z3877,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1322 90),(R Z5069 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u120 Z2075 120),Z6739,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z2807 126),Z7364,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z620,Z4226,Z620,Z620⟩,⟨(R u96 Z1580 96),Z5252,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2239,Z6852,Z2239,Z2239⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7647 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z4532,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1777,Z5521,Z1777,Z1777⟩,⟨(R u126 Z2391 126),Z6986,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3477,Z7824,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3758,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1132 7),Z4967,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1973,Z5772,Z1973,Z1973⟩,⟨Z2651,Z7221,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z366 71),(R Z4052 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,(R Z5128 u84 84),Z1372,Z1372⟩,⟨Z2157,Z6759,Z2157,Z2157⟩,⟨(R Z2877 u127 127),Z7508,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z676 u16 16),Z4330,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u1 Z1672 1),Z5275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2256,Z6877,Z2256,Z2256⟩,⟨Z3317,Z7705,Z3317,Z3317⟩⟩,⟨⟨Z919,Z4576,Z919,Z919⟩,⟨Z1817,Z5546,Z1817,Z1817⟩,⟨Z2459,Z7022,Z2459,Z2459⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z4660,Z1032,Z1032⟩,⟨(R u116 Z1854 116),Z5665,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2515 57),Z7111,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z268,Z3806,Z268,Z268⟩,⟨Z1177,Z5010,Z1177,Z1177⟩,⟨(R u71 Z2018 71),Z5848,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2729,Z7261,Z2729,Z2729⟩⟩,⟨⟨Z440,(R Z4134 u84 84),Z440,Z440⟩,⟨Z1447,(R Z5163 u84 84),Z1447,Z1447⟩,⟨Z2196,Z6810,Z2196,Z2196⟩,⟨(R u121 Z2961 121),Z7581,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4399,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1732,Z5444,Z1732,Z1732⟩,⟨(R Z2292 u76 76),Z6905,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3378,(R Z7751 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,Z4716,Z1074,Z1074⟩,⟨(R u109 Z1905 109),Z5708,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2581 u52 52),Z7147,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3859,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),Z5045,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2054 u56 56),Z6720,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z2770 u125 125),Z7320,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4183 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5223,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2224,Z6835,Z2224,Z2224⟩,⟨(R u57 Z3033 57),Z7613,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z811,Z4490,Z811,Z811⟩,⟨Z1759,Z5471,Z1759,Z1759⟩,⟨(R u62 Z2362 62),Z6951,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3441,Z7797,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z4927,Z1108,Z1108⟩,⟨Z1954,Z5741,Z1954,Z1954⟩,⟨(R Z2634 u52 52),Z7184,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5091 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u57 Z2086 57),Z6743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2815 126),Z7377,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u109 Z629 109),Z4232,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u96 Z1585 96),Z5258,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2243,Z6859,Z2243,Z2243⟩,⟨(R (R Z3120 u122 122) u128 128),Z7667,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z868,Z4540,Z868,Z868⟩,⟨Z1790,Z5526,Z1790,Z1790⟩,⟨(R u63 Z2407 63),(R Z6995 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3500⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3763,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),Z4973,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z5779,Z1977,Z1977⟩,⟨Z2659,Z7232,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z370 71),Z4074,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1377,(R Z5134 u84 84),Z1377,Z1377⟩,⟨Z2162,Z6772,Z2162,Z2162⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7516,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u80 Z680 80),Z4342,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1692 65),Z5281,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u12 Z2260 12),Z6885,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3321,Z7714,Z3321,Z3321⟩⟩,⟨⟨Z941,Z4594,Z941,Z941⟩,⟨Z1822,Z5566,Z1822,Z1822⟩,⟨(R (R Z2479 u16 16) u64 64),Z7046,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36422 ok36422)
