import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s19893 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822284264148849655836) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 828744803935240200) (lf 2885984291) (lf 2885984291)) (lf 1531272257522516036) (lf 3309863)) (node (node (lf 95118293082253) (lf 981879282807177260) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 7969714097152671875092) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14832803997) (lf 3441009)) (node (node (lf 117108257235091) (lf 1008926169741606964) (lf 117108257235091) (lf 117108257235091)) (node (lf 12013887643) (lf 8191237162221244547104) (lf 12013887643) (lf 12013887643)) (lf 1630363545429098570) (lf 116557561364532)) (node (node (lf 18143888236565) (lf 8265123235300205346880) (lf 18143888236565) (lf 18143888236565)) (lf 6912860231) (lf 1933532) (lf 774702706844860440))) (node (node (node (lf 1597587) (lf 981870487519576092) (lf 1597587) (lf 1597587)) (node (lf 1417381) (lf 936839991085285384) (lf 1417381) (lf 1417381)) (lf 14967054535) (lf 3424567)) (node (node (lf 1302667) (lf 981879284820557868) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 7969885233938512265236) (lf 11745452199) (lf 11745452199)) (lf 14967070927) (lf 3416479)) (node (node (lf 10256524826167014998022) (lf 128650914381876) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575607) (lf 909828290939273254) (lf 12953575607) (lf 12953575607)) (lf 1957999) (lf 1053942375476805643)) (node (node (lf 990879889489084556) (lf 1144019866925072448) (lf 990879889489084556) (lf 990879889489084556)) (lf 129206509461699) (lf 3260675) (lf 864774698855563288))) (node (node (node (lf 11074117765) (lf 1144000075715706908) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 972891877848842248) (lf 12416491657) (lf 12416491657)) (lf 53332287332377) (lf 3440973)) (node (node (lf 3288604689) (lf 100060658843700) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 972878684648833046) (lf 1466419) (lf 1466419)) (lf 123710025113761) (lf 774702707851493400)) (node (node (lf 48930482233365) (lf 8634031089679745056822) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362477601) (lf 1071971072335527984) (lf 4362477601) (lf 4362477601)) (lf 1144045712696787118) (lf 116556286296075)) (node (node (lf 10671579287) (lf 1053958869091172436) (lf 10671579287) (lf 10671579287)) (lf 7449731143) (lf 3162383) (lf 83570937610264))) (node (node (node (lf 684626317392527492) (lf 8043600165833586163756) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1417261) (lf 828759097855049740) (lf 1417261) (lf 1417261)) (lf 1558297154224275530) (lf 3375457)) (node (node (lf 10403094675) (lf 105561169854516) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 7969732118148251156512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1859781) (lf 85768752300043)) (node (node (lf 6789122479188201341064) (lf 1144014369366868022) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14161584323) (lf 936857587298123844) (lf 14161584323) (lf 14161584323)) (lf 135255098540210) (lf 139646433427467)) (node (node (lf 123708011454623) (lf 139646433427568) (lf 123708011454623) (lf 123708011454623)) (lf 123159329751184) (lf 3490073) (lf 864776894657495068)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8633941003393546321948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 5903651732698609958920) (lf 6644097059) (lf 6644097059)) (lf 119311307530389) (lf 3309867)) (node (node (lf 774698310208405636) (lf 94565516804140) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 936845489448812564) (lf 3288719399) (lf 3288719399)) (lf 53332690034719) (lf 3391859)) (node (node (lf 117108257235077) (lf 119854821228596) (lf 117108257235077) (lf 117108257235077)) (node (lf 11946770586) (lf 828753601907441700) (lf 11946770586) (lf 11946770586)) (lf 131407546245291) (lf 9328967732)) (node (node (lf 18143888187405) (lf 8634085138372831739968) (lf 18143888187405) (lf 18143888187405)) (lf 5973270597) (lf 1720444884563640382) (lf 954846689523826712))) (node (node (node (lf 1409359877) (lf 1008892085283848220) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 936845488643506184) (lf 56628540203047) (lf 56628540203047)) (lf 16577667223) (lf 3309887)) (node (node (lf 1433735) (lf 1008900882584829996) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 999913476418420756) (lf 16040452263) (lf 16040452263)) (lf 9371954918371161129118) (lf 3441023)) (node (node (lf 10268893331) (lf 139646433427508) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117047) (lf 1071957877524906022) (lf 140200686117047) (lf 140200686117047)) (lf 69826572574799) (lf 954868683447631936)) (node (node (lf 2214846487) (lf 1053962166686400588) (lf 2214846487) (lf 2214846487)) (lf 1053955576127045770) (lf 3547567) (lf 8043735262827291246616))) (node (node (node (lf 7231862348606289805445) (lf 94563100688428) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450121) (lf 936830095748923404) (lf 1450121) (lf 1450121)) (lf 8120967257) (lf 3391829)) (node (node (lf 14026940557) (lf 100062403674164) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 936857584211116054) (lf 12282388627) (lf 12282388627)) (lf 123709622460577) (lf 83571944030232)) (node (node (lf 88520954929301) (lf 8634058111277509328950) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115624272048) (lf 114362364133444) (lf 106115624272048) (lf 106115624272048)) (lf 974947) (lf 123152148201483)) (node (node (lf 14966579351) (lf 1053962167626055770) (lf 14966579351) (lf 14966579351)) (lf 14966989007) (lf 3293455) (lf 6715389547731715719196))) (node (node (node (lf 352267) (lf 819749698234925100) (lf 352267) (lf 352267)) (node (lf 3288703013) (lf 972891878117277708) (lf 3288703013) (lf 3288703013)) (lf 122610245066955) (lf 3490145)) (node (node (lf 14161240211) (lf 123151745384500) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 7969741125347505913888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1613989) (lf 85770967646236)) (node (node (lf 7969822190145161576584) (lf 1008911876090331200) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15235342531) (lf 936859786455629894) (lf 15235342531) (lf 15235342531)) (lf 8121147447) (lf 7822122132363240767512)) (node (node (lf 106113677893777) (lf 7969624018563054534664) (lf 106113677893777) (lf 106113677893777)) (lf 5704933395) (lf 3178785) (lf 1008892084880834588)))) (node (node (node (node (lf 1335429) (lf 85768752693276) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 7231844327605877866504) (lf 15235113123) (lf 15235113123)) (lf 119311307415701) (lf 3260721)) (node (node (lf 385031) (lf 8265096202707324796972) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 999900282278887444) (lf 4228243499) (lf 4228243499)) (lf 12913288357932668928030) (lf 3408249)) (node (node (lf 954848893111279762) (lf 123152819290164) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 434221) (lf 936857585150640164) (lf 434221) (lf 434221)) (lf 131407411765419) (lf 9060679732)) (node (node (lf 121506840682651) (lf 105560633294912) (lf 121506840682651) (lf 121506840682651)) (lf 180325813108804) (lf 140204243271870) (lf 1053925882802372632))) (node (node (node (lf 2483200005) (lf 1053928081826037788) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 114361558433800) (lf 819750800901554310) (lf 819750800901554310)) (lf 999917878626533526) (lf 3260743)) (node (node (lf 1695919) (lf 1144008871808647212) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 828750302432985110) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1585320401457315872) (lf 85770966892555)) (node (node (lf 1253401) (lf 8265006136212335362102) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 1071971071664439334) (lf 12819292319) (lf 12819292319)) (lf 69826438324271) (lf 1053947875249963072)) (node (node (lf 4228112411) (lf 139646433280076) (lf 4228112411) (lf 4228112411)) (lf 42336231399437) (lf 3227913) (lf 954846691403137048))) (node (node (node (lf 319495) (lf 94564845518892) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 7305604284502109274124) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 15101272277) (lf 3359067)) (node (node (lf 14027071633) (lf 1144014369366392884) (lf 14027071633) (lf 14027071633)) (node (lf 1387137825643986964) (lf 1071971070590697494) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1013430876934635680) (lf 83571944390680)) (node (node (lf 119307817394327) (lf 1008906379606097974) (lf 119307817394327) (lf 119307817394327)) (node (lf 1597507) (lf 972886383511928902) (lf 1597507) (lf 1597507)) (lf 679987) (lf 1144037459715145824)) (node (node (lf 53328528744465) (lf 1144037459110969440) (lf 53328528744465) (lf 53328528744465)) (lf 16040714443) (lf 3293461) (lf 8043555121041219354652))) (node (node (node (lf 1400971) (lf 8043645201829859950636) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 936831195797438484) (lf 97318390292621) (lf 97318390292621)) (lf 999920078253867162) (lf 3457383)) (node (node (lf 29139004497941) (lf 139646433067060) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526455) (lf 7969786161343779700768) (lf 12953526455) (lf 12953526455)) (lf 65428391780423) (lf 981879282806915079)) (node (node (lf 85232590831888008332066826) (lf 1144019866924712000) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5704818755) (lf 999913480042299466) (lf 5704818755) (lf 5704818755)) (lf 2089207) (lf 702645112269930520)) (node (node (lf 123708011454617) (lf 828743704423596040) (lf 123708011454617) (lf 123708011454617)) (lf 14295916691) (lf 3178789) (lf 85769960456220)))) (node (node (node (node (lf 1597575) (lf 954848889755303964) (lf 1597575) (lf 1597575)) (node (lf 1315075282931302404) (lf 8191075019440519381000) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 972894631594852500) (lf 3473717)) (node (node (lf 1187975) (lf 9371900847131911159852) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 936856484565254164) (lf 7449600047) (lf 7449600047)) (lf 15101321423) (lf 3506553)) (node (node (lf 1237015) (lf 7517028404) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 828759099599880230) (lf 1564735) (lf 1564735)) (lf 1062978719843958954) (lf 864791193341919286)) (node (node (lf 121506840682637) (lf 1053947873974894656) (lf 121506840682637) (lf 121506840682637)) (lf 58829979623499) (lf 3162371) (lf 7084369463003828371480))) (node (node (node (lf 10000343173) (lf 1053928082228723740) (lf 10000343173) (lf 10000343173)) (node (lf 1368201) (lf 936856483759947784) (lf 1368201) (lf 1368201)) (lf 1108007568218308758) (lf 3162443)) (node (node (lf 2214731789) (lf 94566053969964) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 828753600967917590) (lf 11879686289) (lf 11879686289)) (lf 123710025212113) (lf 123154362793995)) (node (node (lf 18143619768329) (lf 100063611813942) (lf 18143619768329) (lf 18143619768329)) (node (lf 9371810785588483047582) (lf 936856486444302384) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 139654017663150) (lf 8053686283)) (node (node (lf 10805829787) (lf 8634085149367948017748) (lf 10805829787) (lf 10805829787)) (lf 182524098150412) (lf 3195149) (lf 1008889886260592664))) (node (node (node (lf 1368199) (lf 1144008871808237612) (lf 1368199) (lf 1368199)) (node (lf 15772000427) (lf 936836692818788364) (lf 15772000427) (lf 15772000427)) (lf 123159866671256) (lf 3490139)) (node (node (lf 1812127763) (lf 1008911876090232884) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 828753601236353050) (lf 34638307581975) (lf 34638307581975)) (lf 1859779) (lf 85770967089180)) (node (node (lf 119307280490633) (lf 1144014369366786102) (lf 119307280490633) (lf 119307280490633)) (node (lf 5570617411) (lf 122059750834270) (lf 5570617411) (lf 5570617411)) (lf 2023603) (lf 139646433280011)) (node (node (lf 87046201075363972919787536) (lf 8053981286) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 15034097870) (lf 3277079) (lf 774704905331245084))) (node (node (node (lf 42334217805837) (lf 864785693971841068) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 6493974571253223391252) (lf 130303739076749) (lf 130303739076749)) (lf 14832853205) (lf 3506539)) (node (node (lf 46732801122309) (lf 1053958868151468084) (lf 46732801122309) (lf 46732801122309)) (node (lf 105565532897432) (lf 972878685319921696) (lf 105565532897432) (lf 105565532897432)) (lf 13208400242012121219110) (lf 94566053412875)) (node (node (lf 14698127515) (lf 8634031095177303195712) (lf 14698127515) (lf 14698127515)) (node (lf 14295801989) (lf 1071978771064406110) (lf 14295801989) (lf 14295801989)) (lf 25233924214) (lf 7084324427007554584600)) (node (node (lf 8265006124671624773776) (lf 7969660047360073564168) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 14698569923) (lf 3309861) (lf 8043600157037493141532))))) (node (node (node (node (node (lf 286725) (lf 8043645193033766928412) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 7305586267904576503816) (lf 3422855203) (lf 3422855203)) (lf 1531272257522515988) (lf 3162411)) (node (node (lf 95118293049477) (lf 1008900880974053420) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 936838892378947604) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1008927827197329564) (lf 3457393)) (node (node (lf 117108525670547) (lf 119853613269044) (lf 117108525670547) (lf 117108525670547)) (node (lf 12752142506) (lf 8781532972581023940640) (lf 12752142506) (lf 12752142506)) (lf 1630363545429098538) (lf 119852807651339)) (node (node (lf 18143888236557) (lf 981890279399964736) (lf 18143888236557) (lf 18143888236557)) (lf 12027736546106338197510) (lf 2089087) (lf 9371720692151699734552))) (node (node (node (lf 1597603) (lf 8634058096983858167836) (lf 1597603) (lf 1597603)) (node (lf 1351813) (lf 7969741112153366380552) (lf 1351813) (lf 1351813)) (lf 16577716441) (lf 3522871)) (node (node (lf 1433739) (lf 9371927868729675431980) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 8191246162823429537812) (lf 12819226795) (lf 12819226795)) (lf 17114587355) (lf 3359103)) (node (node (lf 10256632915856673923078) (lf 1144042956669141044) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953575599) (lf 114361558679590) (lf 12953575599) (lf 12953575599)) (lf 62129856929895) (lf 100063611633675)) (node (node (lf 990878240020267148) (lf 1053958868151468108) (lf 990878240020267148) (lf 990878240020267148)) (lf 129207314800843) (lf 3318163) (lf 83570400526360))) (node (node (node (lf 13221601413) (lf 1144000075715772444) (lf 13221601413) (lf 13221601413)) (node (lf 1515685) (lf 999913475613114376) (lf 1515685) (lf 1515685)) (lf 8120901717) (lf 3457357)) (node (node (lf 9731940489) (lf 954863182198259764) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 936856484699471894) (lf 3691421747) (lf 3691421747)) (lf 123709890961617) (lf 83566373568519)) (node (node (lf 48929945329673) (lf 954863184077553718) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389089) (lf 114361961480254) (lf 106115691389089) (lf 106115691389089)) (lf 24696987758) (lf 119853613269003)) (node (node (lf 12819095707) (lf 116556286525524) (lf 12819095707) (lf 12819095707)) (lf 7449862223) (lf 3211535) (lf 1053925883742339096))) (node (node (node (lf 1138699) (lf 8264961094718503436332) (lf 1138699) (lf 1138699)) (node (lf 3288703019) (lf 114361558466572) (lf 3288703019) (lf 3288703019)) (lf 1558297154224275482) (lf 3408225)) (node (node (lf 14161191059) (lf 1144019866924613684) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 828753601639006240) (lf 105015777091735) (lf 105015777091735)) (lf 15235326117) (lf 1053928081825431559)) (node (node (lf 7969714099905612644488) (lf 1144014369366933558) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15235326147) (lf 972891881875374148) (lf 15235326147) (lf 15235326147)) (lf 2023543) (lf 6346382606463792283672)) (node (node (lf 88521223381137) (lf 5682227753418909384712) (lf 88521223381137) (lf 88521223381137)) (lf 15034097808) (lf 3195163) (lf 85767007666204)))) (node (node (node (node (lf 1106053) (lf 864776897878818844) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 936833394015420424) (lf 11476967587) (lf 11476967587)) (lf 117112149942421) (lf 3178801)) (node (node (lf 774704907278172292) (lf 94566053675052) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228259887) (lf 855785094202769428) (lf 4228259887) (lf 4228259887)) (lf 69825498701903) (lf 3424627)) (node (node (lf 117108525670533) (lf 1144034160575987764) (lf 117108525670533) (lf 117108525670533)) (node (lf 532533) (lf 114361558663204) (lf 532533) (lf 532533)) (lf 130307900137643) (lf 128651921014836)) (node (node (lf 2214830101) (lf 1008911877164236864) (lf 2214830101) (lf 2214830101)) (lf 4765294601) (lf 1720444884563509310) (lf 981868287690702872))) (node (node (node (lf 2483101701) (lf 1008892085954936860) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 7969786148149640167432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 14967005335) (lf 3350935)) (node (node (lf 1695879) (lf 9371954890327439704108) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 1071971070456479764) (lf 16040583343) (lf 16040583343)) (lf 1843297) (lf 3473791)) (node (node (lf 12282175639) (lf 864791189114060854) (lf 12282175639) (lf 12282175639)) (node (lf 140200686117039) (lf 936856485773213734) (lf 140200686117039) (lf 140200686117039)) (lf 69826572574767) (lf 105559961894923)) (node (node (lf 4228128799) (lf 119854284357708) (lf 4228128799) (lf 4228128799)) (lf 1053962173398212746) (lf 3383707) (lf 8265096191712208519192))) (node (node (node (lf 1105927) (lf 954857684640104492) (lf 1105927) (lf 1105927)) (node (lf 828759099600830600) (lf 7969660049559096819724) (lf 828759099600830600) (lf 828759099600830600)) (lf 6510288921) (lf 3424597)) (node (node (lf 10805715081) (lf 1053942375476805684) (lf 10805715081) (lf 10805715081)) (node (lf 1466531) (lf 936859783234404374) (lf 1466531) (lf 1466531)) (lf 1013431976714764496) (lf 954846692946640920)) (node (node (lf 84122774184073) (lf 981884781841825846) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115624272032) (lf 972885284000301124) (lf 106115624272032) (lf 106115624272032)) (lf 974931) (lf 123154362925152)) (node (node (lf 14966841503) (lf 119854821408858) (lf 14966841503) (lf 14966841503)) (lf 16040730831) (lf 3326223) (lf 7084324429206577840156))) (node (node (node (lf 614411) (lf 9371765739143089799212) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 5903633724897170210836) (lf 26941055082509) (lf 26941055082509)) (lf 122610245066907) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 6845726772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 7305676353091263610912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15906414757) (lf 85769960259595)) (node (node (lf 7969822190145161560200) (lf 105559961993280) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 14161633475) (lf 972891882009591878) (lf 14161633475) (lf 14161633475)) (lf 8523800679) (lf 8043483061248158040088)) (node (node (lf 123705863938193) (lf 5534689829625983565832) (lf 123705863938193) (lf 123705863938193)) (lf 1745107) (lf 3211553) (lf 85768752496668)))) (node (node (node (node (lf 1597573) (lf 1053928081825824796) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 7305631303900850290696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 121510330671253) (lf 3309873)) (node (node (lf 385055) (lf 8634031084182186917932) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 1071957876316946452) (lf 7449468971) (lf 7449468971)) (lf 15101321435) (lf 3424633)) (node (node (lf 954846693886673028) (lf 123153356161076) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 434205) (lf 972891879727890468) (lf 434205) (lf 434205)) (lf 1071986469458690250) (lf 8053489675)) (node (node (lf 86322065875085) (lf 105561170165824) (lf 86322065875085) (lf 86322065875085)) (lf 180325813092360) (lf 140204243140798) (lf 83570400329752))) (node (node (node (lf 4630683653) (lf 85769423994908) (lf 4630683653) (lf 4630683653)) (node (lf 11208532105) (lf 972878683709308936) (lf 11208532105) (lf 11208532105)) (lf 1108007568621060246) (lf 3342663)) (node (node (lf 7600842271574581133446) (lf 1053936878321745964) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 7305631311597431685142) (lf 106114751783085) (lf 106114751783085)) (lf 193520556818464) (lf 100064618266635)) (node (node (lf 18143619768341) (lf 8633941017687197483062) (lf 18143619768341) (lf 18143619768341)) (node (lf 17114325175) (lf 936857585553293354) (lf 17114325175) (lf 17114325175)) (lf 140203773485263) (lf 105562176946240)) (node (node (lf 6375596059) (lf 128650914381900) (lf 6375596059) (lf 6375596059)) (lf 182524098199620) (lf 3260681) (lf 954846691940007960))) (node (node (node (lf 581639) (lf 1053936877918650412) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 7969687071156861091852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14564368537) (lf 3391835)) (node (node (lf 14027202705) (lf 105558217064500) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 828750302701420570) (lf 1499191) (lf 1499191)) (lf 1859683) (lf 83570936971275)) (node (node (lf 119307280507017) (lf 1008906380142968886) (lf 119307280507017) (lf 119307280507017)) (node (lf 4765294659) (lf 1071965575314260038) (lf 4765294659) (lf 4765294659)) (lf 1666396739890462770) (lf 128649974824971)) (node (node (lf 53330676293657) (lf 1053965466160939104) (lf 53330676293657) (lf 53330676293657)) (lf 14966972615) (lf 3162391) (lf 8264916049926136627228))) (node (node (node (lf 1663115) (lf 8265006130714777223212) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 7969669061156398088212) (lf 95119232770189) (lf 95119232770189)) (lf 999920078253801626) (lf 3391851)) (node (node (lf 46731190542357) (lf 981901273039798324) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719513) (lf 882806692772347936) (lf 106115288719513) (lf 106115288719513)) (lf 61029808136231) (lf 94564845453323)) (node (node (lf 10671595675) (lf 8043735284817523802176) (lf 10671595675) (lf 10671595675)) (node (lf 5704884293) (lf 1071971074080358474) (lf 5704884293) (lf 5704884293)) (lf 17114783927) (lf 702645112806801432)) (node (node (lf 123708011454609) (lf 7231790284410349322248) (lf 123708011454609) (lf 123708011454609)) (lf 1794259) (lf 3195173) (lf 1144000075715215388)))) (node (node (node (node (lf 1204363) (lf 954848890426392604) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 936838891573641224) (lf 1351843) (lf 1351843)) (lf 990909030104334484) (lf 3506485)) (node (node (lf 1302673) (lf 8265123224305089069100) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 7969876226739257507860) (lf 11879702699) (lf 11879702699)) (lf 17114603743) (lf 3539321)) (node (node (lf 30238247673875) (lf 8053899316) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823350956087) (lf 855785095410728998) (lf 69823350956087) (lf 69823350956087)) (lf 1941739) (lf 1008906381149601846)) (node (node (lf 121506572181645) (lf 9371999937318829768768) (lf 121506572181645) (lf 121506572181645)) (lf 99739700883462732043010058) (lf 3195139) (lf 819738702581776408))) (node (node (node (lf 11074084997) (lf 1053928082765594652) (lf 11074084997) (lf 11074084997)) (node (lf 12416589989) (lf 8781532959386884407304) (lf 12416589989) (lf 12416589989)) (lf 1777753) (lf 3195211)) (node (node (lf 3288473613) (lf 1144008871808729132) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 882806692101259286) (lf 106114751766673) (lf 106114751766673)) (lf 123710025212065) (lf 9060532235)) (node (node (lf 48930482233367) (lf 1144014369366573110) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581121) (lf 936857585955946544) (lf 1581121) (lf 1581121)) (lf 131407344681134) (lf 1008922873824018516)) (node (node (lf 10805829783) (lf 1008922872280514644) (lf 10805829783) (lf 10805829783)) (lf 5302214727) (lf 3244301) (lf 1008889886931681304))) (node (node (node (lf 1630343) (lf 7084369473998944649260) (lf 1630343) (lf 1630343)) (node (lf 15772016811) (lf 7969714092754625363980) (lf 15772016811) (lf 15772016811)) (lf 1794139) (lf 3211615)) (node (node (lf 3422740499) (lf 105559961894964) (lf 3422740499) (lf 3422740499)) (node (lf 65424633159703) (lf 114361558581274) (lf 65424633159703) (lf 65424633159703)) (lf 1859747) (lf 85771235524636)) (node (node (lf 119309428007061) (lf 1053942375879884854) (lf 119309428007061) (lf 119309428007061)) (node (lf 6644359235) (lf 130855843856494) (lf 6644359235) (lf 6644359235)) (lf 1859795) (lf 128650914381835)) (node (node (lf 88521357631641) (lf 139646433427558) (lf 88521357631641) (lf 88521357631641)) (lf 123159329751184) (lf 3293463) (lf 774704905868115996))) (node (node (node (lf 80999653353768227677749252) (lf 864785694508711980) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 828750302298767380) (lf 792728653582860428) (lf 792728653582860428)) (lf 14832853149) (lf 3285391)) (node (node (lf 83417800140907063963435012) (lf 116555749425204) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819259563) (lf 7305766425083811184672) (lf 12819259563) (lf 12819259563)) (lf 1925227) (lf 100064886702132)) (node (node (lf 14698111123) (lf 954868681635692608) (lf 14698111123) (lf 14698111123)) (lf 116561454579844) (lf 206716307161176) (lf 774702703892070424)) (node (node (lf 8265006124671624741008) (lf 8191020976244990836744) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 14698569875) (lf 3162407) (lf 819740901605031964))))) (node (node (node (node (node (lf 286739) (lf 8265006121918684200988) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 936831194992132104) (lf 2886000675) (lf 2886000675)) (lf 1531270608053633044) (lf 3195179)) (node (node (lf 6346382602072256233604) (lf 94564845715500) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 828753600833699860) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 3482023)) (node (node (lf 86321931657349) (lf 1053962166686400564) (lf 86321931657349) (lf 86321931657349)) (node (lf 12752142490) (lf 936857584882204704) (lf 12752142490) (lf 12752142490)) (lf 1630363545428901930) (lf 123154362794036)) (node (node (lf 15944730714125) (lf 981890279936835648) (lf 15944730714125) (lf 15944730714125)) (lf 13893165251) (lf 69826438225983) (lf 864774695634239512))) (node (node (node (lf 7158066364012550996100) (lf 981870488190664732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 936842190108573704) (lf 11611185285) (lf 11611185285)) (lf 14967054487) (lf 3277117)) (node (node (lf 1695883) (lf 8634085127377715462188) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 936859783100186644) (lf 16040452267) (lf 16040452267)) (lf 17114587343) (lf 3383707)) (node (node (lf 10256632915856606773254) (lf 8053981236) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575583) (lf 972878685722574886) (lf 12953575583) (lf 12953575583)) (lf 69826572574827) (lf 1144014369366392839)) (node (node (lf 990879889489035404) (lf 116555749425228) (lf 990879889489035404) (lf 990879889489035404)) (lf 129207314768067) (lf 3482023) (lf 83570937397272))) (node (node (node (lf 11074183301) (lf 819749693805723692) (lf 11074183301) (lf 11074183301)) (node (lf 1351817) (lf 1071971069651173384) (lf 1351817) (lf 1351817)) (lf 5973385241) (lf 3490125)) (node (node (lf 10805715085) (lf 981884780365135924) (lf 10805715085) (lf 10805715085)) (node (lf 1499315) (lf 8191237156723686408214) (lf 1499315) (lf 1499315)) (lf 123709890961569) (lf 83571943833624)) (node (node (lf 48930482233353) (lf 954863184614424630) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288670369) (lf 972881985465417790) (lf 106115288670369) (lf 106115288670369)) (lf 202317723713584) (lf 119854821228555)) (node (node (lf 14966579355) (lf 1144030862041350228) (lf 14966579355) (lf 14966579355)) (lf 14027448523) (lf 3244303) (lf 1143997876692516888))) (node (node (node (lf 106507) (lf 8633895976193365557292) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 936856484028383244) (lf 26941055131661) (lf 26941055131661)) (lf 1558297154224209946) (lf 3440993)) (node (node (lf 10403111059) (lf 116553870311476) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 7305658338692754096160) (lf 105015642841239) (lf 105015642841239)) (lf 1941701) (lf 85769423388679)) (node (node (lf 7969822190145161576596) (lf 954868679756578880) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 13624729795) (lf 999913479639646276) (lf 13624729795) (lf 13624729795)) (lf 8523817079) (lf 702645108243398680)) (node (node (lf 106113677893785) (lf 5903588682303826657288) (lf 106113677893785) (lf 106113677893785)) (lf 1728595) (lf 3244315) (lf 954848888547082268)))) (node (node (node (node (lf 1138821) (lf 864776898415689756) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 6493974564656153624584) (lf 12013838499) (lf 12013838499)) (lf 121510599237829) (lf 3211569)) (node (node (lf 385041) (lf 1144008871808434220) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 891813891221798932) (lf 7449485359) (lf 7449485359)) (lf 69825498701855) (lf 3252619)) (node (node (lf 702645114753925252) (lf 123152148201524) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 532525) (lf 972878685588357156) (lf 532525) (lf 532525)) (lf 131407411962059) (lf 128652189450292)) (node (node (lf 88521223397525) (lf 1008911877701107776) (lf 88521223397525) (lf 88521223397525)) (lf 5973270537) (lf 140203773386943) (lf 1008889885857579032))) (node (node (node (lf 1409392645) (lf 1008892086491807772) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 882806691161735176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14966907031) (lf 3211591)) (node (node (lf 1433759) (lf 94565517017132) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8191327227616722354196) (lf 1450033) (lf 1450033)) (lf 53332690018337) (lf 3506559)) (node (node (lf 12282159251) (lf 7822284278442500816950) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117023) (lf 936857585284857894) (lf 140200686117023) (lf 140200686117023)) (lf 69826438324327) (lf 1053947873035026439)) (node (node (lf 6375612447) (lf 123153356161100) (lf 6375612447) (lf 6375612447)) (lf 1053962173196812426) (lf 3178761) (lf 954846690732048408))) (node (node (node (lf 73735) (lf 981879282806980652) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 6272586616372495335436) (lf 1400875) (lf 1400875)) (lf 66526963769369) (lf 3473749)) (node (node (lf 14026940553) (lf 100063074762804) (lf 14026940553) (lf 14026940553)) (node (lf 1466515) (lf 972891878788366358) (lf 1466515) (lf 1466515)) (lf 1013431976714764448) (lf 1008889888475185176)) (node (node (lf 101715094462613) (lf 9371927874227233570870) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115624206496) (lf 1071964475802632260) (lf 106115624206496) (lf 106115624206496)) (lf 811091) (lf 123154362990688)) (node (node (lf 1318945) (lf 1144034160576233562) (lf 1318945) (lf 1318945)) (lf 13893198023) (lf 3195157) (lf 774704902915325980))) (node (node (node (lf 1155211) (lf 864785691555921964) (lf 1155211) (lf 1155211)) (node (lf 3288702989) (lf 6493929535256949604372) (lf 3288702989) (lf 3288702989)) (lf 122610245001371) (lf 3408231)) (node (node (lf 1220629) (lf 7516815412) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 828759099197227040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 129757540286628) (lf 94567328546860)) (node (node (lf 1269787) (lf 105560633081920) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1071971073811923014) (lf 15235375299) (lf 15235375299)) (lf 8523800631) (lf 8264843990133075312664)) (node (node (lf 123708011454621) (lf 5903624711100845686792) (lf 123708011454621) (lf 123708011454621)) (lf 14698586323) (lf 3244321) (lf 1053928081825628188)))) (node (node (node (node (lf 1204359) (lf 85769960652828) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 936836692550352904) (lf 1351717) (lf 1351717)) (lf 990910679573217476) (lf 3375413)) (node (node (lf 81605370723245044590002182) (lf 954857686519414828) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 936853186030321684) (lf 4228243495) (lf 4228243495)) (lf 123710025195727) (lf 3449251)) (node (node (lf 954848892909928580) (lf 1144037459110920244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 368669) (lf 999913477492162596) (lf 368669) (lf 368669)) (lf 1071986469458690218) (lf 864791188308672519)) (node (node (lf 121506572230797) (lf 1144019866924924992) (lf 121506572230797) (lf 121506572230797)) (lf 1663051) (lf 140203706269886) (lf 83570937200664))) (node (node (node (lf 4630814725) (lf 85769960865820) (lf 4630814725) (lf 4630814725)) (node (lf 1368229) (lf 1071957875511640072) (lf 1368229) (lf 1368229)) (lf 1108004269683425430) (lf 3457353)) (node (node (lf 1187857) (lf 1053936878858616876) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 936836693489877014) (lf 12953460911) (lf 12953460911)) (lf 1585320401457315872) (lf 105562176487435)) (node (node (lf 13745439023113) (lf 864791191529979958) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 114361558761520) (lf 17114325167) (lf 17114325167)) (lf 140203773485231) (lf 105561169854475)) (node (node (lf 4228112407) (lf 8053981260) (lf 4228112407) (lf 4228112407)) (lf 1495237412451287052) (lf 3293449) (lf 9371900836136794882072))) (node (node (node (lf 1122439) (lf 94565516607532) (lf 1122439) (lf 1122439)) (node (lf 11745468587) (lf 828750301761896460) (lf 11745468587) (lf 11745468587)) (lf 15101272217) (lf 3440987)) (node (node (lf 1543675923) (lf 954868679756480564) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 7305631313796454940698) (lf 34638307680279) (lf 34638307680279)) (lf 7181492323) (lf 1143997877296545816)) (node (node (lf 88520954912905) (lf 9371954895824997842998) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033730115) (lf 114362766786634) (lf 5033730115) (lf 5033730115)) (lf 2023651) (lf 9060679782)) (node (node (lf 87045020344130017658339344) (lf 1144037459111116896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 16040714439) (lf 3211543) (lf 774704904660156444))) (node (node (node (lf 1155085) (lf 864785693300752428) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 828747003763834900) (lf 97318390243469) (lf 97318390243469)) (lf 990912328639266970) (lf 3441003)) (node (node (lf 46732801155093) (lf 1008922871206674484) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 891813892027105312) (lf 12416639129) (lf 12416639129)) (lf 65427854647335) (lf 94567328956460)) (node (node (lf 10537361555) (lf 8265096213702441074752) (lf 10537361555) (lf 10537361555)) (node (lf 5167947781) (lf 999917878491463768) (lf 5167947781) (lf 5167947781)) (lf 2023607) (lf 9371648634557661675544)) (node (node (lf 7084274890716363292816) (lf 7305577260705321746440) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1728707) (lf 3227941) (lf 7084369465202851627036)))) (node (node (node (node (lf 1597579) (lf 954848890963263516) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 7969732104954111623176) (lf 11611185315) (lf 11611185315)) (lf 14967054547) (lf 3359031)) (node (node (lf 1433745) (lf 8634058105779951190060) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 8191237155624174780436) (lf 12819243183) (lf 12819243183)) (lf 140202833862863) (lf 3187075)) (node (node (lf 30238650343447) (lf 139646433280052) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732417495893667069982) (lf 882806693175001126) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15906726061) (lf 100064887095350)) (node (node (lf 720662262378037388) (lf 105561170247744) (lf 720662262378037388) (lf 720662262378037388)) (lf 99740291179273090748661770) (lf 3227907) (lf 7822284261949826400280))) (node (node (node (lf 13221568645) (lf 9371999917527620468764) (lf 13221568645) (lf 13221568645)) (node (lf 11879620745) (lf 936857583271591944) (lf 11879620745) (lf 11879620745)) (lf 6510288981) (lf 3244363)) (node (node (lf 2214731785) (lf 1144008871808794668) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 891813891356016662) (lf 12953460881) (lf 12953460881)) (lf 123710025179345) (lf 702645113813434392)) (node (node (lf 48929945346057) (lf 8265096208204882935862) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592305) (lf 8781560002974881234992) (lf 4362592305) (lf 4362592305)) (lf 1144045712696787118) (lf 116555078336523)) (node (node (lf 12819112095) (lf 1008922872817385556) (lf 12819112095) (lf 12819112095)) (lf 6375989323) (lf 3260685) (lf 1008889887468552216))) (node (node (node (lf 1122313) (lf 819749695282135084) (lf 1122313) (lf 1122313)) (node (lf 15771984035) (lf 936838891842076684) (lf 15771984035) (lf 15771984035)) (lf 52232909840411) (lf 3318163)) (node (node (lf 5570224147) (lf 1053947873035026484) (lf 5570224147) (lf 5570224147)) (node (lf 11437512784544503578662) (lf 7305649331493499338784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15772442819) (lf 954848891969896476)) (node (node (lf 119307817394313) (lf 9371999931821271629878) (lf 119307817394313) (lf 119307817394313)) (node (lf 13356277955) (lf 972891881472720958) (lf 13356277955) (lf 13356277955)) (lf 1859763) (lf 128652189565034)) (node (node (lf 106113677910173) (lf 128650914431082) (lf 106113677910173) (lf 106113677910173)) (lf 14027440272) (lf 3326231) (lf 9371720694350722990108))) (node (node (node (lf 81000833945388945089052676) (lf 9371810775139363586092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 7305631310497920057364) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 15101305045) (lf 3375473)) (node (node (lf 83418980732527781374738436) (lf 116556286296116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819259547) (lf 7305793446681575456800) (lf 12819259547) (lf 12819259547)) (lf 61030076801099) (lf 5100699659)) (node (node (lf 8043492070650799079562) (lf 954868682172563520) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1630279) (lf 25233924184) (lf 7822194189957278826520)) (node (node (lf 1335331) (lf 5903633718300100444168) (lf 1335331) (lf 1335331)) (lf 1744981) (lf 3211559) (lf 819740902141902876))))) (node (node (node (node (node (lf 548883) (lf 864776897207730204) (lf 548883) (lf 548883)) (node (lf 3422871587) (lf 7969669054559328321544) (lf 3422871587) (lf 3422871587)) (lf 1531272257522401300) (lf 3260715)) (node (node (lf 702640716170477700) (lf 1053936877918847020) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719403) (lf 936839991890591764) (lf 3288719403) (lf 3288719403)) (lf 69825498701915) (lf 3359091)) (node (node (lf 117108525703317) (lf 119854284357684) (lf 117108525703317) (lf 117108525703317)) (node (lf 12752076954) (lf 972891879459455008) (lf 12752076954) (lf 12752076954)) (lf 1630361895557480490) (lf 6845530123)) (node (node (lf 1946378261) (lf 9371927879724791709760) (lf 1946378261) (lf 1946378261)) (lf 113263053914246) (lf 1720444884563640414) (lf 83567984410648))) (node (node (node (lf 872488965) (lf 981870488727535644) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 828759097586614280) (lf 1368103) (lf 1368103)) (lf 14564253847) (lf 3277119)) (node (node (lf 1302663) (lf 1008900882047959084) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 972891878654148628) (lf 12819226791) (lf 12819226791)) (lf 17114587295) (lf 3408255)) (node (node (lf 100615582834835) (lf 139646433361972) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114341567) (lf 999900283486847014) (lf 17114341567) (lf 17114341567)) (lf 69826572574823) (lf 1144014369366392843)) (node (node (lf 2214846491) (lf 1144030862041055308) (lf 2214846491) (lf 2214846491)) (lf 981897982089117834) (lf 3514795) (lf 1143997876692156440))) (node (node (node (lf 13221666949) (lf 864785690750517292) (lf 13221666949) (lf 13221666949)) (node (lf 1515697) (lf 828743704692031500) (lf 1515697) (lf 1515697)) (lf 66526426865689) (lf 3375445)) (node (node (lf 11879456909) (lf 1008906378532012084) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 8781532967083465801750) (lf 12282388643) (lf 12282388643)) (lf 123709890896033) (lf 864774700399067160)) (node (node (lf 10330573015638421438472) (lf 9371900852629469298742) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 869299194036617376) (lf 891820490707484740) (lf 869299194036617376) (lf 869299194036617376)) (lf 24696987696) (lf 123154362843232)) (node (node (lf 12819095703) (lf 119854821326938) (lf 12819095703) (lf 12819095703)) (lf 14027448519) (lf 3260687) (lf 774704901304713244))) (node (node (node (lf 221195) (lf 819749697698054188) (lf 221195) (lf 221195)) (node (lf 3020251149) (lf 936857583540027404) (lf 3020251149) (lf 3020251149)) (lf 1558295504352788506) (lf 3473761)) (node (node (lf 12013756563) (lf 119852807847988) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 936839992695898144) (lf 135802505322647) (lf 135802505322647)) (lf 1941669) (lf 85769423388683)) (node (node (lf 7969822186296669536392) (lf 981890277923455040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 14161600707) (lf 8191327254005001420868) (lf 14161600707) (lf 14161600707)) (lf 8121147495) (lf 7084252369413516525592)) (node (node (lf 123705863938201) (lf 936825697433911304) (lf 123705863938201) (lf 123705863938201)) (lf 6107603027) (lf 3277083) (lf 981870486713958428)))) (node (node (node (node (lf 1204357) (lf 9371810766343270563868) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 828750301493461000) (lf 11476983971) (lf 11476983971)) (lf 121510599237781) (lf 3244337)) (node (node (lf 647179) (lf 8043735273822407524396) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 114361558532116) (lf 3154468903) (lf 3154468903)) (lf 12913153249393756454942) (lf 3375481)) (node (node (lf 7822122132367603810436) (lf 1053965465221333044) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 532509) (lf 936856485638996004) (lf 532509) (lf 532509)) (lf 131407411962027) (lf 9329049652)) (node (node (lf 88521223397517) (lf 1053947873035337792) (lf 88521223397517) (lf 88521223397517)) (lf 5973254153) (lf 140204243271902) (lf 83569729241112))) (node (node (node (lf 2483134469) (lf 9371954881531346681884) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 891813890416492552) (lf 12282290339) (lf 12282290339)) (lf 1108007568621060294) (lf 3227975)) (node (node (lf 1695903) (lf 94566053888044) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 6493974572352735019030) (lf 62126769446957) (lf 62126769446957)) (lf 193520556818520) (lf 83571943604235)) (node (node (lf 6715326495144419672198) (lf 8043645207327418089526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292335) (lf 972891879862108198) (lf 12819292335) (lf 12819292335)) (lf 61030076833839) (lf 1053947873035026443)) (node (node (lf 2080595991) (lf 8053899340) (lf 2080595991) (lf 2080595991)) (lf 8634058124478159274122) (lf 3211529) (lf 8634031073187070640152))) (node (node (node (lf 188423) (lf 1008900880973856812) (lf 188423) (lf 188423)) (node (lf 58826892337187) (lf 828747003226963980) (lf 58826892337187) (lf 58826892337187)) (lf 8120901657) (lf 3490133)) (node (node (lf 11879587985) (lf 100063611633716) (lf 11879587985) (lf 11879587985)) (node (lf 3557072917) (lf 999913476552638486) (lf 3557072917) (lf 3557072917)) (lf 1013431976714698912) (lf 83571944243224)) (node (node (lf 88520954929289) (lf 8634085132875273601078) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115221553312) (lf 114362498351174) (lf 106115221553312) (lf 106115221553312)) (lf 811059) (lf 123153356161035)) (node (node (lf 53328528777241) (lf 123153356210272) (lf 53328528777241) (lf 53328528777241)) (lf 14966972619) (lf 3227925) (lf 7822194192156302082076))) (node (node (node (lf 1269899) (lf 7822284272944942678060) (lf 1269899) (lf 1269899)) (node (lf 3020201997) (lf 828744804740546580) (lf 3020201997) (lf 3020201997)) (lf 999920078253867210) (lf 3424615)) (node (node (lf 46732801122323) (lf 8053686324) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 7305703374689027883040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 56631493189671) (lf 94563100622859)) (node (node (lf 10404098780955983101962) (lf 105561169952832) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1613893) (lf 972891882278027338) (lf 1613893) (lf 1613893)) (lf 7986798647) (lf 702645111598841880)) (node (node (lf 106113677861009) (lf 6493920521460625080328) (lf 106113677861009) (lf 106113677861009)) (lf 14295916739) (lf 3277089) (lf 85769423585308)))) (node (node (node (node (lf 1335431) (lf 8043735265026314502172) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 7969714090555602108424) (lf 29140078338083) (lf 29140078338083)) (lf 990910679573217428) (lf 3391797)) (node (node (lf 1187979) (lf 954857687056285740) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 7305793440084505690132) (lf 7449468967) (lf 7449468967)) (lf 140202833862875) (lf 3473785)) (node (node (lf 954848893111279748) (lf 128649974825012) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1423172670111186972) (lf 828755801064947750) (lf 1423172670111186972) (lf 1423172670111186972)) (lf 1071986469458493610) (lf 864791188308672523)) (node (node (lf 88521223348365) (lf 1053947873438023744) (lf 88521223348365) (lf 88521223348365)) (lf 58829174317131) (lf 1148553160883421374) (lf 1143997876691959832))) (node (node (node (lf 9463472261) (lf 1144000075715624988) (lf 9463472261) (lf 9463472261)) (node (lf 1450151) (lf 936853185225015304) (lf 1450151) (lf 1450151)) (lf 1108007568620961942) (lf 3490121)) (node (node (lf 1140957193) (lf 9371999926323713490988) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 7969714098252183502870) (lf 12953460909) (lf 12953460909)) (lf 193520556769312) (lf 9060319243)) (node (node (lf 48929945346069) (lf 100063074943030) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325151) (lf 972878686393663536) (lf 17114325151) (lf 17114325151)) (lf 139654017663182) (lf 6845726731)) (node (node (lf 6375596055) (lf 139646433427532) (lf 6375596055) (lf 6375596055)) (lf 182524098199564) (lf 3178765) (lf 981868289704280088))) (node (node (node (lf 1237127) (lf 94566053478444) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 7305631306099873546252) (lf 11611234467) (lf 11611234467)) (lf 123709622493337) (lf 3473755)) (node (node (lf 1812111379) (lf 981890277923356724) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 7969714100451206758426) (lf 30239992635415) (lf 30239992635415)) (lf 1925347) (lf 774704907143184412)) (node (node (lf 119307817394325) (lf 100063612026934) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033746499) (lf 118761215950936) (lf 5033746499) (lf 5033746499)) (lf 2023635) (lf 9329115238)) (node (node (lf 87046200935750735069642768) (lf 128650914381926) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 16040845519) (lf 3227927) (lf 8633850931400998748188))) (node (node (node (lf 42334217707533) (lf 8633941012189639344172) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304007577741) (lf 7969687075554907602964) (lf 130304007577741) (lf 130304007577741)) (lf 15101305051) (lf 3457387)) (node (node (lf 46732801187861) (lf 116555078336564) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 114361558630432) (lf 12953526425) (lf 12953526425)) (lf 13208400242012121219142) (lf 94567060668460)) (node (node (lf 120407060603027) (lf 954868680964603968) (lf 120407060603027) (lf 120407060603027)) (node (lf 14295802051) (lf 1071975472529522776) (lf 14295802051) (lf 14295802051)) (lf 206716307161176) (lf 774702702281457688)) (node (node (lf 8264866511433774596240) (lf 936830095480487944) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1728659) (lf 3260709) (lf 7822239228152575868956)))) (node (node (node (node (lf 1335443) (lf 9371900838335818137628) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 828753600028393480) (lf 11611185285) (lf 11611185285)) (lf 14564352151) (lf 3408183)) (node (node (lf 1695889) (lf 981879284283686956) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 936857584076898324) (lf 16040468655) (lf 16040468655)) (lf 140202833862815) (lf 3219847)) (node (node (lf 84022336846697872777953286) (lf 128650377510964) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732696719620923834398) (lf 891813892429758502) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1941677) (lf 1053942375476805639)) (node (node (lf 990879889489084564) (lf 1144019866925006912) (lf 990879889489084564) (lf 990879889489084564)) (lf 99740291233317385788735498) (lf 3252619) (lf 8265006119719660945432))) (node (node (node (lf 10000375941) (lf 85769960947740) (lf 10000375941) (lf 10000375941)) (node (lf 1450149) (lf 936859782294880264) (lf 1450149) (lf 1450149)) (lf 66526963769429) (lf 3391821)) (node (node (lf 3288473609) (lf 864791188308672564) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 114361558548502) (lf 864788446912544912) (lf 864788446912544912)) (lf 123710025179297) (lf 702645106632753163)) (node (node (lf 18143619751945) (lf 954863183406465078) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 972891880533196848) (lf 35738356162593) (lf 35738356162593)) (lf 139654017433774) (lf 116557293224020)) (node (node (lf 14966595743) (lf 9371954912317672259668) (lf 14966595743) (lf 14966595743)) (lf 6375989319) (lf 3293453) (lf 9371954879332323426328))) (node (node (node (lf 9739988966106397196292) (lf 7822239236948668891180) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8633859947400709554314) (lf 828753600296828940) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 50033349713947) (lf 3342687)) (node (node (lf 10134659219) (lf 105560632983604) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 936838893184253984) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15772442787) (lf 1008892087498440732)) (node (node (lf 119309428072601) (lf 100063612108854) (lf 119309428072601) (lf 119309428072601)) (node (lf 13624713411) (lf 1071971073275052094) (lf 13624713411) (lf 13624713411)) (lf 1728691) (lf 8053981195)) (node (node (lf 123705863954589) (lf 1144042956669255786) (lf 123705863954589) (lf 123705863954589)) (lf 123159329751184) (lf 3424537) (lf 819740897712701468))) (node (node (node (lf 81000834017453136196747268) (lf 954857684640301100) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062946280693907596) (lf 936836693355659284) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101304989) (lf 3408241)) (node (node (lf 86321931657363) (lf 1144030862041055284) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819194011) (lf 936856485370560544) (lf 12819194011) (lf 12819194011)) (lf 61030076604459) (lf 116557292929076)) (node (node (lf 1286173) (lf 9371900858127027437632) (lf 1286173) (lf 1286173)) (lf 6912794691) (lf 1941725) (lf 8264916047727113371672)) (node (node (lf 2617548835) (lf 6493929528659879837704) (lf 2617548835) (lf 2617548835)) (lf 46734814781461) (lf 3260711) (lf 864776895462899740))))))
set_option maxRecDepth 524288 in
private def p19893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfcc23b849308dd305e28d8c168c0b130c2c044df89be18121b4c4810b010d9e1b483670ac130d61b1837a986706642c04c3184ee0222617c2cf01f517ee0ff86830bf608aa616c5710936164a615c0b7004e017a614c4c103f1307619c82c506110c9619280b2853b0a740e58c1c974f072c5d34609838e015c30442e78b7217aa172c2e705ca15825d3c2ab174d305e26b85188b8b17140eb4c13824217640044c11818a0f72352c6a50b5913ae275858097f312b40eb8bf1982204825f5c5c117e1094e05f828700d20994013825297d309e42c04b8f87aa2e3a01dc03b00c12f9e2b8858e97cb037c0974bdf835e03640904bad8b1a0aac19c46a58ba6197a350c0c901111a7e5fb81208d3b2f9c02f436386c60d842b0469583661702346c5710936163a345c64f095d1a1e089848103411a16144867b817600bc13586768b7f00fc0cb85be8cef01945fc467180a22f7a337c03900c119ae0d48be48cd301bc5d6465f83522fa2300c1a90c01017e026805e82df019c0b7422b80a208aa03fc06500fd05c6033817080f7019403d439d80d60e721c1c0530705048602781208247013c091411f809e047a1cdc06b073501f6032807c873f01ac1cf465d8d2a1a2a32cc6950cdd188634a86208bbf1a542ef463f8d4218fa2ccc68d0b3117d634685f48b9f1a342e745c18d3a1702148c69d052118e634e86388c9f19ac33446458cd61962321c66b0c9d18de33586448c6b19ac31b462b8d0a19da312c6850ce117e634286428be71a1431a45538d4a154a2f7c62b0cbd168632e85f8862f19ec18b459d8cf617ba18ec69f0639166e34f85f28aa71a1c2a943178c4a0c5a004c5a1001116662ce8008863b166c00442918b3200220d8c1b105220c72108c07104210a8603882a0874f01cc1d3408b80da022a044c06d01110ea603983a8875b01cc1d6423180b208c212fc07104bd04be02b812e810b01b404240e980de03a20bec06f02f905360a68c1296f700f45d0460d80b22dea304c2ab180505260dd805702922faa302c4dd0049167e05f859e8b7f0314043c06d010d094e12986050c121a7c32e860d0b7e0ac403d833b182d309e0988bdd806e01545ee4387802a00841c34c2589920f82611c0d107c1308625483f308e9307e28e827e8c5319743144b8b80ca02ec135802f00f5171e01e8b8a845b0144116406180aa018204ac5c7012930760698c1b879202ca60cc2b50165305e0bf81f48cdb1a243364c158c5a18ee34f863a875701cc1d54bfb819e07da1d7c073075d000e16c80028b97172c04a4be9809a04e409045c18b8202525efcbdf04591a2635086890aa51a0e026802b00bd180609c80bd0512000a002c04d0d05000e0268bfb0cba1804115800500062fa25fdc04d0b6a176c5fd46278cf6189a5f9c009012a2fcc2cd4c1381be0b8a319c62b0c65170e2e1809484a301a41284c1197ee17b2607c565181b121c3114bd987ce111c5ec45a78b4e193a605c3e3096130262b285788ca71a8432946938d2a1a4a2e4c5c9012919263508648980f0bc41a44c0583da0d32351c6a50d46162a601c3cb0165180e1eb84a885c7015c0e382e3025d175e34e86028b8b17b42d8c68d0b61167e0288c02824b013c04a85c50b3e175c0924c038052017a2dcc69f0b7130060f6834e97ff149441b4bfd8b8a0252317c68d0c5d032e01c80ca97f7017c000811e97f301ec15885b90d3e1832309c61301292fde34685d68c27175c34685c48b47168c30945d38d3a174a5f2c04f005602f409c868380be025434185ac8bcf19ec2f345fb97ca17ea5fac69d0bf5178e34f85e297e71a7c2e14bf18bd2075a5f7c0c103aa025434185e897db02542e2859f0bae04825f5c0df025d2fa608f805f17cf174c5f2c69d0b59173634f85cc97c7168c3004be18d4e19ce350867297bf180404a85a30b91182e15880950c161a0e34e85c08b4b16943414bdd818601825edc5650b5616225c0c5651701188e2248bba8b5316a43114bd988062f5e327857b0b4f169c34c45ab8b561a8a5eac1cf09612f4e09582ec97a3159c2bb458b8aca162a30bc6a10c2d16ae2d5868f0af52f3e2b2857a979b192c2014bcb8ada162a30ec6a50c392f2625786490d42198a5e3c3eb08a6120408384168d171a2c2a9464b8d2a192a2f0c5a70bc12f1632386518d4a19425e1c1ed09a12f0618283070596097a108c211054a097a150c2a104bd2efe2c38bbd8a861a8c352867c977715dc5dcc4af07c71a4c34a866487b30f6404f83e2976f003c010837a841b08341058308976b0c9c182443786ca10da5d9c073079a0d941d74bb18292037c0864baf813e02bc0fb415580b60e1a065c0550196055403045d98cf617625d6c07106112eae05280ab00492ea60af845882bb0154068815c974f0f5c0594ba58aaa156c2194ba3819606ec0a781f69743032c02a815d82ba01825cfc4c1173b0f241f04b9b853e14fa21bc073079a0e9a218c4370aae10c25ccc4c70b012e5e25c8580972b06fc0fb84bb0b012e4e5c88430971301cc1af8b8897230f1c5c7c05b06ba0e1a5c6c055078e0e1a5c5c055019a01825c4c3c5074d2e1e2b4844d0af52e161cc850497070e642334b818af216245bfc68f16fb1a9435140e981d205f21f8c5690af50fbe1f783f100492dee10782a10461) (ReplayFast.packedGroup 6 0x17d602c8a87014e02642748a83005607fc37b8261043217d42cd860f0b5e091c54480bf05120ac402f833b03a604c40fd8a7e8def0264005808914921bdc135824715111bde37b841d977215f2091c0ab0132048c1ed8a8e8247048c20e8157157910760558099083a016c0558099071a2b5255ec05b08b2104467e8d008247015c091813108962af41c58b4308b2104455d813915e52d0e560813915f1048e055809900ae015409181690da2112420ec3db16ad048e02c80571a2e0e2c67e8b5916462afc57b8b490846107405e81a909d2138458585610d0616b42e9865f0246036416c8adb05fa2d0a68bc0ab0132016c56ac3db169d29465288ad5030a295a528c18903022942689c4e50b0129f602d8057156604d453e469d8d3a197a5f9c5650b0d29ee0ad841108b128260af81fa87370d5c1cd46b38ae2344a309c4790b010a5602582d9052a1acc30949e589ca1036206858093c7278c4f281851411278e0c4818113c5047602b805514f5046e08e811b17e5345607a840696ef029c02d8057159a2dac16c84f316ba2eb45bb4d1380b6015c1f584349a2328cc09d8a0094f729bc53d89f100ae0154687c133140129ee02b8a6f00aa283a537ca7b027204fc5374a7b94f604d45584d0d940a04cc4fb4d0b826a2afa345c68b0d59342623d8179033d341e09c813f14e13416193834c8db30e641db46c58db21b12681c47b0b012af602d805700aa2af4517813915e934065a78cff87162d2267ec0ab19f702641f04671851219c267cc2c5060933de0ff8297045933d65d5815487ab0f540aa4cf386be0e9a678c5730b2133be14680bb17f933b60348067144a0bfc5054ceb8b06163451b833f063d33a62b48c2d064e0ccc49a830b119914361e8850d06da0ea237fc49b08a2132c1f5842f172210520efc1df19c5195e31586568dbb0bc41a546c58d7a1b2c07b86c48db31bfc36c80f50db91bfe07980f10dfd339e1f58ce58aea1582671c47f099d33862b983290b25337e1f9846f06ca10e266dc48719b615342a58cdd8a022f842c34cdb890e15246694cd98afe335e0d0819f007e022266ac575085d334e243846096a7148c26a8500969b010c0454a35969a28d41c58b5299a3287c58e8ccf87162c7a666cb17164213fc5944ccb87322d520b2c1f102c933260f8834e998f2df42c44a75890a14842ca4a4794f629d40c18a46998711dc6614cc180da01bc6604cc588fa1144643471d8ad2159c38e4cc380e601bc24b8472998311fc0f681a0997f0e642804cbd888232ee1f384028d0f01b400d800d00de1a1c0ce4cb98afe068234dc6ad0c9e12ca2d4c56905be15ec2d4869a996f190c65ac69907e132ce24d84cc9963121c2314caf83ca0d2a656c18514b530560218088873f0eec1ab8383182a0e7a148c05103fe0a42655c0c704e20222654c56b0b11329e0de80b2819f033c652c1bf0165328e1e383dc8d471a8c3474c9b80ae326a638c3f318e132866288502993f151464ec5a50d2d24ce465830b1265326e02d8430993311741cd4c97835e03640b74c9580e20a8c0594be997d21a82649c51f01112fb60278bec84cb099410282508d3f06bc34f85e502dd0d961e683648c2706a4309812298c3140c62fc319049a0c0a2a4c6450d5a195c31585250a0215242c34c5988a20dea13bc277018e022262ac321058a0c0a3acc759069d314e5be85868e0f07c423e87068eb30a7426847498c9e1ab23a1c2b7069d1cf623e85808e6f11f420a411787e611c2088c117001e0442395c5250b111bce18c834a876b0fb420a436586ca05520f5c72b0eb2019c035806503d61d2437983b50e7a11e439b8c590e851bce62986e10de507ae0f58c548e0f1344266834f053a0d2a0f5c1eb0dc3147c2c0440580860d7c1bd43b5876a1d2462f847708fe195439b87430dc2192c1b983e70e0e10121dac06b00ca10f46498c610dc21cdc1b983b50c82192c203870781ee1c1a649c06b00ca195c2fc873706e60ed262ccc5918ed324623c83ed082d323e0bc81a2991b04ac645c575087132262ba82ea88330fac20c4c8787d6105a642c57502560baa641c47f0b01320623b858098ff096418445058a4a141263ec4d70a2531ee0f6834a8cc7198c2574c798aea04ac229843298ef121c2324bcd80ce01ac62383e7179a195263ac51d0b0131ce23d8c7182f211c2637c1d3096d31b626d84d9004931361f6846e83d711fc62641df83d6077c0594c6b8d260fc2634c2ab0a75319e33c8637076d319628d858098c715c42c94c5f80ce01ac23b847d18bd3186033806b090211ec62fc743188e1cf262ec2590a29315e0ad819e8e57315c395858098b709641814c598cae17e41db4c5798ae313662686e098af019c035848108f61cf43a18737188e1d4c2fc8656989b0c4c383472b8ae23134395475380d601941db472b80d601a428f851b0de61d4c28285210b220c34193872a98ab1bcc629c3110e0d313603580650cf218dc6264c518d2619d2627c2b7069131361db873698971954624c6930af5311e1f384668cdb01b406280b285cf19b427c407b83aa0b9c03d4c458192310e0218086985303446144c1b837e034460d4c41831201ea61fc47f034930f623b817d001e021a61dc037010d11ae23580e8987301ec17381d6823f06d416c811e986f)) (q (ReplayFast.packedGroup 6 0x171421d805b00b2015c1ad8b4915862cac0db814708b2102421c85750ae2036c30784f481b7012c05e81390d5e1b4414a80db0da9051e0a385c4881b002c00c84e50b8a10341bd462780ae01540d681b713f913de29384f68723016c02b855b0aaa10e208dc11b072118062af85ff8ab210e22f0c5e1145e0e3c5a345e1871a0e2451645a78b4e10022e2c0030973121464d4413817e0a242e08bed0b5a000402f40db852e2f6a047c05b082600d65a7838d16ad000e0018035011e17842e2838b071a17fc06d8b6709722d8a2ffc5e10b8a023c1ad838d0716344c5b145c58006023c2f0805b06b617fc1c785c516c117fe02d8b6a8bc3023c001805b00aa0d6c51e8055148201541c485c5147117263518c088b8b036c689441380aa28c206dc0190016104c1bd408f86b6023c02a8003006a036c518435982f233e206dc15b028d023e01a8003011e11441b780ab01320f7402d801500160d64680408f806a000c06d808f097a17140ad84570bbe2d222e2c003006a051e22880150016044a047c0190016023c0a384b596ca1324580435982b6044a047c08f06b20d6e055809907b90d6605e8057002a002c5b28b59159e10440ad81a909d2043c58a817f0b8a1a0a047c0190016023c0a3c41106f5023e02b808f16ca2b0c25f813915fd023e25e84c9158a04e458040358006036c3a6835b06b210ec3a385670aee1a4432480350716023c55e843b08a61722047c05714f6056c366824319fa2b0c58781390c1d00d606d874d0e8e0d6421d85670aee1a642f0835b0d72000c25a815b0d9a051c300837f00aa17fc01a8cfd1486015467e808e8c031d343a385670aee1a5c2f983928b93101c39d44f584862c3a1acc35b01b60d642e4838d0e8e02ac04c805909ea29222e4c35906b6036c02c80550c02288c3a384f58e9a13d427985770d661a3c629875086b3036c3a680ab0132015439d844306b217222efc01900160dea1acc0db0e9a1cec221835b07161cec1ac857c86b7036c3a680030156026402d835b0e76110c504845902b6345a1adc5df0006189c06d835b0d9a2af421d874d015602641f0874b0afa1a5c2d280a70132016c02c805715922cb42a3813904862c1458381f703f605fc0cb833b1759177e02d80550bbd189e055809900b62824300c0db0e9a000c22786cd06b7041c36f83130e09082602d80591659000e02d800304122a7a1acc6910c92101a104c05500b6000c4fa8aa319fa12f4550838f05b62a5a091c3eb0835000e09180db041233f4554838d014e026402c805714e22a3c5438aa700061b3409c8a7f03f60d0c1788a9505b21c6a001c60105ee091c0018a888413048c1c5838d0032002c1048aad18b22a72104ccc50032002c104837b1531082600c800b097a0dec54d412381b601544fd82090c4e015c02a812308aa058a104c05504120e244f982db0d9a113c3a642db8032002c662837a841301544fc8209097a27da104c0550c4d081e10482070aa5001e5fe862f0706001c1ad8359024a0b6c332429789e60a5c5fe862f0706001c1ad8359024a0b6c16b86658aee18d62a9868e824713044fb40db80aa12ac09180db0c4f33f44fb40db8956048c02d805501b6177e67e8a3c81b7177c09180db0bff015467e85f58486286a2efc123096b02ac04c805507c228c20abc57d0da1036e09180db0dd212d433285df028e1a4c02a85f50afa1b440ad81568beb048c37480ab013201542e4c3db1481055e0ab8a0e89df156c2aa843481b702ac04c812307b6036a08dc6350d31036e05580a900b2015451080db1482112421e873f0eaa1acc27980dd8a7e291206dc055148628c421d8a7b02b628e41a9803501ba023e04782471451023e02b8055140a06a402c8a2103fe030404780da81bb015403280670d5e279c50581cf03261ac206dc2890096170c2e48671063a2f8c27a84ef01b60374115855302361a3c2bb86d0811f016402a8a210512015c50281a90156029c025808f07820e041dd8a45045a28fc2fe85ff063a189c06c8a0b08da33ac254412380b2015c09185f50e2229ec0ad8a8316860e2c53280bd19fa2cac56181ff02721a0c35785ad048e2fd459c82890cd60e041164a6594f62992307c15b014e026402c860e94cb056c05580a7013201641f0860f95fe2cac123860f03ee065c59c833b02fe1a145324b4382b610ec05580a70132016c02c8b4307c22cb458282470c1e07dc0cb8b3b067605fc5d6c68514cd2d0e055809900b6015c1f08ac9027210743684a8382462a0c1c58243160f02ac04c805b07c22c42541c5f50e22048c53d8a830486048a541c0ab01320f8458747118e220e3420e8a8295ab091c59f4aab845a0b4c5bb4a838e220e342fa81230156026402c8c9b07c22cbc1218b13005607fc1238b3f017e0a2454186d100be17ec17b82f50b5a2ddc5fa822c95070164597828900ae2b340538099026204e458381f703f605fc0cb833b0cf629a2524c3db165d1c462fa8a490dd3112421e844b0e7e1b44083871106261ba2524c0ab0132016c504c3db16d51bde20985808beb02ac04c805b0bea0f6c54f45f582460e2c1c68cfd0bea2a62300c2431505000e02c8a87051202fc0ff805714e2029c3078a7f1a0e06a4300868300060b4c2d68a9517ea2eb411684f31555183e05380991411) (ReplayFast.packedGroup 6 0x279c2048a1a86ff015403480670d6a289450582ff06990a4602a833f146e33b402a8a3900660d4c0d4811f01aa012c132831d03fe17d2132c5d5024108b6123808480f702e403d411f80b20154510408f811e036c22a8cfc81270a342e0408f806a000c06d808502be04c408f838b0052035402c8aff15ce023c52c824301262b7a047c08f04862b7a047c05915ce00a4047409383fe019405b86830b5a174c5fa829102420dfc049822c82c7000c08fc0d50b8904762be83e70b4d036e0b18035023a0e341c5835b16c6036c001808509722dd42688ad500b22cbc09a80d5017e167c14485ad0ba62fd4121811f16262d742fd81ff06862aaa0fcc1890302294a0b1c03504ca04741c68003026a00a406a808501da029c04c805900ae0154368816319fa2cbc17b873303f205fc1238b3f0b3e0ff42d74265815602641ed8003023a04d401a838d010a016c02b8431090a10743668059165e0bdc17a871b16ee1d1a129c64f096d047601a800301da015408e838904a628e413280ab014e016c02b8019001610c41bd8c910d6612a2132c035023a0e2402a82530b3628e2129c003023a099409b80ed00ae01540b18381198a177c12943818d9a1124368425381da106436584430da10476001803501da015c02a8253023a058c2d183810d9d173e1b986c88b47094c02a800301da015c08e81630d5e285c04281a900b2015451180d5048e28ac14485a181822fb208ec05502390ff62e6830b01f5094e02a80030266285c08ec3fd148102160018055010a04741298135026e28ca129c11d006a015c02a8a01071a2b0208ec00301da021408e805500ae168450082531a15168602a8085000604d4076811d04a628c22cdc00301da0b6a042c0550cca021405e80bf016e166c59a8a610b462bb22cdc0ab01320f7402d8d01010a02dc531800300ae2afc06a8059164600a411f8b0b011f07fc04c800b0112173c13085d10b420862042c0030052017c042859b011e006400585b593ca0dea2cdc3fd06b6000c02b85ad0ba62bdc55f84138352082606a812081fb06dc09040858b5a174c01a838b071a000c02b8b4b16922aec06a80850992197c5794085806a0e2c67e8b48806b00d402d80fd010a094c5a740358826016c07e808504ca00d207ec0ab0132016c12380fd07ba2cea07ec0fd010a000c20980290b6a04d406a859b0b4608242cf85af0b9a173e04c80190016021c1bd817f0bc9166e2da81350052016c1ad82090b3e16bc2cd82431622299c0ff826b043116d602d805706b62b222d1c0ab182103f60428413000603b4053809900b60ff407e815f0b462ea40fb81238902048a2d1c41300b602141fe80fd098a1604209805b000602141fe80fd098a057c07685a3068607b436280a7002a106c2af83ed02fa0c122d1c0850826016c00183fd01fa057c2d181350d8e147c18686c08b47016c02b8ac887fb094c132ccfd0982326a07ecb6b071e2d82042c05b0b9e2bd4042824715dd0216001805b00ae173c55980d500b22b9457a80ed082629f42cf82890b5a175c2e9811f15f603f40428a5714a20bfc1328aea810b000c20985cf00b62bd407e817f01da29f402c8ae50b3e16d42d18289017e0264005808504c20c3c15840fd80b6015c55980d501da29f402c8ae50b3e16b42d785cd005203f41fe85df15fa0dcc1b8824315ba1adc14844ff81aa13fa2f2c3fd01f9173e1ad84130006015c02d8ac901aa04fc2e2c0bd00521a7227fc6a50b3d104e02d805506b628f20adc18902b5102604c800b04e6021214bc069040a0c720adc0b900f903762e785e481b70064005847d06f5005e2ad841a800702ac04c80db07b6005c02a8a31002e016c02a8a3d002e104c2e2815b0006121402d805701b6116420484390ae213fc06e840d0c4e10ec1df84f500b201540258a21148a13cc3a386cf0eaa1aec0e8829689ff02ac054853e881b015450a40dd8006121402b8017082617140ad80a701b602640fd834303ee063402d8ba9081210e42ac830481b7005c20685c50006016c02a80db0c5e19ac06e8a13099228f206ec05501ba28442648a3881bb037426484ff0c1d03761a983bf095602ac05480550096104c27a8a15036e16fc4f382471452172c31985ef07061244279858301b9172e03282890176172a335c62f002e171402a8a0f099228c2317c01700aa18bc332c35b1461183e242860e8c5f000c24281cd0b8a005c27f860f86b6133a27fc0150016130c23e847f0826056c08744f580ae0154502441380aa27da14acc9d0a85036e00b805900aa0d6c51040178156026402d805901b6005c1ee8b2c802f171400b82950c0a02ac67d8295802e036c2e2805b169e2a7c0ad8581002a002c207810f08fe116200bc0db00b60a54209801703fe0d6c1218b108827016c1ad8a9e852b1034055809900b60f7468040178b8a056c06d800301560264123801707ba15fc242805b00ae012c5648b3b160a133c0db813908b21abc36684090826122c21c85710da9005e06d85c500b6094c59d80db002d094e2648cfc802f02ac05480a70132016c00c800b002e146c28f83dd075214ec12f808916d22db45998a6709fe094a0a3c2471671036e1c5840d0b8a02ac04c805b028e036c0ad845507b634020a3c0ab01320f7454c40db800612141c583bf081a))) (q (q (ReplayFast.packedGroup 6 0xc4442f4a7b97722f3a538c2cd0605299e290868c93cf0c3442547f5901e2f8452247e193ce214a3e5c7e106160c4c3e547e18fea1f82532c31106261f5a530c30b10e1296646d830d10a1295e189831510b1294e18888a494a30c4445b4a49862222d243dc30b10f5288651088d8948b14b42b585869487312432083b2946f0c444504a2d862222f2514c311115521ee188887a944b0c3442b4a21861a213a50dc8d7061a213250cc8e314270c2c188887c91c7216418688e2942302c4011825e9417007c12f4a0981e61e5a3f2c84b062a1f92502c30d11c12806193840893f70c3446949f7862a1faa4fac567119127ce45a83111241279e18688dc93cb016416b49e380b20bc416b4985854a0c0a3e5c3110f951f863e3830d0fc121de020808a8fb70c443ed486f83e21332236c47b08d9203e26a852d0a011fd618787f4901b0c443e7480986160c444374807862a214a400c31110ed1fd618a88468ed30104043475586161fa23a8c31311b11d3618588068e971f8c18788d28e8f0ccc2b985928e7f157c182473b844209f22efc35f0bbd102620485928e6715c42b0471b80e60fbc20a841706be1b1608180248d4b1a945ed46c18d8a1b02388c797170e234225ac073004a043425a4705815e04ba331c6530cc51bfe010801302251ba607a80ab85860b4200cc01901551b7e1fa80248d6303d45ec4589861626121d7c9250d62244a18dc56d063616220edc1db016502ae05583ae8dab0ccc36a400789aa159c00346d58ae6165a35ac8f30d6a23e2107c567041e2d4a368c565087e312c35146cf8fd60c3c46d45ef8bde1aa2366c52717b51b2e17586c9838203940be46c78aa2100a0b1c32702c51b16189830b10191b063f8830f11c11ace35985fc8d7b05b435dc32119f11ae6189883a8d6b1ad447f46b1921214e449445fb8d6217ea2e8c31902da0c122e2c5c50ba119760b683190cba0b0418245d7856e175a35bc56b0a4e161a35ac8fb0a7223d2359c3130616202a358c3130616203a357c0f701ea1dd2352c5250a5a2462351c3e719a51a7e01282cd07ee158233bc3e70cee311a34eccd30cef2f14200467193a6121c4e4466186261fd2328c6510cc119ae12183488ccb2f5c203465f887e101a31ac2bb05050f8e25b83e30af918be351857a8c4f0adc141460f8a4a2f6a2fec7ef061e237a282c5050a4a18ac35585888bf71fcc18788e28beb2a2c5498585152117be3498c088bcb149c65445df844213b22ebc2210505174e2e98313061620022e9c7e5061e23522e8c7ed061e23720b1c1630b29173e07081148b97246429689268b8b0c2c18988088b6b15942b488d08b4f02e461c45a3835a2fe22d0c0bb0ced13de2b584f68b3f0194677459b819a19ba2c1c55d0609005628e80148a73149466d453781a6328a288c0d90d3d143e23f8c3c89ff00b4620435b88f20d6a02ac1c500a908b60e2822c82b700b40ad44f58ae21bfa261c47b18e112fe0df8c288973032461844918a3631f2235c1c508d508462878210883b10742488088896b0d7c20d44918022004c12f80b1075111b60bc84710abe0c2220ec09d013e097c01183a8881b0f5c15280b28813156418143fd98ce14121c0c32718c50dfe0f68ce286b705e404743538b220b8e2ac8bb485b70adc60242d7858a0ba2150c32919e10a462b88590841f31442bd41f98a8e32742be416387a20a94288853a82af0f5c0e5858d0951051e2518116824b0c4c18a8856823f1da4221877281b707e46568ad68153054c5ee4099818630ea047c3ed08e102162b285ab0b0d016610782a080ab0f3c23684a88097039417140358a6e02c429c401584b209f2005c03d00c1001e31a85788007000c003803500ae002c1c6835b1599002e02b80550095000e0038035000602ac04c801900160f6c2da80148097000c67e8a0480070d6c0038035000603b416d801580ae13d41c58ac2800f00d406d8353000e0e2c1ad804b00b22bfc25f84b5036e005202cc085006a001c1c5835306b601645958003026a13fc0a3404b81b6001c0018135011e10ec0ab86990c9e058c14840158956000c0038135006a0e2c04780db0876035407683bf01fa33142ee86cb0bde1b4408e848e800f0d4c04780db0006015400a813306fe001c26484bd0986183c50c400780aa0d4c06d8003011e0054099837f081a12fc521800301b6023c1a9801502660dfc20684c50b0200d41df81b7000600540998353023e021406d808f06fe12ac02a804b048e28a4144838113ce019405d85cb0bde12442c180070a3602a2003c035023e06dc00180d5077e036c09282d700aa10ec0258a4509e6001c3aa40a9815602a429e43818132002c649437f81da02ac053809908b20fac20d848103ee0f6c206401586a6023c06d800306fe116407680a70132015400a800b07d6106c240847903ee1af40be808713c50dfe04786d101b610ec2be86970be60e4c047800301da33142e786ca86a7036c047859b13ca116214bc3e708010a4621d84b70d99094e129869884cb03b4662422b8bfa08aa047c08f01b60064005845306f508b6236817c811f0d6c04741d583521682047c035011e047c02a822d1452036c042815f081a03040d48131000603540258a3906a600cc148837f17e209940ea8297063a05fc0c48a2503fe) (ReplayFast.packedGroup 6 0x10ae35d816d08860c44441889b08562292053c871014e223e62a821105dd029e00c88710d7605b454d83111126223c44c887f090e0e6422480a690e32bcc555816d15d60c441858873100221b4438843f08570e641b98676842315cc19982c50e8e33c4108842b0ac12bd61b9896695e72bac5098311061621cc400886d10e22bbe1cc86d095db0f9c6584aeb80322022573c4a309852b96222865095af32842bc4acd90f62892564c97d061623f24f3c80913ce235254dc311112126fe22489be949326fc22687b492a710f44a949fb82922e4a4acc44912e924f62b3891c908b1c44489843d11f91c46224844311e91b56221893c8ca31ef421e87b28ba302842e844a985960c0a21cc5650ad2159c4ac435b86221e0a12fc4db043613b200cc0190902344a042c399014d006604284390902021400c825f07d6105420d843b095219441ad8a248ca315c434584a515910d6e1d7835b0ad2286c2bb86910d2e1a643f0863f0b4a193c23283990a8e12dc1db834104da211a254c90111d2243c42789131222231c1cc8569159a15da232c9fb1091108e0b68ad687231354291850286b722fc151c30d1089029e257865108c9021600c8481010a0fb41ad8179082a121421d8423146e0a8c16280a7072212a402d8929119e14942b68bbe80b7016c52488d0895324844ae86228723249453d8926814f0e444894085803212041f58bc7082a10ec04280a709520e42053c3eb058a15d454d8a37014e01bc15144a98daa12a456e890b11e221643888399159b1a4431f81f904da0eda36ac907124e1b162438a7a895325744918c0d12090e46487891515ba2442053c48107d6106c085810309b613643628bab014e12a41c843af90aa0c3446f423b869608ec1a641bd8daa0c140de819e810b248448488ef07320eba02dc5250109006602d837906ee00645e383eb0ae228dc0018acd00de025c1938adf860a0c1c03882ca95af121417e468780de01c41834097812e02840fd8686959b0b2c012817505450b2e16582cd0049016e00c805b0873128c1ad405b8902006412f805b07d62f1c252841b07560f64564830b08712b262b8832705222b240c6830700e22942564c34d0e0b0a7c29d443985f210e21b3c307060a01c42ac8a5080b7120400c83eb0836041c081825f00b60bf417c857107b20c2c1b38439862220044388ccb10d90d9e5d983ab0e0a10e217ec2e30d15016e24083eb0836042c08381030032097c0378173025e15c421c8a3700b600941b382fd0b252a76193834a8dab067c0d180c503f5097e24082c506660c0c36a825f09b62a6a36ac333058a0c0c17782a50daa0fac212841494a70a6c12f4a51864e2f041838a2d854a1642177c2c5066615cc54e82ee94530c0c10885608d170c9c2c94019890200641f6835b02f2121423a83cf14a610542118a3705460b143458a29145a0c444358a498ad2188a345c01907da12040bc847506b60f3c5298415084628dc15182c5087612145288a7b14920c4445c88690a4a15b43454a658a4a2b32528c48100320d6c1f6817908ea0f3c5288a5386be0ea2528c485082a10ec508856514a615ec347831116fa229c43ec52517e5006643e8018946f0b2c26d856090fb29442428a6510fa2b2456b8a3695932a8c188888b11720e6429c4aa38aca188a43ec87d14cb294c5518a4894a3299400cca5100320c4445d88a3111a0e641ec80351162148c5b94a6594ca006456f8ae5146e0c44564468b8d16161a572ca4915bf29945518c0f15af0c4444f852508922b5a56ec52515af0a545e74ad589aa14b46308ca8959f08fc2764ac9959214e41cc888a959b1a2c5f94ac991120e6424383d916e12b160f4834c95770c4444f4a6594ca28a2362c4810ab6136c26c86c508352996529887d90fa284618888a890fb0c4455988a68e37327c60440558a4e150a00cc07300320f3c02a84a90ba302b40e58bc080330c441ad8019090229941ca85d1117a22ec43e8a1110d615a41d6802300261c6c21d857b0d2219cc5a988b090fb0c2c43e45d186222aec1ad8019090229942e888a1113e159429283ad0046004c38d8ac388762af614a857a8bff16942a145d186b600645d98481072a14e445c8565157a28441d583ad015e008c010801306d60d7c38d841b0876041c2bd812f0d2617fc2e84abd8a720c2c43c4abb94ca0c4445388ab11522ace2928aad852a3022508cc55075628441d6487386220c2c43949e3864231542ba89e295570b14199830495530934550c2c506660c0a532ca651556130c5248aa114a60e541888893113a1b4445b4aa195422aa24f2cc5506422792554caa914912aae0b1880094030c4444e416382c628024aec5650ad22572554ca53176620041d583ad016202bc011802106d60d7c12f8c55155215fc20d841508760c4c188889d0fae21940838569025e15ec34c864f095e121c21c8571116d2aa62c0848114c92a8e188889d181e22da400c30b1001201e53288070fd92a861ad8a64944b289447049f793ee214254fc3150fe52a7602c830285470c2418282a304bd21d6188887495370b146734a998aba0c0a54bcc0b0af52a5609287f08fb70c4c3ed4a9186221f322e8c4870caa1aa463b858b8ba2162a545c52d101e2f846544a8986222262543c311112d2a0e188888e94fb)) (q (ReplayFast.packedGroup 6 0x11ec1fd817710f611ec5328471075205dc5d541bd882e040c0ba80eb033e05440de42c7858e2b92575c0430d4110f6454843d112d10a6214841f0ac12b9616480248ca304bc218444b95ca194422589bc882f12041f780250206105a543ca87137f110c4df4ac58aea2f4a174ccd50aea157c1744953991a11624a2c95312892a6e4ac897d087a26324acc44312b12a1e4e2843d13a92a0e5a28b37067e2be253ac047022507ee31086a883c7027c05781fa83b7078c0ed4a6588f611ba528c48708cd290e04081a0945b0fec238493d8af2302449e45ef8bde2fca2efc51d1a06096426b851d0a3214541e885df074d0c961918324944b14746414a218a4a2efa508c44f0f112816221844f0ef91ebe221844f0f5d27962b2856912c124160bc847491c7027404d8338919b10e42bb48ab8622233236ec1ed0d3b0c8436e43af875e1a72452c525193e2f3a450c3331859223e1938c2c8987124c2614885866e05cc1824883866a28b418146578cae2e0a2c5c1790609118e1f386910d1e194c5be858b08c518be2b2862e90fb0bc44f2487990f222822c4c589121121ee25083a908e90bbe2ba82ee90f30c4448448738c7216da2cbc4850a42165a438c31111e9218656280b290bb331c33e47e186162442381c87314411b460b6819e8d7b2aec48346a3862222ea1d7c30b075d1a7646f831110f11a6e62386938cae140233bc3990765198e40087e08c83067c0d0803f02250f6e05783da8ba30a9414845ab87ea1cca2c2c5250e35141e0b68af28967220c186896888cf0dcc21e841d97920a5a0d1c42b02bf010c0d141478a4a0c6a03bc15f18ad016e2938544803301dc0bc84b300b6215c00c83671409006603b8179003212cc02d89251226248449484c3090a051c35d88cf0b521ab43278845095d051e2598a2500b701dc0bc847b028e119c00c807702f212cc23d84c3090a107435d8507087e161402d86bb0c81161649385650b56247c52289188a0f121455188fe883b12142c0841d039a238c3f083af0d3621f220ec5d103423364036809d013e2f0460e841d1841119e00c84b3108a01dc0bc850706ce119c354869309661aec1f888c68a0f12cc510446780ee12cc488890f0986119c48a44b380ee05e423d85070d760d9c26184850b0a284418888b5111622f445c88690b521a9c356863f0c9e12cc0e681a107e601d423a8395076d16a6292856d0b0d161600c807702f2141c1b384c3090a1aec2c283110b5210fc32086770cc62994435467790ce198e2b48bba8c8325745dd45a9890a2a8c44c458580ee05e428383670986121418888ab114a229c2a8c5ef10f90d9e19383668a0f141c43d4531879e0ea2283c07702f211ec0a38077098612144398aa3142513f624284c288cf121443e44658a4a0abc38d43e980aa32745e8439781ea32f2177c2f517a5099e1798c84814f0b0c16f408585ee05aa03bc0a70032211403b88ef11fa242449083e70d4501de0538019010a0bbc422850708ca23144268905061a235c03b890b09fa0fc203bc8e706e61c0c65b84010cbe15342a883e908ce0e5c2b4857b0d221a6431f86730c9e0ee425784b700ee099c24685030a6216142d4813317d9119e1b983b318d61902232c46507ce0dcc34e82970732190c65a88ca88cb23042b484650cc623c4193857b0d2e1694476862314ea150a211c4610846119a331c5691819141e0538019010a0bbc42288e511e623e442583990cc6153433b86910c7e19cc1db82670a0d198e47c839910961c0433188ff0ae219dc348865317060c340b68a5111a919de1f888c28cc7121c3318cd285df211447488c7122623d41778900814f0214053464b85ee32ba053c17f014e192c1888677114222d444586b587ce0e6421e869d86e61a7233bc30b062210fc33b888110c215a41b9857b0d221a6431f86490c9e0ee432f84af096e00b407a81ad00f519de21f831107ce19dc17783e710ca1a8e1b983990d3b10041d985f90c9919de42e8887058615a42bd86910d121354442464b862222a444188631136110c177c3730ad20bba053c0a700322a6c4048311112e217c2b484490af613f634c864f0ae212bc242868a814f00640bf80a70c960c4427e88a1116a222c45e83e7073210f41b9869c89fb0c2c188843f09fa218444088a30ad20dcc2bd86910d3218fc324864f0772197c25784b7005a03d4246807a89fb10fc18884fd0caa21ac45b856906e60e645214655887e1b1227ec3e7087e0c4442e888d110e0b0c2b486d1090e31242bd86a90d22161c27e86888c97006405383111152220c455889b0aca110c1b982ef97ae0a5a108c373052d029e54d8a83062222646078896810b021417782111541021600c8085108a029c33b864b13c6286a325c64b0caa1ad40b686bb11c61f8423283990d45192e325829713c60dcc23246b595da311c4788399124519de4748901121e0e641b986770d7a2882053c01911ca23cc47c83990d6902160538085111e21ea042c019150e21ec35d805902da0bcc5728a11062222f445088b51116121c042442b833e068c0628088814f21c405386bb111e05b4575842a80b3315402c8af7864215d416b4aeb862210fc2be86910d2e194c2d28aeb116e22344518af387ce2e0a575caed113a227c011c5250a850046008802306f5) (q (ReplayFast.packedGroup 6 0x1d1c24285ef0a4e245a597c52717012b0e0fc891e94ab24841f48916905f11fc41747478e8e248c48b8921123e15ac2bc86970b4a0152465c5270ad621723f6c44304211d1e49087ed0e8e232a3f6c7ed0d1a14842b48ac3123d1fb6597870d0e161fb452a84cd09961a34155c3cb05552cbe48f85930b2a24842b18521165d1fb623f87ed061e223c46e49fb93f61cda618c451099930a624d892290a7214c18a80190fd91cee28f82b70e75309652a83dd0995308661089d90a5a2772610c5250a4e275a60ec9db13c2148c4ef442b88f605e421545198a32144c152853e90bb21742a149fb899627ec266421384ba084a089c04708222edc0894c1b95c62ae409c8a1e854f092c15382308caf0e6432b850097ab121c5ea4c118642303e1628c8498170c9c3d6c7ad0d15300e0f78bf29483146c5204bfb89461a2a597cb2f0a852fe6255844908792fce15e834e97e306a40eb448b8892122c53d47ad86960d2406785908edf1dbc3d680f301ee1e3a3d6c7ad01e223da1e2c3c5074d2d9e1de8c988dbf068401f819e81c7038c36f40e181c205f25b1c1590b350eb628e825905010db61b683ac8807152c2014af9865230b2479c8f301e603d43f748f3903603c447d481795f2205c07888f295f303cc07a87e6957f01cc1e78ca48aaf2afc547813514610bae2ab855f05d528265b38a089563147c2764a6b8a3a096428c42ab8556329a525c1890cf5291e01a853f07a21462520c4d709d9283e06883cb18490a7e069829f180506ae0d5828b0b8109d613a8aea8f572d8c1c58a408897112c221844f08921eaa0c2c185148d1d9e3c283130ecd282657c8a0f027a2ac232dc13d02860514535448f891e196a3e3c6af0f691df63be8a090f9e03d43e34a0981e203cc425477d8efa1d8c07b87768ef70c443bd4819808e04523b7c76f103203d43f546af8d5e28243f946ed8ac20bec28c46db842a005236bc6db06261b5a36dc6db062a1bb206dc0db14951b5e18886d68baf147c2eb469386861a1a28bc3990d26118203cc0790771028e17b8687014a028c039806d00e201bc66081e519720d3c15b8327003214fc28b433981460284038806f17c60ce41834be3858a19a25f0c1010252114c0b34bdb89ae008412c82cd162a305c18483d102f60e9a5ecc07100e6305a5ebc259002a2f4e14080c7010d218615d886097a30f141ee482f83da1332414c829105d2f2625583de841306d4104430385ea0c0a5e2c81d01ea1fc25dfc43f088e1eea5ddc30b12352b5e26a852315ad28a60dc8bfa85fb06fc0dc82fc88d70c042358a289773148c2a14bb38652313a5d6c32706912eae16585608d0702fc34140cf87ae033a5d4c571094e164a501c04d009e014c5014b77809a02fc14380948cf70cfc145867a96eb0fac21ac575025610d25b9c48717e52dc623b847f02f9030e01b80c296db01043504ad387d631e2527ccc508fa11440238414860704ac0b3422d8a4a140a073c51d04b20c1c181855d01ce08b428c454187ae15020c2cad3030a293a20dc48108352b4e0c48a4e950300d429d83d70b2529de196859294ab132c06884cc9497292c53b81831501293e52a8181149d06160c28ad296d32cbc2a346118b3a18425b3cd11028a04e45604b65882229b626684d1079229b25aec3cf19e529b606983dc93ff026c05783dc93df29b44ff89ee949b114426845eb80d2019c52645e38bc617aa5acc00f00c12d1e1e184ae966f146c59b42e1809e01441704adf97ba092a294c5290916161a238c47108ea0f3c1af832515bd05a6095816890930c4c42445318ab611c423a836d0a6120b61e783a6891f123c3bf843f0ef9196e44b88a908821e02247c44d088e22420b8c48f02e2178c32d411b823615da414c82b105a20a414a4b45856e0052414c82b0a4e20a2237c3a508dd1f4e3e983110fd120b6604882c95cb1494572834d055a1c6a02bc05715be03940124b4386162112217cc1b078e10ba59fc25b04aa006259dc1b704112ce606b81a702e129b609f813914d92cde26b8514811f11e40474b35964a0b645a2473f82f21cfa03bc47b02f201da114c22909f12cce1ca8512952f10fc54b4463890e118a597cc9d0af12cb623c846e802f147c00b84ec96572c5412c8a98962b147462e44138266104a482c47b120913fe05c84fe94df11dc537417788f605da1dac47907690aee15d82b30165043e0238bb7021d2c4622a8cb2961f011c1bd4b0b8b220a94441830701ce05f2583c32d0b22164c1a58349019f0a7c067432d865a0cac05944f588fa13d24dcc443089226e2582c487179518d60408634960301bc0398474886704b421a83d30865049e09382ec958b0b2c01280ff02ea0fdc56240c3818602224ffc13f026627fa57fc5e30b5d2bf60f68c3e837b0b2c0de4945908a0c2c54d46d58daa25120dec48107de06f40124afb804a05d456f4ac5825203aa539c2c5158929be249811693e329bc5078d0f13e101260828048945b01cc539417782ee28b2576c3f319c9254e4a98cd485370a6c14f851487b7026c1ed4ae586322e0255bc1c101ca04ba539c35f0049281e1d684d906be13b24fcca07150227e409c8a72940f285c503813f156d285e0998135142d0dae1b583a68dab112436a4541855615021e9c3d302a9299621d84308753) (ReplayFast.packedGroup 6 0x9ec1138ade96030c4c0e9442f816210ba266c57109991ffe22887fe8ba311ec64743a980420ea2238cb0108e110be052842e815b02b42e84171836605c20d5c0c10355296628e8bd680af1a1c02b44a98d0e12a242dc31110b51e76221844f0f39262e1568b68881715841b1840b161d1ed6221844f0f69163e252858e865b110c22787b085230a44252832c90eb0c9c54044b1983221d452c446d88f6342464781cd010612c4242846c8fc31f844c541fb83f61caa4f4c52513d1236e0e988db028e24722c7c5710b1d172e2e581d298cf231c21f88c2810b07c40424c63856e2f02616cc2d18d21a323a6c911087e23ea367c6cf06261d32605cc0b0f2514f61e5853c943b117450e49f58ad227d20e5c1cb069531864aa843f128d2036189880c8ec70c443b14c5d86221f2262cc49313f51da63b4827c98af30f462048ab9156219a629cce913c91eee22784490f75313614b8906977f0bdc22a87468ccb0b3c33247d98fb231345df4b3783da00621d3cb37182e14cc1d341a5808201140d24593894a164a219c3f70865314624d84ce989b0c443ec4c4b86222252624c51f1905310e1628ad49883214418a80190fd530f6188831300321f5242acc3d10aa00645dfc3150fdd26ee5df89bb089a1ec261fc8ed03a60e644834c3d862200643ec4aed858a2bb261dc22304360092363c57b0d22192430b86c705a130e601284338aea10ca3b4c76904fd30a61bc8b7e856313641584c1d8622247260cc30b14b10cc60078088865f0cbc19880b290170c4c4054c0b86161e82365c2c506421b2c35d44cd893613325b5c47716d5300e190834a824f0b240934bf987ae21823d6c10300490ca619487ac97e70c444224bc583e62fca596c2f716592f0e17b874697830bdc664445785ee115a5d9c36f0e6f114439b49fb88fa0fac662845113f52c2e228882e8e8f07b46608747105d11ae58585c885430c9c2b98ce1054211ac62a4b0785ee313a3d6c57305e61eb2540ca810b21163e0b78b06899b13342c74bab82e60aea5d4c4a50165298e5318b5507622d225d3c1d10c15077e05681de974b1a1c5bbc2bd16ed295600c87ca8007000c52a440d80061032583c003160d0fee00183fa88d3000c23444cd800613325c9c0031755042600181088557000c15545ef800617ba3a3c0030e8d1eb600187ac957f000c55f40e38006038a14fc003053d2186001886096ff000c636469f80061a7a5bbc003183129de0018a768953000c25442bb80060aea196c003065911c60018470885f000c21740cf8006033a57dc00315f52b160018ac483b7000c0ed41bd800606f2516c00314590c960018324882f000c20b42c780060b1a165c003059512d600184b488af000c22b466d800619b25a6c003174d0a76001829c8167000c0594025800600921f7c00307dd16ae26e85aa962b137c58a41df800602bc4ff81de8e1715cc00183290e152a6612c8a9914d5022e0458b4d0082290239fc73f12092dd62af890488df000c1fd846f0049137e00184de96d7000c24b8cc3099a125c2c74335866a14d42c841178ae2045c55b8cde88db000c2368c7304ae0fea5b0c1b9031a07d259cc1f106952cd65cc834e965b07941a74b0b890a20ba57fc02d00f52b5e28e85149587159c2918bc295832cd45604a4383d2290a52ac55f07f60974184415f808e057a3ecc7d906262152234c3270d0e302a0b7c2f71805037606e816e86d711a41e7836a949f149c5b943fb87f60fe40124a3d890a12ba28bc4d50a46145a266c593099a0aac26544038c92100a51cc56715ad28ae53583d11629288e3e582210e9700541d68a41018e310a154c74b06160aa250ec85315fe248a50bc4bd07b127ae12c8c1e881b01c4206469580ce1a524f4c3f116fe0c6a158c2b1174910f621e88178886205a07bc8f30ee203dc3c949d5938a11044ea4923805202f409f805e903301a41438bfc902f2fe444847c798423072357c573092e164a09dc0bb17d9043609d89ea81e31abc3e3881f01e223fa00dc01b021918460888707021913be09680ea85630f4c27741d981820ac430881d88f532edc40c478b902e1ea407b878a8e6f0fac39b47ff87d62e4c39b40f38ffe2f1407980f111f91ffe3d9877301ee1e52154c3130ffd08c6306823105522cda490c30b03a5042608081090049247e3438bc085570344155490f80d22dda1d4c01f07510e6e1dd839a8b1b056433745418b1a150247cc2f1176523762298b7490a7060459c47ab88f231322f5c0650bd51c1e1f58a4e8ba30cd4585445788ae1c1a1d4c00f07510cae19585d0826f04dc50b4791818a310a3acc3eb178e2cb40be45ff944628744f48685145517be0e18c948b4704ec2d143e387c61eac1c6838914710f8e5b58b61071e28f20e9c9210bde243c0e988f9087e17fc46e875906830d041f14759924217bc48781d311f210fc56141d38bfe074c3ac879083a724842f7890f0bfe23740e9844d07c51c3628f83688e170bc43d645ff985217fa333c5210a8517fe52a89230ae217bc487891f0e161c3442983270d160a445d48485094a148415d834d039a12c42ff866694ab295448f4c298bde243c22489208eb32f1c2e245ef8bde24823a3c47f0eb231ea2f7c7470bde30a25e1cc9f0af1245e23f8bc28da303b436845ef923e))))) (q (q (q (ReplayFast.packedGroup 6 0x150c1ca87548bfb10fc2fe47558a421242328c5cb16ba02bc32847518f6e0e643d2441988a61062129c5350a6602ca0e7c1cf04a51afe3b886bf062d1cce14b89a88e630fcc399472f886e0fb21d3c3a706be305a289cd071a190e861d085330a251cb614b89a48e5327bc53c8a0d026a2aba38cc19b0dc11c5e22a84cc8e2b0f5c26546fb852e2202332c0d30cc91abe1b28b8f0a250c363ce830d0afd199614d82be88eb0e1428c43f982f211ec1fc83a508e9197e504865e8cc3027404f853e84fb2f4c13e465f95062b043cc45fd888e1efa2fbc9d50f8917c665d8824821f104408745e18d1a0f2c616411f823e1114227881c8ba70d941ea84908b9733cc28c457f940a225c2228780882b10542bf84ec827b2c9409e8ab886eb17841ba45158a3a189a27ec77103f21dca244ca470a290a9e153834888db149442e43ed969e33fc518437586ea2d2a1c5c52317fd0dd6519838b16a108de5bf8219858e339a06ec3330d5d00ae1f6821906be11d2003c0071266001c1138007046e147c6418375000e00ac06e8c67087e0c2c496402b800e0374015823681bb24c418588c68057001c2be86990c9e1a44329864914aa0dd4015813102fe122427e830b0df62304461846d01ba231227ec57d0d32193c38c892b125a11b435a892e8913295407684890616230c65d81ff118912264968cbb03fe24ba1bac007046e2f1c0154007800e0dd42e243f188f605e4298437586ea001c4904375800e0dd423f873100561154266899b132e15a42bc86970b4a01544c74375800e265c0158bc712f2262421f85690aee1a5c2d2813102fe1cb439786990c9e0c5e2a184b7095e151c5a3828d035a2fba154c07100da0a020a3c8d70626200a003c1470f9600ac003814703ce11fc588856914320ebc151c3170af1051e2b482a30af21a3c5be86910ce600ac003845506ea0c3c18582a90bfa051c2fd857116d61f9c1cc8b530d9d0dd6624800685470dd415180070ad2174c22185770d2e16944058023157a299c2fd4375800e0a8c2b4802b0af2115423f81e719661a4432484c306820c5c4b8897f0fda261a1a0c97b12da1fb44c143178d2e169401142a3800e06ce28f873c800f06cc00382a308920c5a151c1b3000e112415141b3800e00ac5e38b43000e00ac5e38958800f29541ba80070ad20c2c18b83410bf903761f38cbb052e2bcc1cc84610066035c0d980dd01f50dd6003856906160dd4474834111d90dd61ba800707e21a44324856903fe084418589010682241a1bac007061600ac5e3856909f9062e1368b68800f29542b485770d32193c34b85a50d22192431f800704c200ac09882a905460dd42e983730316101a1bac2a90a3e00ac229848904421b3c50383d917722dbc1cc8982831712bc25b83b903160dd2244c51f0c2501ee4b2829712cd001e0ff85690aee00ac34886170c7e1a64327807b0c92001c4b482111301001e2b485770d22185c31f86990c9e01ec24488d312ce0b0c1f3800712d512262b485770d32193c34886490c7e05fc13081310b950dd60d68afe83ff147c681407b978e05fc130813112ea235439489650be211b44b981ff095e12dc24483b3076e0dd403d45f1978e259439480ed01fe04140558b7f042a2ac4257836f161e12141d983f518e607fa2e5c4b7095e0dcc1dc81ad15fe197a27ec8f511f60d061a08b6884330fb443d808e8057086401584fd061a0c2c3bb44fd805608643bc44f988921db2015c21900561d9c187830b0ec90c5e187875485471d44402402b80560a8c10c831686371e2421f878c862f312418582cf88921e32151c21900563124224879e8433113c015410b8216040c5bf402b8056086411bc7df0cc222fa10cc02b0432089e151885b117d0866624802b043215f434c864f0d2e169417c82210a3e2b0c15685470f3631bc4a8421980561e64624857d0d32193c34b85a5126224d438b871504c2089a015c2190056198c01589970ad20be4110851f13162b0a113c4af0a8612dc0d68547168e0a345d34219805624820ffc965073225ca015c02b0f9607fc2b485770d2e1894015821881ef03dc47987b08433088417c830f06161b3c11387ee83ff00ac3e5802b044215a42bb86970c4a0be427c880a80570b3c01581ff075e27a450c41ff862e00ae17c82cf0ad215dc3478b7d0d2e1894110802b061615a40ff85cb0636249a0ffc22711b500ae17c851f04422b0c15685690aee098434c864f0d2e16943128c8309fa11645868249046e28cc592802b03fe08642f88bf50ad217dc1138cf70a8917de6058c6f0fc113f628f8c83012e15c43d642cf8ad20b3c27e85770d2e16941d78023143113f616783178ad215dc34b85a514aa1a342908543075d0b3e17c85690aee1a3c5be86970c4a1a4432482210a3e2b0c156870d12ee0b3c2fb88df1322267c18b84fd148917de11388a513290c5e3d086b113050b3e2b48c8312ee098422c8b0d049208dc5198b25005607fc10c85f715ce09840bf8317059e199465d8af492ef25ec11389768f5b0fac3d68a3706f20ddc0de4adf894e2ea2405c80b11bd0a8e18582a28ef31e1418887788fbf0c2c18787de8453135429782288f5b147c11084811562005c12f84d902161eb2561c27d0506183456f44f98d9e089e26a8a390a462b0c12684f9055a) (ReplayFast.packedGroup 6 0x73c1c585690aee1a4433982110d4615a42bb86910ce60e2c0e782110622222444f88b30732203c4564211987e249c0e981d1901e24620e7cc5900ef007c1c5800703da15a42bb86910ca6192423f807704d2074418881ed08fe084457288a3111a073c44c4211913a221c108889283a3074c0e881b315ca073c478426984d20c4448388ed11f6073c0e94077803e0e2c003807719050e2e28d83439906007a195c51b1905005e2408ab10216005a18ac8a7113e1b1445d42a78e5a26aa14bc19d04e20d3213bc3fb08e109a64598889112a073c44f4077803207b423f83a902f2190465c86df04ee1a846008077122d092e0c286fb10fd08a662688fa83a323ec57288fe839f2bcc3688cba8367241c572890a830b1a5c2d286910c7e1d5208fc84d062a1f9a04cc31318b9010e472829711cd007e021801f0a3e189c39d82b70132183412582f7030a044408f83d90896116412c81b301ee2a9a0d9c44b049a0adc130833b054e0c4c12a81b308720e2a0d9c327069a2ebc17e866c823f0614021801f0a3e189c04c82b70e76183412582f71902047c07b832d18a615dc348864903660c4c2f8881a836723ec65d8906823f010c00f851f0c4e1cec15b80990c1a061412c824b05ee09340d987af1472073c189811e839f110c47b41b38086007c28f86270e760adc04c860d030a0964640824b05ee09342be86910c9206cc0e7831303a20d3418c8229107a28e441b42298c1e1b3441841d18a3e16043c881e103e60d0c558850f0b05073e00f80430e760adc28f862704b209541938a81069a15543c88ab08367074c51c876f11ee32ec48141858086007c28f862701320adc39d860d04960bdc0d98269030a1eec1ec82f7056e098419d81cf065627942bb80350d2e1a6418986250c9e1b9441587fb10821b9c41c8771106612dc25782290a5a122c24681d10c162d02195c32b0e75073e3f78911039e1e4a134c043003e147c3138099056e1cec30681b304960bdc1268185054e115c189826888af0934153826106760cac21c8313071720a41c58813147220421c5c57d0d32193c34b85a50d2218fc3a98543096e12bc5b48b47051a0e2c0d680c10dc6182a195c32b064e0e4e2b88a80854f074c51c83930f1e24343f581cf839e15f20c2c043003e096439d408582521fa202bc80d0fc9007e00f8057010a0c4c18884430f9d021600f805708861f9200fc01f00ae010c15387d9030a0cec22b831306221f3c3e487cd06e615a404244578996115c55e856317f5132e0e9836702da115c265808b81161f8a265c543157a19fc2a585690ca62e0c462445783a6148c62042a78fb2007c1538185900e0614189831115ba1f720c2c5b5100e15dc55e81850a4a1fca153c88f0085015e02b8043054e1b5c22b8483889e10a621483130ec510a63bb83150ec90a9e22482a68727112448641858d2e16940c240578fb2015c2be42a78fa604a618a8313109d015e34b85a50252007c02b82a7062230f42a185230fad0a9e0e98bb90fd5015e00f86970b4a015a094c1290fb109be55e83b90a8e0e4c1368027051a16840c2c31314ae008c0e9412989ea010c00f833b087204a45d9808480af0c5402b412981162a443f1408b862a2122042c5770d2e16942f986910c7e2af41c985470772009c146826d0b42015e18981d31772214200fc085003e015c3ec8a4106de021400f80430022036c0848439119a1a4431f86970b4a06142f983d901160e4c2a3805d055a0a9c17b8128830b0ecc1ca84910a422af2094c4590eda29a4589826f0f9904262b88bfa81b7120c632405797e610f200fc61314820de41bb851b09ae2f6402181850b9602c424481090fb2146c26b8a4106ee0de40c286af01b610ec094801f010a10e4262857908761a3c5be84290d6e1794242831900ae10c2262c449089e1ee2214ca5704d3113c27c412989ae146c2e580af025e194421883d70921036e28d8a4106ee0de40c284d70b9602c42448bd90086036c084c2f707d609741658109004a2f84094824901d60bfc1a440db8fb2146c520837706f2061426b85cb01621224306809f0016036c12582ad119a1a5c2d2854681b729041bb837917b2146c0c284d70b9602c424480850596027c0058baf119a1a6432786970b4a18341ec86af0116010c12386f701b61f6446686990c9e1a3c5be86970b4a010c19d826881b70cec1a682ff01b620a42ff8aa7009a1afc09f8ae914b62bc43428ae084d30f6420884291406131426588290d7e1ca413487d5149e1f42134c26904da2972265c31506261ddc4278bd51099131652b88290eea144c25b4231862621620c2c3eb09ae2f642b88b92810b146c64080431482132c4478bb70f52146c26b86af0b9602bc24c8085025e29940c2408588aa02141248bc0830b010c28d84d71482132c44780110b022edc2e580af02fa126404f82310f521abc1b7808b001604bc21884c50ece092c4f882ad030a13f23b3c247069a0c6421c85770fb21a44324876d0ece1b343ea83110fd51db63488649062a0c4c3be840710951d9e3ba87f31a2a207a265c4f518b2132a38ac51b0e79132e28d847d06ee135c2e584510e2a12445c4882d09951c561e587148c27146c309433f864e2a74123834c83b30a2c19f81d88087001c52087cb14b2010c1d647558766)) (q (ReplayFast.packedGroup 6 0x67a0efc1c503bd084e12e84a8839f2dcc0e78cd28423110c5084127824e0452107c0cd07b9045e24b8477022d07e6010843283c313741d041bd85ee163a0d9c2a10d75025e04b846e823f047c18883130fa1068e0d18311153d068e11887dc825304a4414418584b2039c20440158a3a00541d6863500da020c08183251456157426f817518fd059e03a83b682bf15a44a341058a9a1182081c25915320c1c59583d11755038e28e873c812f01bc039847280931154437401f8366025c02480e3003e15cc1998aa1167e2a0204bc1b301c6012400f8a4101b60dbc26b8573058a177c19981a30ac20f9404b844b03c1025e17a8c0e8093038c0d98049012e12043708018812f06cc03b804981b6038c0d980490206295404b851f089611641ec801f020a13b412f855b09b2057c14180831871057e1238b56820b038c08180490896007c2ba8104820706cc2ef8a4106de146c0718049089615f40d98d030495012606d80e3128a036c0d98339003e0b14071810314aa147c2ba810509da136c26c82ef158a08e40418048820b038c06d857d0d22192400f82c5036629540ff851f06de30d40418283055a07e4114830b0681040e0d985df003e04ac2ba81b305ea29041b784d70a36038c1628d0314e6102c11c816708760612071c0e30422083c00f40e3803e06cc07180db0e6e3314383837702060ce411b40e3836631240d980db0672007c162857504220864109815f0ac20bbc0de822f020a038a10cca190afa1a3c5be86910ce6198c56a84b084271ebc3ce832d0f6a119450241e18afa1a44324821283472f64520837706f20b1c26b85df03c2068a109c40113cd084628d8c830365073e2908b328367073c00f81b3041f15cc162833319e2261454041cf839e036c2fd41cf803e06cc06d81ce8337114c0cd41e1845e084a0e7c1cf181107763c5876a839f1a44347867316fa17142fd8c430d9d06ce3a581b2837b0bd4539845504720c0a0d9c0db0f95042e2ad810b0835066e1f58ad311ba04ac1e982b106ee10520ccc2f10642313a0abc1ed08fe335a06dc157056e036a0cac47d1499036e00f80db00b20bc400f415782ae007a0afc12b08aa0ac20abc321180d036e00f84d701b629041bb8bd906f2086206dc15f09ae290428d801f05e21abc06d843b089604ac21a8a6507e60bac1b581570921036e28d84d7003e2f6406d870b1482083c2e580af02be1abc0ca8515010610141bd849106c2180c4a941959482007c5ec80db0e16083c0af836f030b092c2be40db82be036c00f84d715d9057e28d873d0a36290400f82f1176e160435d8c0303c22dc2021ca9d08d20644171402b978e0b3a00fc01f00561c340af801f0032007c0af80070086073c00381ed0309057e00f802b00ef146c1b4402b803e01dc0cc802b000e147c0af402b8086065436a804300ee065400f8007033200ac0cd833b02fe15f434886970d3219242d2864f0366008c4aa894711a21c9c392894d072e0c5a0d9c1d30e3e2504390895d1292253c35883168337250c4ad893712a22584577894a833301dc00f8019032b007c23f86e1003e01dc00381cf00ee007c00381ed0086061645580eb0622074c57288d081d72194572886a80ef007c2ef8043044e01dc00f8043071622ac28d83270b021b542be86970b4a0cfc2a181910a420d4a03bc04314820dbc1c58211115601dc60486d5049501ee188886680ef318449d81850af9010e00f80430a3e0da400f80430366001c28f815f032a15a400f8077008606cc003807b0af21a3c30e851f0e76189c126807104ae020c0cc8ab10ab6157426c8b7f15f605d418c871901d6046416f82c303a621143528a391239066628f862700ea1cec12685690af21a44324863f06de066451c83b90d2e169401189b083330dbc28f862700ea26e41dc87331345065600f80430366001c28f815f003e01dc02181b3000e01ec28f81950b0103fe07f819e832b147c313808300ea1cec03882b70ad215e4347861d033606640ca8297069e0c6417d82f7137606f4558855b16fe03ac08c82df0586074c3528926837b26ec2b485790d22192431f836f07720a9a0afc581056e189c0cc8d048057147c23d863502f214c4558815f00560dec1b084708367007c2ef804280f706cc021c077003e006403b801f17b229040ee826904220e9c021837906ee09740de4043948208442b481dd00ee15e4348864906de010c18583af1536061403d4043908a010a0eecbd90a36007c1348581067e0c9c0f481dd0322094c1a94269842215a400f80770af229041b784d717b2146c2e580b1091209740d1824b17e6205a125c6910c92010c1348311049509a6188831480871a443248043030a08a20d1c48106f20ddc20b8025082205d40d14211803e083e28d8d0280ef01dc21d801f0716001c107882f093e245c1e481ed064e2e94682420f803e01dc21d838b000e320c0f6847f178629b4602831908d61ed4272873680ef01dc28f8342836707fc00f4077803e0e2c00381ed036601da0e7c1ed067d06ce23f85e118a101de00f838b000e07b40e78211036601dc18888a3116e22341cc820f116101de2b4838b003e001c0f68077039e08440d9833b0aee1a5c2d285f30d2218fc5728311110e1cdc1b7826e8367074c0d98ae511e20e64107891c8423) (q (ReplayFast.packedGroup 6 0x2c41e585c1057e2ca41468b18817302e45918ae303ce171a06fc0df164a0dbc099c04d0b1a2c8c091cca319a1037e1c48b1f01a72c8c068c3c7009a0f72066c3d70165002e0ac800a816b0e3458f405d87122c9201dc38d143d009e0a585c6802704c401d8ae31646004c50f80b5164a04f40a18a85029215d4013844b07d610bc611402780762b8c59180b50026287c09e8b2502862a140a48575009a04c406f861101a205fc0668a6f09822c9c56c805d14be009c05b86ff14ea2c740de83c51641034626384c107d610bc61240cd95ee2d8205ac03b15c62c8c2648092813b132405a4013964600ec5718131009a171c0098b630992027405ac12308b1027626483db03ed004e59181310b8e2c74026806100262e345928389163d017602e809387b22c8a02ec03b15c601740cb8a85164604c42648b2502862f7450f405d964600ec5718131009a309c50f809303ee1324592813d028601745424093984e287c01d8ae303762ae409a85bf1509017601f8197176100ee098804d00ba287c01d8ab90266027201dcb23007601bc02e8a1f02620134122859b17ba09245848a8514be2c640a080650172062433d8b8b164a2c6c2db8427084a182458f8b2705ae2ca402981ad012502763378a848077017450f8131009a02745428141164a2d642128b27150a01340058b1d00662b640c0803b17ba2c2452f80b9037a2c841248b190cf62e2c58d85b7038e04bc2138283163e0b5c28680530d2a0a34594409d80ba287c098804d0cdd01760e6805d027d013659180c9019a297c50f8145185602d459480cd143e034457180c914be034c58c809f013a16b42d785b10c7216e40c68219164a058c5428241164e01340b88b1d07aa0d9429d8351164213ec1d883bd073905c6208813786ba2c3a026ca1f009a019466882d7035604dc58d8b1709d22c240b88b8a8483287c10c8a17164908661c7838d163a2e3c58f418d835a06a40c68b2715722c941c6842d163d05c60c182ff15b1058e2d785b904da13fa0a2c0cd143e0344571813f828a2c9460d8131027e2a1421380df02e2334205ac0cd02c6334410c8b25016a108459340b584322c940b180d316320a340668a1f0192297c013806501a22b8c05a83c3035a334400280cd01a2109c60d421982c62c74066838f143d072617f8b1682c7033450f8b91163e058c0d0c38d1649058e0688ae302c606360d681a9164e109455c416397222c7c1e080d316320a340668a1f009a032452f802700ca034457180b50136167c2d88005124604c460d8163150a04b40b8416395c6287c60d813f17ca2a12073c29b0ed1022612f891b01120682057c51d04b22cac54c80e702c60f443308b9b0ed1022614e8267018e022404e80b104aa0acc1838c0502f226bc1ef89c7015e07940c6818f0f822adc60f827b13ae0eac1a48399159609045528135147d02be14e826701120acc1a64089853a099c10c80af02e60c1404483070ab20f6c12c853b0b22099c14e8173060e0964063860d0112273c182855f12ae276c3e38b3116be0b6456881c918e62de424389c684330a74133821905b6275c28e8c5b04b2157424442db84320ce416d89db053a27641338757139e14e44e3847b0b1605e42af8a4318e6128405942db853a0b6c1334219853a099c3ab8861013e08641c94339853a099c1ca8a990e7e275c4e38399135d0cce2b6848714410a764ec8267018e255c18c8323064e276c2b6829d13ae30845de872a853b147c12c82a684cf22bc188891a818f15d40cc80c683430c4c41a40c781d221f2044cc0503da11fc36f81a1018e0b6c044425b8ade15ac4b141cb8b7a0c4427f41bd86aa0ec45b3887300f905c62088a7481b7236448882af109d028e17b82bd02e208fc32581cb01462d345ad80db092206f43e3417182e231ec5ce4171853a33040b841cb83ca0bdc03983cf03962dda0c8c0e9003105c605283de81af035c22e817081d30c8417880e9032231ec2ba8c370d95064617883210696096c62a80e90d761244284819084b70bc41908349058a1aec190869d04ce28a2074cc550a1603a4178832106961aec0c8c1910b0103a619082f106961aec1a482c50cd206e45bb83a3079a315412d82bd157e03a43648c8a854b1f6c54a402b8056211213fc5df0e95061619381850a3e1644345832d0e0a0274152834d04fe30cc5ca432d950206162ef81848637088400f4315800e2aa451c41fb8ada07ec16e4231846217da181c05300d60eec5fe4103864e040c0c242f598fe1574535427996da09e45cb41cf8d221a3c3298b7d039d04de05d8818821b27e432d810d026e05044fe410d8cb604344f641e383c6308a177ca7f142a04d455a42eb809a014c51742e5879614fa171c51b054d0b5e58f83bf164d03de07b80f10a4e1dba164c24d0721092e164824a859f091427642c78032068a153c4d709110a8625787490d6d0a5e614810a8507107c172426f86261dca134c4451a29097e5dd899284bb2674185892482ef15cc0bb402b889e00aa125c3f709dd05de19982d6812f11ec0bb8096846317f452440ff82ea03fa117c327110a220c3458bf90b21040e08189ea844f0c6c223844d11e908661298b2a84271a6432786970b4a1a4431f8753062d000e0bc847b18e61b7c001414d84262bea025c14d0096) (ReplayFast.packedGroup 6 0x2b6422e81dc804f001457180110982013400481bb004e07d467080010992131c5428c8705d203c4079831901ee2e02013c12b001100460028ae3001206ec58f804d174607dc50f815103410026008800900022a1455c80d501622c8458f83570776014c0028ae300d6009c2ea863b0b720e6c1ce845b09f600a4593845d15b200c40bf818f14be00b403e80bb00fe0c7458c826103fa093c5298b168063001457181b9036e000454280d501622c841dd806b002605f40078ba1164a0e2458e8b230492311401e8b190276297a014cb1f01622c841ab83bb157200240148383004e175431d839d09aa13ec1cd845b0bb618a42dc800515c601340df8031081a2c5c01980370a822c6c01f8ad9008f29c40be403f867614840588b2108be06c42b782d505cd00ce0bf803f00662b6201fc17f000a2b8c0008a8500de063c0678a5f163200b405d807c8067004c2884031963e02c4590835707762ae400480290706009c2ea863b073a13541cd85db0c5217340088001150a0354029806b00262ca4666852f09e2148c2968245161200c418e820300662b640d7845f007e00dc0bf8c2e807f1a2430f803f06320c8416e832712c100fe19d831f163500de002803f15c500ce02980b1164201ac0008a8501aa0d5c018831d000a2b8c17f8b1b036a00cc01b803f897e2c8a01bc001150a00c42e685b9000a2b8c009817f031e03ec52f821700fd00ce19d831e804f02c45908b1f157200241ab83bb0022000454280d500a601ac00980fd17be08245938ad9163609145848031004e0e7431e859904020722013c04d00de2d3405880268053000454280d501622c841ab83bb0026013431686310c7617641ce80fd17be08245938ad9163601bc5a6802785fe3332008c001150a287c0148009157203540588b21163e0d5c1dd8053000a2b8c035801316460e345928a0f1652018459381b701fa304c2ea85dd03fa18ec319839d070613ec666852f17da02fc05b8b1914be09c4529400981622c8458f8b2300122c741d88a5f19a20014571803702ba0172004cb23163e0014571804d0012287c5bd8b9f086100260d0800500122b8a005c38d164a002626483d8800b2c8c01f8005163a02e40588b2100022a140048a5f0762056c2dd85b917ee02440138b1e801300fc0088005017206b40588b2100022a140048b1f00160c0c5fb807119a1002601f801101622c840028b1d06aa0004542803301720ef40d6806b0026109c0138ab90bb2013c06a80950012075405e8b19008e287a048c01101622c8405c83bd035a01ac029800b0b8501c60548092801702f4060800a807f2c940028b1d0712034458f4011800a004455c803f00e2109c6684071943e2c741c78b24807f004455c803f04922c6201fc04d05160a1c1468b1b162e2ca40388608802302440588b21000a2c741aa8001150a00cc05c81ad00d6004c06a84131826004450f80b514be011c01f8b18808f00dc11e8b09040232ac58b403f81622c84026828b050e0a3458d8b17165200fc1e58bc8802317642d98046800b001455c8001150a104c5fb85ed0196004c008808d17e212ac1ec40118172001455c8001150a03540588b21077a06b4035801317da075405e800b9632092450f400581622c8405c83bd035a01ac0008a850026002c50f8029017a004456c81c1000a00f6037804d050a02cc1e58b2905320a4c0e48b1a8023287c0008a8501622c8450e80b88017032c0588b2101720ef40008a850b8e054c59284ad0016035c56c400b8b8e00f405c8485016201bc0e080e500162c7c1ae80250eb20042005c0b90b8e054c59284ad019602c459083bd035a01ac009804d00a609141248b09163203040058beb16360a343048b2881970004542817f0312311452f40b9964e2c8c030c04d07920f72017cb25009a053c030803d005d009e0008a850026109c01340b580022a1406a8189005a004c20985d50bb217340e580fa8127104c55c40478002248c542403f809a01c45a68b2700022a1400982ab07962b8c2f780c1035a2b640c0845d03ae178c429402796762ae2005c001150a004c0268a4b03b2297c1308c14800300040108047007e2c7a000c027163a002c592800101260e3c50f80390e6e0452023c00b164a009c017c3891639009e0698b1f016200045918c4514be011c0058b25012612ac009838d143e009c065824504922ae45718b09163206a4017826b03b2169c58d818315b2173c0e180e10f56125410740b1964601345e8403f96460f1c0aa400b81262c8c25e800b0002115421387ff0221002e049800b163a1154000810e801701342c68ccf143d000601f800114be065c049847f09a2002c099403f80160134091804d19462c7c0058b1d16c60172005c00114be065c571819315b2069c01f817f012601345918ca30162287c0058249004e2c9458c83dd157203041e480d90b462c9a058cb1f0956004c05e81d70bda16742d880b116121a0c1c68b19164a12e430240b195d609d4139827916322c5c16b890e80032c8c0008a1f01be2c7404980b1164a139430240b1809a328c05a40019646037c58e85c7020e000409b8b1e8003037c58e8027157205fc0098093095602e40658ae317e217b45fb85e90352013c2e38107009a002c3a38065024200042d38261161e0d7c59083dd0776)))) (q (q (ReplayFast.packedGroup 6 0x159c6048039002e01c427a8c1d116101c6038857d0af2159c604844913a101c605f8039002e01c205fc57d0af2159c2628039002e2f1c3e540398afa02fc01c8944817f228405f40c58892004205fc0390af2159c6048995061624f201cc5790ace00e406580cd018a0ca405f83110de9031601c80c4819b00e42be8c0911f22a1a065c0390afa30241188227062223e4247403998122be42be87b50afa10ec2bc856303e20bcc095874702ca05a401c812702d208cc00f40c58afa30244df40bf8e2215f2023c57107020d9c1938109003202b4253817d1416011a05ec5590e760c9c12a832c817702e41154015802a0c5a05cc015063902de00a860a816b27c40b08044816711ec0bc8a430bbe0fc428f873b0bae088412b808304ee13b2057c30b028d027607a86c680c70c9c03180ae80e322840c881b280d7135c1b284750ba501a648589cd06220c6c45140678b2a0a7c2674033810a2c2c4e18067008a03d4019406788aa20ba019c82f010a019c4af82c303da00cc4e1843b111e130c4f089cb0ada0f9c65d89b50c9a191c18883730bf2154c45c83b30cee134c1ca8a6b13b9019e19081ed069a021418882b71171013641f883b0a4a210a022c043008a0c4418987810e1a1dca022c04304de01143d980670f7a01343e181ff0f6e1ad43d24067808a147c0218c8304dd0136021826f0086177c0264063864e040c12c84091656020418381c504a5005600a80630af200542b381ea80cb096404e4063802a0c6c03186910c7e1d4c377406386221a4431f806b00ca0edc37e40158e2600541858734808331fc12c82cd060e0cdc0274015802a02cc3754015802a02e40208a250eb50106020831900d601a419383210ec21c8c2b685050ebd01063898015180a0adc05b401580c61b4c00a83270e260c4c32586ea802b1c4c0358067002a1d3c3a280410e82311c32286ad0ec202d403186d300e21c8c2b685870a422c1418c80b716561d6c2a4875e816b00543a78745090a121c1c0876080c700543a787450e26018c020874080c703d42208bcc80831c4c18986eb0e1a02da00ac0150eb604243af8761016a1ce200ac71301661bac03183f902f20c4437c8259002a31fc2f58041059502e638980b786221be205ac06b00ca01a41fe40b386261c4a02cc2f100b1006e2a18597095d0036006801a8077144c177403786361c3401b86c10ae20e0419384a3094e129434380ad05762b7c0f78d04806f1b0427a82b71a0a0bf40fb80c50bad005e1628ce709c2088400f851f055200dc00b82f10d8100de370851f0166003c11082a906f20b1467382970e0e066c04a847906360f641b68b55169200ec01b80b50d922b6c05b840f00722d5c1c78a30816f061c54740b58aea0ac4176840f0472155a059c51f04420aa41628ce709b208dc09681f919121b84240840f04fa0bfc1254095858a135c673400b812a15c453b800b0a6a2b7a058c1bf019902a61b982688137026c04f8387025d029e55b8be5025e0cc40ce40a5958e28ec09c8b02813b135c56b82a70cc2039a018c1790061025604f80a50a66002a049c47f099902462b480a680b303a402c40858026249203fc3470cbd01f6076842a80e30bcc608406189aa32fa016c02d0636244a016c913010a007c0308703048600b2030c90d122a2444293806117020ab406d831900e201f43358a4080fb0064042407189d2007a030c5270e35017666184770e2e037408b40539876007a027c253162901361888780808b1e0418880438f261e54021801f044210a2021c0450d2e16940218542808b15f4108802b09ea30243cb40438f0e007c2a380450f0a010c0e985230f1d011615782210eed010e0bf86c306760cac015878d042615f201fc32b03da2b940e9403d864a0cbc003403b9076209c1cc8814806f1d443e1403388fa30c2018cb75061100b600c804318c9004e18d8012804f088413f4013804e074c28d802d00261f640188c830e9a15f4348864904520dbc5208581075e090c02140318fb2009c0e9851b124e320c26b851b0026241c01688fb12221d340178bce804f00b4013874d09f615f434886530062244447d8013120e0f9c4768c3f15de108c4934031805a009c3a684fb0afa1a443298007058a2444009890711f6118c49388ed0a0e2aaa013c03111be0ebc28f8c83004d00c627d8013187e223c49385650af21a4433981d0804b10ec4174013804a244423b8013004a130c4884025804a007c255822110a9009600f82210062009449385650a3600b447d801f0e1e00cc6408911006e12143178a970fb20c640e6847b07f206940a6403787e631cc3ec4033805a23ec3a6844708ee124c024879280630c6c1d74025803e1c3c0128031182e082c01983fb120a1f62019c01f008a01042e887d88063007c11183a50e1e135c1658730804b135c535821d044a2f6c1d28024805f0f9c0e7402d803e08843ec807700520c6c42a4029803e11f42758736804f0c3c3f740138dc21f62008c9bd10e20c6c448400b85222f9a004c56704b5000659180d100010016188857e800300145718001163e00240088b23001600bc0a785c70139002e0028ae31646287c0058b1e80232c8c0048b1f000a2b8c00884c90982131c5928b27004e004c0a7803a802702c45908001150a004c55b8c87186e) (ReplayFast.packedGroup 6 0xf66818038802b007c122801d003e085401e801509d22d5c1ba803f00aa03b429b804280ab00145cc816a808715f4348804306162cd405f403f87b22d5a00ac03d000a04c400e801f042a015405786910d2e1a3c34c86170b4a1874327807705d600fc008830b062602fc00a82c300d604640a886f30121005600a8942807f13a401f4077803e085400e8055015e1a4430b868f0c3a00f40028077062601f418580ab017e03b459c81f102c20c6408c809080fb007464187f680ef0df400e801b00aa02bc34c864f0d2e18943488617000a007c10a8011084e01ac2a782c31286251c27b893e80d70b4407680cb02c1015600f8055000e007400d84e9007a01ac1f6803f07b1015600f82150afa1a44021801f09d201542be86990c9e0c4c0028077096e03b40e6807c80ef03b400f84e9000a01dc03ec161084e0f641f64077803a006c00281e51051015622a8004807b139c00f4005803a007c01e82110442001201ec03d003a007c039801b042a01544f2857704460884348864900ee312c18983730fda09a4203803900fa1dc203bc9a5013a1e8a02ac01b042a15f4348861700aa01dc2b2807f013a0c44110887e80ff08843bd40779276269c37487a680ab0854110857d0d1e187434b85a50d22192431f861700ee1594011805500d20c44449885f0aca0cec16180ab05c21df4049832b002101a61b987ed00d20e7c08d40778afa1a44324801b06222264054878280e7007400d801f010a15f4348863f044201dc039885911e223441b983b90ad2062a039c08500e601ee56e81d280e701dc042857d0d2218fc03985210a4e1244475839500d101ce039808480ef02142be86970b4a007400d88ff00aa23da017c02f007101a61b983b2807b007c110803c808f03d4021c4030d8d00f600382f9003a006c00f803d0086011c22c851b09ae13a45ab83750cca078c1e383e111c608d404d807e808f001c28d8c830f95010e186801d803a00f6122801e8053086c00f401d803a1c54014401d803e088400e8043090600a45ec801f0446086c1f7801d00861f2c0678129034629ec362848500721eac047847902f612d2014c01d0086007c02382210052120c03487d8803b007c27487370086007c1ec801d08a60f8c1da84370442090c43b8b5714c61124259401d80ee136400e80cf07b2007c22983e3076a139c21b83850a32090c11f816f007a0d2203bc3d900da007c20c845302020f8c10d8cf4808701dc18d8bc7008e01ec05881d30086113c2be86970b4a2b745dc891c8163007c10a80b10ad215e43488617015603b46628018816301ec003804706222cdc075407b810a01ec042801f042a011c4f285790d22185c055826510a902be00d8c0902be15e2043c443023901be163880715aa315a034c2c715ba201a001ca7b07d212142438039012e0264001404f8a4a074a01cc06f0636013c188803914c1013e50d803980de013c04380cf120e00e4195806900560fa44814087807201bc027831b06221bc4195889b010e033c034833b01271594604868f16fa14a434c864f08922ab43118b69096e14ac24680c1016d021e037831b157500e6037831b0d7a01bc18d806f019e01a40278019166e00e45728a0081070bdc4c58c0081030adc007406f90f2013c2ef89c913961624010808900cb19cc33f8bb8809f013c189811f06362422027c827023e013c0138822809f013c41287e7015e033c03487f90ad20a8a027c7e7015e03a44118827019e01a400b868f16fa1a4433982c515aa208418989028083177c03240218e760b24044401b819e006c35980210036033c2e283150d9d00860678a230037013c05880870082033c023801f041a088c0378021003628b4248852101260ebc039c2950af9006e2b880b1008e135c03985610582021c00f8bd90a3601bc1ec81e1066a0854066824301260fb42be8b5706ca1a4434b869908b2109c37686170b4a193c0ed816101da0b44016801b002501ce1fa806f8ae202c4023801f17b2013c10684d704461a7a027c04f00db088c00f404f803e02c4023806f02ea137c0bc80870ae230ec1ec804f019a090c03683010e5e305a036c0b10b56011a027c36306020e9a020c04704b21474036828113d60ae410f804f05ea01cc020404f84b214740368281043e27ac15c806f009d01b6036808101060104027c17502e6013a058c01f046a090c0bb409388860312043c0871892021c45080b101261a5c2d286670d19024e2be857908761c7404940b1819e0eba043c0cf00c70c6c3e54047819e001a007cd05019e0c9c00781e5160e0a92007c3270d0e011c02e81ed03e6003c3458591015a02c2007c04703da01740f982fd0ab22ed40be800f010e175c031404780160c9c2b88593030a011a031c0cf0549002e06880cf0d26002c0f480630549034606882bd175903465ec800a819f007c2b8824308d1033628d82ce80cf146c5674053864e07b423f8cc1180a014c24e80668147028c5964053974a0d32001cc57005a12c44fb81911192014c021844d170e1a6432780030197073425b4003832227d4065802d0e1228f4001405393ee12c40c889f518ae1c240f280530197240c016833f181a2472029c47b07f203fc02940bf92fa0c6c4f3407189aa195a01fc3ed0c0a0dd201cc013143600fc08f40178af2)) (q (ReplayFast.packedGroup 6 0x44418c82470be9009600a82b700260ab40598025007716942a280ac804b1aac26a86730a06093432982b719520c641888307013205b40438af300dd004e15a82b7055a00bc042803b0cfe1a0433e863f0c9219cc32c8b7d0bca1adc18c8485002601ac0128041002a135402c84f7123e2b541be8ab70c010096002836f080e009404c4013856e007c15e847d0e6e0dbc60a808300f2004c00e40498622018a01dc02f00b60212002c265000a025c6318098800b03b457e8c4908fe07b401d84cf15d603240cf816d04ca012406183dd13fe00cc02283cb0d1a001405380a90112091c602832b063201bc00a809511961354052804700860ffc32b403b81da07b423f819f038a00ec66082f1180212645bb403b814603b40f6847f033e312457e8ab7008a030c08684bd007502c60588084816b0c4c01440b386220152058cc49015f0c4c03940ad8622017a050c45b075500e6249803880df05e401c406788f600e2032c4770071017662481568083135c03340378142077a018c669045d008e044851f0106008c0428027002a00dc0358571008200b435a803900ba000c5a98391072a0934018809080bb009c00a806501090106011802700ba320c0568875012100de01b8023810a147c0178041002a022429380830a3e008c01c806f00c200b439e806a8047022404183f3015e0e544828091000619cc33f8022815f1fd45a984850cf231cc31b809102ce175a030c4d50ad601841cc83e70cea1a6c32e8a8a80df01bc0418a510e1a01aa037c0af00de009c00a80b1033201b2058c4870b521a9c3398002815f0c3c00e407f845a317c3954069862601da028c30b00a10086185807e802b005449080688007000c0104033800600ca054c00301690136001804c808b000c02240898006022204ec00304b9026e0018ac88133000c1524097800603ca04ac0030f8d024e0018acc8123000c360408f80060492046c0031319022e0018938810f000c4454083800623ba03fc00312dd01f600189b480f7000c4d6407780062052039c003107d01be00188e080db000c467406b800623f2034c0031331018e001889680bf000c45c4057800622a202ac0031179014600189a0809f000c4f04047800626da021c003138900be00189288057000c43440298006210a00fc00310ad007600187f08037000c3fe40178006207200ac003003a00e400b801513be006c62489d30ce226cc233870d1381007600180170eba02cc00dc003160220ea00bc00313e5005600181d30d72074c00a80030622312445a4015800600640e9830b01022662009c1ed16ca2bf2003c0031252013c04240038006001c03140038026000c04a801c8027004c0018be30039004e001801d003e086c11183ef002600541628560802b0c6c001801d002e1a3c5be86910ce6001c2ac85730962010c56a86628027000c00f84e30215001e00180c70039001636e819080070c6c0038029087a001400d800305a6004c00a8808800b000c169800480530c44009401b8886001c00d8029058e015455988548053000c2b48013058615ec347861d05c20b4c00f82150d8e03b404e83110446001c28d84d7005200ac214877f085600ba015c01506160c44189870310da084c1d7402980060b4c009801b06b6284c00ac2f70029000e0018029002e1a3c5be86910ce6001c00d82c5003201ba014c01f09d2004c001802b00521594003821508861b1c07c80ef002e1a4402384d70d1e03340338243046a00040288b4b14e61162028c05107fe0dc410380b9017616bc046828900be289a014c01b005203a450c40298036001c1634003802629f400f82230436001c00d801300520c444358863003210fc001886680530264009400780ae0cac28d80070052004c604869106260c443248c810f9a1fb401c4057800e00a40098c090d2e169402b83af0046200202bc565003e0854111805708fe07b411d83190b9211ac242843b06fe1b1c0768be915f9015e3ec8ab3100d001e009801b00ae001c509831113c621aa003c01b00ae00a400982d30ad2007c0038579042a1a4430b81a3062202ac45d80f501061e0a02bc01b0656068a014c01300362a2401480bf00b200a405f805705ee001202bc029017e1594009805718020ab45b48c4a805700a402c80be80530c2c009c31b0026015c01581d30a3600a4640808b00720dcc0434029802600ac3ec805700521594016843f179e1a4431f864907d201a4045402b802600a460486970b4a008c3ec40298026006c18d81a2802700ac195802b0026006c18d802900862864468856901060012015c01b005223fc18d82c7005a10fc18d8a1901d201ca014c31b0052004c035801900da1c04015814d06322cbc47b402b805a0fe401c802b0d8901ae18d80291096004c19581d30a4a16145c082ad055e0c6460280be805301ac01480390636004c19581d3181214942c2869117020ab43398319067a3014469884704c62e12014c06b002600a424285510656074a014c0130052074c2218bcf0d1e2df42b284fb0b0a1cac1568319180a0d64003406b802600b421f8655007201ac242807b005301b4014809680d72a8c0164011890e004202ac019100d010e4f18a18807f14942b681fb0e56141435386a9040a0a3c32986730c42094428082df0c0e15342f38c971705) (q (ReplayFast.packedGroup 5 0x175c17d87910699002e0118003015e001c0068b45002a022426a856b001602245dc8014801b008c00180b4801719fc33e867316fa01fa003c0030121000604c8093000a000400c40058a36320c1b480050622001a004c311000b000c04980010006021c001800d000a0154005800900c6015c007848706e61072007c009000610f2006c0030a360062005c0030032146c01e4009800612046328018800f00f40168005005e121c042884505420222002c00319060064049800b067d000e2ef80230006001c0028c490e1a01440118015011202540048020800f001404485df0006025400a84d51892066439d85d7049a01d42818679000e18dc36c40098732018400887f4800f01f403d808b0666011a001c51f000e1604033857100061a2a003c5df002a008c00280210a3e320c185808d0d6a1c3405f40038e1a022400384850bbe0054001809d0a2e0f9c04d40078ae202f4018400580ce1b82001c02301020082000cbbf00060cac000800f000e00cc00a8001180a0c6460082f1000a027c02e816d00de00340448095001211b4023804307ce01c2006c001000e300417889fa800b11fc003837f1982000460283230a7a20bc019831918020bc40f6804b064a083c0648afd022627ec00a80450112025400480a508da011c1b9804280070264624800d00ee00340118c4900020014001819900360094624800d0002003c0148015009a1b8423e80650112018400b4003989201cc30c862b004e000c00a400d8626008a003c0070046001c624806900720114000800d05e2001c624801f00260054007848507320c4c0588029009a15b42a4810519b9004e242800501c631d425d834d0632009424d8012804b1b6c05540138c2a186c5be864300262f2c021401f98920092003c49b00560034178806d003e020c2428001005e0264602832b06320054003854117961a9c3398039093202841cc8b8504c62cf2015c099001a0bc4000849b005630141958015063205fc161831100be021c02a8039073200fa015c31100550096189801a801b2f140008c01013200040128c01000a1d0c260800d09320c92006c00d151d00966008c4f0131004e2228373080d000600082bd0026017401b805280270adc04c4001800211f4009802518ca0252012c73d004a2d6c1a28194804b11f415e8025068a11445364025849213946518a348027319401a400181120ad40028013065603a428d84d700820b8c08882470c1a00043578a8d09e62a3c1728a928027025401a80890026009415b82ad016615ac2c3803b0d55009615b8013090a013c0128048809f1a9c33f82ad000a151402780331952) (ReplayFast.packedGroup 1 0x800b000e002400e8003111e00140494009800a002404c4007811e001604080068007001400180188017088400580070aba2ac400182b70e76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19893 : (runProg 6 (evenMask 217) (s19893,get4 s19893 0) p19893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h84 h90 h93 h100 h102 h107 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u114 (R u84 Z2696 84) 114) 116)
  have u120 := (R u116 (R u114 (R u84 Z2705 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2707 84) 114) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s19893 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4981,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R Z6754 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2157 u46 46) u58 58),Z3505⟩,⟨⟨Z287,(R Z5260 u102 102),Z287,Z287⟩,⟨(R Z1127 u94 94),Z7078,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u126 Z2393 126),Z3828⟩,⟨⟨Z470,(R Z5390 u90 90),Z470,Z470⟩,⟨(R u93 Z1490 93),Z7465,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2740 u54 54) u61 61),(R Z4276 u90 90)⟩,⟨⟨Z653,Z5625,Z653,Z653⟩,(R u36 Z1771 36),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5031 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z6813 u40 40),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,(R u107 Z2220 107),Z3575⟩,⟨⟨(R u71 Z324 71),(R Z5290 u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z7154,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2438 107),Z3875⟩,⟨⟨(R Z515 u43 43),(R (R Z5413 u90 90) u124 124),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u93 Z1580 93),(R Z7591 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2825,Z4355⟩,⟨⟨(R Z702 u94 94),(R Z5652 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1909,Z3323,(R Z4835 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5055 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R Z6874 u40 40),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2255,Z3674⟩,⟨⟨(R u7 Z342 7),(R (R Z5316 u90 90) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R Z7253 u28 28),Z1235,Z1235⟩,Z2489,Z3982⟩,⟨⟨Z559,Z5469,Z559,Z559⟩,⟨(R u30 Z1620 30),(R Z7726 u40 40),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R Z2877 u115 115),(R Z4583 u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z5784 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1996 7),Z3382,(R (R Z4896 u115 115) u124 124)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5214,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1076,(R Z6982 u28 28),Z1076,Z1076⟩,(R (R Z2316 u46 46) u61 61),Z3758⟩,⟨⟨(R u65 Z418 65),(R (R Z5350 u90 90) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),Z7407,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u116 (R u114 Z2589 114) 116),(R Z4103 u115 115)⟩,⟨⟨Z593,(R Z5507 u120 120),Z593,Z593⟩,⟨(R u65 Z1694 65),(R Z7798 u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4731 u124 124)⟩,⟨⟨Z794,(R (R Z5872 u120 120) u124 124),Z794,Z794⟩,(R (R Z2081 u100 100) u120 120),Z3437,(R Z4939 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4987,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),Z6764,(R u1 Z827 1),(R u1 Z827 1)⟩,Z2166,Z3524⟩,⟨⟨(R Z296 u102 102),(R (R Z5265 u102 102) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1135 7),(R Z7123 u40 40),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2405,Z3835⟩,⟨⟨Z481,(R (R Z5395 u90 90) u124 124),Z481,Z481⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z7491 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2749,(R (R Z4296 u90 90) u115 115)⟩,⟨⟨Z663,Z5634,Z663,Z663⟩,(R u36 Z1820 36),(R (R Z3233 u61 61) u64 64),(R Z4789 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5037 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,(R Z6834 u40 40),Z935,Z935⟩,(R u107 Z2225 107),Z3611⟩,⟨⟨(R u71 Z328 71),(R Z5296 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z7164 u40 40),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2451,Z3883⟩,⟨⟨(R u107 Z523 107),(R (R Z5417 u90 90) u124 124),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1586,(R Z7596 u28 28),Z1586,Z1586⟩,Z2833,Z4432⟩,⟨⟨(R u7 Z710 7),(R Z5728 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1920 u102 102),Z3339,Z4860⟩⟩,⟨⟨⟨Z87,(R (R Z5197 u90 90) u102 102),Z87,Z87⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z6896 u40 40),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u36 Z2259 36),Z3708⟩,⟨⟨(R u71 Z364 71),(R (R Z5322 u90 90) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z7273 u40 40),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2498,(R Z4006 u102 102)⟩,⟨⟨Z573,Z5484,Z573,Z573⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z7743 u28 28) u40 40),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u57 Z2939 57),(R Z4655 u115 115)⟩,⟨⟨(R u71 Z749 71),(R Z5833 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2012 71),Z3388,Z4922⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5220 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1087 30),(R Z7027 u40 40),(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2332,Z3762⟩,⟨⟨(R u65 Z431 65),(R (R Z5366 u90 90) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z7419,Z1389,Z1389⟩,(R u116 (R u114 Z2602 114) 116),(R Z4114 u124 124)⟩,⟨⟨Z597,(R Z5601 u102 102),Z597,Z597⟩,⟨(R u65 Z1701 65),(R Z7818 u40 40),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3022 57),Z4741⟩,⟨⟨Z798,Z6727,Z798,Z798⟩,(R u57 Z2093 57),Z3469,(R Z4945 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5007 u102 102) u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z6785,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2177,Z3548⟩,⟨⟨(R u7 Z312 7),Z5270,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R Z7134 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2426 u43 43),Z3859⟩,⟨⟨(R Z489 u90 90),(R (R Z5400 u90 90) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z7547 u40 40),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2761,(R (R Z4306 u90 90) u124 124)⟩,⟨⟨Z682,(R (R Z5644 u115 115) u120 120),Z682,Z682⟩,(R (R (R u36 Z1839 36) u40 40) u52 52),(R (R Z3259 u125 125) u128 128),(R Z4795 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5047 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z969 u115 115),(R (R Z6843 u28 28) u40 40),(R Z969 u115 115),(R Z969 u115 115)⟩,(R u107 Z2237 107),Z3647⟩,⟨⟨(R u71 Z332 71),(R Z5306 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R Z7192 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2477 u46 46) u64 64),Z3899⟩,⟨⟨Z546,Z5436,Z546,Z546⟩,⟨(R u93 Z1591 93),(R Z7626 u40 40),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2840,Z4456⟩,⟨⟨(R u7 Z719 7),(R (R Z5746 u102 102) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1931,Z3353,(R Z4865 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5203 u90 90) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1044 u29 29),Z6925,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u107 Z2269 107),Z3733⟩,⟨⟨(R u71 Z369 71),(R Z5326 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7286 u40 40),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2506 u128 128),(R Z4042 u124 124)⟩,⟨⟨Z579,(R Z5491 u120 120),Z579,Z579⟩,⟨Z1659,(R Z7750 u28 28),Z1659,Z1659⟩,(R u57 Z2947 57),Z4670⟩,⟨⟨Z776,(R Z5846 u115 115),Z776,Z776⟩,(R u71 Z2019 71),Z3418,Z4929⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5239,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z7048 u40 40),Z1105,Z1105⟩,(R Z2344 u125 125),Z3789⟩,⟨⟨Z452,(R (R Z5372 u90 90) u102 102),Z452,Z452⟩,⟨(R u84 Z1425 84),Z7440,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2630,Z4221⟩,⟨⟨Z621,(R Z5607 u102 102),Z621,Z621⟩,⟨(R u36 Z1714 36),(R Z7834 u40 40),(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4748 u120 120)⟩,⟨⟨Z803,(R Z6738 u28 28),Z803,Z803⟩,(R u121 Z2119 121),Z3488,(R (R Z4950 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5016 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z6790,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,(R Z2186 u122 122),Z3568⟩,⟨⟨(R u71 Z319 71),Z5276,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R Z7147 u40 40),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2432 107),Z3863⟩,⟨⟨Z493,(R (R (R Z5409 u90 90) u115 115) u120 120),Z493,Z493⟩,⟨Z1553,(R Z7578 u28 28),Z1553,Z1553⟩,(R Z2770 u125 125),Z4320⟩,⟨⟨Z693,(R Z5648 u124 124),Z693,Z693⟩,Z1879,Z3317,Z4800⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5051 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z6858 u40 40),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u107 Z2241 107),Z3661⟩,⟨⟨(R u7 Z336 7),(R (R Z5310 u120 120) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),(R Z7217 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2482,Z3947⟩,⟨⟨Z551,(R (R Z5462 u102 102) u124 124),Z551,Z551⟩,⟨Z1604,(R Z7707 u40 40),Z1604,Z1604⟩,(R (R Z2873 u115 115) u120 120),(R (R Z4547 u102 102) u124 124)⟩,⟨⟨(R u71 Z733 71),Z5770,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),Z3373,(R Z4884 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5207 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1058 93),(R Z6941 u40 40),(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R (R Z2294 u100 100) u124 124),Z3739⟩,⟨⟨(R u1 Z398 1),(R Z5345 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R Z7322 u28 28),Z1358,Z1358⟩,(R u121 (R u114 Z2541 114) 121),(R Z4058 u90 90)⟩,⟨⟨Z587,(R Z5502 u115 115),Z587,Z587⟩,⟨(R u1 Z1674 1),(R (R Z7760 u28 28) u40 40),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2957 121),(R Z4707 u115 115)⟩,⟨⟨Z783,(R (R (R Z5866 u115 115) u120 120) u124 124),Z783,Z783⟩,(R (R (R Z2077 u100 100) u102 102) u120 120),Z3427,(R Z4934 u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5244 u120 120),Z267,Z267⟩,⟨Z1121,Z7071,Z1121,Z1121⟩,(R u126 Z2380 126),Z3808⟩,⟨⟨Z460,(R Z5378 u90 90),Z460,Z460⟩,⟨(R (R Z1443 u90 90) u124 124),(R Z7449 u28 28),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,(R Z2635 u52 52),(R Z4247 u124 124)⟩,⟨⟨(R u93 Z635 93),Z5613,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u114 Z1758 114),(R Z7847 u40 40),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4771⟩,⟨⟨Z808,Z6744,Z808,Z808⟩,(R u121 Z2126 121),Z3495,Z4958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4983,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),Z6757,(R u1 Z819 1),(R u1 Z819 1)⟩,(R (R Z2159 u46 46) u58 58),Z3517⟩,⟨⟨Z290,(R Z5261 u102 102),Z290,Z290⟩,⟨(R Z1128 u94 94),(R Z7090 u40 40),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R Z2396 u102 102),Z3829⟩,⟨⟨Z473,(R (R Z5392 u90 90) u115 115),Z473,Z473⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z7467,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R Z2741 u54 54) u61 61),(R Z4283 u90 90)⟩,⟨⟨Z654,(R Z5629 u120 120),Z654,Z654⟩,(R Z1791 u43 43),Z3211,Z4783⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5032,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 (R u84 Z906 84) 114),Z6814,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,(R u107 Z2221 107),Z3579⟩,⟨⟨(R u71 Z325 71),Z5291,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z7155,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2439 107),Z3880⟩,⟨⟨(R Z518 u43 43),(R Z5414 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u93 Z1581 93),(R (R Z7592 u28 28) u40 40),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2826,(R Z4363 u124 124)⟩,⟨⟨(R Z703 u94 94),(R Z5713 u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1911,Z3326,(R (R Z4856 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5056 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z6875 u40 40),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u36 Z2256 36),Z3675⟩,⟨⟨(R u71 Z361 71),(R Z5317 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z7267 u40 40),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2491,(R Z3985 u90 90)⟩,⟨⟨Z561,(R Z5470 u120 120),Z561,Z561⟩,⟨Z1638,(R (R Z7736 u28 28) u40 40),Z1638,Z1638⟩,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z4631 u115 115)⟩,⟨⟨(R u71 Z745 71),(R (R Z5786 u120 120) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1997 7),Z3384,(R Z4899 u124 124)⟩⟩,⟨⟨⟨Z194,Z5215,Z194,Z194⟩,⟨(R u30 Z1078 30),(R (R Z6996 u28 28) u40 40),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R (R Z2318 u46 46) u61 61),Z3759⟩,⟨⟨(R u65 Z422 65),(R Z5351 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z7413 u28 28),Z1373,Z1373⟩,(R u114 Z2596 114),Z4105⟩,⟨⟨Z594,(R Z5508 u124 124),Z594,Z594⟩,⟨(R u65 Z1695 65),(R Z7808 u40 40),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3018,Z4734⟩,⟨⟨Z795,Z6715,Z795,Z795⟩,(R (R (R Z2082 u100 100) u102 102) u120 120),Z3443,(R (R Z4941 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4988 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z6774 u40 40),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2171,Z3545⟩,⟨⟨(R Z298 u102 102),(R (R Z5266 u102 102) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1137 7),(R Z7128 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2409,Z3837⟩,⟨⟨Z484,(R Z5396 u90 90),Z484,Z484⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z7526 u28 28) u40 40),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2755,(R Z4298 u90 90)⟩,⟨⟨(R u30 Z664 30),(R Z5635 u120 120),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u36 Z1822 36),(R (R Z3234 u61 61) u64 64),(R Z4791 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5039 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z6835,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u107 Z2228 107),Z3613⟩,⟨⟨(R u71 Z329 71),Z5297,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R Z7166 u40 40),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2454,Z3884⟩,⟨⟨(R u107 Z529 107),(R Z5432 u102 102),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1588,(R Z7607 u40 40),Z1588,Z1588⟩,Z2834,(R Z4451 u115 115)⟩,⟨⟨(R u7 Z713 7),(R (R Z5729 u102 102) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1921 u102 102),Z3341,Z4861⟩⟩,⟨⟨⟨Z88,(R Z5198 u90 90),Z88,Z88⟩,⟨(R u84 Z1017 84),Z6897,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u36 Z2260 36),Z3710⟩,⟨⟨(R u71 Z365 71),(R Z5323 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7278 u40 40),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R Z2501 u128 128),Z4010⟩,⟨⟨Z574,(R Z5485 u120 120),Z574,Z574⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7744 u28 28),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u57 Z2940 57),(R Z4662 u120 120)⟩,⟨⟨(R u71 Z751 71),(R (R Z5835 u120 120) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2013 71),Z3390,Z4924⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5221,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,Z7038,Z1088,Z1088⟩,Z2334,Z3763⟩,⟨⟨Z436,(R (R (R Z5368 u90 90) u102 102) u115 115),Z436,Z436⟩,⟨Z1390,Z7427,Z1390,Z1390⟩,(R u114 Z2605 114),(R Z4115 u124 124)⟩,⟨⟨Z598,(R (R Z5603 u102 102) u115 115),Z598,Z598⟩,⟨(R u65 Z1703 65),(R Z7823 u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z3029 57),Z4743⟩,⟨⟨Z799,Z6731,Z799,Z799⟩,(R u121 (R u107 Z2112 107) 121),Z3470,(R (R Z4947 u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5008 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,Z6786,Z859,Z859⟩,Z2180,Z3550⟩,⟨⟨(R u7 Z314 7),Z5273,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z7136 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u107 Z2428 107),Z3860⟩,⟨⟨(R Z490 u90 90),(R (R Z5401 u90 90) u124 124),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7557 u40 40),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R Z2766 u125 125),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨Z683,(R (R Z5645 u115 115) u124 124),Z683,Z683⟩,(R (R (R u36 Z1844 36) u40 40) u52 52),(R (R Z3260 u125 125) u128 128),(R (R Z4796 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5048 u115 115) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R Z6844 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u107 Z2238 107),Z3651⟩,⟨⟨(R u71 Z333 71),(R Z5307 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,Z7195,Z1210,Z1210⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3915⟩,⟨⟨Z547,Z5439,Z547,Z547⟩,⟨(R u93 Z1592 93),(R Z7668 u40 40),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2865,(R Z4462 u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z5748 u102 102) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3355,(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5204 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z6928,Z1046,Z1046⟩,(R u107 Z2272 107),Z3735⟩,⟨⟨(R u71 Z370 71),(R (R Z5341 u90 90) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,(R Z7297 u28 28),Z1341,Z1341⟩,Z2507,(R Z4043 u124 124)⟩,⟨⟨Z581,(R Z5492 u124 124),Z581,Z581⟩,⟨(R u1 Z1663 1),(R Z7753 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4695 u115 115)⟩,⟨⟨Z777,(R Z5848 u124 124),Z777,Z777⟩,(R u71 Z2021 71),Z3422,Z4930⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5240,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z7049,Z1108,Z1108⟩,(R Z2345 u125 125),Z3803⟩,⟨⟨Z453,(R Z5374 u90 90),Z453,Z453⟩,⟨Z1426,(R Z7445 u28 28),Z1426,Z1426⟩,Z2632,(R Z4235 u115 115)⟩,⟨⟨(R u93 Z628 93),Z5609,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u36 Z1723 36),(R Z7836 u40 40),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z3057 121),(R Z4749 u124 124)⟩,⟨⟨Z804,Z6740,Z804,Z804⟩,(R u121 (R u107 Z2121 107) 121),Z3489,(R Z4951 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5018 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z6801 u40 40),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,(R Z2187 u122 122),Z3569⟩,⟨⟨(R u71 Z320 71),Z5285,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),Z7148,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2433 107),Z3864⟩,⟨⟨Z496,(R (R (R Z5410 u90 90) u115 115) u124 124),Z496,Z496⟩,⟨Z1560,(R Z7588 u28 28),Z1560,Z1560⟩,(R u126 (R u114 Z2803 114) 126),Z4342⟩,⟨⟨Z696,Z5649,Z696,Z696⟩,Z1893,Z3319,(R Z4810 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5052 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),Z6862,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2242,Z3663⟩,⟨⟨(R u7 Z337 7),(R Z5311 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R Z7249 u28 28),Z1222,Z1222⟩,Z2484,(R Z3955 u115 115)⟩,⟨⟨Z553,(R Z5463 u102 102),Z553,Z553⟩,⟨Z1606,(R Z7713 u40 40),Z1606,Z1606⟩,(R (R Z2874 u115 115) u120 120),Z4562⟩,⟨⟨(R u71 Z736 71),(R Z5771 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u7 Z1990 7),Z3375,(R Z4886 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5209,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1064 93),Z6942,(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2295,Z3752⟩,⟨⟨(R u1 Z401 1),(R (R Z5347 u90 90) u115 115),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1361,(R (R Z7357 u28 28) u40 40),Z1361,Z1361⟩,(R u121 (R u114 Z2542 114) 121),(R Z4060 u90 90)⟩,⟨⟨Z588,(R Z5503 u120 120),Z588,Z588⟩,⟨(R u1 Z1675 1),(R (R Z7762 u28 28) u40 40),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z2961 121),(R Z4715 u124 124)⟩,⟨⟨Z785,(R (R Z5868 u115 115) u124 124),Z785,Z785⟩,(R (R Z2078 u100 100) u102 102),Z3428,(R Z4935 u124 124)⟩⟩,⟨⟨⟨Z268,(R Z5245 u124 124),Z268,Z268⟩,⟨(R Z1123 u94 94),(R Z7072 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u126 Z2384 126),Z3823⟩,⟨⟨Z461,(R (R Z5379 u90 90) u120 120),Z461,Z461⟩,⟨(R u93 Z1484 93),Z7454,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2719,(R Z4256 u90 90)⟩,⟨⟨(R u93 Z644 93),(R Z5614 u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,(R (R Z1760 u100 100) u102 102),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4773 u102 102)⟩,⟨⟨Z809,Z6745,Z809,Z809⟩,(R u121 Z2128 121),Z3498,(R Z4963 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4984,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z6759 u40 40),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2161 u46 46) u58 58),Z3519⟩,⟨⟨Z294,(R (R Z5263 u102 102) u115 115),Z294,Z294⟩,⟨Z1129,(R Z7097 u28 28),Z1129,Z1129⟩,Z2401,Z3830⟩,⟨⟨Z477,(R Z5393 u90 90),Z477,Z477⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z7469 u40 40),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R (R Z2743 u54 54) u61 61),(R Z4286 u90 90)⟩,⟨⟨Z657,(R Z5630 u124 124),Z657,Z657⟩,(R u107 Z1802 107),Z3231,(R Z4786 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5033 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u114 Z909 114),(R Z6824 u40 40),(R u114 Z909 114),(R u114 Z909 114)⟩,(R u107 Z2222 107),Z3602⟩,⟨⟨(R u71 Z326 71),Z5294,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z7158 u40 40),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2444 107),Z3881⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5415 u90 90) u120 120) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u93 Z1582 93),(R Z7593 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2827,Z4365⟩,⟨⟨(R Z704 u94 94),(R (R Z5714 u102 102) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1914,Z3335,(R (R Z4857 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5193 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z6877 u40 40),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u36 Z2257 36),Z3677⟩,⟨⟨(R u71 Z362 71),(R Z5319 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z7269,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2493,(R Z3986 u90 90)⟩,⟨⟨Z564,(R Z5471 u124 124),Z564,Z564⟩,⟨Z1649,(R Z7737 u28 28),Z1649,Z1649⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4643 u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z5788 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2007 71),Z3385,(R Z4903 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5218,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z7011 u40 40),Z1079,Z1079⟩,(R (R Z2319 u46 46) u61 61),Z3760⟩,⟨⟨(R u65 Z424 65),(R (R Z5363 u90 90) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z7416,Z1379,Z1379⟩,(R u116 (R u114 Z2598 114) 116),(R Z4109 u120 120)⟩,⟨⟨Z595,(R Z5598 u102 102),Z595,Z595⟩,⟨(R u65 Z1698 65),(R Z7809 u40 40),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3019 57),(R Z4735 u90 90)⟩,⟨⟨Z796,Z6716,Z796,Z796⟩,Z2083,Z3445,(R Z4942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4989 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z6782,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2173,Z3546⟩,⟨⟨(R u7 Z305 7),(R Z5267 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),(R Z7130 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2411,Z3854⟩,⟨⟨(R Z487 u90 90),(R (R Z5398 u90 90) u115 115),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z7527 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2757,(R Z4300 u90 90)⟩,⟨⟨Z679,(R Z5636 u124 124),Z679,Z679⟩,(R u36 Z1827 36),Z3257,(R Z4792 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5040 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R Z6840 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u107 Z2233 107),Z3644⟩,⟨⟨(R u71 Z330 71),(R (R Z5304 u115 115) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z7167,Z1182,Z1182⟩,Z2461,Z3885⟩,⟨⟨(R u107 Z535 107),Z5433,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1589,(R Z7613 u40 40),Z1589,Z1589⟩,Z2836,Z4453⟩,⟨⟨(R u7 Z714 7),(R (R Z5736 u102 102) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1922 u102 102),Z3351,(R Z4863 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5200 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z6920,Z1023,Z1023⟩,Z2261,Z3712⟩,⟨⟨(R u71 Z367 71),(R (R Z5324 u90 90) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7283 u40 40),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R Z2503 u128 128),Z4022⟩,⟨⟨Z575,Z5487,Z575,Z575⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z7747 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u57 Z2945 57),(R Z4666 u124 124)⟩,⟨⟨Z758,(R Z5837 u124 124),Z758,Z758⟩,(R u71 Z2016 71),Z3413,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5236 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1090 30),Z7042,(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2336,Z3786⟩,⟨⟨Z440,(R (R (R Z5370 u90 90) u102 102) u120 120),Z440,Z440⟩,⟨Z1391,(R Z7434 u28 28),Z1391,Z1391⟩,(R (R u114 Z2611 114) u122 122),(R Z4192 u90 90)⟩,⟨⟨Z599,(R (R Z5605 u102 102) u120 120),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z7826 u40 40),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z3031 57),Z4744⟩,⟨⟨Z800,Z6733,Z800,Z800⟩,(R u121 Z2115 121),Z3471,(R Z4948 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5010 u102 102) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z6788 u40 40),Z864,Z864⟩,(R Z2183 u122 122),Z3563⟩,⟨⟨(R u7 Z317 7),(R Z5274 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z7140 u40 40),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2429,Z3861⟩,⟨⟨(R Z491 u90 90),(R Z5402 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z7558 u40 40),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R Z2767 u125 125),Z4317⟩,⟨⟨Z687,(R Z5646 u115 115),Z687,Z687⟩,Z1871,(R (R Z3261 u125 125) u128 128),(R (R Z4797 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5049 u115 115) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z6847 u28 28),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u107 Z2239 107),Z3656⟩,⟨⟨Z334,(R Z5308 u124 124),Z334,Z334⟩,⟨(R u84 Z1213 84),(R Z7197 u40 40),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2479 u40 40) u64 64),Z3923⟩,⟨⟨Z548,(R Z5440 u120 120),Z548,Z548⟩,⟨(R u93 Z1594 93),(R (R Z7692 u28 28) u40 40),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2866,(R Z4463 u124 124)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5750 u102 102) u120 120) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1946 u40 40) u46 46),Z3357,Z4867⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5205 u90 90) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1051 93),(R Z6936 u28 28),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u107 Z2275 107),Z3737⟩,⟨⟨(R u1 Z389 1),(R Z5342 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,Z7300,Z1353,Z1353⟩,(R u57 Z2518 57),Z4046⟩,⟨⟨Z583,Z5493,Z583,Z583⟩,⟨(R u1 Z1666 1),(R (R Z7754 u28 28) u40 40),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2955 121),(R (R Z4702 u115 115) u124 124)⟩,⟨⟨Z779,(R Z5852 u124 124),Z779,Z779⟩,(R u71 Z2022 71),Z3424,(R Z4932 u115 115)⟩⟩,⟨⟨⟨Z247,(R Z5242 u115 115),Z247,Z247⟩,⟨Z1114,(R Z7058 u28 28),Z1114,Z1114⟩,(R Z2346 u125 125),Z3805⟩,⟨⟨Z456,(R Z5375 u90 90),Z456,Z456⟩,⟨(R u84 Z1428 84),(R Z7446 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2633,(R Z4236 u115 115)⟩,⟨⟨(R u93 Z631 93),Z5610,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u36 Z1725 36),(R Z7843 u40 40),(R u36 Z1725 36),(R u36 Z1725 36)⟩,(R u121 (R u107 Z3060 107) 121),Z4750⟩,⟨⟨Z805,Z6741,Z805,Z805⟩,(R u121 (R u107 Z2123 107) 121),Z3491,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5019 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u114 Z897 114),Z6802,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u107 Z2216 107),Z3572⟩,⟨⟨(R u71 Z321 71),Z5288,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z7149,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2435,Z3866⟩,⟨⟨Z499,(R (R Z5411 u90 90) u115 115),Z499,Z499⟩,⟨(R Z1574 u29 29),(R Z7589 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u126 Z2807 126),(R Z4352 u115 115)⟩,⟨⟨(R Z699 u94 94),(R (R Z5650 u120 120) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1894,Z3321,Z4828⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5053,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),(R Z6864 u40 40),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u36 Z2253 36),Z3665⟩,⟨⟨(R u7 Z339 7),(R Z5312 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1225 84),(R Z7250 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2485,Z3974⟩,⟨⟨Z555,Z5466,Z555,Z555⟩,⟨(R u30 Z1608 30),Z7722,(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R Z2875 u120 120),(R Z4571 u115 115)⟩,⟨⟨(R u71 Z739 71),(R Z5772 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u7 Z1992 7),Z3376,(R Z4887 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5211 u102 102),Z141,Z141⟩,⟨(R u93 Z1067 93),(R Z6954 u40 40),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2310,Z3756⟩,⟨⟨(R u1 Z402 1),(R Z5348 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1363 u28 28),Z7404,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2550 121),Z4082⟩,⟨⟨Z590,Z5505,Z590,Z590⟩,⟨(R u65 Z1689 65),(R Z7787 u40 40),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2962 121),(R Z4716 u124 124)⟩,⟨⟨Z787,(R (R Z5869 u120 120) u124 124),Z787,Z787⟩,(R (R (R Z2079 u100 100) u102 102) u120 120),Z3430,Z4936⟩⟩,⟨⟨⟨Z269,Z5246,Z269,Z269⟩,⟨(R Z1124 u94 94),Z7075,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u126 Z2386 126),Z3826⟩,⟨⟨Z462,(R (R Z5380 u90 90) u124 124),Z462,Z462⟩,⟨(R u93 Z1485 93),Z7461,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2731,(R (R Z4271 u90 90) u102 102)⟩,⟨⟨Z647,(R Z5615 u124 124),Z647,Z647⟩,Z1765,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4774⟩,⟨⟨Z811,Z6749,Z811,Z811⟩,Z2136,Z3500,(R Z4964 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4986 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z6760,(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R Z2162 u46 46) u58 58),Z3522⟩,⟨⟨(R Z295 u102 102),(R Z5264 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1132 7),(R Z7102 u40 40),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2404,Z3833⟩,⟨⟨Z479,(R (R Z5394 u90 90) u120 120),Z479,Z479⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7479 u40 40),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4295 u90 90) u115 115)⟩,⟨⟨(R u30 Z658 30),Z5631,(R u30 Z658 30),(R u30 Z658 30)⟩,(R (R Z1814 u100 100) u115 115),(R (R Z3232 u61 61) u64 64),(R (R Z4788 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5034 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z6829 u28 28),Z917,Z917⟩,(R u107 Z2224 107),Z3610⟩,⟨⟨(R u71 Z327 71),(R Z5295 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z7163 u40 40),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2446 107),Z3882⟩,⟨⟨Z522,(R (R Z5416 u90 90) u120 120),Z522,Z522⟩,⟨(R u93 Z1583 93),(R Z7594 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2830,Z4367⟩,⟨⟨(R u7 Z707 7),(R Z5716 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1919 u102 102),Z3337,(R Z4858 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5195 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z6891 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2258,Z3707⟩,⟨⟨(R u71 Z363 71),(R Z5320 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z7271,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2495,Z3998⟩,⟨⟨(R Z572 u28 28),Z5472,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1653 u94 94),(R Z7741 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z4654 u115 115)⟩,⟨⟨(R u71 Z748 71),(R (R Z5830 u115 115) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2010 71),Z3386,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5219 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1084 30),(R Z7017 u40 40),(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R (R Z2320 u46 46) u61 61),Z3761⟩,⟨⟨(R u65 Z430 65),(R (R Z5365 u90 90) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R Z7418 u40 40),Z1386,Z1386⟩,(R u116 (R u114 Z2599 114) 116),(R Z4111 u120 120)⟩,⟨⟨Z596,(R Z5600 u102 102),Z596,Z596⟩,⟨(R u65 Z1700 65),Z7812,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3020 57),Z4738⟩,⟨⟨Z797,(R Z6726 u40 40),Z797,Z797⟩,(R u57 Z2089 57),Z3446,(R Z4944 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4990,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z6783 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2175,Z3547⟩,⟨⟨(R u7 Z310 7),Z5269,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),(R (R Z7132 u28 28) u40 40),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2423 u43 43),Z3858⟩,⟨⟨Z488,(R Z5399 u90 90),Z488,Z488⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z7541 u40 40),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2758,(R (R Z4304 u90 90) u120 120)⟩,⟨⟨Z680,(R Z5643 u115 115),Z680,Z680⟩,(R u36 Z1833 36),(R (R Z3258 u125 125) u128 128),(R (R Z4794 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5041,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z6841 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u107 Z2236 107),Z3645⟩,⟨⟨(R u71 Z331 71),(R (R Z5305 u115 115) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,Z7191,Z1197,Z1197⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3895⟩,⟨⟨Z540,Z5435,Z540,Z540⟩,⟨(R u93 Z1590 93),(R Z7623 u40 40),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2838,Z4455⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5745 u102 102) u115 115) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1923,Z3352,Z4864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5201 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1030,(R Z6922 u28 28),Z1030,Z1030⟩,(R u36 Z2262 36),Z3713⟩,⟨⟨(R u71 Z368 71),(R (R Z5325 u90 90) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1305 30),(R Z7284 u40 40),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2504 u128 128),(R Z4030 u115 115)⟩,⟨⟨Z577,Z5490,Z577,Z577⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z7749 u28 28) u40 40),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u57 Z2946 57),(R Z4667 u124 124)⟩,⟨⟨Z771,(R (R Z5845 u115 115) u124 124),Z771,Z771⟩,(R u71 Z2018 71),Z3415,Z4927⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5237,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1093 30),(R Z7043 u28 28),(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R Z2342 u125 125),Z3787⟩,⟨⟨Z450,(R (R (R Z5371 u90 90) u102 102) u124 124),Z450,Z450⟩,⟨Z1393,Z7437,Z1393,Z1393⟩,Z2629,(R Z4211 u102 102)⟩,⟨⟨(R Z620 u29 29),(R (R Z5606 u102 102) u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1712,(R Z7833 u40 40),Z1712,Z1712⟩,(R u57 Z3033 57),(R Z4746 u115 115)⟩,⟨⟨Z801,Z6737,Z801,Z801⟩,(R u121 Z2117 121),Z3472,(R (R Z4949 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5013,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,Z6789,Z869,Z869⟩,(R Z2185 u122 122),Z3564⟩,⟨⟨(R u71 Z318 71),(R Z5275 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z7145,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2430,Z3862⟩,⟨⟨(R Z492 u90 90),(R (R Z5408 u90 90) u115 115),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u30 (R Z1521 u29 29) 30),(R Z7568 u28 28),(R u30 (R Z1521 u29 29) 30),(R u30 (R Z1521 u29 29) 30)⟩,(R Z2769 u125 125),Z4319⟩,⟨⟨Z689,(R Z5647 u120 120),Z689,Z689⟩,Z1874,(R Z3263 u125 125),(R Z4798 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5050 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z6851 u40 40),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u107 Z2240 107),Z3658⟩,⟨⟨(R u7 Z335 7),Z5309,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z7198,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z3931 u102 102)⟩,⟨⟨Z550,(R (R Z5461 u102 102) u120 120),Z550,Z550⟩,⟨(R u93 Z1595 93),(R Z7693 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2872 u115 115) u120 120),(R (R Z4535 u102 102) u115 115)⟩,⟨⟨(R u7 Z723 7),(R (R Z5752 u102 102) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),Z3372,(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5206 u90 90) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1054 93),Z6939,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2281,Z3738⟩,⟨⟨(R u1 Z392 1),(R Z5344 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z7303,Z1355,Z1355⟩,(R u121 (R u114 Z2538 114) 121),Z4056⟩,⟨⟨Z585,(R (R Z5501 u115 115) u124 124),Z585,Z585⟩,⟨(R u1 Z1672 1),(R (R Z7759 u28 28) u40 40),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2956 121),(R (R Z4704 u115 115) u124 124)⟩,⟨⟨Z780,(R (R Z5864 u115 115) u124 124),Z780,Z780⟩,(R u71 Z2023 71),Z3425,Z4933⟩⟩,⟨⟨⟨Z263,Z5243,Z263,Z263⟩,⟨Z1118,Z7064,Z1118,Z1118⟩,(R u126 Z2377 126),Z3806⟩,⟨⟨Z459,(R (R Z5377 u90 90) u115 115),Z459,Z459⟩,⟨(R u84 Z1437 84),(R (R Z7448 u28 28) u40 40),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2634 u52 52),(R Z4246 u124 124)⟩,⟨⟨Z632,(R Z5612 u115 115),Z632,Z632⟩,⟨(R u114 Z1746 114),(R Z7845 u40 40),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4768 u90 90)⟩,⟨⟨Z806,(R Z6743 u40 40),Z806,Z806⟩,(R u121 (R u107 Z2125 107) 121),Z3493,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5020,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z902 84),(R Z6808 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u107 Z2219 107),Z3574⟩,⟨⟨(R u71 Z322 71),(R Z5289 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z7153 u40 40),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2437,Z3868⟩,⟨⟨Z514,(R (R Z5412 u90 90) u120 120),Z514,Z514⟩,⟨(R Z1577 u29 29),(R Z7590 u28 28),(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u126 (R u114 Z2816 114) 126),Z4353⟩,⟨⟨(R Z701 u94 94),(R Z5651 u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1897,Z3322,Z4831⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5054 u120 120) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z6869 u40 40),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2254,Z3672⟩,⟨⟨(R u7 Z340 7),(R Z5314 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1232 u120 120),(R (R Z7252 u28 28) u40 40),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2487,Z3975⟩,⟨⟨Z557,(R Z5468 u115 115),Z557,Z557⟩,⟨Z1614,(R Z7723 u40 40),Z1614,Z1614⟩,(R (R Z2876 u115 115) u120 120),(R Z4582 u124 124)⟩,⟨⟨(R u71 Z740 71),Z5773,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u7 Z1995 7),Z3378,Z4888⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5212,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1072,(R Z6961 u28 28),Z1072,Z1072⟩,Z2313,Z3757⟩,⟨⟨(R u65 Z415 65),(R (R Z5349 u90 90) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z7406 u40 40),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2551 121),Z4094⟩,⟨⟨Z591,(R (R Z5506 u120 120) u124 124),Z591,Z591⟩,⟨(R u65 Z1692 65),(R Z7790 u40 40),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2963 121),(R (R Z4723 u120 120) u124 124)⟩,⟨⟨Z788,(R Z5871 u124 124),Z788,Z788⟩,(R (R Z2080 u102 102) u120 120),Z3434,(R Z4937 u90 90)⟩⟩,⟨⟨⟨Z272,(R Z5258 u102 102),Z272,Z272⟩,⟨(R Z1126 u94 94),(R Z7077 u40 40),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u126 Z2390 126),Z3827⟩,⟨⟨Z467,(R Z5381 u90 90),Z467,Z467⟩,⟨(R u93 Z1487 93),(R Z7463 u40 40),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2735,(R Z4274 u90 90)⟩,⟨⟨Z652,Z5616,Z652,Z652⟩,(R u36 Z1768 36),(R u126 Z3207 126),Z4777⟩,⟨⟨(R u1 Z814 1),Z6753,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2145,Z3503,(R Z4980 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19893 ok19893)
