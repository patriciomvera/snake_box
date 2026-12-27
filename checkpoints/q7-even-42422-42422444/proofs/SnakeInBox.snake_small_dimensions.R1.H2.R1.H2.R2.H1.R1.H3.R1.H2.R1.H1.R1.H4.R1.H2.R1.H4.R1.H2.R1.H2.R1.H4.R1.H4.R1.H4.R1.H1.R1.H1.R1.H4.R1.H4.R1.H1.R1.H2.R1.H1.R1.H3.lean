import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s37146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424627) (lf 5534689831825006821388) (lf 57349)) (node (lf 1297089471455674384) (lf 7527091320773662916632) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 11953940565910645915652) (lf 981884781036519478) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856929839) (lf 1130491476795719692) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 106507) (lf 1144008871808172043) (lf 828747003898052630) (lf 106507)) (node (lf 58827831877675) (lf 6862999537914772619308) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920055308) (lf 102262635282490) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 206716307161176) (lf 137999044444186) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 102262098051083) (lf 882806693175001126) (lf 12013707411)) (node (lf 12282405043) (lf 9371927868729675431980) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369477) (lf 116556286427220) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195157) (lf 1103492970520854566) (lf 3195157) (lf 3195157))) (node (node (lf 101715094462601) (lf 123154362826848) (lf 7674737355146901635140) (lf 101715094462601)) (node (lf 11584834533905444192282) (lf 117659824586804) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810645) (lf 123152819372128) (lf 1810645) (lf 1810645)) (node (lf 3244363) (lf 1103490773510832196) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204357) (lf 3441023) (lf 828744804203675660) (lf 1204357)) (node (lf 2617548835) (lf 963882480644489240) (lf 2617548835) (lf 2617548835)) (node (lf 14430036163) (lf 1144014369366786102) (lf 14430036163) (lf 14430036163)) (node (lf 17047609518) (lf 1130534357749841932) (lf 17047609518) (lf 17047609518))) (node (node (lf 139271) (lf 98965107015732) (lf 972878684648833046) (lf 139271)) (node (lf 26941055131685) (lf 8043600165833586163756) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 117661435248716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438225983) (lf 1103475377931894816) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99516071190675) (lf 112158239719435) (lf 972878685991010346) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 94566053920812) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834291348) (lf 119861129707610) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326241) (lf 1103490771766001706) (lf 3326241) (lf 3326241))) (node (node (lf 10404224882845061103626) (lf 7114358795) (lf 936859779476357194) (lf 10404224882845061103626)) (node (lf 69823216672799) (lf 1008905280094470196) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332689952801) (lf 139646433312870) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473749) (lf 138002266046538) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483134469) (lf 83571944226840) (lf 101164465766412) (lf 2483134469)) (node (lf 55528894341157) (lf 981902376712224792) (lf 55528894341157) (lf 55528894341157)) (node (lf 1777861) (lf 963886880972767290) (lf 1777861) (lf 1777861)) (node (lf 1666396739890462770) (lf 1103496267847827476) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433735) (lf 837769590141796359) (lf 972878684917268506) (lf 1433735)) (node (lf 1433647) (lf 837764096744439852) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 112158239916108) (lf 16040714443) (lf 16040714443)) (node (lf 3195139) (lf 1103473179177041956) (lf 3195139) (lf 3195139))) (node (node (lf 10256524826167014998022) (lf 116557293224020) (lf 12348801072) (lf 10256524826167014998022)) (node (lf 105015777091735) (lf 7527109350565335220276) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769369) (lf 14362280042) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244337) (lf 138002265882672) (lf 3244337) (lf 3244337))) (node (node (lf 14832378005) (lf 139647037456490) (lf 14832378005) (lf 14832378005)) (node (lf 9371806279240076607646) (lf 1144013269855240244) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6778806339) (lf 1103469878763061256) (lf 6778806339) (lf 6778806339)) (node (lf 3408225) (lf 828743704423596040) (lf 3408225) (lf 3408225)))) (node (node (node (lf 188423) (lf 1008900880973791239) (lf 828753600833699860) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1008889887468552216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 981886980462428218) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056518695862450) (lf 1130507970141470742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 1144014369366392839) (lf 7969903254934091546656) (lf 5436219409)) (node (lf 16040583343) (lf 954857687056285740) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 8265123246295321624660) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260681) (lf 1130517866685792292) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 139652339130494) (lf 1071964475802632260) (lf 18143619768329)) (node (lf 12416639157) (lf 918833286875807796) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 1144034160576086106) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3309887) (lf 134704671424600) (lf 3309887) (lf 3309887))) (node (node (lf 4228112407) (lf 774702705905336344) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 918834387058524214) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219142) (lf 1103490769484300296) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3441003) (lf 6272631650169745866760) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548869) (lf 3408249) (lf 6124985642184786214924) (lf 548869)) (node (lf 15100813471) (lf 7527109335172172431384) (lf 15100813471) (lf 15100813471)) (node (lf 14295867589) (lf 981884782378696758) (lf 14295867589) (lf 14295867589)) (node (lf 69826572574799) (lf 1130494775330652172) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155085) (lf 918833285130780679) (lf 7969714098252183502870) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 8043591158634331406380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871749) (lf 1144016568390074426) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056379) (lf 1130511268944838682) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 1144016568994218042) (lf 972878685722574886) (lf 14161207443)) (node (lf 12550856883) (lf 1008900882047959084) (lf 12550856883) (lf 12550856883)) (node (lf 1531272257522515988) (lf 116556286443604) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277079) (lf 1103500667102363686) (lf 3277079) (lf 3277079))) (node (node (lf 119307817394325) (lf 123154362876000) (lf 8781623064364780814404) (lf 119307817394325)) (node (lf 1126004372998078634) (lf 117659824750644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825498701903) (lf 1144037459111116896) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391821) (lf 1130534361507938372) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1335431) (lf 810731499300257799) (lf 7231844329804901122060) (lf 1335431)) (node (lf 11208532131) (lf 918817894384107544) (lf 11208532131) (lf 11208532131)) (node (lf 14564253893) (lf 1144014369366868022) (lf 14564253893) (lf 14564253893)) (node (lf 139654017433774) (lf 1103472078591655956) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 385035) (lf 98962892029963) (lf 7453376400973216923670) (lf 385035)) (node (lf 24741897609229) (lf 819749697698054188) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 8265123241897275113548) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884026638398) (lf 1130507970812559392) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14295441557) (lf 981901276059746388) (lf 7969885246033140170794) (lf 14295441557)) (node (lf 1499191) (lf 1144008871808794668) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 123159664476256) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211559) (lf 134701583679530) (lf 3211559) (lf 3211559))) (node (node (lf 12550660251) (lf 139646433263623) (lf 1071971067906211920) (lf 12550660251)) (node (lf 12819325111) (lf 98963160858676) (lf 12819325111) (lf 12819325111)) (node (lf 1585320401457250336) (lf 8053981290) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277145) (lf 1130534362313244752) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 83571944390680) (lf 8781541968785162420236) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 117657945636888) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564335753) (lf 954865382698156090) (lf 14564335753) (lf 14564335753)) (node (lf 2007251) (lf 1130534358286712852) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 954863182198259719) (lf 972862188216320026) (lf 1695919)) (node (lf 7449485359) (lf 8265060173910305767468) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 112157703094348) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260675) (lf 134701180649508) (lf 3260675) (lf 3260675))) (node (node (lf 100615985504407) (lf 1144030862041055243) (lf 972886377069330480) (lf 100615985504407)) (node (lf 105015642841255) (lf 8264979113515059462196) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384981) (lf 139652339056760) (lf 14564384981) (lf 14564384981)) (node (lf 3375413) (lf 138003205521456) (lf 3375413) (lf 3375413))) (node (node (lf 120957017735316) (lf 139646433361931) (lf 120957017735316) (lf 120957017735316)) (node (lf 12752191648) (lf 8043618185729653817398) (lf 12752191648) (lf 12752191648)) (node (lf 7181459491) (lf 1103473177297993736) (lf 7181459491) (lf 7181459491)) (node (lf 3514795) (lf 5682272789415183171592) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 94564711235595) (lf 891813891221798932) (lf 1237127)) (node (lf 12416508069) (lf 83570937593880) (lf 12416508069) (lf 12416508069)) (node (lf 113263389532354) (lf 1008908577824047162) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523817079) (lf 1103496267982045206) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715081) (lf 954865381221548043) (lf 7969759141945038684196) (lf 10805715081)) (node (lf 1369121227842879504) (lf 117659287715884) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107586627) (lf 981901274516242516) (lf 6107586627) (lf 6107586627)) (node (lf 3195149) (lf 1130534359360454692) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233365) (lf 119855827943514) (lf 1071965575314260038) (lf 48930482233365)) (node (lf 12416639129) (lf 9371864822732938641460) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867820241098) (lf 119854821408858) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195205) (lf 134706147819630) (lf 3195205) (lf 3195205))) (node (node (lf 10805829783) (lf 6862999526919656341528) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 8265096208204882935862) (lf 13624729795) (lf 13624729795)) (node (lf 61030076604459) (lf 1103496267042521096) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 765686706665242632) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 7010429357724455305228) (lf 155659)) (node (lf 1319065) (lf 8264979098121896673304) (lf 1319065) (lf 1319065)) (node (lf 954875284410613892) (lf 1008906379203444790) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076833839) (lf 134702523580428) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887797121270329483274) (lf 117659824193543) (lf 828753600967917590) (lf 9887797121270329483274)) (node (lf 102815948431523) (lf 810742498040643628) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 8265096220299510841420) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105589) (lf 1130517866014703642) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 112159246549068) (lf 7969903258232626429990) (lf 1220629)) (node (lf 12550824083) (lf 94565517000748) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 1144030862041235540) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162395) (lf 1130534359494672422) (lf 3162395) (lf 3162395))) (node (node (lf 119309428072601) (lf 123154362990688) (lf 909835982688829510) (lf 119309428072601)) (node (lf 483381) (lf 981883681659109428) (lf 483381) (lf 483381)) (node (lf 12913288357932669026382) (lf 7517061220) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178833) (lf 1103500669249847366) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 918817895927611416) (lf 7969759128750899150860) (lf 1597603)) (node (lf 11476983971) (lf 8043735262827291246616) (lf 11476983971) (lf 11476983971)) (node (lf 1712327) (lf 8043699252721969889338) (lf 1712327) (lf 1712327)) (node (lf 1657386792661942320) (lf 134700106907668) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647199) (lf 98963563118599) (lf 7674755344256643710998) (lf 647199)) (node (lf 95119232770189) (lf 7822257251347178405932) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 9371927886321861476428) (lf 7449731147) (lf 7449731147)) (node (lf 1153061709118619838) (lf 1103492970118201376) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12147925125) (lf 116557293060180) (lf 7969930282029413957674) (lf 12147925125)) (node (lf 11437260579116744491030) (lf 963870387895451700) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108004270019068054) (lf 14362165348) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326247) (lf 16845832240) (lf 3326247) (lf 3326247))) (node (node (lf 14698373275) (lf 7517028363) (lf 14698373275) (lf 14698373275)) (node (lf 12819292335) (lf 98963160875060) (lf 12819292335) (lf 12819292335)) (node (lf 1013430876934635680) (lf 1103458883646619656) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440987) (lf 134706147213406) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 810742494416699403) (lf 972854491634925580) (lf 11074117765)) (node (lf 11611185285) (lf 981868288362102808) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 981902378993926202) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 1103472078725873686) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 1008906381149601846) (lf 101165807566880) (lf 2214731789)) (node (lf 4228243495) (lf 9371864818334892130348) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771728) (lf 1144026463994839116) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3449251) (lf 1103486373316771876) (lf 3449251) (lf 3449251))) (node (node (lf 7895918115861830975622) (lf 14362402916) (lf 1071975465952673840) (lf 7895918115861830975622)) (node (lf 135802505322647) (lf 837768494254080052) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272277) (lf 119853613351002) (lf 15101272277) (lf 15101272277)) (node (lf 3359031) (lf 138004682096688) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 6715389545532692463640) (lf 1302559) (lf 1302559)) (node (lf 17181376672) (lf 837769593765707830) (lf 17181376672) (lf 17181376672)) (node (lf 1603336999258325028) (lf 134699301601288) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457381) (lf 7305586267904576503816) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9739988966106397196292) (lf 94567060553772) (lf 7969849205141493235732) (lf 9739988966106397196292)) (node (lf 1515687) (lf 83570937610264) (lf 1515687) (lf 1515687)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 8523800631) (lf 1130534358420930582) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 1008908577555300363) (lf 7969885242734605287460) (lf 1204243)) (node (lf 1369155862660497424) (lf 117659287879724) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14295916739) (lf 1008922871609426004) (lf 14295916739) (lf 14295916739)) (node (lf 3326221) (lf 137999849750566) (lf 3326221) (lf 3326221))) (node (node (lf 10330573015638421438472) (lf 119855827992666) (lf 972891881070067792) (lf 10330573015638421438472)) (node (lf 12416622745) (lf 954862083760619572) (lf 12416622745) (lf 12416622745)) (node (lf 15101305051) (lf 123152416669792) (lf 15101305051) (lf 15101305051)) (node (lf 3162439) (lf 1130512370872401982) (lf 3162439) (lf 3162439))) (node (node (lf 12819095703) (lf 8043591147639215128600) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 954863184077553718) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 137997836861448) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375473) (lf 101164196954120) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 7674512144379207122956) (lf 548883)) (node (lf 10805780625) (lf 837753101091291160) (lf 10805780625) (lf 10805780625)) (node (lf 1468229558381068294) (lf 100063075139638) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 110621361578709332567638062) (lf 1130512367516958732) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 13758472325) (lf 1008905279020367879) (lf 891795194289455126) (lf 13758472325)) (node (lf 102266259734699) (lf 6863008545114027376684) (lf 102266259734699) (lf 102266259734699)) (node (lf 8117504253868195217548) (lf 954875279242330188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007261) (lf 1103472079396962336) (lf 2007261) (lf 2007261))) (node (node (lf 10182836929063844724740) (lf 112159246598220) (lf 972870983906361386) (lf 10182836929063844724740)) (node (lf 3557072917) (lf 94565517017132) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406084) (lf 119861129543770) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293467) (lf 138001058709546) (lf 3293467) (lf 3293467))) (node (node (lf 7969822190145161576584) (lf 9060532324) (lf 972886377472131142) (lf 7969822190145161576584)) (node (lf 69823216705591) (lf 9371927873127721943092) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382577569822) (lf 139646433362020) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3342673) (lf 1130534361642156102) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 117657945825304) (lf 882806691430170636) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 954846691000483864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630345) (lf 918836585679126586) (lf 1630345) (lf 1630345)) (node (lf 974899) (lf 1103486372243030036) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 98964099989515) (lf 972859989193064470) (lf 1302673)) (node (lf 95119165653132) (lf 837764095402262572) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448523) (lf 1008918474234003532) (lf 14027448523) (lf 14027448523)) (node (lf 2105599) (lf 134700912590880) (lf 2105599) (lf 2105599))) (node (node (lf 1237015) (lf 116557293109332) (lf 107764488110128) (lf 1237015)) (node (lf 11437512784544503480342) (lf 819754095341912116) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777753) (lf 14362165350) (lf 1777753) (lf 1777753)) (node (lf 3260715) (lf 138001863180336) (lf 3260715) (lf 3260715))) (node (node (lf 10805797005) (lf 7517061127) (lf 10805797005) (lf 10805797005)) (node (lf 17114325151) (lf 98963563561012) (lf 17114325151) (lf 17114325151)) (node (lf 9445746396616225063072) (lf 1103464381204840456) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244383) (lf 6272523563778688778248) (lf 3244383) (lf 3244383)))) (node (node (node (lf 13221798021) (lf 954857688062918700) (lf 675621314274443284) (lf 13221798021)) (node (lf 56628540203047) (lf 1008889886126374936) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 117660227403834) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 1130496975025029142) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 100062672109579) (lf 101165807943712) (lf 3288473609)) (node (lf 12819226795) (lf 954857685714108460) (lf 12819226795) (lf 12819226795)) (node (lf 15101206733) (lf 117661972119636) (lf 15101206733) (lf 15101206733)) (node (lf 3383707) (lf 1130512369127571492) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 14362402928) (lf 1071961177267748926) (lf 1253401)) (node (lf 9076653869361651925142) (lf 963882482523537460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1144034160576069722) (lf 1794139) (lf 1794139)) (node (lf 3162431) (lf 138001998348358) (lf 3162431) (lf 3162431))) (node (node (lf 6375612447) (lf 8043555118842196099096) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 8265060179407863906358) (lf 5570601027) (lf 5570601027)) (node (lf 56631493189671) (lf 1103486371437723656) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424615) (lf 828750301493461000) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1188963496839159814) (lf 94566053412871) (lf 7969903248337021779988) (lf 1188963496839159814)) (node (lf 1351817) (lf 83570937692184) (lf 1351817) (lf 1351817)) (node (lf 44535388872717) (lf 102262635266106) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577650871) (lf 1103473178505953306) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 102261426962443) (lf 7969759143044550311974) (lf 1812127763)) (node (lf 3959857203) (lf 981879283612598316) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 9371954912317672259668) (lf 14430134419) (lf 14430134419)) (node (lf 3260687) (lf 1130507971215212582) (lf 3260687) (lf 3260687))) (node (node (lf 119307280507029) (lf 119855828107354) (lf 130854232637534) (lf 119307280507029)) (node (lf 4228341787) (lf 954862085102796852) (lf 4228341787) (lf 4228341787)) (node (lf 15101305045) (lf 123152416686176) (lf 15101305045) (lf 15101305045)) (node (lf 3293511) (lf 134702925856830) (lf 3293511) (lf 3293511))) (node (node (lf 53328528744465) (lf 810731502924365848) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042021443) (lf 117659958820918) (lf 55531042021443) (lf 55531042021443)) (node (lf 1957999) (lf 1130484879725854732) (lf 1957999) (lf 1957999)) (node (lf 3482023) (lf 101164197330952) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90117) (lf 3506547) (lf 5682263784414951669772) (lf 90117)) (node (lf 10625756950164884619280) (lf 7822239225953552613400) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758931139) (lf 981884781170737206) (lf 13758931139) (lf 13758931139)) (node (lf 69826572574823) (lf 1103472078054785036) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 221195) (lf 819754091852234759) (lf 7010456384819777716246) (lf 221195)) (node (lf 58827831894059) (lf 7527082324569524437036) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 1144016568390041658) (lf 114912724082885) (lf 114912724082885)) (node (lf 25233924184) (lf 134702523695130) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161191059) (lf 102263642062906) (lf 891813892429758502) (lf 14161191059)) (node (lf 12550840499) (lf 1008900881242652716) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369429) (lf 1144030862041186388) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227925) (lf 1130514568285077542) (lf 3227925) (lf 3227925))) (node (node (lf 119309428007063) (lf 123152013983755) (lf 7969903274725300846660) (lf 119309428007063)) (node (lf 105015911276715) (lf 117659824603188) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810637) (lf 123153356243040) (lf 1810637) (lf 1810637)) (node (lf 3260747) (lf 1103500669115629636) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335429) (lf 3473791) (lf 7305586270103599759372) (lf 1335429)) (node (lf 2885984291) (lf 8265060162915189489688) (lf 2885984291) (lf 2885984291)) (node (lf 14430101703) (lf 100063612059702) (lf 14430101703) (lf 14430101703)) (node (lf 16040706222) (lf 1103464382010146836) (lf 16040706222) (lf 16040706222))) (node (node (lf 253969) (lf 98962757812235) (lf 101165136855062) (lf 253969)) (node (lf 3288703019) (lf 8264961094718503436332) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 117661435297868) (lf 1695823) (lf 1695823)) (node (lf 1720444884563640414) (lf 1130496975696117792) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12147925139) (lf 1144026463994478599) (lf 101166479032362) (lf 12147925139)) (node (lf 1098979476296319124) (lf 1144008871808679980) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441748119) (lf 1144034166481862746) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178789) (lf 1130512369530224682) (lf 3178789) (lf 3178789))) (node (node (lf 10404368998033136959498) (lf 9060614244) (lf 972888576495386698) (lf 10404368998033136959498)) (node (lf 11732412989545260630046) (lf 1008905280631341108) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287299617) (lf 8053981286) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490133) (lf 1130534361910591562) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630618117) (lf 83571944243224) (lf 1071957875780075532) (lf 4630618117)) (node (lf 55528357404677) (lf 1008923974476496920) (lf 55528357404677) (lf 55528357404677)) (node (lf 14564237449) (lf 8043735281518988918842) (lf 14564237449) (lf 14564237449)) (node (lf 2023669) (lf 1130517865612050452) (lf 2023669) (lf 2023669))) (node (node (lf 1695879) (lf 837769595309211702) (lf 101165405290522) (lf 1695879)) (node (lf 3288719403) (lf 9371783753541599313964) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1144026463994675276) (lf 16040714439) (lf 16040714439)) (node (lf 3219847) (lf 1130494776941264932) (lf 3219847) (lf 3219847))) (node (node (lf 10256632915856673923078) (lf 116556286296075) (lf 130854232637488) (lf 10256632915856673923078)) (node (lf 101717107859607) (lf 7822257255745224917044) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549291054346960920) (lf 139652339056746) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3260721) (lf 134704133701680) (lf 3260721) (lf 3260721))) (node (node (lf 14832377997) (lf 139646433312779) (lf 14832377997) (lf 14832377997)) (node (lf 12819308705) (lf 1144013269855305780) (lf 12819308705) (lf 12819308705)) (node (lf 6778806307) (lf 1130491476527284232) (lf 6778806307) (lf 6778806307)) (node (lf 3440993) (lf 7674512142180183867400) (lf 3440993) (lf 3440993)))) (node (node (node (lf 319495) (lf 1008900883591462956) (lf 7969741118750436147220) (lf 319495)) (node (lf 12282290339) (lf 9371954879332323426328) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 981886980865081402) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007253) (lf 1130511268676403222) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 918836583665713159) (lf 909815091967901728) (lf 9731940489)) (node (lf 1071961176664260774) (lf 9371900847131911159852) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 981901273710936148) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 1103500666968145956) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233367) (lf 1008926172358901850) (lf 909835988728627270) (lf 48930482233367)) (node (lf 12416639157) (lf 918833287144243252) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 119854284488794) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 138003206307928) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 774702706307989528) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 918834387595395126) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219110) (lf 1130512367248523272) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457387) (lf 738665108900970504) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 155655) (lf 3424633) (lf 6272559594774731063308) (lf 155655)) (node (lf 10805829785) (lf 7822257240352062128152) (lf 10805829785) (lf 10805829785)) (node (lf 13758931077) (lf 9371927874227233570870) (lf 13758931077) (lf 13758931077)) (node (lf 69826572574767) (lf 1130496974353940492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9887652990688889487364) (lf 918833285130780683) (lf 720658410059857942) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 8264952087519248678956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 102262635364410) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105595) (lf 1130512368456482842) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 954875280248963148) (lf 101166210596902) (lf 12013756563)) (node (lf 12282388643) (lf 1008900882584829996) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 1144030862041202772) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293463) (lf 134701315244070) (lf 3293463) (lf 3293463))) (node (node (lf 119307280490633) (lf 123152416636939) (lf 1071964470836445252) (lf 119307280490633)) (node (lf 1126004372998078618) (lf 1144031965176905780) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 7517028452) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440973) (lf 1130514570432561222) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597575) (lf 810731499300257803) (lf 7969732107153134878732) (lf 1597575)) (node (lf 11476967587) (lf 918817894920978456) (lf 11476967587) (lf 11476967587)) (node (lf 1630405) (lf 1144014369366933558) (lf 1630405) (lf 1630405)) (node (lf 62129856716849) (lf 1103473178103300116) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647179) (lf 98963160465415) (lf 7674737329858134196246) (lf 647179)) (node (lf 3288703013) (lf 819749698234925100) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 981896876067078220) (lf 7449747535) (lf 7449747535)) (node (lf 140204310388927) (lf 1103489671583268896) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99516071190661) (lf 1008922871206674439) (lf 8781541985277836836906) (lf 99516071190661)) (node (lf 34638307680295) (lf 6863008549512073887796) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116066455) (lf 123159664525408) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227943) (lf 138000118562858) (lf 3227943) (lf 3227943))) (node (node (lf 14698143899) (lf 139646433263627) (lf 1071975465952723032) (lf 14698143899)) (node (lf 12819325103) (lf 98963563511860) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401054597152) (lf 139646433362026) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293529) (lf 134704670687320) (lf 3293529) (lf 3293529)))) (node (node (node (lf 9463472261) (lf 83570936971275) (lf 7969903243938975268876) (lf 9463472261)) (node (lf 11611185315) (lf 117657945702424) (lf 11611185315) (lf 11611185315)) (node (lf 1712265) (lf 954865383100809274) (lf 1712265) (lf 1712265)) (node (lf 2007219) (lf 1130488178931875862) (lf 2007219) (lf 2007219))) (node (node (lf 927837191354318982) (lf 954863185621057590) (lf 7969732118148251156512) (lf 927837191354318982)) (node (lf 3154468903) (lf 918828888695078956) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 112158239965260) (lf 62128917192721) (lf 62128917192721)) (node (lf 3293443) (lf 137999715532836) (lf 3293443) (lf 3293443))) (node (node (lf 118209782161559) (lf 119861129830490) (lf 1071965570347876400) (lf 118209782161559)) (node (lf 105015642841239) (lf 837768493448773684) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441764505) (lf 1008926170010091610) (lf 119311441764505) (lf 119311441764505)) (node (lf 3391797) (lf 16442441776) (lf 3391797) (lf 3391797))) (node (node (lf 120957017735308) (lf 139647037456504) (lf 120957017735308) (lf 120957017735308)) (node (lf 17181425848) (lf 8264979114614571089974) (lf 17181425848) (lf 17181425848)) (node (lf 15235301538) (lf 1130494775062216712) (lf 15235301538) (lf 15235301538)) (node (lf 3375461) (lf 5903633718300100444168) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1368199) (lf 94567060521004) (lf 909828289731313684) (lf 1368199)) (node (lf 11208532105) (lf 1143997876692353048) (lf 11208532105) (lf 11208532105)) (node (lf 119860593524939) (lf 1008908578226700346) (lf 119860593524939) (lf 119860593524939)) (node (lf 8121147495) (lf 1130517865746268182) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 117660227526714) (lf 972867685371478052) (lf 14026940553)) (node (lf 1369155862660497452) (lf 117659287732268) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6107586579) (lf 981901275053113428) (lf 6107586579) (lf 6107586579)) (node (lf 3244301) (lf 1103475378334548006) (lf 3244301) (lf 3244301))) (node (node (lf 48929945329673) (lf 119855827959898) (lf 936859785516154954) (lf 48929945329673)) (node (lf 12416639129) (lf 963886880570114100) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867820241050) (lf 1144034160576168026) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3227973) (lf 138004682702958) (lf 3227973) (lf 3227973))) (node (node (lf 12819112095) (lf 7527082313574408159256) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 954863183272247350) (lf 14161600707) (lf 14161600707)) (node (lf 58830516477995) (lf 1130517864806744072) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 828755799051681800) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3539321) (lf 7231790286609372577804) (lf 286731)) (node (lf 1319057) (lf 837753100285984792) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1008906379606097974) (lf 1630279) (lf 1630279)) (node (lf 69826438324303) (lf 138001058463756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11611021453) (lf 117659824873524) (lf 7305676347593705472022) (lf 11611021453)) (node (lf 102816082649251) (lf 810742498443296812) (lf 102816082649251) (lf 102816082649251)) (node (lf 130306155323533) (lf 954875277900152908) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105581) (lf 134700509937690) (lf 2105581) (lf 2105581))) (node (node (lf 46730922074131) (lf 112156897542155) (lf 7969930279830390702118) (lf 46730922074131)) (node (lf 1482805) (lf 94566053871660) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 116556286525524) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195163) (lf 134701583302698) (lf 3195163) (lf 3195163))) (node (node (lf 6789122479188201341064) (lf 123153356161035) (lf 8781560015069509140550) (lf 6789122479188201341064)) (node (lf 483373) (lf 981883681927544884) (lf 483373) (lf 483373)) (node (lf 12913153249393756454942) (lf 8053932132) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211601) (lf 134703462727750) (lf 3211601) (lf 3211601)))) (node (node (node (lf 873787397950718084) (lf 954846692946640920) (lf 101164465389580) (lf 873787397950718084)) (node (lf 15235080355) (lf 8265096191712208519192) (lf 15235080355) (lf 15235080355)) (node (lf 14027382921) (lf 8265060181606887161914) (lf 14027382921) (lf 14027382921)) (node (lf 202317723467824) (lf 137998641790996) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 647215) (lf 98965107114036) (lf 7969903249436533407766) (lf 647215)) (node (lf 130303739125925) (lf 963872586381869100) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 1008918473428697164) (lf 6375989319) (lf 6375989319)) (node (lf 1153061709118554302) (lf 1130514567882424352) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14295408773) (lf 116557293076564) (lf 972870984309342250) (lf 14295408773)) (node (lf 11437512784544503578662) (lf 8043600170231632674868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9076770979996205891734) (lf 14362214500) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3162411) (lf 134702925594672) (lf 3162411) (lf 3162411))) (node (node (lf 120409073868947) (lf 9060679782) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819292319) (lf 98963563528244) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214430691488) (lf 1130480481410842632) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3473755) (lf 138004682096734) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 837764092583575559) (lf 8781623033578455236620) (lf 13221601413)) (node (lf 12148056197) (lf 981868288764755992) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 1008923976758198330) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023603) (lf 1130493676490096662) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 100064618643510) (lf 972865486348222496) (lf 3288473613)) (node (lf 7449468967) (lf 963886880033243180) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 981902380738756692) (lf 14027448525) (lf 14027448525)) (node (lf 3482023) (lf 1130507971080994852) (lf 3482023) (lf 3482023))) (node (node (lf 7896026202252887867526) (lf 14362132491) (lf 936853188446388286) (lf 7896026202252887867526)) (node (lf 135801968320663) (lf 837768494790950964) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 119853881786458) (lf 14564368537) (lf 14564368537)) (node (lf 3424567) (lf 138001461477438) (lf 3424567) (lf 3424567))) (node (node (lf 2214846491) (lf 6862963498122637312024) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 9371783759039157452854) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 137997836484616) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506533) (lf 7969669054559328321544) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9739988966106397196292) (lf 94565113888779) (lf 7674737328758622568468) (lf 9739988966106397196292)) (node (lf 1368201) (lf 1143997876692369432) (lf 1368201) (lf 1368201)) (node (lf 44535388921925) (lf 102261427306554) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798647) (lf 1130491477735243802) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 102261292744711) (lf 7969903257133114802212) (lf 1543675923)) (node (lf 1369155862660481040) (lf 1144031964640034860) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14295916691) (lf 1008922871877861460) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 134702523793446) (lf 3162383) (lf 3162383))) (node (node (lf 88520954929301) (lf 119853881704459) (lf 1071971072872398928) (lf 88520954929301)) (node (lf 1515673) (lf 954862083894837300) (lf 1515673) (lf 1515673)) (node (lf 14832853205) (lf 123152819322976) (lf 14832853205) (lf 14832853205)) (node (lf 3211591) (lf 1130514569895690302) (lf 3211591) (lf 3211591))) (node (node (lf 855771900802187414) (lf 8264952076524132401176) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8338874188302428700867) (lf 954863184614424630) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630361895557480490) (lf 1103512759717183496) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408241) (lf 972852292208689160) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 548899) (lf 3359103) (lf 7969660049559096819724) (lf 548899)) (node (lf 15100813465) (lf 837753101628162072) (lf 15100813465) (lf 15100813465)) (node (lf 1468229558850871302) (lf 100063612010550) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 110621361578709332299202606) (lf 1130514566540247052) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 13758734477) (lf 1008905281637974068) (lf 972859988790083606) (lf 13758734477)) (node (lf 102266125508770) (lf 7527091331768779194412) (lf 102266125508770) (lf 102266125508770)) (node (lf 8707800064226900869260) (lf 9371900864724097204300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941725) (lf 1130493677161185312) (lf 1941725) (lf 1941725))) (node (node (lf 10182981044251920580612) (lf 112157300195339) (lf 882806693443436586) (lf 10182981044251920580612)) (node (lf 1387137825643986964) (lf 94566053888044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002018649834406036) (lf 119861129560154) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178785) (lf 1130507971483648042) (lf 3178785) (lf 3178785))) (node (node (lf 7969822190145161560200) (lf 6845923339) (lf 8781623065464292442182) (lf 7969822190145161560200)) (node (lf 69823216705583) (lf 1008905279289163828) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 139646433427556) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 1103496271471706186) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483101701) (lf 117657944915979) (lf 909828289194442764) (lf 2483101701)) (node (lf 1351717) (lf 954846691403137048) (lf 1351717) (lf 1351717)) (node (lf 14564335813) (lf 918836586081779770) (lf 14564335813) (lf 14564335813)) (node (lf 811091) (lf 1130507970007253012) (lf 811091) (lf 811091))) (node (node (lf 1433745) (lf 1144013269854748679) (lf 8781623039076013375510) (lf 1433745)) (node (lf 129753983303844) (lf 837764095536480300) (lf 129753983303844) (lf 129753983303844)) (node (lf 14027448519) (lf 1008918474770874444) (lf 14027448519) (lf 14027448519)) (node (lf 2105569) (lf 137999447474208) (lf 2105569) (lf 2105569))) (node (node (lf 30238247673875) (lf 116555346771979) (lf 111063023042608) (lf 30238247673875)) (node (lf 101717107957927) (lf 819754095744565300) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 14362280038) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309867) (lf 134703462531120) (lf 3309867) (lf 3309867))) (node (node (lf 14832378011) (lf 7517061131) (lf 14832378011) (lf 14832378011)) (node (lf 105015911309471) (lf 98964100431924) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 1130485978969063432) (lf 1859683) (lf 1859683)) (node (lf 3277151) (lf 630578717843881992) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7231862348606289805445) (lf 981879282806915079) (lf 828747003763834900) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 1008889886260592664) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 1144031965579558970) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 134700241125398) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 100064618741814) (lf 1071957877122252832) (lf 5435957257)) (node (lf 16040452267) (lf 954857685848326188) (lf 16040452267) (lf 16040452267)) (node (lf 14027432081) (lf 117661972168788) (lf 14027432081) (lf 14027432081)) (node (lf 3178761) (lf 1103492970386636836) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768341) (lf 14362214411) (lf 909834889216999492) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 8043699249423435006004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905995) (lf 119853881802842) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211583) (lf 138002266783818) (lf 3211583) (lf 3211583))) (node (node (lf 2080595991) (lf 8264916047727113371672) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 918834386253217846) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780423) (lf 1130507969201946632) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457383) (lf 7674566185375712411656) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122437) (lf 94567060668460) (lf 909808494898135060) (lf 1122437)) (node (lf 1515657) (lf 1143997876692451352) (lf 1515657) (lf 1515657)) (node (lf 1495239061920104516) (lf 1144016568390025274) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 139654554370230) (lf 1130494776270176282) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 5570224147) (lf 102263641948218) (lf 101166210220070) (lf 5570224147)) (node (lf 3959873587) (lf 981879283881033772) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 116555078467668) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 1103489671985922086) (lf 3293455) (lf 3293455))) (node (node (lf 88520954929289) (lf 119854821228555) (lf 7674737351848366751806) (lf 88520954929289)) (node (lf 3959775259) (lf 9371900851529957670964) (lf 3959775259) (lf 3959775259)) (node (lf 15101305037) (lf 123152819339360) (lf 15101305037) (lf 15101305037)) (node (lf 3342663) (lf 138001460740158) (lf 3342663) (lf 3342663))) (node (node (lf 1297054836638023696) (lf 810731503327019032) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55531042086981) (lf 117659958902838) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929895) (lf 1103464381473275916) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506545) (lf 1071957875511640072) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 5903624713299868942348) (lf 155653)) (node (lf 1297089471455625232) (lf 819738701910687768) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14295802051) (lf 981884781439172662) (lf 14295802051) (lf 14295802051)) (node (lf 62129856897103) (lf 1130493675819008012) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 352267) (lf 819754097288069172) (lf 693636812295585814) (lf 352267)) (node (lf 90067113590792198824411146) (lf 7822230229749414133804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 102262098444346) (lf 130306155323595) (lf 130306155323595)) (node (lf 2089211) (lf 138001058578458) (lf 2089211) (lf 2089211))) (node (node (lf 10403111059) (lf 102262634921995) (lf 909828290939273254) (lf 10403111059)) (node (lf 12148170915) (lf 1008900881376870444) (lf 12148170915) (lf 12148170915)) (node (lf 48933972254741) (lf 116555346919508) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162391) (lf 1103496269055787046) (lf 3162391) (lf 3162391))) (node (node (lf 88520954912905) (lf 123154362843232) (lf 7969930296323065118788) (lf 88520954912905)) (node (lf 105015911211163) (lf 117659824635956) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 1144037459111002208) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342667) (lf 138001863393348) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597573) (lf 3506559) (lf 6272586616372495335436) (lf 1597573)) (node (lf 2886000675) (lf 918817893578801176) (lf 2886000675) (lf 2886000675)) (node (lf 963883583311200390) (lf 1144014369366818870) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139654017433774) (lf 1130485979774369812) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 385041) (lf 98962892029959) (lf 1071957876451164182) (lf 385041)) (node (lf 26941055131661) (lf 819749696892747820) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 117661435363404) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640382) (lf 134700912214048) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14295408787) (lf 1144026463994478603) (lf 7969849217236121141290) (lf 14295408787)) (node (lf 1098977826827436180) (lf 94566053969964) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441649815) (lf 123159664427104) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195173) (lf 1130514568553513002) (lf 3195173) (lf 3195173))) (node (node (lf 10404369013426501148682) (lf 7517011979) (lf 8781623067663315697738) (lf 10404369013426501148682)) (node (lf 11732696719070832476190) (lf 9371954894725486215220) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1585320401457315920) (lf 139646433362022) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178841) (lf 1103500669920936016) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483200005) (lf 83571944275992) (lf 7969849200743446724620) (lf 2483200005)) (node (lf 55528894275589) (lf 117657945538584) (lf 55528894275589) (lf 55528894275589)) (node (lf 1613961) (lf 8265096210403906191418) (lf 1613961) (lf 1613961)) (node (lf 2056437) (lf 134700107284500) (lf 2056437) (lf 2056437))) (node (node (lf 1433759) (lf 837769590141796363) (lf 855768597904474138) (lf 1433759)) (node (lf 3288719399) (lf 963882481986666540) (lf 3288719399) (lf 3288719399)) (node (lf 1071971074416656582) (lf 112157300408396) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3227907) (lf 1103475378200330276) (lf 3227907) (lf 3227907))) (node (node (lf 10256632915856606773254) (lf 1144030862041055239) (lf 972881979022753840) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 963872586918740020) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956297240) (lf 14362280048) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3309873) (lf 138002668585008) (lf 3309873) (lf 3309873))) (node (node (lf 14832279693) (lf 9060679792) (lf 14832279693) (lf 14832279693)) (node (lf 17248542881) (lf 7527109351664846848054) (lf 17248542881) (lf 17248542881)) (node (lf 7181492323) (lf 1103472077786349576) (lf 7181492323) (lf 7181492323)) (node (lf 3473761) (lf 7969660047360073564168) (lf 3473761) (lf 3473761)))) (node (node (node (lf 581639) (lf 1008900880973791243) (lf 747678908312502292) (lf 581639)) (node (lf 12282355879) (lf 83569998069784) (lf 12282355879) (lf 12282355879)) (node (lf 120410416439491) (lf 981886981401952314) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007221) (lf 1130512368188047382) (lf 2007221) (lf 2007221))) (node (node (lf 10805715085) (lf 918836583665713163) (lf 7969930276531855818784) (lf 10805715085)) (node (lf 62125695688749) (lf 981902378054402092) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107603027) (lf 981901273845153876) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 134701181026340) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 1008926169741606923) (lf 936857586492899398) (lf 48929945346057)) (node (lf 101717107974297) (lf 918833287546896436) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224209946) (lf 119854821359706) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 16443179102) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 774702706844860440) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 9371864823832450269238) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 1103492968507588616) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506539) (lf 7969732104954111623176) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 286727) (lf 3449251) (lf 666609713886167052) (lf 286727)) (node (lf 15100813471) (lf 963872585039691800) (lf 15100813471) (lf 15100813471)) (node (lf 14295801989) (lf 1008906378800791606) (lf 14295801989) (lf 14295801989)) (node (lf 69826438324327) (lf 134699570036748) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887797105876965343236) (lf 954862082686615559) (lf 7305649325995941199894) (lf 9887797105876965343236)) (node (lf 96218878664867) (lf 810742497637990444) (lf 96218878664867) (lf 96218878664867)) (node (lf 130305886871693) (lf 1144016568390123578) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056429) (lf 1130514567479771162) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 1008918473160097799) (lf 1071957877524906022) (lf 14161240211)) (node (lf 12282388627) (lf 9371954890327439704108) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522401300) (lf 116555749605460) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326231) (lf 137999850127398) (lf 3326231) (lf 3326231))) (node (node (lf 119309428007061) (lf 123154362925152) (lf 7674755370644922777670) (lf 119309428007061)) (node (lf 1126004372998013082) (lf 8265123228703135580212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825364451407) (lf 8053899364) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457357) (lf 1103496271203270726) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 819738704125280280) (lf 828753600296828940) (lf 1335443)) (node (lf 12013838499) (lf 9371864807339775852568) (lf 12013838499) (lf 12013838499)) (node (lf 13356277897) (lf 7822338323837052616762) (lf 13356277897) (lf 13356277897)) (node (lf 202317723713616) (lf 1130494775867523092) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 647175) (lf 98965107064884) (lf 891795195900248086) (lf 647175)) (node (lf 26941055082509) (lf 9371765739143089799212) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 981896876469731404) (lf 5302214727) (lf 5302214727)) (node (lf 1153061709118619886) (lf 1103490771094913056) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 117108257235077) (lf 1008922873824018516) (lf 7969903260431649685546) (lf 117108257235077)) (node (lf 34638307581975) (lf 7527091336166825705524) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068102) (lf 123159664590944) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260711) (lf 1130534359763107882) (lf 3260711) (lf 3260711))) (node (node (lf 12550627475) (lf 9060565094) (lf 12550627475) (lf 12550627475)) (node (lf 12819325087) (lf 98964100382772) (lf 12819325087) (lf 12819325087)) (node (lf 123709622460577) (lf 139646433427562) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359067) (lf 138003205570648) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 1143997876691730439) (lf 909804096851623948) (lf 10000343173)) (node (lf 12148056227) (lf 1144031963297857560) (lf 12148056227) (lf 12148056227)) (node (lf 1777801) (lf 954865383637680186) (lf 1777801) (lf 1777801)) (node (lf 2056439) (lf 1103469879702585366) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 117659959091254) (lf 828753601639006240) (lf 1187857)) (node (lf 4228243499) (lf 918828889097732140) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 1144026463994724428) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3318163) (lf 134702523777060) (lf 3318163) (lf 3318163))) (node (node (lf 118209782145171) (lf 123159664713824) (lf 972888576092618800) (lf 118209782145171)) (node (lf 105015642742935) (lf 837768493582991412) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101272279) (lf 1008926170412744794) (lf 15101272279) (lf 15101272279)) (node (lf 3473717) (lf 16845094960) (lf 3473717) (lf 3473717))) (node (node (lf 120956615032972) (lf 139646433427467) (lf 120956615032972) (lf 120956615032972)) (node (lf 140750240546976) (lf 837769592960401462) (lf 140750240546976) (lf 140750240546976)) (node (lf 195719848542276) (lf 1103475376321282056) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391845) (lf 675614714117668872) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 94564845453323) (lf 972878684514615316) (lf 1630343)) (node (lf 1368229) (lf 83569998086168) (lf 1368229) (lf 1368229)) (node (lf 119860459299010) (lf 1008908578629353530) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147447) (lf 134700241502230) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 981886982408585274) (lf 972878685588357156) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 117659287765036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430150867) (lf 9371927890719907987540) (lf 14430150867) (lf 14430150867)) (node (lf 3260685) (lf 1130496976098770982) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233353) (lf 119853613269003) (lf 972888582535184458) (lf 48930482233353)) (node (lf 1515701) (lf 8043735278220454035508) (lf 1515701) (lf 1515701)) (node (lf 1126020867820175514) (lf 1144034160576233562) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3293509) (lf 1103489673596534846) (lf 3293509) (lf 3293509))) (node (node (lf 10671579287) (lf 7822230218754297856024) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 954863183406465078) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 1103500665089097736) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3309935) (lf 7453250292487068925960) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548875) (lf 3187075) (lf 7305577262904345001996) (lf 548875)) (node (lf 15100813457) (lf 837753100420202520) (lf 15100813457) (lf 15100813457)) (node (lf 1468216364241534982) (lf 9371954895824997842998) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 69826438291535) (lf 1103486371706159116) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13758505101) (lf 117659824193547) (lf 7969759134248457289750) (lf 13758505101)) (node (lf 837765199746654370) (lf 810742498980167724) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 130305886822541) (lf 954875278302806092) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105565) (lf 137999044821018) (lf 2105565) (lf 2105565))) (node (node (lf 46732801122323) (lf 112159246565452) (lf 972868785286086694) (lf 46732801122323)) (node (lf 3557187621) (lf 1144008871808630828) (lf 3557187621) (lf 3557187621)) (node (lf 119311307415701) (lf 1144030862041284692) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244315) (lf 138000118186026) (lf 3244315) (lf 3244315))) (node (node (lf 7969714099905612644488) (lf 1144037459715145824) (lf 7969930297422576746566) (lf 7969714099905612644488)) (node (lf 434221) (lf 981883682330198068) (lf 434221) (lf 434221)) (node (lf 105785658228184424664121374) (lf 139646433312868) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244369) (lf 138001997611078) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 954846689523597323) (lf 909804095509233676) (lf 1089541)) (node (lf 12013887651) (lf 954846690597830680) (lf 12013887651) (lf 12013887651)) (node (lf 1777863) (lf 918836585276473402) (lf 1777863) (lf 1777863)) (node (lf 974947) (lf 134702523645972) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 98963563118603) (lf 909809594409762838) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 8043618180232095678508) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 1008918473562914892) (lf 7449731143) (lf 7449731143)) (node (lf 1148555360443678910) (lf 1103496268653133856) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14295670933) (lf 116555078336523) (lf 8781623050071129653290) (lf 14295670933)) (node (lf 11437512784544503578646) (lf 8264961099116549947444) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108004270018969750) (lf 14362280036) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3195179) (lf 138001460478000) (lf 3195179) (lf 3195179))) (node (node (lf 981886983952621714) (lf 8053899275) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325175) (lf 98964100399156) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214430625952) (lf 1103463281693196296) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3490139) (lf 5460866824533992112136) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074183301) (lf 837764092583575563) (lf 828744804740546580) (lf 11074183301)) (node (lf 810742502000967812) (lf 981868289704280088) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 50033081278531) (lf 117660227239994) (lf 50033081278531) (lf 50033081278531)) (node (lf 2056419) (lf 1103473178237517846) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 100064618659894) (lf 936849888300892192) (lf 5435957261)) (node (lf 7449600047) (lf 8043735273822407524396) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1008923978503028820) (lf 123709085573325) (lf 123709085573325)) (node (lf 3514795) (lf 1103489671851704356) (lf 3514795) (lf 3514795))) (node (node (lf 7896026205551489900678) (lf 14362402922) (lf 972881985465417790) (lf 7896026205551489900678)) (node (lf 7010591510958326464662) (lf 9371783757939645825076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 119854284439642) (lf 15101272217) (lf 15101272217)) (node (lf 3522871) (lf 134703329247300) (lf 3522871) (lf 3522871))) (node (node (lf 2214846487) (lf 7822194189957278826520) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 7822338321638029361206) (lf 4765294659) (lf 4765294659)) (node (lf 195719848296484) (lf 134702523547656) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539301) (lf 675614717204676616) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1188959098322862084) (lf 94567060602924) (lf 891794096388620308) (lf 1188959098322862084)) (node (lf 12416491657) (lf 83570937643032) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921869) (lf 102261695742010) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114783959) (lf 1103472078994309146) (lf 17114783959) (lf 17114783959))) (node (node (lf 1812111379) (lf 102263641899066) (lf 7969930278730879074340) (lf 1812111379)) (node (lf 1466419) (lf 8265123224305089069100) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 1008922872280514644) (lf 14698602707) (lf 14698602707)) (node (lf 3211535) (lf 138001058676774) (lf 3211535) (lf 3211535))) (node (node (lf 84122774184073) (lf 119855828041818) (lf 118759604600920) (lf 84122774184073)) (node (lf 1531963) (lf 954862084163272756) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 123153356193888) (lf 14832853197) (lf 14832853197)) (node (lf 3227975) (lf 1103496270666399806) (lf 3227975) (lf 3227975))) (node (node (lf 1318945) (lf 810731502521712664) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9371900852629469298742) (lf 1613893) (lf 1613893)) (node (lf 15906480301) (lf 1130534357481406472) (lf 15906480301) (lf 15906480301)) (node (lf 3441009) (lf 936849886690279432) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 666609716973174796) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 9371783742546483036184) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 1144014369366769718) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361574202983892762670) (lf 1103496267310956556) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 918828891648401540) (lf 1008905279020367883) (lf 891813891356016662) (lf 918828891648401540)) (node (lf 102266259726498) (lf 7822239236948668891180) (lf 102266259726498) (lf 102266259726498)) (node (lf 8707854109071898132620) (lf 1008923977966157900) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1153058959936815324) (lf 1103473178908606496) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 10182981059645083369476) (lf 112159246647372) (lf 891813892698193962) (lf 10182981059645083369476)) (node (lf 99517816152213) (lf 1144008871808647212) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 119861129592922) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244321) (lf 1103489672254357546) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 7114358791) (lf 1071965570348073030) (lf 1269787)) (node (lf 69823216705567) (lf 1008905279423381556) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 7517061222) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 1130517869235929162) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 1008889888475185176) (lf 936849886958714892) (lf 4630585349)) (node (lf 55528357404707) (lf 954846691940007960) (lf 55528357404707) (lf 55528357404707)) (node (lf 1712325) (lf 918836586618650682) (lf 1712325) (lf 1712325)) (node (lf 811059) (lf 1130512368053829652) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 1144013270459334708) (lf 720660609083113498) (lf 1695889)) (node (lf 129753983303820) (lf 837764095804915756) (lf 129753983303820) (lf 129753983303820)) (node (lf 16040730831) (lf 9371954907919625748556) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 1103512761327796256) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 116557293158484) (lf 114361557975088) (lf 30238650343447)) (node (lf 101717107957911) (lf 819754096281436212) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 139652339056742) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178801) (lf 138001997414448) (lf 3178801) (lf 3178801))) (node (node (lf 10403094669) (lf 9060679786) (lf 10403094669) (lf 10403094669)) (node (lf 140200551866551) (lf 1144013269855191092) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913040483) (lf 1103466580228128776) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 7231754255613330292744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 981879285827190828) (lf 7969714097152671875092) (lf 1105927)) (node (lf 10847144907794593103878) (lf 1008889886529028120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 8265123232001670463546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 137998776008726) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 100064618807350) (lf 8781532972581023940640) (lf 3288604689)) (node (lf 12819226791) (lf 954857686116761644) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 117661972234324) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 1130514568150859812) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 14362402936) (lf 936856486981271620) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 8265060178308352278580) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 119854284456026) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 134704134553680) (lf 3244351) (lf 3244351))) (node (node (lf 4228112411) (lf 774702705502683160) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 918834386387435574) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780391) (lf 1103489669972656136) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359083) (lf 7969714090555602108424) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1187977) (lf 94566053412875) (lf 7969930269934786052116) (lf 1187977)) (node (lf 101166211170440) (lf 1143997876692516888) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104460) (lf 102261695758394) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 206716307161176) (lf 1130496975293464602) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 102261695397899) (lf 972868784883105830) (lf 10134659219)) (node (lf 3691405347) (lf 981879284283686956) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 116555346903124) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 1103490771497566246) (lf 3326223) (lf 3326223))) (node (node (lf 101715631349911) (lf 1144034161180262490) (lf 7969903271426765963326) (lf 101715631349911)) (node (lf 34638576050203) (lf 981902378591273012) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843421) (lf 123153356210272) (lf 1843421) (lf 1843421)) (node (lf 3162443) (lf 1103512763341062206) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164884619280) (lf 810731503863889944) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042021381) (lf 117659958968374) (lf 55531042021381) (lf 55531042021381)) (node (lf 69826572574827) (lf 1130485979237498892) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359091) (lf 7674755336560062316552) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 6051198665889813790732) (lf 286725)) (node (lf 1319071) (lf 819738703118647320) (lf 1319071) (lf 1319071)) (node (lf 117111747289283) (lf 981884781841825846) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856897071) (lf 1103473177566429196) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 614411) (lf 837768495797583924) (lf 828750302432985110) (lf 614411)) (node (lf 90068884478223274941366282) (lf 963869287846936620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 102262635315258) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056411) (lf 1130507970409906202) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 1144016568389681159) (lf 936849888703545382) (lf 12013723795)) (node (lf 12148170899) (lf 1008900881645305900) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522516036) (lf 116555749572692) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 1130517866820010022) (lf 3227927) (lf 3227927))) (node (node (lf 101715631349909) (lf 123152148201483) (lf 8781587035567761784900) (lf 101715631349909)) (node (lf 102816351084699) (lf 117659824685108) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034719) (lf 123153356292192) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375437) (lf 1103512763743715396) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1204359) (lf 14362402827) (lf 8781343810401557757964) (lf 1204359)) (node (lf 6644097059) (lf 918817893981454360) (lf 6644097059) (lf 6644097059)) (node (lf 14027382981) (lf 100063612108854) (lf 14027382981) (lf 14027382981)) (node (lf 139654017433774) (lf 1103469879568367636) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 647185) (lf 98965107032116) (lf 855766398881218582) (lf 647185)) (node (lf 3020251173) (lf 819749697295401004) (lf 3020251173) (lf 3020251173)) (node (lf 5436465223) (lf 1144031966787518540) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563509310) (lf 137999447097376) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12147957909) (lf 117661972357204) (lf 7674737340853250474026) (lf 12147957909)) (node (lf 1098979476296204436) (lf 1144008871808729132) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804250415255) (lf 123159664443488) (lf 135804250415255) (lf 135804250415255)) (node (lf 3162407) (lf 1130517867088445482) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 9060679780) (lf 8781623070961850581072) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 98962892423220) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1585320401457315872) (lf 139646433427558) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227993) (lf 138002668699728) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630683653) (lf 83571944325144) (lf 7969885229540465754124) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 117657945587736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1777873) (lf 954865382295502906) (lf 1777873) (lf 1777873)) (node (lf 2007267) (lf 137998642167828) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 918834384642424843) (lf 7674737332057157451802) (lf 1695903)) (node (lf 4228259887) (lf 8043699245025388494892) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 112158239932492) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 1130496975964553252) (lf 3252619) (lf 3252619))) (node (node (lf 100615582834835) (lf 1144030862645379156) (lf 972885277557686320) (lf 100615582834835)) (node (lf 135802102669463) (lf 8043618184630142189620) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509781) (lf 139652339056752) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326257) (lf 134704670638128) (lf 3326257) (lf 3326257))) (node (node (lf 87971266199692) (lf 8053981195) (lf 87971266199692) (lf 87971266199692)) (node (lf 17248493729) (lf 7822257256844736544822) (lf 17248493729) (lf 17248493729)) (node (lf 6913024067) (lf 1130493675550572552) (lf 6913024067) (lf 6913024067)) (node (lf 3490145) (lf 666607517949919240) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1122439) (lf 94567060504620) (lf 972858889278455828) (lf 1122439)) (node (lf 819750800901554310) (lf 83570400722968) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982156300482) (lf 9371927876426256826426) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023543) (lf 1130514567211335702) (lf 2023543) (lf 2023543))) (node (node (lf 14026940557) (lf 954865384644313146) (lf 828753601907441700) (lf 14026940557)) (node (lf 62125695672337) (lf 1008923975818674220) (lf 62125695672337) (lf 62125695672337)) (node (lf 5704933395) (lf 981901274113589332) (lf 5704933395) (lf 5704933395)) (node (lf 3178765) (lf 137999715909668) (lf 3178765) (lf 3178765))) (node (node (lf 18143619751945) (lf 119853479051271) (lf 972886383511928902) (lf 18143619751945)) (node (lf 1515703) (lf 918833288083767348) (lf 1515703) (lf 1515703)) (node (lf 1558295504352788506) (lf 1144034160576118874) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178821) (lf 16845832286) (lf 3178821) (lf 3178821))) (node (node (lf 10805829787) (lf 9371720692151699734552) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 8043735279319965663286) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801099) (lf 1130514566271811592) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539307) (lf 828753600028393480) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548871) (lf 3473785) (lf 828743704692031500) (lf 548871)) (node (lf 10805780625) (lf 8043618169236979400728) (lf 10805780625) (lf 10805780625)) (node (lf 117111747289221) (lf 1008906378935009334) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076833871) (lf 137998104920076) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81000834017446539126980612) (lf 954862086109429812) (lf 7969732112650693017622) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 810742497772208172) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 1144016568390189114) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056413) (lf 1103496268250480666) (lf 2056413) (lf 2056413))) (node (node (lf 7748434236364146507923) (lf 1008918473160097803) (lf 7674737338654227218470) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 94565114347564) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530389) (lf 116556286476372) (lf 119311307530389) (lf 119311307530389)) (node (lf 3490073) (lf 1103512761730449446) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349897) (lf 123152819290123) (lf 7969903275824812474438) (lf 101715631349897)) (node (lf 1126002723126591642) (lf 981883681524891700) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451359) (lf 139646433280100) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490125) (lf 1130517868967493702) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 918817891967762439) (lf 7305676342096147333132) (lf 1597587)) (node (lf 15235063971) (lf 963886878691065880) (lf 15235063971) (lf 15235063971)) (node (lf 14564335815) (lf 963882482926190650) (lf 14564335815) (lf 14564335815)) (node (lf 202317723713584) (lf 1130496974890811412) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 385055) (lf 98963160465419) (lf 8781541974282720559126) (lf 385055)) (node (lf 3288702989) (lf 7527109346167288709164) (lf 3288702989) (lf 3288702989)) (node (lf 6375989323) (lf 981896877006602316) (lf 6375989323) (lf 6375989323)) (node (lf 9445881521099734106302) (lf 1130512368859136032) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117110136316053) (lf 1008922871206674443) (lf 909820589526040618) (lf 117110136316053)) (node (lf 65424633159703) (lf 7822239241346715402292) (lf 65424633159703) (lf 65424633159703)) (node (lf 972895731106496662) (lf 1144037465016746080) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3309863) (lf 16443179056) (lf 3309863) (lf 3309863))) (node (node (lf 14698111123) (lf 7114375179) (lf 14698111123) (lf 14698111123)) (node (lf 17114325179) (lf 1144013269855141940) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214430691536) (lf 139646433427568) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3391835) (lf 1103512765085892696) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 1143997877296545816) (lf 7969930265536739541004) (lf 10000375941)) (node (lf 12148121765) (lf 8265123213309972791320) (lf 12148121765) (lf 12148121765)) (node (lf 972891882010476680) (lf 9371900854828492554298) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2023651) (lf 1130491477466808342) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 981884783385329718) (lf 7969759139746015428640) (lf 1140957193)) (node (lf 7449468971) (lf 918828890037256236) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540220432) (lf 112158240014412) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3350935) (lf 138001058660388) (lf 3350935) (lf 3350935))) (node (node (lf 6715326495144419672198) (lf 123159664394251) (lf 118753564753968) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 837768493851426868) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384921) (lf 1008926171352268890) (lf 14564384921) (lf 14564384921)) (node (lf 3522869) (lf 134706147213360) (lf 3522869) (lf 3522869))) (node (node (lf 120957017686156) (lf 6641602569237720039448) (lf 120957017686156) (lf 120957017686156)) (node (lf 17181425824) (lf 837769593363054646) (lf 17181425824) (lf 17181425824)) (node (lf 195719848542244) (lf 1130496974085505032) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424613) (lf 828744803935240200) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122313) (lf 94565113888775) (lf 101165002637332) (lf 1122313)) (node (lf 12416508041) (lf 83570400739352) (lf 12416508041) (lf 12416508041)) (node (lf 119860593516738) (lf 1008908579166224442) (lf 119860593516738) (lf 119860593516738)) (node (lf 8523800679) (lf 137998776385558) (lf 8523800679) (lf 8523800679))) (node (node (lf 936836693155217544) (lf 1008908577555300359) (lf 101166076379172) (lf 936836693155217544)) (node (lf 11216124826914795126800) (lf 117659287814188) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698586323) (lf 1008922871475208276) (lf 14698586323) (lf 14698586323)) (node (lf 3293453) (lf 134701314867238) (lf 3293453) (lf 3293453))) (node (node (lf 10330573015638421454856) (lf 119853881704455) (lf 111063023206474) (lf 10330573015638421454856)) (node (lf 12416622745) (lf 8265096207105371308084) (lf 12416622745) (lf 12416622745)) (node (lf 9224362949183415074970) (lf 123152148234336) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3342661) (lf 1103490773108179006) (lf 3342661) (lf 3342661))) (node (node (lf 12819095707) (lf 963869286504759320) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 954863183674900534) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 134699301978120) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342703) (lf 7969759126551875895304) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286739) (lf 3219847) (lf 7453151215494289850380) (lf 286739)) (node (lf 1843361) (lf 837753100688637976) (lf 1843361) (lf 1843361)) (node (lf 12027736546106338197510) (lf 100062404050998) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 1130507969470382092) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11610988677) (lf 981883683873701940) (lf 101165136478230) (lf 11610988677)) (node (lf 95669055742114) (lf 9371756731943835041836) (lf 95669055742114) (lf 95669055742114)) (node (lf 8707854109071898132676) (lf 954875278705459276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007277) (lf 1130534358689366042) (lf 2007277) (lf 2007277))) (node (node (lf 46732801155093) (lf 112157031759883) (lf 909820588183650346) (lf 46732801155093)) (node (lf 29140480991253) (lf 94565114363948) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510330671253) (lf 1144030862041350228) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277083) (lf 134702523826218) (lf 3277083) (lf 3277083))) (node (node (lf 7969822186296669536392) (lf 1144037459110920203) (lf 8781587036667273412678) (lf 7969822186296669536392)) (node (lf 1564735) (lf 981883682867068980) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 8053981284) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3260753) (lf 1103512763877933126) (lf 3260753) (lf 3260753)))) (node (node (node (lf 872488965) (lf 117657944915975) (lf 972854491231944716) (lf 872488965)) (node (lf 15235113123) (lf 954846690732048408) (lf 15235113123) (lf 15235113123)) (node (lf 14564253833) (lf 918836585410691130) (lf 14564253833) (lf 14564253833)) (node (lf 974931) (lf 138001058529300) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 98965107179572) (lf 7969930271034297679894) (lf 1187975)) (node (lf 130303739076749) (lf 8264979109117012951084) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1008918473831350348) (lf 7449862223) (lf 7449862223)) (node (lf 17249067233) (lf 1130517866417356832) (lf 17249067233) (lf 17249067233))) (node (node (lf 7822230218758660702340) (lf 116555346771975) (lf 104465953177648) (lf 7822230218758660702340)) (node (lf 11437512780695877238806) (lf 819754094939258932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108003719927611542) (lf 139652339056740) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244331) (lf 134703328297008) (lf 3244331) (lf 3244331))) (node (node (lf 10805797013) (lf 139646433280011) (lf 10805797013) (lf 10805797013)) (node (lf 17114325167) (lf 1144013269855158324) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214162190496) (lf 1130484879457419272) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3162463) (lf 6051162634893771505672) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221666949) (lf 954857684640038919) (lf 7969669061156398088212) (lf 13221666949)) (node (lf 1368103) (lf 9371927857734559154200) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 117660227338298) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 1130494776001740822) (lf 2056403) (lf 2056403))) (node (node (lf 2214731785) (lf 100064618692662) (lf 972878685319921696) (lf 2214731785)) (node (lf 11745452199) (lf 8265096202707324796972) (lf 11745452199) (lf 11745452199)) (node (lf 15101206735) (lf 117661972070484) (lf 15101206735) (lf 15101206735)) (node (lf 3547567) (lf 1103490771363348516) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 14362165259) (lf 104465953439806) (lf 7896026205551422750854)) (node (lf 9076653869361651925158) (lf 7822338320538517733428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638552) (lf 119854821310554) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3522875) (lf 134703463465030) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 963864888458182680) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 8043699250522946633782) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365607) (lf 138001058430984) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359079) (lf 5903651732698609958920) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1188963496369373188) (lf 94565516541963) (lf 7674755343157132083220) (lf 1188963496369373188)) (node (lf 1515685) (lf 1143997876692402200) (lf 1515685) (lf 1515685)) (node (lf 42336231399437) (lf 102262098395194) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783927) (lf 1130493676758532122) (lf 17114783927) (lf 17114783927))) (node (node (lf 3422724115) (lf 102263641915450) (lf 828755801064947750) (lf 3422724115)) (node (lf 3691421747) (lf 981879283478380588) (lf 3691421747) (lf 3691421747)) (node (lf 14430134467) (lf 1008922872817385556) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 1103486373450989606) (lf 3244303) (lf 3244303))) (node (node (lf 101715094462613) (lf 119854284357643) (lf 1071975470918910040) (lf 101715094462613)) (node (lf 4228341803) (lf 954862084565925940) (lf 4228341803) (lf 4228341803)) (node (lf 1810651) (lf 1144037459110953056) (lf 1810651) (lf 1810651)) (node (lf 3260743) (lf 1130517868430622782) (lf 3260743) (lf 3260743))) (node (node (lf 53328528793625) (lf 810731502655930392) (lf 53328528793625) (lf 53328528793625)) (node (lf 55530505150531) (lf 117659958804534) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906472108) (lf 1103463281961631756) (lf 15906472108) (lf 15906472108)) (node (lf 3457393) (lf 972878683709308936) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 8781316788803793485836) (lf 1106053)) (node (lf 1335331) (lf 7822338305145354944536) (lf 1335331) (lf 1335331)) (node (lf 13893165251) (lf 100063612026934) (lf 13893165251) (lf 13893165251)) (node (lf 17047609550) (lf 137998105296908) (lf 17047609550) (lf 17047609550))) (node (node (lf 139275) (lf 98962757812231) (lf 936849887629803542) (lf 139275)) (node (lf 1417261) (lf 963870387358580780) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 117661435199564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2089087) (lf 1130494776672829472) (lf 2089087) (lf 2089087))) (node (node (lf 10268876947) (lf 112159246712908) (lf 909828291207708714) (lf 10268876947)) (node (lf 101716973625493) (lf 94565517049900) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 119861129642074) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277089) (lf 1130511270018580522) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 9060565092) (lf 7969930299621600002122) (lf 50031738740763)) (node (lf 69823216672815) (lf 1008905279691817012) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 8053932134) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424597) (lf 1103500669518282826) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409392645) (lf 83569594793991) (lf 972878683977744396) (lf 1409392645)) (node (lf 55528894275619) (lf 9371900836136794882072) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027366537) (lf 9371864826031473524794) (lf 14027366537) (lf 14027366537)) (node (lf 679987) (lf 1130514567077117972) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 1144013269854748683) (lf 828753601236353050) (lf 1302663)) (node (lf 129753983254668) (lf 837764096207568940) (lf 129753983254668) (lf 129753983254668)) (node (lf 13893198023) (lf 112157300392012) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 1130534359092019232) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 116555749425163) (lf 118759604551728) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 9371765743541136310324) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 14362214506) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211569) (lf 134703730999344) (lf 3211569) (lf 3211569))) (node (node (lf 10805747853) (lf 8053932043) (lf 10805747853) (lf 10805747853)) (node (lf 140200551866543) (lf 98964100481076) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181475939) (lf 1130488177992351752) (lf 7181475939) (lf 7181475939)) (node (lf 3342687) (lf 7453115184498247565320) (lf 3342687) (lf 3342687)))) (node (node (node (lf 73735) (lf 981879282806915083) (lf 720657310548230164) (lf 73735)) (node (lf 10847144912193109417990) (lf 1008889886931681304) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 113813212455107) (lf 981886980059775034) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 138001058545686) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 100063611633675) (lf 7674737335355692335136) (lf 5436088337)) (node (lf 16040452263) (lf 954857686519414828) (lf 16040452263) (lf 16040452263)) (node (lf 15101206673) (lf 1144031967324389460) (lf 15101206673) (lf 15101206673)) (node (lf 3227913) (lf 1103496268921569316) (lf 3227913) (lf 3227913))) (node (node (lf 48929945346069) (lf 14362279947) (lf 972885284000301124) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 918833286741590068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 119854821326938) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277119) (lf 138002669437008) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 774702705636900888) (lf 6375596059) (lf 6375596059)) (node (lf 6644359235) (lf 918834386655871030) (lf 6644359235) (lf 6644359235)) (node (lf 61029808136231) (lf 1130511267736879112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391851) (lf 720650713478463496) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1253513) (lf 1144008871808172039) (lf 972858889681436692) (lf 1253513)) (node (lf 1400875) (lf 6715425585324827770924) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 102262098411578) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 25233924214) (lf 134700509560858) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094675) (lf 102263641997370) (lf 855785095410728998) (lf 10403094675)) (node (lf 3691405331) (lf 981879284820557868) (lf 3691405331) (lf 3691405331)) (node (lf 1744981) (lf 116555749556308) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 1130512369261789222) (lf 3178773) (lf 3178773))) (node (node (lf 119307817394327) (lf 123152013983751) (lf 8781623061066245931070) (lf 119307817394327)) (node (lf 32439015923739) (lf 1008923976355545140) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 1144037459110969440) (lf 14832804045) (lf 14832804045)) (node (lf 3195211) (lf 1130534361105285182) (lf 3195211) (lf 3195211))) (node (node (lf 1297089471455674392) (lf 9371756720948718764056) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 11953868503918561476612) (lf 1144031965311123510) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129856929871) (lf 1103469879031496716) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391859) (lf 972852292611670024) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p37146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8475b833f04cd3ade949868701420374070928d1d6e495c7595293859e0214949873d0d7e1bcc72f8f6700c212dc05a5293859e1a1c176862b1cbe3d7c030928d24ae3d6a948c2711e314a3e3f58716a51b0b3c0428687096217a457d82870e6a1b0c37a80b501ba39cc2ae8ebaa5030b7434586890d0a098c1e081eb04e20f4291ec68b01ca0f42916c2cf010a3d0476e8eb31f420a8406e84b7246948ae344922aa4431a34344922d244202bc16e82bb245708c414e40afa4423ba4788822100c648b414f868d0d121a1491580a3015e07447a882bb05b20f041949288a3cb4794174522b9ea24884788922d053e1a3434482bb05b20a7401692691d2e020c915926701ba48f2933c2c500c648d2910d22103a24a0491682b11e5a02147a882c31f6648a40f88e7100c207ac75f80dd016a1bcc35f9266a5170a7c1745255a4aa1c9a942c1db027d499e14f92618e7a0ba2910d23d24424a2c6fa5221a50a0b7478880c11ea2499c940922d1ea20ac4796822505860ca49309220a51709d47b5528985d2479412d5287902a1c9a942c1f50d161a2434283c106ce0f42941c8170e254a06916927f8d1a1a2415e82bf05b249ea93ec2bf24f708ac14e52798d0e47a424584871f323e247d483d524ea3eca93bc8150ee149d6253806503be49ce05a86f70d8e1dd420a5271816a49be3899263902e1bd2916d22d1ed5497606e923983f602d4918871a8fef1964326806900d60d6c3fb522da4863cb49168067018237d41e18ebf24723d42916c3c31ea2490c796922d05423ba492e8ebf04ea37d491cc05f01ba48e4161808524c607c40f78fb31ce23a5c914816124db03e4935c0b50dee1b1c3838140a4c71a2434283c106820cfc7388f1102c2498a934c1ef2445497691692431e5a031416e8f111ea20a84774925d07863afc93382751be9499e931815902ce05847248e7124cb03f40a7526381ba48e403181fb0e3a1b1c36f8078a4bb490c796922d1ea20a8477482a51c420b74788822505820ca41a08e7104ea37d49308ebf037206fc92e526180c6096c39386bf0db6036491c926102c20014038526180c6058409f825b24bf1c243f5872ca4bb3a5c07c81db00c6392413a8df502ba00e406c925b827e01c492cc70524ab205436d523f902e1c02917c155086614b2916d2431e5a1a1c344922f156a2bec141885b247e0214916522fa47e490c79680850d121a14917887f15862c8c141922d9ea248b491e524d903a1ff2924c0dd246948be7d98085249a492491f86890d0a48a492a83c106520d347888063044a0b2c12d872b0d8e1bdc05a80cd00d23d4491780d301b23ea47108df50096032c269809ca4ab48a434380c905820b7491b8f111ea23a5c03192350aba48bc06992551f45495e243846aa4ab11ac7d484871c4149367d98e7100c24924344868524524934043855d1d2e49541e083671ed5495691f82c11ea248b491a8ebf01a6494e0dc8e20a4a31c2c112825b249f1b34397524d8b0a4924347868b0d121a1c32b864d1f4647a492185371e5a2b9c559837b1d2e06d4017846f0972492e10b85b4a4931a3c34586870cae193406381f103de07ac7d98e970b0a15747d191e908d614dc57381cb090e16d2923c81f0fbf20643ef52458e5e02d436686faa46f1a243439236a4871a24920c2d9053148fe91c923d9d7e0f0c7b5523983a21a2434381d303aa48e291dc22504b548869108e70a47339c474b9237820a06d291ac2e9016a48ce39e9231902a1bca917c68701c20ba439e86bf0de602d425284a7244d48b606e82e90e7a1afc37980b524573ecc914c687096612bc913cf9923d23e8a3fbc6890d0a02fc06083c08da71b4c3fb52258cd21b6435252238d121a1c0da51b78cd246da910c3411ed51d5633184090afe146236bc6d70ea947f62c191fc8dab14243d186810daa204290fd20f0db31b6440d521d82960d6a90dc6690d4d4866404874b90321d2a90bc665242d1b6636c88070d01485e1808322a42b19a43405213845a00ca908c79f0a11483e33886a68ea320743a8520d8b4a1e7440c87c0841f083c905c1290391152e33184ed0a961604094851a90032004320479f901a1e7a904c0ed07a105c60b8870f8daa1c3a903c79b0f5b20743d652058f5a207440346d18da21d4c19a52038d120e2c1c6830f052d4806016802f0b9547fe11b82db052d47f61098095039547ee16c8294a3f30b5c14b51f789ca13ac8fac3ff003a1d9c40a86bca3e71694405880d0f8547c61c5838f23df08ac8f6c2d9052d47ae1d7838a8a6b0fa429a51e9897e0fa423751e78cca0db419051e58e4e205439e438f8d120e3a3acc8150eb1478e34286b90d3947863bb91df8fd61c228eec303064108be0618032845b08b411786608b5316142d447b7902a1eda8edc57b094147662fa869ca3af1a143448c88a3ab20543c84535897e119a297c5350ca214ba8e9cde70aba37c28e8c4270a5d473e1f18483239b12e423351cb8cda150434051c98cae19248e3c5830d39471616d8298a38719fc2e791c190121f3640c87cca37f195c32485f50af61a728dec65f0ca207b40f78358a377114c2b3410d820604340e451b989ae137c06551b78cfe1a9440391b5903a206a8d9cd2b0a76336a8d8c66d0d0146be27884f3006546b611882d704cd) (ReplayFast.packedGroup 6 0x18240739257254a02d4969c19f0b1e3a52952c085258a1bd437b86c30d8e1dfc39592b51dfe3c0c76183db08b6014495246cf810a4b147838f8f1d224ad425a86cf0e554b362fe8d60a57b014c04e4d078d120b6414c92d324fd1b363448685190617f463e42ef815a4b140f892372442043c164868f0d121a1c177927f24863adc3668e0b1dda3c8c06984b50ee2373c2258f270c56357463f8d0725860f0c0e54771806e3b3c03a825d0db6006c35f8771082d1b360f8923705de49fc0569221021e0b2434292bd259a1b341528b1725b32c74537c5fd16311b369628e091c3236cc95a84b51d9d0bbe05681f1246e043c9108a6f25a63adc96c86cd0caa0bba366c6cd24af12e492b46cd85921a1c70086cd01b236fc6f391d30bd2356a700c4b1096a3e2a366d2c50d121a1c3668eff1d163e2c95a85e90e5631f46ad86cf8d8e067c96a46cd8d9e4ad43978ecf0d9a379c3bc8e008d9f1a243438e7b1e0617a41ed8c7d1ab6105c0cf877b016a1b3c37e4ecf8e4e1cbc35f86cd0db61de476752d9815a4b4c96281f1246e488408782c91dda3c8c6e784b501b24b3c96c80c924ae3c941ed84170ee21de435f86cd0db61cbc03a800704b94b660f892371cfa3adc344868507820ca412f8f2b0e56077c96bc6c725ab1bdc05a52d383e21a2434282d905320f04158834104f94b3e32a82c90d121a1c75b8e7d1e463c9c6e784b50c56357463f819f256702d437986f70d7e1b1c36d87751d9f3b3c03a4a6f815a07c491b9221021e01fc95992cd08964b3c53752d1900a1dd2961c2d91e31341e0f892370d121a141e0832905e21cf435f86f30e4e02d412f92c294df01fc537868f0cae191413d8445089a14646d18d070a7e3d8a967c1f100d21a2432b864d0c563c9c16c844d053a14b40168150a59b112c17752cba56a105c964c72f0f7a1de2177c085258a0b2417792b50e4e1cac35f86c70e7a1bdc963862b1f1e3a447d384b503be02d2963c6891b3a31fc14082ec85df021416486891e0e39ec78684ab0c56077c6ce8c7f016a0a0417752c580c6019477f52c3833e39ea959c0ad2442043c07080a105921a2495e92b308963c9c78382d904ba4afe10f829c9d773aec1e18f66a57b037405082c925664ad474f83c31de94ad6112825ca567037405380a10e5e1b343bc841b1d5e0f0c7ac52b188623cf2952c4710139495e3439256821f043c9528dd301ae4ad2952c27b1e614a5e34583d09c030f6c20e410fa4424a940568ef105a6043c0e881f103de07ac74080832561043e70080ad1de2488495e92bf1e2a043c94b92b2821f089416980630d0e1a1491b8e81021e09742ef8f3d23d23d042f48f4d258315746b386031ac5043e91b8e81254a0b4c031872b0d8e1bdc08780b4a57f4a9477882d300c61a2434282d905320ac41e0829d06ce0ca410f827d04b61cbc366844508721de479c8f3d07aa177c20b52bd8d12020c0428e811e2a488c16c92bb805a0a72959d2a505a64acc958cf3104ee09ec95852b980c61a2412d923b043e3c5495bc2d905394a5e95d9297255b06e47534e01a4424a940568ef105a6018c93f8e0f2486020478a92b725724ab405a8e011cba078c7a652bb83a6075474092371cb94ae6112808105a6018c34386f50dee1b0c36387350e5609742ef8f3d23d23d042f4828705523b2c13b8f30a56f383c06892b59d4e4ace1e18f30a55b02040e881eb016a034475352a58d0e12c425a923d9e8247a479e4e01a46e3a04087c1df1e9902b691086890d0a0b74087927f255a02b40e883c106ce0d34798868b07a2074405182cf010a01ac70982a505d21cf439f86bf0d861ccc3748e0101da48f406581b70972022c003803f050e17a471f4e019c0218ac13692a51dc138063428b191c022c7a056d221255a043c93f924305ba01ac3448685015a07ac1e183c1069a3cc4709922d094612ac25b80cb01da3e9a700c60d164d02b634583d1059e021493f924305ba1a243428269067e09bc1e081f1015a4ac49168e011bfa381494a8db2a5633a9c7658dd3252a3972916c085054a034c00640ad8d0e02b425884b7096a48b4957d1e91f294ab6087927f24864a42955c0f101f249a473e52a980e2001409f52a785de02d2952c0d300824a8e04582e90dd24a8640b873ea53f12e4065529d900a1c1a94dc7072533201437b5281a3be04fa087c26d021d0bbe37d82ef0e8b1b343a2523da47a3a540f18e4aa47b076c0ef8e6e9d9f002420b400d85921a1c17492350e7a003403080650d7e3964732873323d20a1c2f48e669d6f020c0428e7c8cab038406c8dea821f0b74915806b24421a3434586890d0a196432b82bb25023adc1e0833f069a48f41e880cb037206fc0878ecf1e32397c7988e85059e076c04184a30cae1954030923501c203647af8dd7009612e425d809d045e12441f952979d02076c72e4ecf9e623b3c1508f18a4db1dfc22d4705902a1c1275bc2dd245648840e881f103de07ac9488085059e3adc7658e531cee3a6c77380dd096e49b40b08ecf04de371a75bd22105ba48ac94882cf010a07ac0f881d11d6e3a9c72e8f4d096e4a5494b8dd2a4db0184936529784de3cc294ac0610076035c0b0929380e24a3605a9231a4621b6a75bd22105ba48ac9409291044607ac0f781f103a2031c34682bb00d6)) (q (ReplayFast.packedGroup 6 0x1b3e36182ef033e043c05692210d121a1c34286cf1b3a3bb474dc2d9053a0b9c01892971ce711bc1b38da1818e0f026cec6590c9a36841ad92c31b39368634391e900c20b241b383c31b3a032416c846f1e463a8c01783d3096a177c06e81d524d210743ba8eb725ad367634391e90d121a1432b864d0782031c237853700620a7479185df1a711b3e3448f251e060b6414c829d05ce0a7c0168eb324d203740ea8e8d0106499c25b8fa08d870bbc3618f5b015a067c361929705ce0324910810f0d0e11bc01792691dea1a1c8f482c91ce639942ef8d9d1b421b3c1528dfc9ce709fc1648f591d0a12d42ef81db245a36746d086cf1c251b0e1e186c29cbf1a1c8f4846b1c32121c7c746c3810a0bbc0cf9221021e0b2405686870d863c0c72b8e9f23d20bac25a8efe8d87043c13d85d704ee0214177819f24420b2434392c10542394c76e8e9b23d2075476c84b52531175e06e80d91b850bbe08785d705de037406c83c31ce50bbe9108e5f0bd21b0c2eb82ef0962021c08782c92532075496082a107863a6e13b8e9aa5830894952c28724c31ccc35f9260a5330a8c9334e5f8d86175c91084b1010e043c1648e5f24864a6475192a504f6373a952c1d5252a09dc76352998786175a72fc5d70d1a397c93fc2770575397e14f86c30bae0bbc91084b1010e067c08780ad0d120b6414e82e7005a49a472f926701ba0364739c27b1b85397e0ea81db1ce51b0e2eb82ef244212c4043819f021e02b434486c31cb20b6414c829d05ce0a7c0168e4f24d2037472581d324cd1b0e04382c90d1a1a1413f85e9044a09ec13b8dbb1ca60aec06c82a11b420a1c59186030e6a4a8417645d7833e397c2eb81e31ecd175e056819f252e0b9c16c864d05de48842588087021e0b2434386571e3217a49168e1303723a1407c85d71ece157436180d91bae1124936c5311a391b0e03180b50dea1b0c38981a28baf4884056819f252e0b9c16c8f190bd20bbc2588087021e0b247af80e10c56175a761c2a11c090bbe05682ef1de925be01c807086ff078c78642ef815a0bbc1e18e9e85df4884056810f033e395c258808705920bae0ea827b04ee372c94a8ec285cf1a2434286590c9a07ac1e1835b0781067e05692210d121a140f882e7033e0b644b783c106823d642ef8ef485133c0c2ef8f8a833f0b9c0f892372442043c16480ad0d0e3adc177837f0bba0bac78191e9258a3bfc25a860f051217ec306819e8b1f205c374419f8d121a1c3428d6b191a0a040cf92a6851302b4087860f2442163c144460f81c2034c78392571c110a2691080ad0d0e47a477f84b5258a043c164860f05da1cf435f82891ac5183e1508ec304ee3bd22c7c6850c56180c783925724fe38241528b2285d7488405681f1246e0b9c1bf85dd05de3adc087868705d647a42c782a11dba09dc7ad42eba442177c112810f05923e2c936860f050e1ccc35f873d05d60ba431580d31f1e495c70c460fa442177c08786890d0e1a1430785fb0c1a4a9492b927f1c322c0456180d325314a9608786890d0e1a147c78d6b191a038494cc19f24cd49b691085df021e0b24344868505420a9476c8e1904f2495c7c78655095618ac2eb860d050232322ebc22500c61a1c6b185d70d7e493639e82f08bbb1a1c73d8e8d0bbe47a4745437f85de07c491b82e7021e02b4910868f0d161a1c34285e906fe39ec2ef8e8b1d2a17742188d631b56161469f8d810a4a16ba2eec62b08623a421bfd22105de0b9c056837f0bd23c34343868525810a263798733050e0a24111819f1d8602d413c80d91b950dfe91082ef03e248dc75b82e7021e0a8c1bf45d78de61ccc05a819f0515157e8da87ca86ff175c2ee82250bd20b2434686870d0a0a1c39986bf0e7a0bac3018b231ace475c15d855f06fe08ec6ca8f858b9e190492687ca9a0f0dec63042ef83e248dc75b82e72442043c16480ad0d0e1a147768e7d00c6177c79191e91f0a3c9479584b103be157405a86f30d7e1cf417886030bf6359a173c1f1246e488408782c9015a1a1c17791e905ce25bc7768f2b1cfa3c9425b8f2b0aba077c04380631a0e02d47c2c0e101b23c9c2198dce9a0f021c03186f50dee1b0c36387130e56097400b81a292df10e468342e783e20bbc91b9221021e0b2405682e70b1e17a46d08e7b12de3c326d0c08500c6089495a82870e5226e640b873492df4884056810f05de07c4173858f0bd21a1c2ae8d5a8b1f02140f8868723d248dc7468f031f42077c25b926701c203647ce84331bcd0b9e042868723d248dc164829f05420a944dc862b05ce163c7468f031f42077c03192b5096e49123f4d2990e55163e34384b10bd236842c78063254a25ba2c7c4b10bd23684042858f0d8e1cac95a84311e0d187610b83d08b1f1a1c37b87e9016a18740ef858b03b2163c6a682171ce536860428e1f1dce3c347d3805100c6039c04e92b508e212443948f850d860f5c93649b9a46e0b246d084b10bd2185c3f486c70e5626e478692db80c64ad24dcc6871372358c95a92a58aba39ea6d0c2a5010a1a1c8f482c91c363c0c7d08063256a12dc394872b0d861b1c38986f70fd2185c140868723d248dc74682c91f4212dc0ef80b50342037407a8eb3037e38fa367c2a1053e021496282c90d0e1a1431586cd05ce0a046d08d5b0d9e) (q (ReplayFast.packedGroup 6 0x3b1a97cc0c7018a02fc3438f7308de00c413352f79dd209a47b552f58b421342954c0c7018a3aba92dc0d70bae3a9a385c05f0e161ef4397825b002e001c92d470b80be1b8c38592a88fd312dc914425f8fd2097a979c7eb0ebd4bc60f381ef25df1a2c1e752ed8d0e12bc2598e6723d23992975cf35065a3972974d29d0e29498e00e80b524c61b0239dc7bd0e7549ee3448ecb24f63c52973ce9706fa3cb23b5c8050ed54b9611582bca5c703f4396477b8ec61dea970c6f5016949be1be80b524de06828eac0b523aa133296fc0b509a247568ea86f2a5bb3c541be8f34a5a70dfc0fd52cb80be033c0458073258f0cbc37552c586fa0a12961c08505094b06344927ea57f017c06b81d503f604fc955d29d0e394a6e3cc87630de14a5639d87bd0ddd49fe11882d705391b2e3de86caa46348c4039526189ca14fc36a522b8cd219fa769c81f0f5f20643d7480b901a202a4e0c6fb01691e7674392371cc11cce40c879c841b1a1c344929b1c26083491b89c11e6a398403087331d52075493f80c5018e3dec94a8f1b053a48ac018822b1df211bc76982c51ee6021c2579260a52b1a1494a86251efd4a5625b92bea4ff48dc4e08e610e663aa40ea80611e6a1a3c3438689036a00b401780ff039e49fc78d929525563dfc95f84a3096211bc7b952bf8586021406e80b50dea3d4c40b873504e20a1c1128ef8a5573aa4347864d0d16195c75784bd09863ddc7bd85b50a6e168469452958d0a032430f82e304e23d4a93fd2371cc20754343868924ce0a74158809b01920b0416d8ed308d63dfc7b980870962498694a8c119ea609ec6ed4733938248dc73080611e6a1a1c34481e7036a06e4016802f01fe385c71d808101a600fc04586e90dce205c40a86f50e66304414e80c905820b6c2378f7f1ee612c405a8e7d83c63dea608ce1701023cd478d82c3050e08941118ef91da609a47a949c1a46e1a2c3468c1113820f2c1e781b904ee0afa608c6590c9a23661b38358841b4a6c7098e872556270474082c70d161a341e5820d1cfa3adc60882bb1cf609d41128dbf050e0364930420d8d16384c74383cb06da083434282db1d2e236493f839117794aae1068e130cb2193413291d786ce0d5a46cce9724fe475a106ce131d0e4a6c34592ab1cf623641e583cf06ce0832955c68b24563044759c36707953046743868d13820aec1348e8493831a1434492ab15792366709868b07960d9c1b988d8841b1a1c34281e9041a392c74a832d184a30142c28c1091b3018c7408e131d0e0b1c94d86870d0a4b044e088d7184a236460292bf0e4e205439e82e9019a032c7598e9724ff1a8474a49c1a582384c743929b0d0a1a343448399065a2c8c4e0927ea583384c743929b0d1a1a2455e88fb179e0cb493fce4b029e00b414e927ea57f018c344923b04b64afc73e52ab96460e64553529b8726384c94c868906da0e545a752998d160f2a94bc217079d499e3449266a50307bc1e0526785360a6401680c52445493601e8074a46f07b491b522d806e00e470b81bd1c75474e170810e9ebf043c17086209eb7124404e4f598d0a0b84770c4bd0c49206e40e881b24351c0638088170db93b6673e85e91d193b0e8e98dbe9d67128c26084bd25a648d40708fa71f3a15747484eaf8d0a18a274fc2c3058a3bb274dc00700e939ce0768e53897a032a709c10f05c225ba702c0611e564aac0f181449bbf1a1434481f106820f026cec0ff24d1362e36784af1e551cb603481f10e5925be34286208e5b0d040a74615a502018c37c872d016a18541304771902a1cca307c60f1d86382a367c6871e4a47a479146c7900a1caa361c15d027d1afe06c80d31b65183e15682a51d8d0dfe38e832f900a1b7a177c6871bce47a46f142eb80c625ba113c16103f5067e03080b525360512087c227015a0bbc7819221021e067c1bf832f1dda021434391e91dfe12d472b82c907860bac74f437f8d0e47a477f84b51cae018430782c9252e0b9c16c837f1dda48b40428e09016a495c3798f070d7e18ac9264227833e488408782c9015a1a1c0318227252e0b9c06482d90d8647a4237802f07a649a43638e651cb212d42ef92ca8d8f3adc34391e900c60b2478c8f591d0a089425a85df03b60974916872b1c261b1c92b86f71ebe038405a46c3844e0bbc7ad422784ee089a197c6890d0e1a1416c829d006239ca113c2ef033e488408782c90d0e09ec11391e91cce3b746f380d900760cbc17480630e821b1c36f807102c20f0c759432f853e0a849218f24844f09ec03182ef033e488408782c91b3a1b0c76e8ed91b8e195425a85df0d9e3b843158ecf04ba097c6c58da3044e0cbc8e146cf9b8e3b6403192570ee23812361d221021e0bbc03182c9015a08843618de7051238047c580d90d9d1b0e910810f033e36741b986c31bbe177c2fd860d1bc61a147298a7a9bbf043c32a822100c64884164825d0e4e1afc36d8ddf1bc600ec0388e5382c20f0c757465581b2034c32a92571b65377e91084b50e4e1afc39e86e7021e1a1c7678e9b24ae12e48e78db308d6377c04082ad0086394a74dd221021e0b246f5862b05da4b1c14f92431b9d394e238808e9b3b018c1648e531b76399411080d9096a177c367cecf04b91b0e177819f015a1a2434386850d861b3c7338e9b1cb1) (ReplayFast.packedGroup 6 0x1be43f5875f074a07cc2ae82d906f23dca0f9d3270aba3e8c0f98f25059e1fa40ef808300be4cb499e80b4a65b4c9c2ae8fa303e63c94167800d0d0a1a2437b88050e564cb47b983c106524cc40568f02a65b1be43f5875f265907ce993855d1f461fa40ef808303e64cf606c8f40a3a7474c7b9533b8c5632320f9c05f0d124b0414e8f0304560b4c0f9533180be48ea996cfa306fa077c167932ca64f1a144b780c90c3d4bc606c80cf1c1d1b3e2ae81df0106017c99b86cf019e00dc2599244a5bf02d437988150f22133a954c6850c3d398e344829d00521a343448299053a032c1158e62a4eb017c20d526d8032105292dc4bd1d5d3e6601580ca9f170b843124e6381ce0afa72fc6851bfb0b6c3124d1d85b60a72105c08301b649d20f9cedd016a00ec731400da5e2003406c8e81001a036c06780c7018a1a1c344925b03d6347472f820b1d5e07cc6fe8f7b1f423ecc1be82e69bfb07cc105800d019e036c0638d1d1cbe496c0f586870d0a1a247c58c6118ce37f435093269bfb082c34486871f16314492d81e9018a031c00680db1a3a3abc7d48dfd1f313e2e0f980c5018e003406d8d1d1d5e082c0678e5f24b607ac0f486870c9a195c1be8f7f1ee617a4936925b03d6003406d8d1d03e60df47bb842f1ee107ce06280c703e63abc105925b03d64b0434386851e363cac79686a11a4607cc00680db1a3a4b0492d81e91e4e3c8c6fec64d0cae10bc298420b801a033c06d80c71a3a397c92d81eb03d207cc96080c50c9a1a14344865726564ca41be8eaf2662082c7d086a11bfa14c462d4dfd9a3a031c00680cf01b6397c1058f9d085e3e2a105cd1d24b6031406381f3001a033c06d8eaf26624b0499481eb26560df40f48dfd0d1215742f48f9525523eb40b2820b142d4aa600680db085e3e9a68ed25b03d607a400680db019e07cc96086870c9a1a2432b84130a6e4aa496f933b1a3a0df46284d1d8cae193420985370d0e3dfc7bb8e1724ae4c9c68e533b8cae193420985370d0e1a1478d8f2b1e5a1a8469152dfa552195c92d864d03d2104c29b81eb001a036c06780d903e64b0499b931d06fa4cec96f855d1e994cee9998e612673387c92b8fa69cc31a143448e60a667388492b8fa8a5bf3e8c7d086a125bd4c767bd8f771c2e157498e4dfda66637f492b8e6aa66f3cac7058f270aba495c792525ba4b6003299ac05f001201ca37ec6fd01694cce737855d1ccd4cc67d9855d244d4c969149324a65f017c922532d8d420e92913c687244d4cae3438f711ef647a42ae8f72a6531b3c2ae8f2aa64f17a47b953259e360b3c7bf53238d421662990c47108d54bee0ae8072a5f305740a052f780be05840a052df8cae193420985370d0a1a2462d4ed9841a3b6474b52b58bd21172914c2cd25f53cc637988150db6017c9264ee78b424b7a763c32f0f293aa614580170341003600681f304e23cc2730c6a118b5003606380c50d0a18a4006460f80be4aca006d32125e207cc9608eb703a2017c056931b001a3aa47438f7f1e363dec0f4860f1cc202d407c86f525f2205c2ae871306f6069a006c1f3258202b498d868b2452183c00683ce8c1f12c495a400d83e602b4960931b24524bc475b81d100be02d437988150e7a00343508f2b1ece09a49918ee6801b4bc40f992c11d6e02b498d81d100be02d437c87eb0ebe07a41d2800d1cb20df4725400da5e207cc9608eb7015a4c6c0e8805f016a1be43f5875f074a1bcc40a873d0db607a4914800d1e323b1c134803b05d201c4307815d037e38ba006d2f103e64b0475b81d106fa0834140800ca4534bc40f992c11d6e074402f8f2d1f6648a405a86f3102a1cf497b932385420ba295ac687096e4ad297cc1d126224be4194819ea6431a2c0fa81f3018e1a14062862526414afe0b092bea64302b41e74e019c023e642568fa2a63f1bcc05a46df8dbe20143a082f0a63b495c7b9531ba5fe0b1c78d5319844a393a919c0b524660bc2988c687095e12cc7b991e91ee14bb697682d305aa3be2976cf1105a23dfa95ac4b5255f4abc7d041f383e607a40f892eea48b02d4731c6f3102a1b6c03a4d0786f2319a20bc5df25690b9e2f48c6083e707cc97881d1018a017c3448e4b1cae39bc04182e725da105c72c829d00624aa473882d31a0e031c05f864d0cae177c7328425086a14c2727d24504b9105e0f980c7018a1a1420b86291ce1341e12e872f0f7a1bec05a80d91cb9105e0f98e57059639bc97692f11c961a1c34484171cce15742f48d06882f0b9c9788e4b01060744063805f0d0e47a42378e6507a60f8c2ef8e63007a105c3b98775102e201436086f7003a02d407a80d7019e389472781bf1bf90b9e0628689043e089414e8e5883e70b9c1cb813925e2081c0f942e785ce4c441038ea885cf031409c931105ce031c0628685263218a475f53198bf2043a98bc00900e91ffe40c87ff0c814c46988816101ae07440fd530780be4c1a98ac37d07454c4e1978740a6231c7440286df261f0584986c0d72617017c03c530989b216e2983c03b00e14c160b080d7058a1c2a981c68f0d0e19343458657010a02040438ea31c163c948f492570a6e16d479385a1129d496e037925aa603017c94952ff859a0b0c79a523180be48c297ec05f007a01ca97dc2d51e593b1e9608f1904d2)))) (q (q (ReplayFast.packedGroup 6 0x2d437b88050eea1bd440b871304fe07cc96e926d034d3e2695487278e4e4cac05692d71f11358e7b985e91ac53e260f9872725824cac05693250106017c05a86f30dea205440b86db0e263e241bd931783e6020c02f9316a5731a1c342868925ba3d446308c670bfa318a7c4c6870d0a3c6c78a8ddf9e5a18ac6b586a11e551c9e0f9932b1bbe1c9c0ee86cf24f618ac7c48f34a4f71a1c3428d6b1ac618346ae4f8980be3bc495c85df1d9d1c9e995810f2656377c393827f24f63e24786527b84fe377c0f98f891df24ca47884f898106017c05a86f5102e1c4c37988150db607cc0ce922100ea177c00286cf25ce069a75dcf3526523d426efd2ed1bbe02ba393c68d01921a240ce84c726563aec14c829d04560afc01884130106017c05a86f3102a1b6c3c88727098a1a1c23684710916133c3158f889d77104c75d8f2c8e4f3bc493d8f5104421c9a95cc00d0d0a032434483c106524ae4778532b819225ba994c6870d0a1a241be86a118cd4c7625e8fa685cf1a1c3448f951e563ecc8f4837d05ce3e82307c1f301063ecc795860f1f424c661ed92b49a0f1a1c34286891a0d4c5e0d3800500e94b5e0ee81df1ef54916253924484bf097c05a52cf859648ea945cfa7095e3e7293ac773249b205c3bf4f9980be3e62704ce0908b1491634384a9094a4aba919c08305a2488602f80b50de6205436d8075000e393a683c6a11a0d474e1be81a49f33104c20a841b07a60f6c78c82891f453dfe00c81a29ed71a147c54f31816a1bcc37b8815100a1b6c3ba931708293c7e1a683c09e331a1c23747f78fee032a75dc05f00de3c5477685df259d3abe16f8eae9d5301e470cc37f04050de60ee808306f1382602f9316991b0a2498c475fa5160a6a393c05f0e4d1b36196870a882f0b1c1688ef086f303e4105c32d033d07ce343932703e6082c8f48f9506f21b343078f7b082e074c75d44179f66105c16784b50106017c11287278bbe393a307c6cd010607741be860e8d9b033c06d93388c1f3ecc167868723d23e5425a805f016a1bcc40a86e71e9a183c3668fa724ae12e430c8e1e8d9b1a14344862b191a18346424379a64e07cc7d98687041647a47ca84b501063cac9608f0d05a6177c36683791ef6077439346cd83e61b32393c68723d2183c7ca420b83e6082c366c0d91e99082e0f98fa10416384c7bd4417815a3c321bcc00d00be1a1434492c105b2490c786829d07820a7c169821f0652096c39388150e7a0ba47a6420ba64e07cc7d984b10106017c0ee82d5016a1bd440b87130e6a082c9608f2b0bd20df4754420b83e63c349938fb30962020c0ee805f1e9a082c3158fa706f210c47ca43798bbe0de4366420b85aa48ca0f9d32703e6082c20b875f1c12033c06d80ad26393826105932703e6105c3af86cf059e1fa40ef808300be1a1c05a86f30dee1bec40a88050f7a1b9c3c887750fda02b479a932b074e3ddc70c931c8c330a9470443a7874e18ac30c8e2180be1a1c93a85fb099e11c420a83d308d91d7e0ef808306fa1d7c16687e900be02d471086f90d424cc2774c4db019538861388f6a9c330a9425c8e09a64249e220bc1f30ebe082c9938e090d0e07cc8f48e190fd2020c0ef86cf059e017c05a86f7100a1cac20b810f1df138660878f709c134c9c0f9820b03be020c342868906fa38243508c83191217ec6464e099c12033c06d93329c133c4411282cd0d0e1fa402f80b50de61bd440a88170db61cd41428f511f120a941f18e21091611b262dcf9908dd0e9e02f86870b0a105426683d308e211b2105d327074e082c96080ad1e35082e99383a70d9e1fa40ef80830416316c16082d926563be479a85df1c0b03643074c5b84164c9c1d386cf03e63ba462d8ddf85920b4c7784c5b8d0e1a2414e803108da11c414c829f23d21fa40ef80831c111b3e9108f7e84170e9c0f993270fd2077c041805f1e5a3bb478d82d304163ba496b8c5a84174c9c7968eed05a64ca40f98687019211bc1e9820b0d9d316e383800d0d0a1a241e083291c0a39646ef8f18874f07cc99387e903be020c02f86871c320324160846f07c60e9c9608f1f1e2a00f406c9244874f07cc3438e19019211bc01882c101821a24798829b074e1d7e06c80db25e2495c7a243a7a64e193434381f323d211bc1f1802f08d61fa40ef8083033a003402f868f0d0a1a2432b80b50de61be440a87eb0db61d7c7c486a123a6495c1bc83a70652316c29b852d029e05fc0e551d38d1e1a348e7c09b09413e2602f924d1f113cc699391d31e5938660f993270fd2077c041805f0d0e3ba470c92c1245202d499691cf1e623c7a996d2c11e4e3cb435086850d120de499d8f149dd3003434480cd01b2033c06d9337053a00a406584b91e893866993839725da1a1c0f991e90fd2077c041805f0d1202d437988150dce3ba48e98299053a00c470c846ca4f300dc0474e1988e20a7c704c05f016a1bcc40a86e70122026c7048e190bbe183a8e9c6a10d0a1a249948eed0bbe0de46414ee981061a1c3448f2d05320a7414f8031045611b4774847124f200ec0478e2083e715740f991d30aba4cb479281f305824c9c7d187e903be020c02f837d0d423d0406c80b50df24cc63f5875f07494cb60f982c1264e15747d187e903be020c02f82d91ee63d0435080d9016a) (ReplayFast.packedGroup 6 0x5743854e2581ae036495692f09c3f0f6c2568087082e1a1c344800d036a03fc078923700be02d437986f50dee205440b88050db61b04383872b1c3e3894716ce5725f238b2712c6870d1200340da80ff01e248dc02f8225003a00e4712832d2475387e3438689001a06d407f92371c5e396470f8eec9c434bfc98d8f149c3f05741754e1780be39c47968f1103c20cb49288e168e131a1c344800d036a03fc0789237015a083402f8087096217a47768e2f1cb20574196813f0e121fac37c80b501ae033c75181b91c15358e05681a50d0e1a2400681b501fe03c491b805f1e5a3ecc70b80850fd21c243f586f9016a035c0678d629b1702b476c4a0f9e56362c5074e1780be39c472486151e213826042803902ba4a4a6efc1e11ce2399c361c5e91cb1185619686c2841748dc32c864d06be104c34480c90d0e00340da802d053a03fc07880db098e128c05681a5098a082c30a4d63a4a63afa30ac0ad034a48a402f86851f663cac7868e6f1c8e02142ef8225065a057430a8c20841748a406d80ad041a017c6b18d8b010a02d437986f7102a20143c887751c4239c41058f109b173cb42ef8eec9ac748a406d805f141e02149594a0f8d0a3cb47768e590d420cb461048eda5f2390a3fbc03925f5183e93b86da83e702b400686870d123a1c78d92bb036906960f081e51cde48dc74a40ad801a02b406680d701b2036c0d28ea71e8a043c17084bd07861fda0d2c0ad01b207cc0d2860f1d763d32393c17d06bd183e0f980ad01b2036c0d28f451e2a4b0499492b0834b02b406d80d9019a07cc00686870d161a240d284bd0c1e3cd41be88ed01960b7c7788d631e7a1c9c5e483cb25d60dcc0aa8a0f029e149407e8f4902d638ca6b1c1a5097a02b406c800d019a4bc4344868703e6036c3078f3506fa23b406582df1de2495c7a080a70146020c02f868b07b61c9c5e483cb25d60dcc0a780f1082a069c94187728e4f00340d284bd015a036c06c860f1e6a0df434481f30d0e033447680cb05be362a0d2c0ad01b603647a240ad815a043c05681a509463daa056c1a503e61a1c34286890e4e02b43f48d6306fa318463386131f65358e0d280ad0fd23dea056c0ad1ac60b7c92d4d63834a358c9888f7a9ac7377c344868703e61c9c1be88ed1ac600343458f0d1f2a362c5e4832d079639bc1b98155141e053c29280fd1f5a05ac7234ddf8e4e0df434481f30d0e1a1463381a50b12317434592969b17196432691d69ac702b46b18727034a12cc7bd81a5096612b40f9837d04fe1a1c34686891f42495c15e8e1f054a2ad2056c1a5015a1a1c6c58f8f23d24a2a6c5c1a5015a12cc7d34d63834a358c17384af1e99358e0d284b31e991c9e0d287270fd23ecc25a84b10eff1a1c9574727834a18646c584b31e5518662518e5e8c1f3d1478a82db1cc50696307810f0c1e0694056800d0d0a1a2417083c10c320b0c3938ee10652020c783834d1cd603e40ed819e8e4f069430c82c3001a1a14307868905c20f0419480ad0106017c91d872f0f7a1bec05a81df263a189230cc1a5015a183c1708f59001a1a1434483c10652017c79392c124860a74783829f043e0b14944460f834a07cc041805f0d0e4b5c39392c1263602d437a88170e261dfc6ef860f0c32358c3678f7123d23dcc7bf92b49ac74b5c70446198c1e377c05692d70106017c0d2872725824c6c05a86f5102e1dfc37988150dce07cc3438d631eee1b3c98c8f7324ae12e430c8e169ac7183c96b808300be069439392c12636358a307c0ad0e4e4b04793860f08623c8a307c72725823c6c6ef8f2d25ae020c02f81a5263602d437c87eb0f761bd440b877f03e64c8c3074ddf815a4b5c041805f034a1c9c960931b016a1bd440b87130d0a0b7c6ef8f891dc23dda7c4c1f31c13020c8e94ddf85be4b043428ee11e4d35ae14d829f254d358e05a86f5102e1c4c0f991d2834b069408781a5015a3d647a241a5815a3d149588f3503ba06940f993292582358a0d2c0ad1e8a12f475780ad1e8a12f479a81dd03e6020c02f8417016a1bd440b87131cbe4b740d24d63a4da3c52056d2450159186e1be832d17910b9e343923c815b4c9c0879327015a07cc30d82e70e4f4b5c3934d078c560bc2393d32725da020c02f80b50de6205436d80750106017c05a86f5102e1c4c0f9800503450b9e96093250e4e077417347278d0e1b3c7b88f1b0c5647a46b142e78106017c05a86f5102e1c4c37988150db64b0499380ad03e606741738d070e4d356e02f92348e4f4b9c98b46218d0e1a1431586a11ad5186e99380ad03e61a1c3428f351e7a3d448f48f411e9a1a8431081dd0106017c16a80b50df61ef43f686f90fd61eec37a88170efe1bcc40a86db03e61a842ca861b09923822310cd670bf635aa057c0c90c4102b60f986870d0a3e2439380ad015e4cac93d8ef10bbe4b346ad4727a5ae3e247cc92c1264a07cc95c87270106017c34380b50de61bd440a88170f221dfc6ef86cf1e3618ac98c84cf26423dca6efcf891f324b04992808300be02d437a88170e261bcc40a86db03e64ae46ef837d262d377e34386851bbd3e667c4872703e6020c02f92ed1f3202d40ee86cf26563cd27ccc6f7100a1dd47cc532b8c5649ea994c6870d0a3cd47788f511e9a4aa635085df1ac149b6041805f25fe)) (q (ReplayFast.packedGroup 6 0x97e01884108417376c1378f52831f063c00686151b7d063e0c7800d1821063e006868b0796063c13d8de6831f1a2c1e592ef031e0034105825f04f6372a12fc3a700c60b9c13d800d05123b0c6f886a106ce097c0be81e90d0a1a1c52b806d001a1a3c32286590d12195c0a78155005a03f4292829b1b6e146c1588ced064a045c5cc42e789620b9c20b81dd010609ec0068ec31be21afc05a86f90fd61eec99143a7801a09ec6fa42e7801a09ec6e9420b831e0b9c30a820a85cf003430a8dce850b0a8455a425d80c609720c7c18f05b625ba0c7c685031e07ce06380c50c49063e20b81dd010607cc7818f2500c608941be92ef050a0df478180631e82105c0ee80831f420b9c40b86f50eb60e9c7ce800d1bce112403381dd0c9a1a2c32b83cb262a063c194832d245e399a1d3c0e1095202d2173c0830e2606fc1d38e3e850b3c947a086870d0a1a3434482bd1c360a940698ab5050a2b0c39a88170dea02d42c68fa0841b15342d941f385ce4bbc36186cf0896105c0ee8083001a372c1068ec31be2089494c81f302fa205c3ad806906fa0774041800d262a0ca40a780f1034e1c5c3f58739050a0a8413b8dc68d9f0df40768687001a1a3434486571ba63d342ae929904ea0aec7658ab50552383c025809d037e10fc22487551c663ce47a4850518851b0e006844b1b9d188637c80b485cf1854173461b8f22133230ac27b253117762a685b885cf105c0ee8083001a372c6f58dcf1ba6018c07084a506fa089405a86f5102e1c4c39a8285054a36cc17381bf1b6e0e9e07a81a085cf0df4173425f801a1a1c3428dcb1b7637d47618df1065a097a175c5550b710b9e345868f0b6a003434386891d8637c46f58dc30b423172144c00d0d0e1a146e58df51bc63b0c9548df084bf1a84605420d8cb219341af800d0d0e1a246e58dbb1bb63b0c30d420b801a1a1c3448ddb1bce37d41be85e91d8631820f9c7130aba00348e98dda815b0b842608624801b384c056800d00be1a1c344820b1d0e3cd43ce9237036a3894016802f01e203fc1068f7308de11b406484a3098212e423881f3053a4c943678f7b010a078c36180b4841b02b4105879d1d0e1a1c344800d036a03fc71d815d1c4a48b4106808704be3be49608f1b1c4217a436782891cfa4c02144c4a31d5d097e056820b0f3a39f41058f35015a1e7474386870d1200340da80ff1c76057471282eb0db6205437982c5010e017c05a84af1ef5082e056825f04164b047108289034a1a1c8f48451015a003432686850d12195c1d3922705ce3a2c91b81b5005e11bc25c8f8f0efe14dc31586a11a8d0e9e34391e9001a017c32686890cae17741d381b51c4a00bc07880ff08de11b425184b908e214dc30a86210d8602d404280811e56382c0dc93028d87017c37986f7102a20143c887070d8623b473546c38c56133a310c05f1e5a39c47048e488c2b02b410686851e9a39747198f151ea21a84730803902ba021414092cb15e6026c70743a7815a017c1d345dd815a017c91b83a79d023adc74b80d9096a02d437986f70df6205440287bd0f221dd43f683a71e320f4c20a43a7815a3a5c25a8e8101b212e47488e95074e1882144c4c11d5d082e05681a5082e1a1c12f91e908a202b4006868904160b9c7458eff01b248dc0da80ff0e15082e12f82890d0e47a400686590c9a1a1434486570bba48dc0da835f005e11bc10584b91cd63c1c7d48fa70a6e0cb43508bfe8bbb105c1448451015a017c74b8e811cf6177425a80d924423b3c009825c85131a14260861e84bf02b4106932704be4b046c592371bbe4c9c12f92c11b161a1c344800d036a03fc71292372452017c1448e671c7e3c9401c815d010a48c405a87e91f410a26993825f2582362c3438689001a06d407f8e25246e48a402f808705121d7c05a4289815a083496086c300be1bcc40a86db051217a43fb8e2e85131bcc40a86db00be1fdc724425f815a0694993828925da097c3438689001a06d407f8e25246e390c99392ed0512097c38486150ebf12bc2588fb28c2b499c04386870d1200340da80ff01e2389491b805f016a1bdc40287070c2a021c6ad461580be397471986151de11c263438689001a06d407f80f1246e1c2470b425f815a3a5c6c58e811d1a3a2c73d80870962069406c80ad041a017c34480b50de61bdc40a88050db61cf4395875f1c960cb412f825b0bf6087c6b5475f81b21a24507802d0ebd283e03680ad00be283c98380711cee00d401e822b00660f847444a0f801a01b402f8159029e0ca474d825a85134c9c056820d05124b046c592371c4a377c9148d8b0d0e1a2400681b501fe03c491b84131c0202b4106805f141e021c05a86f7100a1c1c3618c8d0bd24be47244c8d80be4be471746c38d8639c2507c05f1e4a399c71f808502ba49aa144c0ad034a4c9c9768e05246e38943438689001a06d407880ff0826380402f8289016a1bdc40287071c5a4c9c9768e05246e0a243438689001a06d407886590c9a0d7c71284131c02283c64692671ab70a7c6ad42898cae19342098537010e3e8c1448952991b3d049758e5d010e067a507ce05246e38942098e0100be387c5078d63010a3232702c4131c0202b474b8e8d1cf606942ef8087015a3814740470b9cca1c2c71e4e439e06399c71f870b865a) (q (ReplayFast.packedGroup 6 0x21c0408efe9e233c444cd4f15875e23e2788c917135d3c361b68760922f021c0428edc90db3be404380810fca1e3c48b85f510da0e4c47c8f07875e1ac2781c80b0fc1245e48b8eff899211f277cc67512a53bc63d88eed90161a0276ec5bf0be53b6635d869c9d9f13942b34ecb85b20e1494046b58cea1ad2761c0630ef24b4492792d50026097275fc08709621df275dc0e501953ade75d81db1d6d3aee75d908303c6431275dc1e103ba07948424eb783be07748534eaf8b1e1dca754c41d1d4f183c03a4ea3807a3a6e06c80749d2f270437483a29d2b15f40e74e918c1e01ca0bdc10502f53a3627a85688b6f17d424f45b18b6e1a542d84e8b83da05dc0a74e8983ae01c2743c36b02ad3a160f0832d027d3a0627a85710ad139f606a804308f2023a73dd0b3216a12cc21790a89cef39dc25484b3231939de8d084a7232139c62c0869c9cdf0cf41a383ed87da0fac3304e6b8ef61052733c085059a49ba732c7d90f621582731d25504b5398618083209cbf12a43be4e5d80d207c40654e598cea395e35b86b09ca700dc23c8e4f80e6392e963808c9c931b943cc84d08e471c8c123428980d20a22723c0cf006e01ca721c37d03ba068271fc3ad019538f62a484ed0ea938ee1ea84149c6703f40ab470b83e201a43854e2f80361072716c35106961982712c03d00e138868d284b72345387e23c808c9c371b6c03a4e178b4607f236fc6df2615384e2cf81fd25560502707c69307a1382e01682549c13141408d4e0587c21092700c375034137d611682549be301d492a87849bd700ec03a4de7a49e1b8c9854de387aa10726efc1f11bb703f40a74dd7865e01ca6e9c6db2615373e0738f5a9b970cbc9854dc782c201c26e1c1d302ce00e403848ed854a0b0c042881d000e23b26dfc0850542088c47643e7a4b201ca1f2c3e707ca19826ddc051056e125404e4db783be1df26d9c6b71b1719d43564d6b878a1a726b1c7c70b49356e1628ced81a60104156881c86bb0d740a84c8d811625bc3754c5d92de1d023bfc1610efd304692786e300e9295e0ac930a86bb19e41ab435586aa194c1ae4a0fa59210724b7c32f00e901e602f8078831f018c0c746f980be1be2476c2c32549207604092a29033018c727481789d247da40ac0651d9d203604292c4900b036c266480389524bd2400c08726311ff625b932286f30b441bc47f981024b2a3fbc68923e11fbe0ea92f68fdb075498247eb810249e23f4c68923d501d602f807480ef017c03b407380be01ca0d0c0830341096e031825a811f02040474287810a0a1a0d1c0830345069e04181a68833019420c408b8102022a22dc08708b510560328414883b019420e441b80ca106a130c06304c105160308144828301840a0414380c2050a09fc061027d11660438458811b02040464091810202423f1c4c908f50a2e042828a88bb021c22e461582fa18523ecc80d10011f3e40687d88ea720343a947c9901a1f3a3c4c8190f111b1640286c48f4f20143d34703900a1c0a3bec815263d1af640a86bc8ecb20543be47578eca1d5a3a7c7650e9d1f1e3e487c68f6b1f243da47a38f921e8a3c7c7c90f1d1f763fc87e28fb71fe43ed478d8ff21e323e8c7f90fa11b2640e86c88faf20743ee47bf903a1f5a3b1c7630fdd1ef63b187be8f331d8c3cc476f8ec61dba3ddc7eb0f751ea63f587a88e3f1fac38f46c1902e1b023b4c8170ed11c9640b87248c83200c32046c98ffa190200ec6c900391b16362801c8d831b0400e46bd8d7a0072038c0d700be01c23cec37d03ba0b341d1478580c64b3a3bfc0f900c24a12107c581041d0c96332832484cf01ac13346b58d0a1ad2359c6850d651abe34286ae87171a241c546ad8d0a1ab2358c6850d61146e331851a8ad71a1c2b5456d8d0e15b22b7c6870add15a63438568829f01a40a7415580d205520abc06902ad054e034815282a301a40a845218cc6148228ec6630a39146633185188a3f198c28f43238cca0c8a193c665064d0c863328320871b1a241c643898d120e220d2c1dd03490bbe00682ee8eeb05dc97147618cca47723afc06b23591d760068df48eb700346f54735801a374a397c00d1b951cae0068dc28e2f00346dd4713801a36fa388c00d1bb51c2e1708e528e1305b40fe470780d207a40be814e80e34b4c03846fb83d201a40b992648df3168c754417b80d207a40bd814e8def17d415d46f5858e037417446f3a5421cd203cc0d900f11bbe39f82e8884b01b421246e98f7a1d82365c2d100c6077498a86cb24751b3e34a83ca8d971cac402875c8d871d8c3c24417902a1c420c7d23b0502479205ad299031e48dc00680b51bce3dcc7a08e6704de09d420b80611e063b74196822104b61cbc3de86ef25de06e470d86bf8102034c1568041011502d613d80b48c4b0074365872e816b00343458ddb079e021c0db81b9246e00346e98dbb0d7e36cc6db82c700c2078401f862501161ba440b86f5016a12bc6f84625801a0a7c15292671b9d0b9e0178410850b00346eb420b80c2018c72b418f801a063c1058dbf04de3a12105c18f001a082c0c7868b050a09bc1e5428585ce0df40c792c1001a0e9c14282691bad0a160068dd30d0e1a343448dc705760a1230ac06b03d20d0c0a743a7801a3b0a173c18f25824a42144c1e90195) (ReplayFast.packedGroup 6 0x2fc036806900ce00ac01386570c9a1a1c78c92230a6e0e9c4a55381a4a618b29bfc5830a3d4df670c8072a6f70ab40475379901e1a0a9bbc22104b54dd630185e0a6e701b4034865b0c9e14da9b8c65f0ca614da9b7d25324554db61128818a5b70b2c96d536b903648aa9b4c1d504054d9e1c88902a6cb0e441d788eaa6c70b4436653618cd21a8a8e7c5f5239d4d1e1109346a6bf0f6c22c535d8cea4d529adc87b116e09044d35359902207d43e385a69d53006c0038ea8a6af16f42e6413b827a04ec93150cb8db649dc20a4eaf9d5e0232847d31305d93f968478fe502c2432a9aac06d00d213b429953538ed20ffa9a8cff702c63f3a92fc26124be05127efc16121b13f1e03480671faa3f7c0ad8fc69ac71a9c6b18824a69f15dc0d881c8a69b0ebc1e7534b80d601a4180835aa69301ac03483b506a94cd63708777266a10529a3c2c51031205640a825c8217042c08081c8a68b0a749a1c30907154d06169825c9e573cac09b533f883a02cc12e5227899a25be4b787948f0311641ff876b0f013c7e16e8f1e901b0f8c23347198cee1aba376c37d054a1bb40d08005002e489a376c719251e1cec376880d000e022a99ec55d034d489e1619226a677076c07c8144a67313dc99bc3f10cc14cce0b981509d1b15d42308e8c97f715f45fd51d98cca47625fdcbfb041b39646d982e10d6e08340f593318a9a16bc92191b8843b087426e85b4a65b072c74a80ff03694cae26083f108d11f9e35b85470b5e13b43f3852c97f719b45fd53298fba1eca5fdc74d17f54c9e1b383cca64b20243e685cca6471a2434e53218cd619f298fc4ed263b19e4330463d8c7a0c6a98dc5bf0b994c662be85b4a4330d9490b474d8cee0ed495546398c721f442e786350c7a19fc90c831a8c731d34407831b0c7219fa98bc1eb24214c562c293150c7618dc2f692470d454c562c2908325f54c460e581c9009e0272982c78f0fa54c0e33c852ca60317f497fc5bf1eee17b297dc5850ac14be62df87cb0fae17b297bc5fb0b8a17b297ac5f501360af2173c02105cd4bc63e487f4a26f425c87d832d226d4bbe10d83d0a5db01fc0cc52eba36a1a92973c5f90d654b8e32092dd8f46141a967c58309394b362a78530a5971a6c15e52c9873246da962c5bf0b9d4aee3369260a57314f495ac4e50a114ace22985f2a56313bc2b752af8d36072a956c13906694aae35c86b08daf0cd436b867e902719b440946d18da22082409c3350d021b5e36b8812a55316142b152a589ea15ba951c7d9104104fe92c813ea54308d411b8660a533198411b838ea52b021416189c0a523018c11086bca51711a423792898aea3e52942c087095e1df2941c2d103ca4b52095c36f02560c9a1f5c52907d610922cbc59d0b2d438e87191a30b424382871c59d0b46438a940c66f0d4949ee0f580caa4f308ac14a481b9036201a937c4e50ac549b68e0867ea4d71084019524380d2490a796c4f51e5949962df85d2a4b711d42399012a4af3c0c2f752558c5e494e369880ea4a3202439985089d233a4420a5245a0360594800524380da14ba91ec4c30d590ce607680e520310cc61988639067148ee15092c2a46300dc23a808ca45f177c20d522d8aba1162913c2a5244d48a602a8136a44f022c94a92c2a43f076c07c81a09c13011c704521185b2032a8fdc0d900e547de3708072a3e314142a147018a0a1c0403951eb81e603e480147018e02046a8eec49309c1475e08581b49c93392403951d3807201ca8d6c06124d5469602c8032a31b1adc35646f385860ba437992c2a18b0b0c11182a1050d42d629290b383da04140ab4385870a47ea854c5ef214f0e5c842c27f0711420e3da88250f661f742fe85ed1f6718d4351461387520c241c4458d8b1a184c3514fad8732487a7d4c5830136073a5aacb55072a2b0a7d3c5bd0b9d3e8e2f187bf0f953e162de8f849f3b049c7ce4fa1825e3e761b783229f3315e428c4f9589ea15aa4dac5fd0d490e061c089b49f1f13bc3aa4f8989de14627bfc0e709c13dee10b85b29eef17347b9c7c90fc13dc6073809c9ed71ecc3c6847e9e2316142d349b78ae613bc28d43819e2220241c0922b136d3d6e39987cd0b9a18ec2834f5989de147a7a9c30306493d462ba809b0362073279acf350be13d3603f819a9e9313b428d4f458cf2052c1ac4f418cca1a722f8c5fd0be13cf610b83cc9e7315dc7964f358fae1e1a796c1b10ad53c463ef8f109e57160428c4f158b0a159277cc083010e3b3c4d7c4e5133748443d8498790121a021c0c6b9070125b6099851e92a7131c2d24935898e16aa1c0c3810f661f7478a48f9810e02142f848a98c861a7210ac2150412032a3abc1290a350e061c089870eae25b44548e8112a522a645484c10c460b8477c86b091533be4356486d8aa216ba3abc381130e1d5c04180871d9e159c49a84e312a619d42a3852d0b5e1f9e21385188eaf020c04385710af225b47678934870321b43428083010e26bc1c0869d0cca198c32588a9126a266c1c8891711f21f943f487b503623b3c4b643819df2020c04380851e2a1f9c3f287570f6a15dc4b685670c7e1ac41cb83809e2b26bc77c8087010a17c42fc86ac87030e0478a4f27831a07224d8c303071121b643689b09e4b0b6c791c22b052d21b64368f109e37))))) (q (q (q (ReplayFast.packedGroup 6 0xfc42e55427897211a2a12c3bd0cee1ac2a11c3e9097e11a2a10c65f0715260e4c186b0a7734ee4297541f8d0a19d4330541d88de12e42505205a40a159a4b6c57f081e25b2a0dc6691dd950661b38354a82f1f843e4931aa82b031c0a75413805a00bc14e80c908dd504610b91dca81f08447d4540d872231aaa05c6bb2813085c26c9318a80f0e446435405805e009409b54038c1a3542633c39118cd500617b831aa7ff13dc01953fd8df614da9fdc11724c14f8e5df93e317454fe63eb87f0a7ef11042d753f58352072a9f9c6bb0b5e131c31653f18d721ab29f7c7a30fa54fb6334853b1de24f5a9f5d3d9277f4efc41053e98c0648929f3c63f0a114f96404867e93374f5c272853b13354f8e5cb8fed17854cce35c9332a7c320243415333875e4cca9efc397033a0e2a4d7c9af27ad4f763ef93db8fe618b29ecc66f0c061a8a1ddc3bb06b1334e2c28cd29abb16146ae53d789ca4bea9eac4f90cc14f4e2728ecf240e141a9e8cf5b10114f3e6c185851ac938ce7198198a79b045c50b481b90361a029e5c5fd0db14f262fe9224a78f102c25053c589b603ba9e1c5f10bfa4f063ee88230d494efe405922aa77b0c648e153bb8fb21f829dac60325014e160f380caa7072024915537b86d20d527b9cf730b9d4dd629c853b27054cf633491c2a66b3c0c2f853339d521aca996c39118b14c7e1cb83cea62b19a43368b3ea50714ec5c4524ba42a46c459f522f8f8e1f92913c53b0a7a27f290cc0db244d47762be932c8ddb0b1c3764fad8ce23eb2709c1d91c25399e0ee8e668df3036c37c481d81a620728e7c4c1251544be3379374a22f036c99a4d0781c2341a826c06325051c2606b87088b2f12a42cb48ed81a623b281ac04126f53fb62fe93149f7f077c99e4f2d8cc64c7a78fc1e302893a2e07391dc9ca712d49174e1f81aa387a4e4c6b70b65270e06a8e529007037c4014801895a20023fec1e50ff924fe2bb893e923715cc48d4459894a11624cbc03f2709263e2c191ce922707a499947e78cea1f9a480c1f11e3d21de16f826690db15dc7964869820a3a2a3f5c0cf0fd51c6635c87188f8b049c90c4747922625dc04e40ab80a2095204fc7c510a2021c04089bb120221b482688770102021c434809f000602ac054829f134a40d448b82ed0fca1d043a3878f065e1e6423e807509a23efc2ce844d2095262e10983ce92ef008c0128965852e0324234495b8bbe2052480c8510f8a21b44dd890110ed24fe0d8856c920321a404f8003015602a40438081010a0a7c15a89a5225e445c48b87e505da1e3c3a0874708fa0cbc3cc807509a23fb42ce844d225921b642887c510d9228e0d8856b0cbe0e3a436c9bb10d211c434d8693010e02044d289170fca1e3c23f847d07f6131c49f886d131e0e444518901123625dc2358585098227241d786b290db1a6c349886c922702ec05e8297006211a2451c9bb10d21a6c04180870102269448b87e50f1e1ed423f856507ea0fec4bb893f09de14642a4895a8fd313242d247c590a2228c434891313163c6c3c387ad12ca1f1434d8083010e24ec76789731e5a255a3e2c8a310d23c6c3c689650f8a1e1c3d684c90d36020c04387e91236270c78a897292cb0e4447e485587220e5442a47e98d361a4c1d789650d6207d432886530b561fa429c81b70a35260e329838892cb0ebc4a7c693079d244e428869b0d263dec451854d12ad228e434869b0d26020c04380811146253c3f087e510161e3c3da8f1b08fe11f41fa84c713060fec4898997125e492c28c84e309de159c4b2524b8a7248544c9494f810e021448b85f11355228e1c888690d26021c0408085114617cc3f2878f1e3611f4263891311e20ebc3588675129d260e4c18eb3842e4c6248dc1b12731244e34d86932495231e32987e8914717141c048699146244c2fa839510d121de1ca887691471a4c1ca93b50bea246c48b87e1101624841c8867f245619b44518eb3118d4ed643989170fc2202c43e93b18cfe19ac1c0492586120d5a451c8e5075e2492428d3b111464ed4428888aa76b4eec4518087010211f43c387d727694eee45188b5277a222c26493bb11394ef69d888518bea214445789170b7e1f8415587c90b9d4eee263869b0d2616bc2a68894a3a3109c8e893b9a6061bea9dbc4d90b5d4ed648b88aea767152428c53b1916a0e0445780870bf64ec497b4719876a1c629d8c7df0fe618ba9d7c54f0a5d4eb631992530d054eae0b380391d114ea6181838aa74f0f5420c4e3382aa38cc0cd53a585421bd2754c4c105b6188a40acea910294e8e33a84f50a594e861fd9264a73f3e9c2e785bf19894e7668483fb198d1fe601b87f8a7370884168825aa73313bc2b55397872231e236cc6690db111661eb847308b147e611891f8a72b4a8414e5339820a1cb28fdc03923f53cae01283e326720c04795461f8452099a057c0af0c3d3e8e2de8fa70c063e8a9c9c2110d720f329c8c4790086035425383d51c761dcc96887690f2a0ffc29e84cca64b19ac2de93250cfd4e3e493853b12994d062ef9340a71b030c0608622a717160c0e7538989ca141a36cc6d90d454a56394825a8e774b0c39d9294a2df45e48b785e922454e1e0f181409baf375c38e538581a202329c1d24312b9488e2c08f488caf11dc04643a78186) (ReplayFast.packedGroup 6 0x1cee161873aa91b52eca465557872a2de2a46d48d2ad2555aab6cb0b2acf0e545d1548da972231c0d895672ada14ecab49573292616fca4684e528c20e5454f54618cda5182ab9c53b2972231c0d883af0d72538c5c28b7d0b7e13944c395718fbe1ffc17a83892adf1acc13f85f90bdd55b6ab4956ba9de2e22ab3d5692ace2daaa5cc3af0cee52e41b48f76aad30ebc18189b12a3e08ac8f35567872a2b4aab2c67d2ac7470496255618a7e290aaa0c67d10121f3439992c52a821422aafc53b0a7a281a4c5c98b01954fbe9f79264aabb0e545cd52eba5d61fc2aadc6210f76164aaacc39517413dde1848f771249555ea3c8b7eaaab51745c654cb805a532aaa9c7af0ac5554636487cb2589553e5c0954d872a2ba257bcaf7171d521658a8395175d42a68598153005a0c448f64e0b80aa382a318c5851fda17f422886a9215218c440f84c70f9a521424c554b84220f42aa4d48d16f954f6a9e839529bd551e1fa954588a212624b2c38f071647b40148965075a06c48fe92112a87118449f53f9aa72491c35453bba7f24eeca3753f997820e5459353bb8b7e4fe41ca8b1d155a19cc2fd82f7277654e29fcca97176e17ec7b993f92a713ece7d985eeaa83044411d8324aa7f14f49e9544f8b0a16fc2fe86a9289e1a8a7b9c5bf0c5e0a8c1558f732a71347e2c28d1eaa7b1614572553b8b0a29029e0d3c12a7316fc2f74a6f8c1a29ba94cc689253247b24b2c577036225942b65537891a072aa9ac395162154ce0bb817d039154c620494a2aa5f11842b6552d884614ba774c4d31dd14ca676793290bd954ae2118622a897142c9f7931aa56316040d892b088f7114c23d53d388a60fec9c493d30f4206743ee944b071d54a61f68424aa4f0fec9c493ef0ba95426011802d2a1154960e481cb2a47013c09b54b78d1252daa90c1bd0645547e1d789b1052e547616d951b8d721acaa8cc10902a5545e27b842107e5545627b8660aa2712e423555118bfa5272a87d50f25513bb62c286690a763bb43d888212552486ca87c19d072e4ea2a86c45107ea125aa85d23f0ee5519ea3392a8aa1304dca6b55078f621e7c9c447fb8f8e1feaa82c45325ed519e3da94669e4f064479350a98fe61fc43ef91b50d461aa431a90a8aa0717f433886a2aa03309458f8acd099247ca929c5c924a64c82a4cc19d2931530608b92b8918f231ca60478d84461b1439b92c283431e343d0401d83424a3c00e51f3a3e61a02a6bc1c929ae0732a7fc4e5237553f626494fb8bfa18b2954c4e52551495e92b867ea9f30e5456b54f799f2150451f54f58bfa46daa79c2f70cda0ccaa78d4c907110a4e01482390526032aa77c39515e13086334866d0cd63082a76d431075206a40a88354a9d72ef42c28b92841f1604094820f257a0732a74c6531e0d539e2c085390a4204a4a6e8b88a9cb17142fd85eea9c719b459854e19716537e2c28b7ca9bb2dfca6dc54113dd53668f681c9039a008ca6bc21301394f8e5dd8b9716ce114c9f154d5a9920e2aa69c58129a352d428d54cf8d720ebca66c211079d532e0d691eca973525c0d69497297206a40a854c9861e0c440195415a3d211aca0a8536a98f231c78354c58d724d32a61ca4708a62882a0ed41d093d530635c83af24060e34a5fc2db0d5d52f61f98032a97719d478354b986120ef433b8f7706bd52de1c491ff0cc152d63288f078d723c1aa59c3e308d152c63348b070d02201c1ca91b5161252be2fe9360a95b114c7f68395164952ae2768581276552a62298feca94f0e545855381a7024852940c5c50c1a42a4940544f8c6e0e5c2f7856304fe513aa52c4ed2765528e2c081290aa61482a3bc12928ed52860ce91baa93f138c28c549da4aa48aa2e4c6030c5916362fe8671245646dc404880f100e0e7c1d087df0da646d42f885ed0c5e18b42c685c901c21ceaa4dc19d0acd50e61d486130cf250e2a4cc1f50391525e18483bd0715525618483bd071150ee30983a92875524e1ca8aeca8930f8c2365333a6661ae4a244c258cd219b461254919c7a2bb231cc1110c71523e0a78536a91b0e54572548b8b0a3462a44c5851a593dde8fc838892ef16fc7bb8976a3db0e3c8f6838aa90f470433e548587ea4992a41c5530a3552062c287b110423c549efd3df243551fe3068977248e4a02a3ec39515c551ee8f99214a4db49b498d52dda6361f4e96e87d2a8f30e5457354778422073aa3ac2f717b151ce08b8508960f0e54583547195f60e545c9546f977a51b61ca8b22a8d70e5459054698d12471aa33c82528cb183433786a2a8c70e54589546185ee517e3ff8986a8bb0e5457a545b87f63d6a57bc39515ed516627285bf0cd24f5c2c287b10f661ed43ec87dd104a0bd476e90a72435515e1538edca8ab0e545945453872a2c32a28c3951601513e0ce838ca89b14ec606544b84fe3b72a24c3af130550aea1587d2a88f1efc40354458b7a19ac8e1544385ee19cc364544189ea4c0aa1fcb21287b0e545dd543ba3f22492a1cd1f906ce2492982cbc30c1a2ed22e9c47f260a174aa1bc66b0cfd50d656e839516e9228e2bb88a2a66f0fbc99b54338a7634924bbc5c50c1a17b24b2c96512ee1d1c0d881cb039a084409b543186120ea41c5542f89c61422a16c6510ad52596016802f12c950ae3d1850ca853)) (q (ReplayFast.packedGroup 6 0x28c67bb943905fa3ddc4368b930c72198c2768ed31732152c4f8874716664eec8e546399eee21b43a382fd02765154a6985390a8214ec5188ad5042209041b9807f0c72066aa69c2fd1eee21b4a388747027619a417e8f7728aa21b41ca868115f3202440387df236a4a0457c54b7858e51be0709234a8ab21b45b6853b10da2e4c90a93bb9012201c3ef91b525022e427bbc2fd1eee246caa4530586ce50ea96ec12929a53dde17e95490e8e04ec17e81b1071e3ddc96e839516794b761ca8aed0aee09fc0d88c05980a48527bbc1b104fe3ddc94cd28316d53dde2bb8669170a1a04602c8090fbe3b74228856c967b14ec569474785fa0a4c60292dd2872198c2768ed31eee16143a38b3d033a0e542c28b21155616fc338929904fe0e241cb86a7103e1ebc78a84531c7a2b3a94cc585248e2c9259ec38b071e4a641cb827f0cce1a9c40f83950fbe2c8458d860d2a711d1e33184ed1da63ddc2c28bbb167a19c4982819d0e8e09fc1c483970d4e207c3d78f1508a638f45b347478b0a1d1a982cbbb07160e3c1cb827f260a4fe23a3cbbb167a16fc3a352dd85fa55aa7bbd45517853b4e1d78675296e1ad2602c29305fa246c35ed57515fd0bf65f7829302760bf4334853b1dda185c7868f9d0d7a294c60291cb10121ccc8f3836d04760c8c08885090c76470a5f7c1351da529de2a08a409407499422987cb0f5a1592463c5491e911e86129824d0e5246bc202851e8e53093412980328d7b14ec15346178cd206c43fb832502221a044048733118e142217ec13b05262ba47ce8f0d05fa339c49b893b14722fbc2c2854123962024403881110161ebc8da87c72902486c9b085a70b4a0e5c1cf83a10956037c9d492e10dfa067492687630ac613a417fc45b099211cc992861685fb2ba4149813b05fa150415342fd9e1a3e745188a030b0a479c11d92c50f9646d4a818a3a854f19a43d0413b85261e8c7bb8a77277604ec153943915e50a9e09d839528722e2a09dd46f0a7616fca3e8395173222ec45f8b3f249613943368809101e201c40892dd0d92559439987df0da61d4438783f907fa0bf417f82ab054e142436086bd2a722f0436e87290dfe17fc30085fb0c66132c03a825d023204ec970816f03ae0cc2a3ecb0109ca49429ddca7703620e3c3d18f3909c609fc0d894312775494654b9461155929de3d18f7705262ba47868f9d24a2359c6128a7724c354fc93052519e1a14ec2df9251254b302c336863123853dde14987a31eee51f45bd4f779a223e747868a3f17ea150468cc66d0f435594318c23b23cd0a4e1498b130c620c0cabe4631852634045898d750f46366c3188d572afa16146c98f9d1e1a29a460d950f0f364ae408883250fee067495487b5104a540c6cb463185262c4c68c957c85270a4c58587a12acd0a4e3d086310f460a4c5948a95164216fc7bb865f06122aac79c8aff09ca547c3d887e11042513c5924f7796422ca47bb8aff09ca1614952819d25521ecc3da87dd104a4a0458d551f85ee19c43ec52a5a8620e2c555839705ee19c4951920e9eef21b457842938c621e843d1829306120bd432f8f77072a2eec59e85bf0ce23ce45cb84e50fb21ec43f08821289e2efa149c6310f421e8c149943d1eee16fc952839528620674309827f172e4aa43d987dd260a17ba952cf77072a2cf45cb8585254a067495487b5104a540c5df52a58b0a16fc1c7827f0e8f491c5df4293872a06c41c791f923da1fdc2bb82932a1208440e58b890e8e4a92149c1b1071e08dc1c583ad23fa550c1494f77872a2f0a3d0c7a30f42361c6c18b0b29da36223d0c3030c621e8c7ce8d191e1a1e845948aab13ca547c57f4f0d86063e74a658f768f4318c468c83031f3a1e8c3d08f0d1aca308c53a951faa1e1e6caa3550f8b0a46d43d6950f241d3c363d186311a321e841818f9d2a3e161478687f7033a4aa43d887b50f3e2094a909547a57254fe0888ed2aa43281ca818a78aa3f1e8c3188d190f4235a4a76c5fd1ee51e861818dad1ada479c3fb87a11da60c7c95dc1b707911e860d4823b06063e7453e953f19a2272c1d58ee90f423b4e1b683228f4306742c181bd1da61e843cd87d10f5a4994aa38ece9da7044409392b914f92fce2c292a91da6483a318cae12aae33dc3d18d170606532c7ce8d1919d618c45f98f778c260ea41b091f91eee19e4a7646318b0a343c2df8ae1257618c41cb89b104fe344c923c5fd2a06491c2f74631833a1614181920f103e1ebc78a84531932160c68985fd27f20a9c151863106da548295dc5850606343c9d4838f072e09fc9fc85fd1a2534661818ae983621fdc8f348c789c63ce23d1d48d2af61e8c5818cef2aba0c0c46383af1f3a06c44d88a591a96547c1158761064a0d8408892bb18191e8eabd948d118e06c4abf87a31a3252ec5744d19a9760e545c047a38a760ebc33283031362547c1158237064a044468c87a310221a043338f069a33142427184e5283e3462ac0c39516e155fea4694bb19ad55eea46957aaafb0e545d6557ba97634d2abcd29b099955de07086f2aaeb0e545cb47658eca1b9a928c4e524a208ecab153798fa24de2391d29104421c8a778cef124dd494629d8303064a04449288682aae70a84a9c4f739ee61fcc3e687df258a0a9ca9c5417a82e54e2ab1d5630d05) (q (ReplayFast.packedGroup 6 0x49b42d2823d0486132440b4a5d8b0229742c2889710cb15244324a5d978216fca76924b17322cfc404866d0fbe1ffcab2855b28ad280e153813b06061e8c501853b150a28c68d08b7a94071e8c4ef82a702760c2418182f514062a245988a96940716fc50185bf17322cfc5bd84e50cda1ffc404924a940719a4a7686810cd220243ff8b7709ca2e524efc86d041d25de55693cb155122c62c088918a724d54432c51b0a3204cc31cc4050065083e153813b0ca6197c79c8f070c720e54572820f15e616149e58aee8d8b51f4571463982760c0c32f8f390ca63c1ca7082a716fa22447bb8b8a85fb1394a2f420f841e2bca153c63905fa0a9c149839515fe0eb45948e3d295a2b3a31cc13b06060bf41538293075a38f49f143ada9d204ea17ec91b05250a9e578813b06060e545c4413b82760a9c583863928720bf4331863909da3b4c1d685bf0276246c2c082a7072a21844328af515462c3433682f7245649b4404880707ea1f343ef87ff0ea2146427484eb0a721b142ad94b08c7304ec5738395054d0eb6153813b294d0bf6153813b160e0eb417e85bf05261e8c153813b28a619a431c94f928ba13941ca943915460bdc43fc7ff270518e68d994ed15cd0eb617e8539052604eca6581b110da0e2ca188639075a055c17fc21106e64bb217ec2fd0b7e0a4c153813b28f253e418983952aaa1394a1c946115450bf63d18f3909c60a4c09d81b128620e3c13f85770b7e0a9ca308c0518290a9e09d82a705fa2fbc5cf42fd854e160417f813b10fe246c5c682fd0a722dfc276851907ea2e7471e897708a62d7217ec13b10fe0bf417f86690d02202440387df236a4a045ce487f97de0a9e17e82ff0cd204ec1538b9f19e63e7452e8ae924c23532153c2a710fd22060d8838a90ff04ec54582ff29da2e82153c2fd05fe04ec1538f9d10fe0db4190823b258a1f2c8da87d7250233c429f94ed14bd21fe56b853f13b518e6ab08cd4854f0bf415382fe864b0fd4a4f42ff85fe14e417e813b064a16045f78ba50c721e8627685190e8f0fd49928b9c8c73533ca6e432585fe0bf409d87a319f22e9429f8f9d14c50bfe09d94cb064a2e7c4c48d85291a160417f4325827618e4192866309da2fbc7698ba48c7304ec1928bef16fd116e203851e864b16fc17e813b0f462e948f3823b14610bfe09a87a106490bf609d8ba302760a4c09a83250b022644a6587a082771d1c17f82fd0a8214ec09d839515da27842a58adc82771d1c17e853b0a8214e417f8639027616141ca820f08b6152c56f8737a77e52ba22dc9d50b0213b439b420f8b0a15042ac8b3d13ae528c094953107ea083c2028ac508da06742298a03063241ea09dc74705fa150429c82ff027616041ca845b09da152c39bc51907ea4c944ef445b95e6533c4eb42fd85fe18e43a382fd0e6e1614a49839508b6152c7788adc88b70e5443788730b0a19a434f89e10d02201c408880b116246d43e3948109d2486c35185a50b4e12ac16a80df03ee1bf4a1c86c308b611c4a80473785fa0bfc09d8663292613b4769946c85fb0bfc31c874705fa16149e58457872a19a43408809100e1f7c8da928116310bf617f86390e8e0bf409d866308ae13b42a58ed3072a279ca1c866309da3b4c440887f0b7e2ab492891cb09d213ac40488070f9a1f7c3a886c508a638f456846c58b7e0dd42f68edd04fe0b3c1c4839729e6089496187370d8e1b1496d82451f4d115e17f8457072a533c57944578b7e0bfc3a3839515e60ebca5c838913ae2a7c13f91cb10121f7c2f78aeb0bf62bba17fc74705fa0bfc2a0853b08ae2e144fc854b16e9115e31c84570b0a1d1c17e82ff0a8214ec59985391122438c2a591a1a9da2dda871c9ed0b0213b471e851913d60fd4229897713ed224629c85592532536ca738581042204a4a988405081a073c5ac846d1ee2114c87191a088af1d1c17f854105fa04ec331845709da152c76989fe88af14e4a6d92dd17150bfe31c874705fa115c5c288910b0a0bfc4fc854b16ea3bc690a876389ca22c217fc5850cd222ac45788b5100e204440588b1236a1f1ca4084e924361a8c2d385a5094a0b540fc81f70dfa1b0c3b182fe916b472ca1c8b389163202440387af236a4f7c2b1489185fa115c5c2813b11622ef222bc4570c721d1c17e8891116a2cc62c293cb152522d617e813b152e22c633184ed1da5224622b82fd150d115e31c874705fa115c448854b26f208442a58b8b0d720ebc1b983cc912318e43a382fd112216149e58b87287216149e58b3b0b0a4f2c4fd91cb1012201c3ef91b525022eca448c2fd112250e4a5c8b8a9123115c33182fd112213b47698bc11ee622562fd8bb691230bf459882fd0e8e538c5c582fd0e8e18e422b85810cc616fc35c83af26460e24448889513de17dca8e91cb08e20a5c4048a3124da087cab88243102d115e31c874705fa1e8c09d858527963bc4a1c8b3b0b0a4f2c5bb88b5116251649e984572496202440388110f5e46d43e392a92436169c2d281d3073e037c96f53798b0a3dde9e58b869de318e43a3813b0b0a4f2c17e8b8696672a1c542854b139d2be640d839707160674778481b8cd2206a31ccf7710da0bf4a388f77287218e2518d3790b9d18e65188f7710da18e433184ed1da6152c3a39451072a2a844ec8af92395) (ReplayFast.packedGroup 6 0x159e98f93c888af22d4336956910fe115a08ad1e706da08ec3fb83cf064618e40ce81a9075606f41fa81150acd115e3368f0d0b7e115c33e9565254a21bc40485fd0bcd115e00e86bb042e25d422b48b59e1a007435d88b515be2a748d8880f0da625dc57185fd0c5a131c75949778c2e2b4a45acf0d2ad234645f894ed17e9115e8f387f7079e06a41d58456915f429ca9c48aba83630a2448caa1155a19a443fc4e52a8121be2fe9255242921961fa93248bbb1774325801d0afa1a242f585f71db1218e2a6930890bb06c4a9b856e8bbb00742be868910ba177435d8b210bee3d04a1e4617875e39622eec01d0c2e217443685dd0d7615f434485f71e821af49e98acf072a2d9a2eec61710ba0074436857d0d12343c64c8ceb08a6177435d854d09ae17dc2358f9f0d39218635b85ae90bb185c3d1801c908b1f349ed47a389b2177635d82170afa177231cd3ef2711185e2f58cdd0c2e350465293d31a41185e00e85eb0d76085c2be81b10fee47b4a6c81cb00463dc41e885b9031a479ca8445eba81600722f3c7df2ae5170e9268792822b0454aa2458d8b7e090417b95508ab7007426ec6b7042e4d3222bc1151d650bae26c82ea877f139456943ad89ca3372187cd5f041f17ec7b9413b877e52fc1c4411589ba1354065401d803a0454581820f02750a4e2c0851a827704ec00e811516060a4caae85810a7204d47a48d24852704ec00e8115160635d4677853f14b23e74aae413b803a0454581820f003a0454581955d17de007408a8b030276083e181955c8277007408a8b032aba007408a8cef0276352c6ba87a31aee19a47ce926114b104ee00e81151aea1e8c6bb8cef16060a4caae4115803a04546c9813b0a76150467e8d310a96299209dc01d022a2c3c09d820f06062fba107c01d022a364c3d18d9519fa2c3c107801d022a364c3d18d9519fa2c3c09d82938606185a107cd531dda04ee1ca8ba8822b04ec329865f075a083c2c081150a723d2428c935502661014a64411588ae04ec1818115003a2bdc18794850b0a0a4a187d4e902750a4ea4286690d02201c8da94af2a6a2eaa107c13b06060bd408a801d0f46521422b830f15ee0a4c2c284e5041d115e43683ad803a04ec181954e841f19a434093ed1012201c3ef87ff236a17ac2f38fb28277083c09d8115003a156c2a583ad003a045409d891b041e2bdc2ad866309da3b4ca4285850cd21a0440391b5295e115c5d5455b841e0074aa7420f97de04ee2ad94390ab621b43d18115003a04eca42830f15ee16143348af9052504ee2ad886d0f46045400e820f0b1a04ec7ce8eed0b0a28d48e58807236a52bc67f413b9f3a156c436801d022a04ec40487a3041e16343ef8807236a4a046a845c1aa7e14222c6c1150cda00743d1855b10da3e746818d5924c229aa2adc7a3003a156c2c68f0d290a522ca18819d15ee55345b89467174d163600e954f0f46156c00e8115047a3e741078557215234dca4590b90b1a483c410880b0276472c7768a348b1b0e5c19689b123f244522adc01d15d2553a1d6c54113ba0e544fa430f8a760a4eac08ad884871504522423da866335a107cbeb18023bb460e413b9802472c5284115803a2c4cabe830317de0a4a00ec13b0606007408a8b07173d045600e813b06220c3c32f820f0b0208f429c851b0a3204cc08a839510c618e211ec115075a08f400e813b06120dd4121839510c22a8c57a8b0d16120a9e2df94612796156c2c64115875a045211ec01d02760c0cab6420f841e0a4c3d1801d02760c2417a82430b7e0e5456b8aa315ea2c3433684e510fd083e3d18115803a04ec1818a8b174a53b4aac401d82760c44187865f041e00742c081150a72146c28c8129026608f42a08405108a532211ec9bd0c71045609d820f003a0454153823d06120eb41ca8afb16461614a489500854f0454107946a822b0074107813b06062eec1d6824329d604542a589f9116a20443e38bb90b4a38f42648b62822b0c0c5c2401d841e04ec1818293003a14eca1a401d82760c24149820f0f4630941ba82a704860e5457d8b2310e621bc56e8aa709ca1614a3086810b82170c40488070e661ebc8da93890a124aa490d83fd022a0072153c13b06120a4c10787a3184a0c0c17a8375115e22ac5de8b7504862e4ca7584e52496202440387330f5e1ffc7ad91b50a124aa42e085c307fa486c07a801d83ba0072121c13b047b197c79c420f82760c24188830f0ca6197c153820f13be08f4121858111223c1c1ca89770cd21a0440391b510ba1614537936090bb160442e886492ef1604556866d24da0fd49d94243847a277c153813b06121e8c121853b072a2b8c56a8a9d0b0a2b7c9df950284871e8c11e89df054e16fc09d830906060e543628243154216144bb48b195422a749fd89d0848716fca30824315fa139456f42438cd21a0440487df122e201c8da880f0da61ebc2fe93cb289e4f24a4e862d0b12162c42d839f28dd08f6107813b06220c3c329865f140622c409d830306120a9c10789df14060eb411e8a89152e29fc2c293cb048508f61d6820f1406277c153813b06120c0c188830f05ea197c52e823d17822cec121cb950486201c8da94651765090e2a584ff23961524871423d8b7e53b492588bf173222ec59f8809102219b43ff87c72aca)))) (q (q (ReplayFast.packedGroup 6 0x169c25580df03ae48e2443c83d12c216144a545d98bb2152492145d98bb2490a416c2110ec70dcc0cc45d98cea19e43338763136622dc46e82f7107a272c4a0806d00d6009c00f854f109204dc9b385d910da25e22ecc1170b0a5304272906520ea17643cd47638a7219d433c86670ca620f4416888f117a229c340888710da225c2c28762910f1a0440391b5117a22144438399276a22ca416c6790cce226c465854f105a4fec467839110da230a44dc6670a7220f434088d11136239c4ba854f10121ccc49e94c1108d239e436839111fd2346499854f10864fec4b5839110da23da44dc6670a7220f43408807236a19d444d89470c064f64964858511ce21b4494489b8cce20f433a8391072a153c44d8909109e21b49fd897c9137199c29c8681100e46d440786d30fb620243ef805d27d24f640f28585223225c443688fa907b26444a68985131a260444d883d0cf219d446889950c0648ac4b291b72592202440781e50fbe1f6c3698395131120f64c8894d23ce13b449689850cd6260444d84f512c64fec41e806900ce0dcc2a78211033126064c086531302197c8f3c94d00da01a429b498193222614335867f10121f348f3898104763e9a90dc67500da01a48f6c4f50a6d0d8e33c836326950d6e32e864f06b5477618091e69c3700ec9488e1aa397110428f51a1aa7208ec13f82ba931301744c491198c0619ac97b85c50bde1724a4e84af0bc60894070873aa22f0b6c95093448c4b0884312939a9f4719bc7d15035894e445a683c2c91a0d056e0ad91189463026c518456f8aee15ba7c4c5752a5d3ace35d8eb29e57034c81a49d18ae23e52489c57713a11f9e2b98f88893703f448943ef8af21f9a141c3ef1e55063e141818e8933126c34d8498941f177c5079340a233075462d50eb80e6001c12e4e9182c2445c8ef87ef0032001474845b58d6e15c42da50e98aa216ca871c2170d6e0f4286cc307064542b62308568a1530ee41db80caa11341b47fb815d214141ee2c2920ea0bb024c15f4b21895e15749af4aed95da2c8281bc0e301391bb606986ec838f071c85981929d2b085c74a503189ca142a815c4ef09e606d27eec32d21493f560f381b49fa7073c0e580ff24513f1602b81369f6752246904f9d973a00ca7bbc033035a53527a4c4f707e53c6633c95149e1b541c9eb4ef18a823242776d121227e0a9481f4e778d0e39da769ced3223240dc15490ea9da73b4c15082ad20613b4e81582a521d139de5768e6693a306bc4e84e6789ea4c7271fc1ed02a1387e0218e1e9b9f0c0c1914d9d83da04140a74c0783de06d217ecd2105fa35021d3c3a70396073c60380ff1b3a015c05a8d4d87c600ca55bc39507222ada68cc39307222a5a612cc2520ba3f140b0905699a70b5435085a70b4a075c06f81fb0e3a1c6c38f929d19a601840a080110ef9334e85691171fa9316e0798140985314ec5054c25984a3f4c0b39088984b056c0ae8fdc981712bc73b4c07806200b434381b524d2031c78c80b4980b0fbc2334c0186b60d5c0f8815097df1f14180835d86ba0d525cec4fd0aee280c2b58469035e08ba1d6c3ad1a412e360d5856a8fdb42847fb913f22121fb486b4b7d81ea399a59fc4ef14052cce1ad8b3182121982590c67927a92c660918032960f0c14183803295db0c2c5764b0180a6373a57dc33d0cc12be629385230cc12bd605d80bd0c512bce27a8a0295df2c2c2c28afe95db0c340194aeba2163fe48a090a30fda436237cc16d0df12ba66698cd495bb19e427c830d0cc12b562c091af0066049428d4acd8cf24872554c09b259d2a9e093832695474c0c33c8a9f8cbe0d5a54dd53b148529763a9882094a3040408186609463160c2db4a038aee15a217cc2f905ee2f2a4efc0930395085610a80cb012647724e8c4fd0ad526c633f922b12ef19ac69e45d98bb21b224b2d3bf26c122d61d58e3e916300742be81150a721aec9db48af915e26d2455ccd90a7e291a448cad30a7e275a08ac115003a154400e885d8afa1aec7bd48578cd2351a3fbc6690cda30a2362d0b3039118e62be840909b214842f58693094206fc2d845eb8afa16ba2eec27f0bb915be0d8856e8bcf0ab43fc45dd88a217ca2b3c23b04f9156e2df85ec88af130462d42fd88a6329208ac87f022a177417e855b184a19f440494350bd63d6c1fd8acd072a2d8a17ec01d0d7615f43448f41281617da153cc210cf90456344801d0afa1aec08a864b0d3a0c2418182f50cbe16fc10b85dd06ea17dc42e85e7054e159c36284570cd20bf22b3c6bb042e159c1ca84e508e216fc3fb866928bd179e35d934c822b04542f385bf003a1aec10b85dd0afa0dd431c887f054e215ca3e84570cd24f4c272889128c22a6c17588b091231aeca048a8290af0dd42f3887f054e007435d82170ace4f4c1ca87f729da502c5b247f78d7650245b44567872a2e542b38b98854f16fc3fb8ad515be215c5428a9d054e1b1243fc01d0d76085c431c3a9264d1fde1ca8a308c73007435d85dd075e0e2413f868310121f7c97395388bcf06c44b2411595d23c3400e857d0d121aec7a082170bba17dc45a81152ad2115c44884e50cda550222bcafd0ace2c0208ac8b51e1a007435d82170afa115cab485e709ca18e446d88ab0f62045231cd4ed10c62ffa2f3cc071816) (ReplayFast.packedGroup 6 0x18bc1ca8db381c20ba251bc5390c8619943249227146e22dc5c48bad174621845df8bb5178616f433786030b9a1f2c3df94590bc128de332853f28aa27d2493d3ed0a72198c3328927146e27b45b58b7916e215045b7886116f62ddc6d98b72946f4fb43318e59146a28f44e48a369cb3396433185390c8619240b5854119ba514c13d82770632371272cd45f0cc633c43318cef0b7a33dc33593bc924f198c9ef89269b6716f4a2e922a93930c64a2248618d3239646d9886113920b84a0d8e72a8bf14e434c86911ef5517640787db0c8619248979459882614b2a2bce591b6621844e483b7077239caa2ac66513fa4c944fb54539baa10e4296544f844250f6162825ca87309dc6ea54358c1e01daa19c48b08213abe06a88cf08ea3abaa17c0db25f9508623a9218a837190c32481e90a614cc634c869128360824998541b8d321a442d9540999e2150451b424193fa090453453ef8a7614fc52d4a5f8a7614fc52f53ed80fe044429c93e386e608440cd53df8c861924034806d0a654f7632186490a594f6e29f8a44a7af108c29653d5822e29e254dca9b1499495e2e285fb24ad3dfe2fd8f7f25ed39c63318e7094a3294401953d38d720ebc1e553cb9eb6261a9dfc291071d4eee2fc871895db2bb401953b78cea1ac29d9c4f518094e6601b932ea117076c0e981df21153f4602f8fd09fb7036406e80e11fb53f4603080651fa13f2e0ed81d31f9508062d08200a6c3017c06c82c30c4100a60188029004653c2967d2cf260d40de2c2936099a71604669404b809640da9c6c0511ee14dee02b8518a6f317f42f75375a4d254e29b2c0ff020615aa9acc5810a3d4d4616d8e72a69b1a640e45345930a29f254fc651153d256e25a895aa64f033c03a531f8d6202ba98ec6b921521ac2507c4b5141d4c2625a8221141f0f545074ff3a6a205b40b090a09f9b3f340b6816121353f367e681631fe54bc607c8140a5db03e40d152df8e3a4b7696888cea5a74a8414a4dd79bae08126e3c1d51b8d43a62bc90e8848f0e4412352cfa6260ba2952c3db095a1072951c4b929654a665498391157d40960428083204949a611182a10de549862f488eca4a3021416182a12469492e3b786f09c2f037c70b4e3f820a38fa91cc04d026d487625f83e908493b0e761841d002a206600d8818a42f12dc25585a4866f01840318336a3cf15c42b546098c12162435151a182ee466607e8152a23307c40aa48b5916a0f2a847c0d9211e01d288ac4a5099d0486583803302420c8a85cc12f0aa6147283fcd9d0a6d41d695186a6a0bf04d44db49dba0be276c29d89d4a0cb2b84585853d13c9417e2a0853f15ad41664488af09fff180c9644fdf8c5a4bc42e64fc78bfa49b42ad8f7f88e618b274bc57f0941393e0f284a91d2d334e8d7851898b712a40f294b6932b0ecc1e448238fb6208a4c8c5fd12d526364c28989872e0f2a4c2d3b50abe3e9a4c0c36912fb08441e4497586c2485a4b8c0e1095248d24b5c5bf0fa21f748d085ce92c74f742f6496180b235324aec4871efd25663e687330baa255618c850a8da319c4368920e929b12ec296494b851e00724a3c1e701da4a7a496c1e318b523ee2598e3a91d70b5c06548cf895a232e1ed8414917b11dc727489b8b3e0764384470180721c02449c50507fd223e2b99398910f017435c85d90d624d944494827853e022a02ec95d113614e4449805d0222258490a83911012201c39991b5104e221c4ac94af12a9209e475891b128e50bc493405d91362574449882712c220f429c805d119622f40ac92150db2206c40887c7111d22f641e8539107222f49ac92149197221c465855709de233a465c577042207240d888ca917b01a47e388bd20be058482c48bd82ba059c845489b92ba2584496921510121ccc44d8893117a221c4db892711f620e408b83910a12138c4a348fb80d2019c47d48bd80da01ac03480672332445485c8fff20fe1b6440d88bd096a106c07981e102ba1ddc8ef8140925b257441e889b00d2019c2a0883911f708440ca489b91362582473cf39119b06c4a10489b804e007c44d813702b220f40888893124e23344ae853b0cd21a0440488cf0e6650ba466c83d00da01a40338887129613949ba895d23321424334899b0f361ccc25691b50f821a9c66993609137176441e806b11ce221c449895d11f623344a6892d1136442a4a6c81b0a82258a496c8fb119a25342a08373107123ee035806911f624b41cb835f0612232a496c81b0a820da441c48fb80d601a41aa839726d5239e27788cf1125230e12c85e2912f428c7ef8ff88bb3176447d8961125a25ac2ec88fb11ce230c41e88970cce017441388390d02206c36c881105aa1f1c2d385a503ee07e4255862125e619ec1948391074524b64b585d911f6239c44b892d119a0dcc03580692146442c1968970925b24b41cb8971903625824b5c5d9112e20f43288539271e150441c87578b021d5a4b1c129107125360358069222a0cb485c49479e7223aa496c06b00d24dea47dc8c30bb223ea494c1d512134b4c98548e79186176447d88e691ff1604094948291f71ae41c888eb075e4e3435948e79186176446585d9110e23463288f38919f3ce4465c39111d5230e2ec8892917b177c36c489b80d20cb485148978bb22572447c2d50b4a)) (q (ReplayFast.packedGroup 6 0x5364a79877e98bb394ca84928b00063172729d50106f301e48048379200207c480882d1016640640f4900501be394c7da84a7102a177c80f80b320320de480081e9200a037c25381ed2006020c0e880792012018c0f8901105a21df43c8901d0b42394c7da84cd08e218843dd80c7018a189c34f85950ab2157480b932f101a00f48094e53816640642538379200207b4801808303a201e4804806303d2401406f81f120220b4431087bb25aa4b4480e80c7018a113480d85971ca61a7c313901e9bcf379c8044379816640641bc9005094e037c748950e86f302cc80c84a700f2402499d81e703d63ed4801901101b60de29cdc32d273502cea8780b3202207ac0f881ef29b2401480091eb203a035c21e9013007a0f9c9c340b3aa5e548480081e9200a035c80e81d10166080c2cf8447203502cea90900103d2401406b81ed2006020c80e807920120b4403181d10e361df425980b320295486a90952f888e5422a90c07920120744a2c9362aa3f1b8403b551d85a24044a6c952129e7496498554d983d607c4802816120014a2e03c9009203a4c2c36d832f0e0a4134a90901098bb542403c900900c607449498083200607b40f786cd202102ce05380b300f240240e880c7095e405c1f4921d085e1b340f6928a80f3074403c8c5d200a4cec0f481e703d63ed49229003203a4044041900f04d2403480380d9058e00eca8e94f298bb3174a6c54f3a03210bc80a84b3265d317603c81612002403c1a18269200e00ec80681f12022035c62e93a50ebe402a03cc07920194b3e06c950e80f30314807826f04d23ed480380790dc61d14a979011259e40040f49005274a1bd4805829f29e54b3e807826f2a5e4074a8f8705259e40140f391eb270d54bea8f87052a4307440f881ef200247ac0a0551f8db6536403cc07920191dfe0f581f103de40143bf9000aa3b12a49975515aa12543e99d8fb4aa13406c922816d03d24012a83c2712011540621a9014a9f310bc80c54d9a9b23ed2a2cc0d920191dfe3bf9002a59f03148068fb520220b1c06b9459200e4b3c14f82a1201653ce1188296a9e30b2480654eb81b64cbaa74c4c30849539e0f88156a9b70b7c2618622a9b309bc807525f886e4052130c4372035005e0f08061065a497c96a819f0d8e005c130525f8022004c92f4b31820e2cc2a6ac2c305424b3aa2ad4551f69520ea41875e9dcf12a477354d3819a406419c80eb085e40147da901b02da4c2aa65d00f04d2401aa37d46f200d52fe80e9277028e05640668415002a0024807807306860d041979009209a40420cac1d7058e1df20a3c195296e051ca5cc17d201d52de0c1900e9bcf0b148064195a96240642198181a94e40520a3c14b094637e46fb819b068e0cf40a39019094e52da0a3c14b028e05240c080eb032906060a5814900d2056419484a31bf237dc0c08fb503360d0c1a3833d2012379ca5bd5292029379e05380b3094612d480f80cb05b6402c1128de704b552c6254901ca34b0f948d2417b84420b14253806501c2130480e9017010e05ec80281d90b421df43c884a7099a111492d417b810e129c03288cf0ef24b4492792d504b6078c0ef8329200205ec8015455a01a038401d80750db649dca2a901f0982233c80b54ad8076527aa53c4b32039527e06d8074a9270b1c80854918686403aa46c4b50835520e19f900ea6db02149b65471a8fa51c2a40c01b268151f607092a385a6256a241c483254551e625b901ca8e33ed4a37c275201d51b6801946b83be4072a33d339201d517e9858fb48d9b400492286cca8bb50948075455a8aa4032a2cc269201d515616480e112b64024a29c271201d5096a1290050e0e041480181dd28670f0c808542583a6400c1b98d9ca67709ec80741818302403a974d33b25d2487aa0dc53f0a8233ba8d8c39314351796a1b94470bc9421e86b8fd902ca421a832d1b1183917962de85e4961b2ca4586853b15c5089e06b822693b7276c83253ed8cf214c25c6c57717194f962c18496a22b445483b84772031445623c8473202d25be01e80db12de44529eac05908214a6e0298663238f0f8ca19511588e6445212fc6630046097a724c0db1c913fa61048db4899f4a6c2674e87803210520cac19b1d0e06527f1c4c90b553f8633489b49f7703849344fb98bea471a7dbcfb91fc23edc1508fba9fc30a941548fe29f733ee47f082ad1fd14c06a43931a893b128424e83f508a24c029dec21102523ea27a6c54f1e994cc61fd931a939327245bc52278cc619945df93d51a2547067d385e30476095c13e4a5b8c861a4435683c0946f47047d349c987f62d9a493c0db01b23d0a3d5d2770f49140e0d89430841314e434c86430d2219249f689270a0a140c51b81170f5614ec1048a4514b214b421885ae8413249c9f685050a0628dc08b87ab0a7614e434c86430d22489c4e48a43107229342d985af1cae1ab410482e12371272629c86990c861a44324852d086216bc4e48a5aa44f249c9f685050a0628dc08b87ab0cd225649f247ab946e292c3d58a7114f20e4450d8a690b7a17343e587bf0a72190c34886490a5a104c897944314fa5094aaf4e7380ee396630788ce8f5729a451b8a7912b21fcc3d54861813628aa3d5c53914962124530886114fa4cc42a28a7105821eac30187450c5a) (q (ReplayFast.packedGroup 6 0x1bf43bd83790982232c80b4379834e400400b8353203e40341bc901d004e032c96781db03de020c03081810dfa1ef40178af50d3e16642ac855d10010de69678353203e514c80481a72002051480a82e105b64044805832d294e0de21a9c353028a405425a94532012177c0d3900103b6020c03081ef13821bf4927877b06f506060a2818086f3069c800808303b607bc03089c10dd21e720a2c145203210cc7da8427202600f421781a7248a4004078901d03c605048ef951e828b407462e81a72002078c254877f034e40040f780f1028a05041bc91ac828b051419481a7200249140b08429201e4014809803d0c524024361c32d286518a60f7875f201602149974145834e05148ef86e126763ed48068629248a10a475190128c534b3c98545978b2e01d22f4ce9b0b2f001c12d4145834e40040a2837d83c640720a2c1a7200203c40a24379a3be000c8fb428b865a096a0d3c1a70516407c16d900b201a0b84808900f020a400c1be92cf04ee49a4803428ba01a0a2c80481052006069c16e901105ae402c1be92cf24d2532a145d2cf051604148018083203a12dc1bc8fb50b2e10e480a4597a59e177c9a3946e86f30a2c03181052006020c0f792d525a227049278379202a177c1bdce2f26810de614581052006020c0f7932f007a10ac809428b820a51b20d3c105200651ac1459015034e405c0829003010607bc90e8525085610c421c901b203a404c80c83791f690a2e1bd901f004e005c14580cb0c5240240f780cd2676256c7da41a7834e1a7c1bd901f0962009c00b828b01960334314900900c60414801808303de40740ef855d0c421eec2cc41a786f6407c2588027002e0a2c06580cd034e4044314900900c60414801808303de03c42cb814d078240741ba81df24e23efa2cbc597202a0a2c01784248b2f0dec80f86292012177c01380170516032c0668629201207bc256933b102a3ed21bdc623051718a480483530516402c25181a72022018c0829003010607bc1bd9015097e130c80e9017203e077c2ae8ebf0bd21bf436d86c30b2d0dee314900906a60a2c80584a300c60414801808303de03c43fe901f0982407480b81df0c424a3c1bd8fbe8ffb128c082900303de177ca35936c86a74ceca2c8fb48517069c808828b201e0d04a12428b894618a48048063020a400c04181ef0c42270496a928f249e4b441a9901f051612fc80a85df2902128c20e428b820a400c04181ef094618a480480630c424a3c078802d0515165e251845d07b60f5c80a9013085a10a47da8e8526150d4e078802d09820a2e80e8353202d069e0829003020e03c40168397034e0a2c94787fd0982165c80e480188de405a3fec105200600bc083810905164a3c1cb80f1005a40743c18597a02e3efc1be85968f0711bc23485750ad50a2e0d3828b020a400c0ee86292012018c04181ef004e005c37086210946032c80e84a90966534c80a428b804e005c0668c5d019612f480c41a7820a400c0ee8397020e03c4013802d002e407c0d380cd18ba032c80c84bb0972405480e90170aba0a2c3c188010b2f3b9c805428b98ba406480e84b9202e157494781a2834f407c082900303ba18a48048063010607bca3c862125aa1eec96881a7051640542ef881908390a2e082900303ba009c00b8525203a406c35087fd0b2e15642ae9019202e3ba429a41a7820a400c04181ef03ba18a4804806328f21bf4361901d034e177c80a921d0862405c21590190aba116480941a7820a400c0ee83970c524024031810703de00b4773900b044a0df40d3828b0bd2405c9b6802f004e005c25184ab08d23ba480c41a7810607bc078873913724a3c97081a7096a12c42ac901523d2405a773c38b053918a6a4886289bcf00ec9974629805a099a1a9cfbf06ea0a721a6cf1f203907be0f794f1203d07be6f382c101e200b431484c30982405480e901704ce0ca40f790011e3e478446741ef805a379c16082671bf237dc082810906a60d34808911703dd18a6160802d0c520a7480582c3201918a61608de7005a099c31483bd29264032742d01b02da403c729c3c320090f9e0f2942506824042059c59d095231743cc87bd099a11c429a842b0ab2404c2c9859d18ba078c0ef81e52002400c8088e5325fa1b943cc80b307ce4032729c15928cd0f9e25f803d0b3a12a462e92fd1c921b6c372862b0f6e1e6480f88051f1611c434f85350ab216421bcc05f0b3a12a462e877d0f22201405984710a6a1564aad426183b23b9a12cc16103aa001403841ef859a402a0f3c4a71c7502ce62e84c7202e445425284cc8153035c03cc16d00e5005e0599019296202cc80c8c5d03ce40141f38fb5002e40440f881ef200247ac80e80790152384c80d40a987ce3ed41bc925e80f30de480a816304c1005e059901918ba09641f38fb5002e079c8028379202a01e4804806303a20b44310871f203a168410184372a29005e059901918ba01e480480830152400c0f681ef2002005c80843e783ce4014059901918ba01e48048e530106000c008900303da07bc800901102c20f9c7424e538166406462e825900f240240e8951d2441079e059901918ba096403c900903a24cec0f381eb1f6a400c919901098bb036ca87425986f2405412c877f88723ed212ccc5d00f2402416882592022) (ReplayFast.packedGroup 6 0x4c80682c720220b0c80582c529064022009c1470026005ca588338802f004c99d814701de529c0d9401380264cec7da80172002006c80781611ca5006e009801720024cec7da801b0dc2050c38f9005028b075411341438786403a00dc147019a4ceca2f4013a01a051c066933b1f6a017c00b90012022078400992d50d8e1df436d801b20120cb42f4401b80364cec7da81430076401c11481470176099a0a1c017200240440f0933b1f6a017c0a380cd00261df436d81448027005c800901103c2051c066933b1f6a050c802833928a64024196801305bd050e99d8fb50006005c80081611d11006e808801b2012050c00880030652005c80081450db61c141a64145a6763ed41bd81468287005c80081e1028e033499d8fb500be1df436d871b028a050c1be9012828b005c80081e1028e4cec7da8339044e40120a1c0172002078499d8fb5028e033405b81451bf237dc807833b068a02cc6f39006816708a48d2401b802e400480881e1028e033499d8fb526c60ca400b9001202207840a380cd26763ed49228161200a0ce4009d00d0036404c21490150b32000c0098e631d35006e01e837d265e1b6c009928704b5005e0ab8017202a4074292901b26763ed480681432012051c06683790e3a1e5400d901909521674266842b24b6404c80b80b306f9006e0ab8017202a4074292901b26763ed40a380cd01da40140b681d9033d005e806814320120b1400b86db24ee4a1c0bd820304ba006c20c417b802e1b6c93b900d02864024162933b028e4a1c0a2901901de129c20a801b04b60ca4383900e802f4cec7da8147019a051400b817b14ae053a0bdd00d02864024194901d058a4cec7da8147096605ec0ec90050672527c2f480091cd61cc20bdc147019a4cec7da805f1d86080c0bd90188287051400b81432922053a0bdcf310006527a0a1c159201a051c066933b1f6a403c134900702864c1a0abc17b202a051400b815702a205640a380cd26763ed498594bf0db505ee0a2801702a252dc0a2801702ae05440a380bd267637e46fb817b0672066c1a3833d2a5105ee99d84c7028a005c0a88147297203ba0a3c14707ce40720a3c26f2032051c0bd901500da4034a299009058a4cec7da92cf002e104c8058597202600f41be932f0dc6021c3a29017097e032c16d8d07203d165e0bd842b2029104e0a3900d28a64024162933b1f6a4b3c02f808525aa4cec7da900d28a640241379019065e0df4809817b202a10a41bc437d807a527a137c17b036710c480a4147a03a4034a299009058a4b3c99d8fb5028e06cc16f901102f640540368017095212dc2579019203e405c170929e836705ec80a901d095253e20a3c17b202a01b499d8fb5201a514c8048145002e051c0a78329203a12a425b84af2032407c80b929f05b6402c3c292870db63a8c2139012828f02c40bd901526763ed4806945320124b3c0a2801702b2051c0ab8525203640741bc871d201e05f40cf900482f705ec05881b282f7514c804817b2032080c80682c526763ed4967881482ff05fc0a842038bbe09bc80f41b3a01a514c80482c5259e080c80f84b50365080e0bd826f203105ee209900d28a64024162933b1f6a4b3c00b947d02f6129c80f859720160b6c065806920020df42cc80870405165ea29900926763ed4806947d203e104c0bd859720220b84307837d1cba4002307d45320120214253933b1f6a403416292cf0b33017c7984597a8a640241128085094e4cec7da900d058a4b3c02f8f31094e4cec7da900d28a64024162859704b61cc494386db1d360024735459783c24004194945c87cf0f9c80742ed853e0bb21f3c3e703c64002237c5f51db10d4e01d8c10867f3b2c1e441ef894e378a0bdd015201207bc803817b203e51f4a8741ef858a019462e84a328e2407c2609017203a021c1ed9273028a005c0f1900126763ed446787790ef6493c372930b0b2e05641a9417b82f651520a1c269200e1b8c3a28145067e40440a19001068618540f781d72009050e36d833f202209a480386e30e8a1c140f081ef0652050a0f7c0cd017607bc3af94b120160ce49d29004867f09a480380cd067e1d7ca6a900a86f7033403a4379858a4b3c0a28017065e1b1c98585e902b249141a9c329029d02ce37280b320390b7e80081e10d990a260c18151029e148c2938afa84df403ca83900d201e09bc80292cf00c60b1413d82771f6a401c223901b02da4c1c36d94d5203a402c0d3820284df4b3c25e826f06a6402c36d828920120b7c3114353a6763ed403a803d087a404a144c145250e1e1419487070d864002137d33b1f6a03b425e801705b64d44144806d202a111c922930b0c1e233c101cea9202d07be02f875f0c3e402c8038085059a00ec94941a783b24a120cfc59f0405060638e832f015105160a29015294e40740c08145202a03c40d390011e3e1c343bd81e303de403420a92cf002a067a0c0c1812012069c80081e30652403480792cf04de09a47da9007007618a20c0d00d0302543a0d9c5df1d85060696781a72002078c0a290150302400c0f7802f005a3b0c2ef901f06a60214043900b202e0b6c260829d036611ba1a9c1a7200207bc0f1900f01e246b40cf8161065a50cc802418186a6407c0d3900103b6020c0a2901500c207bc80692cf0302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc345994b4f80422e7253bca771a412ce63438e6692ef19a44bb42eb8af60baa10ec6bb0439170e02a921288b3076c978441d895e11cc2d084590b862012176c05504a907be11093410d8e1d04398877b0bbe0b4c25a823b04ae07bc8af8b39207e10741ed916d09160bb259cc22126820b4c56d913e85db44fc13e80e10c560bb40254a9182c6384a2d2c3fb0a764f2a2b0c5a50ac2131c22893e493f34f443414989803a17d4a3448ad8b02482a205c40b17091ad633a86b90d6214b41db952a88171ad45ba840b17522e7c5dd854113f11ad62058ba9173e14ec5dd440b97762ea45cf8bb917624c8440391b5081652ec5de860310da40dc5c9451d8cea0ebc98f86b488172eec5dc8bb1264220443e388070ea246d4335851d169e102c59c82fb13122ef445683731ac60e5c9568a909ac719d49554a918d720edc1dc83c31522188c6c54a918cea160c74686ad098614dc27c84ed036a5492456c6750d7214745d488ad25560edc1dc8b6301963a343568457097a05ec5484b6384260f424c4c39927d1102e5d88bbb0a3a160c5dc8ba9173e0d9c4c486930d221ae45de860327d240dc1cb8b9315e613d42b58463171a0f2428e8e8d06ce160c5d48b9f115a07d410981b90b56032c26382650942055c2058e7693130d9c5d88bbb17721d345de898927d114765b18bbb17522e7c5dc84c90d06203c40886d30f8e16946b18bbd0b0a14745c94d6397722ea45cf86751ac34fc42fc862499db08ac68e4acd8b0a358a4fcc54b13f114762bb8f9508e22bcca11886d169e13d45d48b9f09922eec5d8866b0a3a4e8ca208bbd16720e643018acc8a3b2eec29c854f24a62ef433a874d20fd04b6096840d0a3933562fa8e709807495433f4ba98d76300c5de8bbb19da14e490a88091752502c66a8b629a0f3f4c15f4cd5a8b63352676c57d1ef531762fa93229807300c62e4cd58aa22dd262ec8ad0afa515c5c24c11897a050a601c54d17092a465488393003a2d3a586cb0d1b4618346d44b0d8bfa180c6cf4afb9b4e36bc2fd8dac95df436c85281611ff52b6e15680d323c9075e0ec81d710352b6666f853f149921162fe884526352b36975862c9583180c12e4aab8afe1462411c603276a208c2f14aa9a19a42440b08fe6954f0b7413346d18c0618921dac5bd0b2d0d86025819285ff0ed41b0414b85fe166c0a5853b0da22c3456d8a578c065272517c3a906123d12368c59b13b61b4443cc369076a4e4a368c14b0a762a742cd8b3d13b60bfc43c86d1150921e6336867f101e1b4c1c8862f156217e41d786b48da30dbc1088365824e3d320cdc1270335052e1b28a9515e2166c17f8b1b029617e431787f1236a0e4456086d1161a4f644368aee8da32a54578867507223c1c560414b86ca2a54578859b02962c3435a83af0c0b0e44560414b86ca2a5457082ff0c0a2bc42cd89db0a72052a302cb1b0c0619bc55582f7162616f431787f30f9a1ffc28085cc86cb2bc42cd89db05fe0dbc1b28aab163619cc36887cf161a180c30247cf8cea4fc210cc21907a11b462cd89db15e20d945558b1b0ce60dbc17f85f90c0b01fc58987cf0c5d0d968ee826d06c90bfe29c86050a76166c4ed8af10da22aac0a5c14b05fd1b46302859b0a762bc44ed837316262c6c33986d110f22c3443ec6b92a951fd617d87fe8f9f16f43f987cf0fe921e629d8b1b16260dcc03f8af110f221f429c859b0c0628bc9ec86090d4a162c577859d072e0b1c27a825d079248d4966852d0a0a03640b984311f8528be2de8a2e8da3166c4ed85390cea2c34329865106e601fc43d8a57152a0bdc1c88ac104220f240cc839702723ce457786d094af0dcc19083230476094c126898502420e5c2108a33a7720f22302c59b15c2276c56c8adb0a8201fc3024a2f903e20843e7c7cd0f9e4702302c9db06e616f43359445264a50dc11d8049101e09f43ed82570bc617942fc85fb0c0a180c71d8b0d0ee61dec38c89b90dca1d7c86280771fd5270602183ff2496023246cc06100be05ba465cbbf0722322a40cc1330a2a52f240ac4a71d2120060b48e08829b4fb4981814d24d51ff618f92288f771aec99147ab8bfa54e23d2c5430f4a1e9c93b871d082a02c405381fc8f3b12cc2cf84150f56150a0c0c18111351c0607a87008f0b12bc916477fa93e129c86547798396013c0e446fd9d4e233a374c28129c91b361fd944a8d8b040c9ff46c39bfa3e2c1c4446f8c861934237463d80620a6a314c371154d1896264862c8c3f1f343a5863d0b9d183e6ac94031aa50eee1d49431020a23620a4c14906120eea2cbc3fb0b990d9618083651599106620c85968bd318dc28445978cd219ac6b045658bea0afa1b0c36107951066335866d0e9a300a1a6c34d0a7e150466a4413a7de50221f3c69307950d361a68d2c86f313648ed434d8a7a33721a2c34514950d1e844834720aa05ac7e7434782ca057c7e04345868a558451943458a7628ba19dca1f144614ec51543398ca2197c1ac42e18d763cf216fc2c919d909be22990830ac909762de8fde816701ac059425b9fe6421a114c3f508a228c2113c3931691080e362819283670e44638419f8bea00720bdc5f51551055e32e864f06ad051e25481e50ef9050e170927a81df03cc19686248037121c7b88025284d005e06f8e5e8027) (ReplayFast.packedGroup 6 0x7c2ec805d110e138429686b91bce4f7c90d89890b06472409b81b51d160732035c0c106da00ac035843d1bc501ae015887b107a019c1b6806b04fa08ec2638069088e17040908f3d0b5607d47f992430ec620e2090c7c10f861f34405867d0a7624c47d38932805700ac31380c186da1872015c627005601b40358067107a030422783f506da09f411d85c106c6102409085070a82211c4208839108620c4264935d1582213a283c06900ce19f440488110f9a1f1c2ea89a3108224447f98fe286c70db441e83630a0e20cc4988541290e1752283c06900ce14ec33e88090f9a1ccc283850d0c7604442e8834710811706333934b10910306220862701820d8e1b78f5881830304313836d1bc5030603385390c4e00ac035855701820db413e8931126608eca2240c18056189c2e084e30c7613941b1884906da0302102d2d10409030633293731026507c1b180c1017e0c84191823b10b215dc79c8f9507824aea42cd1c312d117061b188490b8219f2424c66d0cd623522e0c8090e66204c2e046278056189c4248367110a19b433f880910b20dcc7d08eb30bb2155c45988a1114e16f443387f51f6a102a433c06d00d2138c29b485980da019c22783f511424c94453484980d6019c13e823b1142511445346278056189c035806900ce21241b3941904fa0ea411d839111e921261c888d311b623547da88d68c4f00ac313806700da113c1fa866d0cfe20243e6895126364d5c4d6405da4860172313c02b0cda19fc40485391f42203c36987df0f9a11043138931127a24cc1ca8fa70b7a2164992823b0aca242c80989388c4f19b433f8809101e1b4c3138849131e21ac1ca886690d70e5443a886b07223ed44384849923a245448883911f6a2462313c7df0e661d2ca2d89a31332189c11d82770722500430e88f5022e4f4c80e88408c4f01ac033827d06e6210408b94730a1a18ec809899e805701b4033887b116e189c1b98849134e23744e2823b26b626cc2de802b089e14e47d08941022e3a244c7891e8057269c4d9887b116e0fd49ab87cb0fae23dc2049367123e030c01589bd08d24bdc958845312f123de015801f0aca104246ec87b0c4e0d9c46e8373136619cc45b82f710923e9c7c287d509c61d3ca008111022e25047d082928c4f21ec45b80c3018201ac034806704fa08ec4e289a713663e9c3e591b51f4623741c8890327a6272c31388f727693e8e03580691f4521ee035806900ce0db413e823b138a269c4d9887b11ba3e8ea0c9349072e26144e5487b93662714033806b06da09f411d80c3018201a443d839707961ae44e5862711ef180c7ee8fa290f70db447b887b00d6019c13e823b130a272c9e983931205187635d861c902701b40349370827b04f40f28812840b079c81283dd0a0d07fe22093e48147081405181fe9eb301a40338211202d23de035806720310c0e1818f1e8ae715cc7ac48f591ea511447b5033a50e1b6c74d5025894e10524a8d24312a1407e33585fb1805159604d8564a03b01b403493af00b9406e92c8458a033093c13e5017824e064a7ebc1d903f93e862a48551110d378e09a93590cbe0c8a4efc5fb0c590e1e10989de843319841c392d2832f154c090412f86e60862090c12f06de04840338069032d04867d0865f06de405c090436185b2378a096d0b306c104860968121080a3f5a80bc3051f4140562c08520a02717ec808cf310c592cf659e8ae6a01f11d43f5500da9c22dfa2d7c6910d3216ba805d00b207a0384819500b81a6035489e50098d220f42803c6bb0b6540166ab85851ae9400e9f883c0834f16840d34f19a35e147a576cf1915d90d161a68344a00335d46cd8d971b263fb46ab4fdf8a0a1e72200c505008e10027e7c6871f9d3f5e8d790b89f9f198427ec4fd09f600ca7e5d1770c5644fa7e4c5f506f13f0e09c81d52116078c85e4fc183aa385a268c085010e44b2255c4ab0c56134272bc6b71cae16cc1dd85ae8bd31ccc2f44fbf8cfe20243ef8c03054217ba7dac66b0bf650dc7cc94451806203c93486d301c218b27ccc66b24ad3dee8d98d44850f089416582869e8b3f2c7eb81d51f913cf629c9243271d36de26084688c37020c6db41a7894a037c0d3861a92b7033c4ad4f3188e617b278fc3af07113c0e9908f0329c93bc61fd87e294a3019c0268a5096532c4c5928b29130a2c6a773cd170a7a3622761d1e108b13afe01c80d702ce01ca748c08505864b520f7d17721da45c48b381ef22112bee5868afa9d1b38ec01e9434973f2e7c93a88ce9d130feca1585969d0b19bc2c286a69cef13243194e6b8a764ad2733c3d50efd398e041855d095e556a72fc24b04a200ca72ec223044243e2729c4ed1f31179633585e49c5f462c86e85a1230d384e616853b186537e629f8ef09bef49fc15c42cd85a20b3487b4de78bb24d526f1c6530c96196432f93949ac7041ca734c1197022ef61c88c5497770e445cb4bb98cda19a45ff43bb81da3042186c30d07752ec601e818085170b441454ba9810a4d825a7c02d169d0e9e34483a68c73154431c46ed83ba1bb25cfc4ad26bd04b62a9812c88df15ec237417f83d205fa22dc57f08b52e762b890ac972700dc993495d897225725c2c4c11bf9057e0af892c91d701ac475421d8af608725bac08120490a0e33c82829667)) (q (ReplayFast.packedGroup 6 0x16fc93688c325893f36579942327451e3627582cf922e156c76e82cf0f191b267e68b6a864b16fc2e683250d910e661cc93c893db27b429d89f29ec718ec36a4aa195423d8a742cc2d09923112424c98f109205ea5f6cb6f0bb22d72550c44d05092a7654e92b515412f9e5f48bed17ea3a145f34c5b8bfa21bc9e494af18b618b2854d201283d423e16488d6a11731d42ec8c38841b15f410650898bf6189279ec6531e7a108442150878ebe09f2461c23b07ea1772308c5c50c22230a45ec0cf1179189e29d86268ff7160c3fd44ab81c212aa37bc65b0ded080606f8200902b035c40a45eb8d7617aa641c51119052d3e33a923c874f00bc5a743838d1e0e9a1b0c38306c1358e1a58d6288b713c422d48198a1e206256dc2c515b503be03180ee850700bc1414dd781ae375a45ec04311791e0e01e86fc8e0305ac380419581ba065200bc1d9002d1bde1f887828403076410045dd8dee1774518419b8422066a097c127025d41fe8cc90d902a541be620853f141941ae8c291470c5646221f2c3e520d3015c208505ba4562644407456988ca15a2318c5bb0cba18c42e7505596ee0e44625503b87260e545a85039905a4c6281bc55110b904be0e38583025d40761fa85d094bb29744da50199fc62d7a4d9c81311fd231e2c08549118e52944d98125080a20f4459803305220e3c0de82b8a02f0b0c40e50139216531209dc13b1109394e4368ce89c6707d4a624243803a251a101c2431a49071e1b98211040504be10881c703260274859812f0d2a535a4ddce5315bd26964dd8917134907c671981f10ec504ae129812a85d71aec10d82ea9fe7336c29f8a489fbb304c29d8bf09f9f2cd429d8b2e9f9b14ec5bf4fcb897a400a5fbc66d17ed3ed62fe8d8e9f470b148474fa188121282691d2b51a453e76a458d24982f19b43358c1699b314ec66c4f8599be14ec6974f77aaba2c0a23fc66b08fd346e68d85851a4d3d661b68b54962b2c541c98c7a9bc7284c1c989dc9aff35fc2a08a729a33342c29d8d7e946b506c51a4ab387222aca5aac1351bc60c8c206840510852a6668c8b5494ff2a641c9839114fd0dc64e584f51226523a0cdc07f06e2066a1b2c37106c93cf632f852c9e33305429d8bf482630c84193813110853ba6036884306453aee0f8852e928f2ae44a34bf980aa00ca23fc66d17f106860d0847e95770e441ca8aba9d1735745a6412d86e604b272fc4531dfd267e4cf85f09caf2c241c98c6c97a30e445e8412d8b02152c0948211039e04b40e44a5f94be2a4a729c39318952cae2f58b011d292a6659583951531393e588839318ed2ae61c883951571379e10b801c8f7715f43dd4d7b8a7221725a6ca8f072600745a64d5d872a0e4400e8aba9a9b3534549801d14bf0e4c5a84a3b94be33d42a08a3a9a9b0e541c8801d157d334e6bd8d5d1b490c6e34088090e661d2c9f3831a9907040c7e24bfb817603242704bb7a41213825cfc53b19392e7654d917496670e545db4b31a7b6335a56ed20115b928d652c853b14692c662028846960f008404e4aed963a0e4c6414ad589da14da546c49b06a927be2a484ed294a474446349cb89ea2e324e2c5690d3219824dec09501950d661848359071526ce9bd851a935b19a42c291f2934f2dac29f89ee934734bc2a08a4c933f114459f499988a215ba42bcbfb10ad262e69585411491261e2a6885c92f30e4463d496986ce18724b0c3b3105a3aca1dec569173a3acc232942686bf0c24a4b83bd1c7e0d7a4adc07f0252154c9f14951824a007a4a3cb4b07262a324a0cb3318011ca639491dc927b3f2c8b849398c5a0b1c0708e4e923b0dcc48e47c38b061f0a499c3f50a8e394a498c09b0b06072a48fc6bb252d247635d92ee923315ec8ec45d18b06174248ad2a105350a061409538922307a40aa490b8b0253440db94c692070ebc15a94c503720e3247bd06b20de416c834855d173d23d647a88f708ea11cc81c48f7a2b611e481d48f5a07a45ac23b915c817f02fc0e648dd980e4eda46dcc07079d07de16481f711af07e491a48d59f9a434a469c1f10a6d007e00f8f18919b007c9c248b7803e3f3a27ec01f09f922d600f8aec8b87007c2e148b3803e397a1ddc01f0775206600f88188d8b007c362414d803e0532453c01f253d228600f91a4910f007c4b04143803e050a442c01f131521ee00f931c90eb007c6694871803e4d42435c01f2151219e00f88b490b3007c7ce484f803e3dda424c01f1a99211e00f8ad49087007c5834215803e0852420c01f1dd11ca600f8728907b007ca644839803e4c5a419c01f242120c600f8eba8197007c065482d803e46e2019c01f0065204e00f91ae86b338fc1ac47fb98ba22c21a0c34122311f4e2fa91e28f87007c04d8fa9131e28c44a381cc8c6f18ec2cb462787f6169431a86370fa617322ecd45b130d0b6629f85c0853b0a7468e82d90d5d174604d8a31039a1144a4d45c1a8b64f82286c8cd0add141e1fd825c880f007c72b918c86c73c1c3288571266615a2169c373079104863fd86248187007c4518f39052213f205fcfd5039d02de2038aaa80db007c0988b1880d703f40a8406996620542033c4471d650176169895a80570f541ff40278d76086c1e6401f8056111c0348067105a01ac015885d018602fc05b806d004e) (q (ReplayFast.packedGroup 6 0xa9c69185cf1a050a9e40d93e91a3508161b6826d151a0f220a6c05d0262094c12682050d8a0532133c279089d0816098824d04a6017409182a70762093c1d98679026a0c74088823b1ebe0814133865b08da172a133c6651169081629c83970cca149457c9429015e2bcc603820523fa21042624205840a05c63b08afb165205c41334205840a19f4404880f100e1f3439986d3236a18c4193820e854f017433c8131063a0db41368356840b19a43358aec82e33dcc8a9406d8a7e298a02ec131049e00741028131049a01b418e82530cca017434384fd0cf64cdc501405d86da081483f81350262093c126806d063a044433282cd068a19ec1df84030c7a0c3c5538da1173a3e2c08783ed266e0fcc0fa81bf00ba05c48a791a320a246ac930913282e32bfc153817110210fce13c825a861f0f2c187868b266d0efe332836d026209341278135040a41fc16683f3068a048c1df8da1180e2e747c5810f0bee455c1e8825b0d2a012c0e543bf826a0d1408883c9036e06fc057829b077e4514892904522fe43b447643bf868a117c57f8eed077d117e899914f21921bb482843f3868a2f9a187c58307ce0f240df849e859b081409a8556840b04c4127801d0409083e4c286d51f4e334c3534205826209340368421024608144e5814f059a14bc2bb89cb04a6093c12686c5026a01b411d836d14062bec0578b250a72044423183e307e63e540db83c9072e0f045948bfb1c5e099c8a9820f2739099e1338cca859b048c10289cb029e04c4126806d084214bc2bb8253049e0934362813500da08ec1b68a030a720a9c40786d3101230842318f95036e0f241cb82cd061e0c9e193845f0b4b17ec7da445f98ea0e4c58743278c5a489466184c91aed0c3e3e69565273e516c86242cd9cae26ec72785a52aca3322102c13104a60934362806d08420db41028a331bbe14ba102c13104a6093c12686c500da108409a823b06da08141668ddf164a0c3c29b864f08bd0c3e57d839708a240046b1830f1b5a367c1e2898c861f358c6d6844d064d0b3629c86c50842044411d83c903ea1bec29b864f164a266c7a48403059a0c3c4d7cacf072630f24cdc3c903ea1b3c29c811108a20f8c166844721b10b361f9899b1fc61f043e687330599266e6688caf135e32621f9ccf7197635d47448d7c859b0fcc1668fa714d10b361f98fa71aae35d495c8d00840b14e4098824f049a01b42108135022208ec1b68adf0c9e149c1028397059a114422fc4411e910b361538807236a202439987cd1842117a102c29b02220f9c36783c903ea06dc0df8eb716ea14e415388110f8e20243998c21084208ec2238441089a09b42508f491fa21144631899b153a427c88b9137059a081256fc131049a094c362806d08422b7c6ef853695bf0db49fe83c8953b0a9c40488070f9a1ccc8da845f953a117c2e78b14953b2b7c4c283931f4e31fa4cdca9d13360e4c2d58bca93372a741c98e8517a62f2c4cd8bc8840b03844b884a907260a8c15792d51d0a08148174c8b95fe45d25f3d0d322e92b4e84e83c894a33b9c53e498599fe4ad46aa445f9842117a3b0cccf1b2e368c7448d128b9f3e9c2e78f631a150c9e4c283268dab36947d38d9888bf4fa422f86d5256a18ec2e78d5088bf2f9c678907b19c90fce6af92b51a110c9e6af8a71228e35f2190cd1b1a790c161fd8a3c826319941b6832706421964329865d060a04c4528807d0cbe1d8456986b925560edc43d83d1083e07040df8f4122b617dc201845f07e52bfe7d98d4895cb06dc2b54ad39eb20db456983450aae04c4139844b087202bc0f74ad386da0c84098807b089a3cf2187c26708a62bfc1878d5684cf343c6cf8e891b2504c61b6832123ba0c1432f8327022209f4553875f04ce0f241f386cf05763d6409880c5214a06dc0df8c8b0aae0d14769856b15e20efe23f8ad30daa0efc5724c8b8ca6197c236c4210a6d119622f846508d92c966458b2498c72b7c72b89bb072639ac6314b098a82327256fcb2716122b7c4d78afca2bb308433f515ba72a0ae28abc1c11ad5454e1c98c78a28f161444b44c5898a032a86cc3c907ce06fc250509fa13e454c1969106a14b1bec86c814e8e2f074c0ea8713246e1c5a236d415005e11b24f0c9e113c9064e1e883bb0795049e1088127032542760db93a8a07b21ac1e749e193c2278c9e489e6a043293452493c9148d219e71f835482cb0a5c14d80bb0192219a02ec3cd207a059484e902100ba429281ed03f22ce01748bb43cda2120594848436fa9d64cbc067903c83270dbc0c983cca22f455c851832d221544560f883cc94a728e45328a532a4e289a875c0d9058a0ba43a0832f0d8e43aa6b1d2f92589064e1918d630325004e01c8037002543e61108adb287943b62fe85fb1a79434e8698d2a99170e4c64550dd893217da869cd1f1a8d36860648da0a19703b427050c59a0a26146885097a14a427c31590969d1316f474450bda88e19fa489c7cd0fbe4c6ca86855a8f033b74a9c83d709621e02427c56525ea263c0bd822b00b20f8c443884f1226504a85cc39108152f1e5e38bcb179a189c5e24beba89a2faa597cb2f166a189c596495989ea19d429846378c6e2562319c4c90c4a3f8c3f48633242e0b240ec925ca03b4ad49c48111203942b62768aaa9187) (ReplayFast.packedGroup 6 0x203c36988090f1240ec73b82af15da2cfa0cdc067003a066a4f8c66913b60e54571497d93e22db416c8b5a8337066c1b9897c8337019c0cd89b714be32d4631419b83360e545e44cb587222a2a188cd9d029e0c441c54aa78eea4ce40e44a8d951a2a9c0da429d84560a7254ec7cd258a2a72536ca6d199928de51b932097ff3c6471e8bfe99532d2429d8b42993b0dcc03f90870575318e91588090f9a4b142df880f0da61f7c55f8a810bfa54449bc823f2aee18b252fd22b10121f341ca840b0b7e4b1452f86690bfa3efa625d2c5081530ce36e80768a170fec285437186e230a61ca94dc9843202440787df0da64042607c54100ba273e4e789fb181b53b42054be7859249224c2c98519352f4e334853b00fe09f465a82570b7a180c2f14bc9974a2dec3138b6895c727b440dcdf90a82206a55bc9910815155655b840a8437086c1b986bb00fe155488a4ab78b7e017498a8ab70cfe470c2fe95111012203c8db87df0da64de43168377044655da55bc9ff16f60b645b449e18cfa4c044078ae30da617ec317493392664c92448c891072a269a113cab7044d184633986108def1a144f044f189821bda05bc4f1016d231e27688c69033049440c4b9d80ba37d210cd267043103be0ef8e62808b0114077426181be0982595c6bb16550d7e33b835e938b1a1c4e24b8d84da37da0e7c1cb039e03fc6034b8ba96a3ce25b9d42d27e12d8e6348c770c4a30d2585cb0b16c92d56a228b16969b51146bc4a8b95162a0c3138a848bff132434193ad101e204436987c70c6618943f48fe30c0217fc0ec88d694db36143138d10877b1504536412f8afa0ef40974b29872230ca592d22b101218dc1c88c449447288c9fd8ca88c6f1f3431b4b158a962e2a4f9cd290a82291a40dcb6f103627ca585cba10c4e2dda583c5fd20212bb62288efe95cb15045684ae396c20fec5b94ad1899226b2556c6270bb219b460a463787f618da0cdc9e7155a2b44571853f03352b7e1fd85d495a713bc572857284a719e41294acf8b0251da553cb0728212a762058391191126de4db840a951b085c2be931094a70c241d4861323f2094a4dec80f0da600744de4a33803a1a0c40786d3137b26f46a64a1f87524ada4cac36704f9071e10389948097012c0e34a11a6de53f24f0c6b91ce127561c88bca9397102c1c88c84823f047c0e449bd937a0e441ca8ab71aba2af48448aae937b102c11388b721122d324ddc30709ea362c2a786b4936f0e54469499b876e20b24c6c43d27ed261629d8cbc91db0e4455a48d387222af245bca8307262d02113c227151522d61cb92ac90cf0b2406e81d9246915a633a8568908719ac3368c0e906b316c205406d8a7601b2033c06710b9206e29f85d88f8b17ec090476190821282396c37115e11ca652a845314551b5e25e86b28dab33046ab84531b251b1624c846101950c1e33a830715e51a9e1c98b168cf715046144631981a2fa42ec8bd88c5320d43198a1e8b9f4b9c31245898da61f1c31945698d0a4a8414e44c58a7e2842236c66d05f61b5a232cc6d187631dc3138c4a88bf31042e08c2e87e70fcc629441fa11631221f9c54114190fb65fe86731a750efe35c83c30d650dc6573854113ad04860908fe286db13648e6436599ee0fec65d432789ea507a191c4fd08c6280a18ec14b16150c3e26086ac860f508c1b8430389f242a217fc573088226da166c40d0ae50a9e39686b084cf19f440487cd2aca3e9c69c425390ce0e2a127c4450a3109361fa9356841f16f42f14205988214ec629419b8cda17620b8c9d9256a27520b2d2170b121b620a6c4091d2d04c65168a3f0c4e298a097cb8d019504ae7f98d44804b009401888b708d5049e62c839315e1030653c8a71268a29a202ec05d0d720bfc02e836d21c6017435c80c100fe08441b2812681830db4098824d04a63ba41b680c100ba19d435c813116aa155c1e5812b076e0ee4153412b80ba03041b6865306461ae4098824f0d0a19942fb869d03820f42060c36d026209341298ee9018201741b692ab07720edc35c8131049e09340b283030d0a19940178b5516c6155c43d841f1f96099c20188a1063a0db402e86b90262093c5aa907f049a059418186850cca17dc34e85770aae0d1411d8279068e292c529847f2aca378a060c36d026209341298ee900ba4aac1dc802f084213dca47405d80ba1f14060412395f645e2060c05d033601742a780c1049e04ac03f836d025d0306314805c813b078c861405d81820db402e8131049e25d46e7812320fe02741cb8b55068a155c13c834713c240848d8409d86da01740918323060e04c412782531086197c6e7824d16aa0f24367820704260a6c057809d04da0b8a04ec55701960a9c04e8569017d048e1b6805d06460c1c098897504a6210c210814d0246194c32f88d2829b0db4098825300ba25d41918843060e3cf432984210cba197c0a684210792110410382131e921194065414d818a048e0a7937080bb01741b6812307522b4a091c131022201740918135029a155c1a282050766093c1d8839704761ca415381710262093c1b6805d026a155c1d983b102461ca415385f702a23d7c1cb8345022208ec3329021041e15dc6b583f2854f100c4208267243a107c4de8498841f25dc33e8807236a202439987cd041e)))) (q (q (ReplayFast.packedGroup 6 0x1b4c40487890002012c14f80c301420dd409687e91fc639dc78d8625096e076416480dd05d248d439e806100c623843ac83a5066104b660a866d1b0a49b41fa94ab1a5d0286033804b0002003c05080c30d0620443e3880f0da620243c4829f025a1fa47f18e771e3618941c884b703b20b2406e8907246904b6033804b0002003c0d980a081871fdc6d5926d07ea52ac6a340a18d0620443e3880f0da60a7c45f88bb174a2f0458a87e91fc639dc31289ff096e07da007c0670d0620243ef800100960a7c5e4800f1246326c5f28f5b0cda0fe41fe8391187e29b42df956528c2138c27284e719622664167400f8d0620443e3880f0da62ab468a8945129233e45fa87e91fc639dc312863305ee12dc09e8be68003012c03380c3025a00042a0895b001e28844f588c707222822007c95b0a8248ac40786d3001e0e4405084c929fa17241de40a19432231c4c5400f8a8227ec36889f68003012c9158809025a030c40887c7100e46d440786d30f1219a414f81650c12000400780a103e2231c65040a1872202820f8c00f00960a7c91588090f12203c36988110f8e04b40b28807236a19a430480010ea2066417b8391066e239461b922b100e46d4334860927d6180c92993e903ca300c265839f246906661c88bc4801f012c14f922b10121e2440786d310221f1c0968165100e46d4334860900022224445883480031fa47f18e771e3653f431285850b16037416482e9246a1cfc000800f249a207422e8efe82cb012c061816516ca0e4461d88c719450596025922b101204b406188110f8e203c3ef866902ca07c4126926d07ea52ac0cc936b1236347a126c8c71a7d07c61c8922b10121f3462b94ab049a31fa0b2c04b018605944638b8683330e5c0f84165967648ac40487cd0b02201c3348b5105f62e1c2a48325139504b60618581245620243e688070cd2012c033812d0a7206640cd833b064a0594a3a433b8676256c46389f2867750340cdc95b0f4106662c08c1317420bdc1928d80825b019c061922b100e46d440786d300960a7c09681990336243c48683c08337019c02580c3025a06640cd8165118e34a20cdc16528190666915880710121f343348d8118260bdc2c083250a9234aa096c0672456201c8da880f0da6012c14f8ba11132227441a40c3a456201c3a8880f0da62024334804b00ce06640618539025a150429d819b083e0ceca7e8a38883f0dcc108807f07a24f8c3498111193a08ec30f419b8a7228ec7ee8373042201fc17b83c9116a1d8a096d22b101e1f6c404812d033637e419d8c9106e608445e98b9f04763d34088861e833748ac404863719e60596915880f0da620243ef86691f8d04b665c863719e9030e0b28375033248ac334804b053e019c096815906e608441e883c90d260e5c9b5819b0b0a1554050841f193a09440618caa883f201c3a8880928b60abc030806306622322096c37524562024399829f0336107c09680a1194221b42b38c94814348ac40391b5101e1b4c40487df0cd25444ab289170f5608fc62d80a10de5159e51394c1195504b69158807236a19a430488110f8e203c36988090f12516ca7e89370259107e334841f072e4dac2c285558ace17642aa45679ca6336a20fd22b10121ccc20f8c97145253042aacca310da32b220fd22b10221f1c40391b510121f7c407866928b62fc468685bf24da518427181f120f63ce467441f18cd2559411d85bf03e21a4c1e781f50b4e16ac3508f3083e316fc4b582bb0d4209fca3d84730be5066e91588070ea22024334829f0c620bdc19b819b2456201c8da880f0da619a40f885d9121e0f0662d8cb683e324bc62d8cf2833732e4a2d8cf482cb0664025806702ca0dcc10883d107921a4c1cb936b083e14e40cd859d0b3e435403f8bfb086207c475d83c0883f48ac4078669072211944c8841e855f20443e3880f0da620243c48f1b0c6505960b2819b0a8214ec1c88a0a82cb0a7c0cd922b10221f1c4038751236a203c36988090f1219a40b2839108ca2f1c17b8337025a239462d841e825b170473b8f1b0c4a1fa47f1812d0c51066e5928b288333012c14f80670332019c585922b101e012c1b9821107a21a4c55b41998aaa2c2a096c2c90b16235a025c067156a012c1cb806724564dac8db880f100e204425b86d3236a1f1c0cc812d055e246c3a385850b16066c1ca89d915fa2b1c42f885b0a82182c73b88d71fc5066e2c28b95276a2e420ccc04b00ce22dc1b98211003a0564915880903360e544298539167a01fc7a68199022224042b3861e90a70e5491588110f8e203c369866913e20e4442a8465155e214c31949f195ae1764564419b95160e4c654819a916f27c400e819b072a0e444e98aaf05b22ac20cdca8b116e0e4c2e08b428097066c2c08a930252152c0258ace9527019c5498ab5803a2a62549c19b00ce007415747a18a7216043d094dc8e8f1d1c1ca8ae729560fd49928b048e8f2dfc3a394aa855f0abc11385411526303c1134a93872a2a061c889d2855f0abc1138a81072a0e4455a8aaf15a22afa540c227116e29fc5498a81151216147d64a93872640ec5688b46855f48ac40887c7101e1b4c11382af072a0e4442a8165155e2afc4298e770fd218947f180dd0b16182c91a42afa45629fc45b82af15022a4c7ff8a8e855f) (ReplayFast.packedGroup 6 0x2a9c12281c92a4a0444a02802d021a042c09e83032482155c26886831012353439984a30d0a172c33086ab20d609ec126821d02e109367f288d500923f6c1268ab3150d093615082e5212a433c7f781d5265d091655381bd180e475c18185570d062024122827b1849091610e8a81150d08763ef8395081627a44fd86e913ed083657985571406194427d93f129d207c613d844e836b0ebc2c186b901f60ee41db938b039603fc91c8fc5036a07c4098886a83e3118424c8a030ca23f2a061c0010b0606cc0cc86b907a22a9c1dc83b70096030c04a886b03e207de29c952d068907c6000819903660ebc35c858302ca0ee41db80c3012a21ac7e5868310124fc42fc8913136d030e2c1938b039603fc06141b38332066e35c83ce8333000402581990336160c10882070bea026c15f92f50476094412581bb10121f34962840b0c3e04440e681b3035a252c4208848837748ac341867f0cda2ffa0d9c7cd258a102c30f8391279a31220cdc0010332026c2c181cb033600040cc809b0b0617d415f83c906e63f4a0cdcecb25e906660cc804b003a08440cd812d1532353452f8c63073229fa0cdc01d136d0666025801d136e35340cc839729ea2a620ccc04b03320b4c09641998096353400e89b70002160c34181990bfa2a620ccc8090f9a4c6c1fa880f0da61f7c2ad862d08a2131c4a7849682cb1934454413d81563f4a098c095278904b64ed839513da14fc2a08b6e81873f143b040a1842e1aec759821d09aa40f2025d40b0001003e2c086832ac6202420587cd0c3e175408883f50ae602fa000c001001e012c35c80fb0a72217405090130186150409688090cfe50dc3368a04825b1f341c88a1507e64d5c1fa94aa8187210c33f88090a72503417c85810f9a2754336867f064a201a050c6b901f614e442e8391018619ec05040c38d7203ec29c885d0a3a0d12050c4c51889012e007853900021ae407d885d29ba012c2c0819b09da150428c886513ed012e7e789ed0cda206a007c00f00021a0c403875110121f7c3e680a10096030c27f86f7025a240c098866d05ee0cdc4638ca10b7e4b1498d891728c208ec11f8245057209fc40b878082631f345f08bdf258a08ec15c827f1f322f72096c58103320e4417b8683100e19b440487cd18720c942a48c2e8187000435c80fb0d0620244038751001e012c061839510221f1c399812d075e531447381f5040e0c44098866d05ee0cdc09e85ab0b4e3c1ca5d94c71306099c3af86430aae06dc0dd831923c641c4833906320ae027c0f082c512e104f65118c9082632f545ec8a0129822f5a096c68310122ca40968391185904b639983911412530422f8307186103ee1b9954a8187085ca628391041a30ba025c0a1001e0004341880f0da620243ef87cd0d72516c02580fb01860ebc09685cf118e34a498d8f7f1a4d04b634188090fbe0ebca6293d30d720efc2fc88c7130609fca9c8d3e81871a0c404880f0da6201c3a8945b00960e5440887c70f1204b433682f7066e04c406183910279030e3f48e770c4a3f8c78d80c2827b19b42c0880710121f3463583250a92314a098c7cd07220bdc3368581190a0c942a48c56825b0e545e88391118a23045e585ff179d03ee000868310121f3440786d3100e1d44007945b00960e543ef86b901f60dd41d788e7025a19b417b83370262173c6708cf30b7e4b1498d845328c209141fb878c826352ec66d412d97e2173c5f440fb8d06202440786d3100e1d44a2d804b072a20443e3812d0cda0bdc19b81310722311447480fa82630e44232412d87222f1a025c217298a0e44025820d18810286000800f072a0284096839507220074557412d87222abc30b8ac481430004007812d0d06028440440fb8fd239dc3128fe30187030c31940a1a8b60e541c881151561003e000868310121f3400786f70262102c2df92c5263608ec0508b65165a03ec48182b904fe3e645b040fb8cda0fd4024823b0dee0a7c42885810cc6201c3a888090d722d0417d87f509c60f6428f813d079e0e5c236833301f61c8a09ec1bf057215a45ac40a180021a0c40487cd001e1bdc098840b26360fd4962823b0b7e0a7c42887df0d7252aca71804b027a02841d789032ade0ae2050c683053e201c3a8880f0da62e1c05082fb066e17fc5bf413d9676220c2ff8b3482630004007812d8bee1bda061c4b7027a423a050cb491ac219d45a2404b842e1ae4874400f80021a0c40887c7101e1b4c3ed88090d72003c14f804b165e2c2c3368bed0142222444580c3075e5314a6681f508162d844f088e70b4e16ac308897d0b0e25c2061c0010d06202440786d3001e012c597866d17da2c2c40887c7053e02845ab86b91682102c2df87f516b213944dd8b5a81431e24a2d87e91e3639dc3128fe3111a12dc433404b809608345ac404ba8b608345b5400f80021a0c40887c71012003c5458b2f16160e4c3368bed009600745a0404ba8b63f8c7198b42801f00040078a83072613745a0400f842e0004341880928b62a141c994c516850006033804b0002003c050812d01862612096c95b134652ac1fa93251afd030e29c8f190cda19fc404841f0262150416c8cf881432f245d28b150a8227fa007c0010096003c0508b69072230fc4638ca68143003c033868310221f1c4038751101e)) (q (ReplayFast.packedGroup 6 0x41b457f8a9b0642403408b8391146e311a084c367079209940848331068a155c8aa913f1fee428406c82c703c204fc10981b72182071c06581bf0106128c9cc903e827f42847fb8329068e41b48fd80f3027d0cc6198836707920f9c3678109067209b419181bf057d0cc61b381c706ce0f2436781090672098c19181bf04ca0f9c09281b7026650c4019813d080a14e43b08a3303ed04261b386cf079238fc24d81e902a204242b58331068a155c8ba906d066f2a6c806811715d2337a198c3670d9e0f240f481510212126c191d1cb0a350086016802104a90c5e88184b3221502ae884913f058a3fdc13e80d905d20a7c93c80ab1dd90c467fc914101b245bc8a091231b7e43ba187c6d52001096612c92be8607161490692b485f722cc15c42f98cde208a172c3f50ac10b663018d9485a746f481542cd931e05ec1fa84511e1908a6422822912c50a8e2918e2c853b50ec33c8a5284cf0af415f822b143d09362a481ff827a04cc20693588263102427781ff04c60d541d883b3108215ac56981bd02621b12122c39b073a25c210ec1330599083632d865f128107fe2b984ef12da04941918032816f02dc423840f026614820fbc1f7152a0e4c5a941f7872a18120f8c55f26ad06ee5d1928316f106d666883fb1a2d06ce21085328333016c09e4029852200a20b8c6590c963ee203dc3a91249016e04b825100f61034099805a82ab00b41858263180104f658c8874821b026c2c18fa9021a072a096c58301324f1a08fc5831f52072c07f8fc51f91042e125825112a222ca07bd2c71725030e02e8000814333646944095813617d435d8919042e0e0c1bc406d80da53da022c6b901f5003e0d6811e8003000402286390002011420480950426081c0fa80010b060114331800f0fa606ec40887c710121f7c9de8a31131e11444538e3d25ea159413f894b04763b7420589f315a62a745a683911e22318204ac001008a10240228001001e160c33187d30376202451884511f5204443ef92f50aca09fc11d8edd0c3e102a007c045000218e400080451c7a00044588001012a003c061804509fe11c49928bb906e219f440487cd0279025602295310001003e00080a1008a000471e80450002198c35c87fb012a003c955865104220dc434188090fbe10244db80f708a2042c2ad40f78b0614642238499037e4dfa007c0950426084410380450cc61ae4435800f0cea2d3c0d98ad4801f011433180010b061ae43fd809504220dc434188090fbe1f341038155042621ac251924107860edc204884101ee1944355937f0a3204940db81bf025a26dc0078b75013a402c24c90972636012422880610ab63b74300844d24a244f4a758ff081ef02541038001076e011435c88410812084c435830f093202540dc804500020254109886b08fe160c10883710d0620443878809078607d437b84ff08e202640df8495091a147c00f84e3043e4fc426188f702e216fcab180f70ffe236418b882882e3102c1ca831916a903de34188090fbe1f342df95632636245c3ff804901ee47d41eb83d522c5025635c83cf008a000471e8001008a1bdc33186b90ff60ee404a837102e104c603e813082e3011433180010d0620243e686b90ff613fc23880c326ae04f67d380490b7a11fc40786d30fb620244db812d0bf6407c7cc89df02e2178416180e100560ba43a2876c825b4a641ca8b8681872aec5c140958b0604a456781c9092a40ac9bf40458002160c0cc86b9008a17d40b28f070b06012e35c85f502ca4bd414e8564808b0114025801d0002160c0cc86b902ca0254108812d0d62160c35c81650d0a1a741098207076e0f0c4358a5b1ec23f2c26081fe808b066435c80c3276e02540258199042200040cf80c30d722244341880910221f7c3e38045027a26dc11381b508a24b9c2ad41b587ea07d449a8498827b1f3498d89b6821717e4a8d40458332025410382130002084402586b90186067c1f385571122055434188090f9a04f440786d30fbe06fc24a8493091a07c4212803107a618f4268951b021617e443b8e5d008a05c46a68a870c5a234c1c880e10de654e20b8c7df072a0a84a9c840a808b426c8a29067008a43f209ec19f01921b5c14c813d037207dc0648461036904f609e819f01920a6436b8f8902e206d40fbc49907ea175498d823b08163b4c46941b588ae1aca0b8c49503e104f626186b281870004025819f0d2e02541098211040e066435c83c310d6490409e81b7037205c43e784c1018505c62ab889120da3bb481f9121227e00fc80b413d83320254109886b09460004025819f24820f0c1db86970b06084410386b9027a19d43e78b4f1f9617e426081b30a6e14bc29c86830216203c3698171039a320c24c4171813212540b841b3829e041c1814171847614dc32d865f09f213dc019809d047209cc7e88171036a06ca085c68310121f34ab18fa7021502760fb809d210107de0ed81df214506d607080d91fe906ce9288feb223a447c3c1911a82e33fc489e913b227218bc4b7413d833e49042ab88912232428489090c1227e01840ed808505860a8c91a80d301c240fc2499170821b03fc7e2410b8d4e31f2061caf311ba475c1814095833206cc1d783b90d72012c000858307a203ec55380c30d2e06d404a849509261234435820d03ee) (q (ReplayFast.packedGroup 6 0x11c48f48f2b132e15d4873906126ca08ac5fc426b80f244140569107095209ac87d42739c32391a135c2370f2a099e1978b9280f302b488384a900f21e543c9832f0b1e43ec0569107058e0b0c87f8267205a387c8808b93085a3f9a133d0f7015a441c0718fe7295a439c15891ee81d70df48804079815a441c06684cd08e603aa001c0ad220e442c2548079205a038c0728fe721f6000c11b9105085602ac88040039fce017c86680ad220e12a406687910006186c0ac816d155242fc88485251c7d08de0569107019a133423882368007017c3ca8791065e005c0018072846f14d405691071de612ac886932b243a0c9c57a4079815a441c88584a900f243340748fe7006e486423c80eb8856440203ecfe7006e02b488384a9284101e604080ad220e442c254807900fa005a03cc0ad220e033436d8791099a11e48808429221210b47f3803700f101f602f807d1fcd02b607380eb205a3f9c05682371c8d098e09890f6846f1b6c93b8431220610f4880819591f6442a056c0eb1fce017c073902d006e020407690cd21f602e47798ef502b205b4554816701fe4424830806b01fa14948818317221607641bd86db065e49dc0ca80ad1c76105487f90f722020f4c151823700ae00ca08fc1d9221503fe8668fe71552059c6ed9060812b025410b809b0bea15ec17580ff023d08a62df809b093a131c114425b80ba2dc212cc56519da4bd212ac7170e55094e12d8da304aa320412c825304c602ec064828f071a4bd448f81b1198e13846be8d5f0992099c10881b7037229c46ce82b9057a367c23583e708a642c413a907702ba3ff2133cda304b60964131891f1afa0954640828f25ea331c1c681b11abe53146d394a91b3d098e12d8da304aa320412c8273015e098c05c80c70352081c48f8d7d1262331c27084c904d5098e12d8d9f123e0a4432f82731b4e368c6be826708a2098a148c27304b60954640825907120e2c4408291035a357c0968cc708a60b4c35d8266825b17d4420812d10910b4e12d8255190222046af827308a6099c10b903884e7096c35c86b10cea34ea135c2551902096c0d4891f1afa0e2c32f8da715f63ce48d485851abd099e6d3825b1b4609546408d7d1fda239c6af425b84b63632131c255190209642b78d5f2952331c420817a84b7368c12a8c81075e369c1298c1f0ce20e5c02e8bb505ee09646cf8b0d0b7e26d49e0881f04fe1f7c3ff855b09c6096c97a8cc684b7114412a8c8108a615bc6af42558722095212ccb1b072a0952129c25504a60e44640425386ce0ea4129867900ba19dca18868900b6009c0d8809884ab01745da42538c264c14148829f061a0c24a1883a90d120d9c3a6835715f602bc7b4915907961a4c1e49143058e06e415f9043114209ac06991611ff60ba49898ea2849f19cc3378c2a848b0174205424187ae11dc3c28765011908be0c582138a2a3f12106c0d7121100066138001183101ee1d4830904a601ea0f8d3eb0c0618b48db8245293907be3388a5d0665004e009807280db01b452841db80ca021c25692d4838f0b149bb416f855a0ba20abce611f8905562928152827f2bfc06181339f3a34da098c22b00ba0952091c1f127b104262df91bb0f621f242e640ff89b23e82060c571200d02b60698e9081571294239880480d31c1493b84b31d0e4e1a02dc01f00b60ec44b0405b86ce0b8400fc3670652007c05583450aae016c91c810301fa03fc3a690a1218201a48ba900d07224ba2034c5770ad5016e3a683670156155c1a2906d1ec2007c037805b027a01a41a283670aae0ecc056807d0762032c13c844b087207bc2608a02815b0cdc8ba40699ec204f436783c906aa055c0fa81391c7e07a42b580691916199c8ba867d15362044387816e81570d9c00f85810cc6016c09e809d889a093a02dc273003f1d3400f402d8482279200fc367065204241d883b30752007c13e809d068a155c89f8ff700b601ac91487ed214200b4099405b86ce3fdc89f83a90762016c83683510072055474d9313015502761b3801f04fa08ec08483a907660ec41cb8663027a04fc088806b06b6160404e8e0f0246223c09881bd015a099c4bb89bd0cfd02b613e823b072e030412d8441086a111c056881911ea092c4d740ad815a2bec57741238652048c57589770cfe4034404861f03b5027603581b7042606fc44780cb094602740e38aff06424034a2281db9f3a25e20e3cff92216450482082c501b202049cc413f8b020c8a09ec6510419007e08483a907660ec41b3832904c6240400f83450aae44fc7fb90a100b604cc12c90d6826703640db81bf0426430481f80cb0106076c01b84a3265e0b2416191771a3a448202dd13f214204fc0f19174803f04241d4834f0692098c1b38663003e383c02d8133024a204c019933724fe09b415d8a03015e0c44113953d1531048e57f88970181016e0848367003e0ea42c081c905a60c8a00fc109069e0d2413183a907660ec41e2801f00b606fc5c64099815e2bfc091405b8cc606fc73881330426049409e80cb045e111c28a933721b9007e08483c50cc60d3c1a48263075239c42c0809900b6204c00f8661080a172a04cc58104c60bfc19184f3102602fc04c85f682130d9c1e486cf02122a7c1aa827d1c7e126c11d94310ad60c8c1a2855722ea) (ReplayFast.packedGroup 6 0xe43bf411d83be442a080cfe701b6020c7798ef5020235ac87f90fb058e53aa080c0031b76125487392bd056a43ec92890f681ff01e401290cd037e41840dc90bf01ea020c0749103089a4424032844504f2440487383d5008e14140f387730ed248fc3608401047e0472074c43900f2009486680e9037e4182074cfe702d610d488440e39fce00dc1f183e1220a3abc88140ad81fa084a03cc0792202111405640cd81aa133c04640ad80f2440402e902d01aa009486681591de63bd47f3827d006e527c02c86dd0b1e02b488483cd02d6418424d86fb190619e44138b9c815b01e4048c441220101e681680911fce0df403c86dc812705fc8484091a05a113421c91092722440a03cc58f1c3d00960128fe700f242440b1808f889a442203ec479138101e60128fe700f241840b49109088644048858449086e441c88181e700fa1dda03cc0251fce111407e8159004a3f9c02e92391dea52ac02d8152804b07d40ac806f02ce05b45549061221203f488580250a4a054471f80c7217e381490e9101220a10bc2ae841d220d009603781f502da442418b910302ce418455480fd01ae056402e8213220200f47538e3a8013017409b4003804a40b487d80e31fce442c00490cd03b202b488384a9019a023c38e871f065e2ea487b8003260e01cc873803500f1000e0018025205a038c7f390fb015a441c88584a9001243340ec808f0e3e2ea487b8235017202ec0ac80ff0612024c14a408fa216002486680ad0402441a012d10b0012433405691070b4212a40668025099a1e5c03ec71f04010096056910708f2440401280ad220e02f42388475101a4412004d10b000602f405c80bb106240b487d807d20c2002438a808f053e0a9408090f7217e077c11a829501ea3802047c0090dd602e405d80bd106240b40748fe7006e00940569107019a39f4807808f22024414238880c801301f483080b9017602f4418902d01d23f9c885800325a20cbc723815d02d64244884822f22060024467809080fb442c0db90bf03be000c05c80bb017a20c4816808101d23f9c01b90fb015a441c88584a906de0b1c16190ff06c243da012c559015a441c885800302ae40b401290cd01d23f9c03e859d001244248818219045e424413392ed04d642fa133c2670e2909ae87d80e91fce04040db87f902ba4182117c1070a4a05fa10cc0092206442c05691070b3a442400181df03c6079485f909121fe0d2c85a407d804a43340748157205a01f4885409181224412012c157205a02b4883910b0952000c06680b903ea16840ec822f21fe086484882372202164c3dc87bd253a1c840ad81fd20c22aa40b18025221108de23c95791c3d08be88580ad220e080488581d9015a441c2d084a90e361edc2ca869f0d422bd4886422d80ca440a0abc0ad220e442c2548003019a02e407290cd0b42055c1e48219820e07641a5814f0b2605643de872103f9055e05691072216039486685a101c603348488aa926d21c7419780f6826310dc88140eb81d64422080c0030cba194c32f80bb1de60a7c152821921ed03de9868fe681d705ac0db9060804b0174080822e800702b4883910b000616748848009002b10d48814009817202ec05e80ad220e442c2d090cd106240b400a9105004a02e405d80bd015a441c2d090cd106240b487d8009017202ec05e80ad220e16848668831205a03a47f380f70fd5005605691070b42433487d80b9017602f4418902d01d23f9c00a900f25ba1baa00ac0bb00130a7c15682a521ce3c8c87b4003a216000c8818009205a005486680e900fb024403e9104812303a47f38037015a441c2549219004b02b488380bd08e211e4a599100802b020403280ad220e12a406681d9002a005c96a8791004a13347f3847900d711148804015802a02b488384a921f60b0c87b80eb0f2a1e4c968858f00d6233c882406b815a441c06680bb00d63cac8738f23053e0242035c47108f201aa075c0ad220e033426684751d524412035d10107c636da012c03700de07d4056910701723bcc77a92d1065e391c05481591552059c07f910920c203f403586790a46079c812910107a614542e18156802b443487d808100ca02b488384a9019a02f405c8ef31dea0b2431584ab04c21e543c98791219a0cbc2c7877d028e186c074802503c643fc85f8fe700fa424401b8e47220a0414046815908e211e40a78e3f22020d449d9822d110d0026001910300ca442c056910701ca43ec8668009220a021c00a910d059218ac1304079856204c2012cfe7295a439a00ac0bd0176188a004d0fb015a441c25480cd00121b6c37292770f32009426684ab07a611c46db910c8013039486681d921f6019405691070952033400a84ab221a3aa487b8e9100124b44012400981ca43340718fe700120f54054910108824422012c0ad220e12a420a401581ca433403280ad220e12a43ca879125a2009400b80150829009687d80bd1de60b1c16482c321fe443487b807908d24cac01880251a3a1aac361407981c63f9c05680eb220d000e0569107221612a40018079220a0fa4135902d01c63f9c87d82c9046e44343ca8db7065e03ae24580ea84d7442c0018079220a02b488384a904d61bc43cc823721f509ae885800300f244141f4826b1fce03a487d90cd05920b0c88690f71b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x37c0fe871d065e03dc015902d037e001422185b0805700142cd802b1fce015c86680cf004a391c370910b0e3e3f5a056c43b2211015e10b8004805701ac01580d321f500ae002859b00124424015909100ae112421b91072206129c11b40578b3600947f389c3220e16b4866805726d100ae0049109000a166c012910b00563f9c4e191070b5a43340ec827280af1c741978e468057154402640099af60016012802b000a00248808057015a11c4243902d0086038c7f38433009a440c84880d1011a03ac37340d1800a0094056847100ae121c81680092202010c0718fe70866440c015804d2122029c0688e3b219a1ddc0db91df01dd038e72380cf1c9502b600280570972000c27040798d9206ea02bc009220200ac02b804d1fce00f4882802500f240b472380cf08ee392a03cc05700f2442407e817900560174a914079815a01e481640ad8056015c02680091fce44048828025117901e600491010056015c0268fe7037e43345d8910a80df0b040654057a20a01bc02b910880df00248808005004a11242178fe7220612b47464057a12244140049101000a009402b84332206233c3b987770b1e477c22c90bf036e06f4866902d0086034432b4057a122441402b8fe680d33f9c012807680af0024880803d004a22f481681bf037a433485f901b015100260028025087e109c7f3910300124244241910501d2233c816877723be06f40774009800a120c0158005001243342139103220a10fc7f3843b2212442c96f889a801303f402b817300110016885806f2212441c0158005212201347f3807900d2433203cc02b000a424402680fd00de4424883859d00f2440402b80251de63bd40df81b7038205cc37d81e9093640b485f8f95026e0c04071835d149e10446b5855d09124412034c1d90df10016883806f221200940f180691fce03e438280ad02824334002818080d301bc8848139220e167403c9101004a10b4881852f00d2290c0c290cc81f3009407c40ad804a1c1422c80ac81f3036c6e9407980de4424883802b221601e486680f9212201345d88fe681f3037c254859d01fe42fc07c8a9081ff06f411b902c80f301e4056c1b7217d01e6885806f2212441c05690910952167401281df08b201e438691030f7a164c2ac855d23d24412056c02b009a03fc7f3404d81fa01340ba800880df441c0378189031605e48668fe7212202b488184292202442c012942f0dc21c7c06f85a126d102b60378189219a05e4848818b1fce205488340919fce00946e5406fa20e00ac0128091219a01bc7f384372206017491c80fd212201a488540799d86079a034c0df0b4201a438d936880df0094056910100de43344e1902d037a42fc0e98078815b4334080909100ba02b2080c4431fce037c01289288123441c04880ff089a3f9a07fc025037e270c8164079804a38947f3402b80f2040c88091090056441c27f802501fe440c21c8fe7020250ba07fc103220201e4884802b220e13fc01281e701fe1dda081c12900f24424015910709fe009428884451fce040c81681bf219a23fc2d18a4282070094081412980f24424015910709fe00940949103295611147f380ff206904a621594aa8207391c080c6e101ff1ea42a1809d8b3a442a03cc515220200ac88384ff004a10d488183d501fe02747f3803d00f250ba04ec5130a1e027207fc5152202144c2878479205a06fc86681bd217e03fc04e8fe681ff074c0128e2480f34d4c36e402b825203fc03c91050202111c3f3802b004a530c5204101a2020f5c27f8025294a0714816804308ee0ffc3b3876f24ee1b944678e47220610cc7f34079820200ac25c80ff09fe14e43f38467180a14d41e98519220600940e0807881ff120c21f8fe7084e440c28a910909fe441488583db004a1e7407490cd037e40b2077c459217d03a672c8e46805704a40154079a19a1e74885402b88e201e4866802b08123bcc77a9101155613b4081813d02a64244074910908e213fc01e80a90db61b74382876907fe00643f7402b89fe112428a8fe72202035c01e8025085e01cc88186dd0ed200aa03cc47109fe00942048e3d2202126c8488079089210bc7f39103007a00ac3b380eb80d2442a03cce3d09a6009400187551f1e1944885887b1535009601290cd01fe3f9c0ab910902d641840db90fb004a433407f8fe702ae0f340f48079220e057426b800301d620cc87b82c32216166c884816b20c2126c37d8151205a033c02f81591de63bd485f89d101de4414141836c81d701e48838025219a057488584d90b3643ec07f8fe702ae0f34884816b20c2126c37d8151205a033c02f90ff153e2a8c16380ea82bb056401290cd00f2441c0a8902d01fe3f9c0ab83cd03d244240b5906121f6126c37d867901fa06dc85f815d21fe2a7c5f786ed129a43dc86588711c7a443491482df21cd057601290cd01fe3f9c0ab910902d6418400183cd03d206dc85f81c109361bec33c8151205a00dc0678079220e3bcc77a83b1069635ac4539105221627bc1209101091e0f92075c0eb23ce14d485f80ef2209055e03c8447220d054603c9107004a43340df906101fe3f9c0b58101888e442207fc0790896441a074c44b1fcd01e60749103094e019403c8025219a06fc0dc81c320c242fc07f8fe700720474080910107aa) (ReplayFast.packedGroup 6 0x3f9c001910507ae00e400490cd0ed248fc1ff8477205a06e40058e08802b10d4008401388720046008844b1fce001483080390006441488180251ce5004688380610006441488188cf0ef61b94883800520c200948e98fe7002211cc03540118012433400191052206233c00c902d0ee649340dc90bf1642442a004d10b0012441c2d080df00064414257800520c2009400991030022440402383d708e6015c2668fe70f2a10dc3b588932211004600991030012442c88385a103b200148308429085a44240088fe680270024885910703b2000c882802507b600548808013221240943bb871f1c2d0056001910507b6442c00491070b42037c2578473099a1e5496890248027002488591070b42037c0ec80250886024438e81fc8013442c0ec8003220a00148308025002644040238015001211242178fe72206035c039832f03b500268848003220a021c0099101221612bc0ec801500123f9c00290610a0a0f5c01284330f3a440a00ac0a5002a3f9c0029061002644040238003220a442c257802500e61b6c37092770f5238ec881842f2212167c8f8401580064414009910107ae442c0029061004a10cc22491031fbe4422009c0ad2216076400290610b3e03a4008c03901520dfc384400980be035c9468008801703d485f400380064334009910701be009488581d90b4207f400891010016009438e832f285e3f9c09880112202047c38e401380064334068800a8007002c0018013205a005425c848701ed00560059107002a00940089101007e3f9ca17832f01b6017c02c800b00d2424402981e9217e020c08e84a700064b5416080cb0982443416490fa80d3002c02c8069004a0044880803f1fce50bc36d870501fd01a6002906101e203cc049406181c243ea02cc0112202009402c86db285e00fc7f340598022440400592770e0a079c8818119221500fe226800a8027002c00984490031004e01f80890022440400580251fce033c009910b0232477c37092fc80273f9c0089101000a0094881801301d61b6a01fc00500160044830803f003211247f39101008e0094071847101f100fe008910100160014830802500a64244079910b00b201848818317007d0186217800a80b3002c02990912216078c002906101e6018404080112202011c0128003220e035402c84a9220612fc466843705824a340344059894e00fe9c3870d0ef638ea008c011205a00fc00c4053820a05fa01fc43b001500461f1800b000a418401281010916014c0088fe7007210ec88380db00e61b7491f841109fe154c08d80f301ea424471f90be8023110c005c011007e002c2169100801700fc00590bf2216077c002906101ea44240128e090dfe105c0d1855923d100fe8859109220600440029061001642fc07a8025015601aa008d10b08a23f9c01f80d921f5002e8858129220e0164816910908a2001483080250b3a06e486681d901de037c0fe871d0e361c8494e87a70f32057c84881ed00164404245880308d212fc11681028017037c2ce802503b207f439087990e3a1e9c381871b08a2001483080031002200c0058011020601bc00b412980b240b48858487097244240dc90cd08d203be2cf800520c200941e983e307d2440488185050f49016622880ef00b2442a077c44b003101667f380cf007f4424882800520c23f9c01c805f004a0164883859d095201cc72486db0dc21b9493b87a90f321334238810301de00fa081c7b724ee12a42ce9105004a12fc2609103221a52342ed8603204a1514303867f0b220f7430d920481df442402c91070b3a3f9c2548025000a418401c80730dca1e642668471101a156403ecfe72212441c0029061004a00e403986db0f6e49dc2ce84a91c9210ac88190250836164c2c883df03ca0be202cc00520c23f9c01c802500b201cc36d9277090600fa02cc00520c200e40128471090e038c816403fa20223eca119102803343ec0948fe700fa006402c80250ff20a7c15282628033439c00c82ad21f50066081800520c203bc00c807d220e035401f808b0dd64b442169025220503be0029061007e00940948fe701de391a094c44500f9027604e84cc81df03bc3fc407da20e440401289c31fce0014830807d221204c470f86eb023f4b440f3407d9c3e1bac38180d50a0a382400c807c8233001483080250a4a24b484841039fce439c01285e721f5040622080052446014c8e340ffa70e442a07cc00520c242fc7f380cf004a000c88089c30e02441c88484b901ef16b427040ef8dba48fc1ca811881a303442248fe681a303bc370871f004a047c06840ef800a3afc83040eba4ee0c5c71d40d1a1f603740fd40ab91f6542c704408f8aba068a02bd42f1d8e02aa015c087094a11cc8ea4009807a02a2002c0050b360094015902d037e06f486690bf03a6015c88080d1220e037c0fe871d065e50bc7f38009011d034602b9101005640b40df90cd037a42fc0e980050b3600940688fe7007a035c9be40d18866440c02b9101005640b40df90cd037a42fc0e980050b36009487d80dd03fa1c74968819480af00ac81681bf219a06f485f81d3000a015c21380d101d310fc7f340d18b36009406b81fd0e3a1c7c19780d1260e439a068cb01056243ec87b83171751015e015902d037e43340de90bf03a600142cd8025220e)) (q (ReplayFast.packedGroup 6 0x5fc0c4827f11660aea0c4c18b072204e45d38f990815061697282be82ff231c71e94ab030205d460b805d0a9619fc404874b024a145c08880af080a15243498185070e06240df86fb040e05fc08e82fb051a54b4442418b98e631dc7cc8c7482ff36841e18839176e0ae40bf823b072250045e64189824a194c4638693030a193c1e892af023a0adc15a8271047106167ea88da830352ac2a4843d0bd505fe056811b0272150449e4179806620f49df417582ea092c08e417582f205d4796811d046652ac222899482f3152471e867909da1a34343868f0a32512405a905d07660ec49eb80ca82eb0c2c08e4029805200720b9c74d12b24e8c6ce842108462bcc944846882db030c51a41699c6a38dc34e41638b2e18ec285415f8722037a0aec2112229054e02e8060825735ec050c153047a030c0a980a10b7e017403c812b10f23e141ca933d07222cf411d81030409054e4ad812b825614e442e8202825704ac6bd89f2825735ec0b1812b00ba537406181530a7205741af949504620662095c15f0b7e04ac4d18669245617f439b926d1012203c54d87df0da601f48088b0882bf057c4c541638e5a0174614415f8b7e054c29c857910ae19fc8e18809100e1f34192831502af017409c415380ba2cc406189a7072241bc344805a8257055c1a2806f15b2054c2b8812b2456203c36983450a7217f49f941578a72055c447905f036230420abc5390fce223c1fa815326361f44407815700ba53740d8815d87220fca0abc06f1361054e29c89f3115601bc6988d430fce223c1fa922b10121f3482f81b108160e449ab8c7c82a30e445c040f78586088c91d40eb863202b206fca0d1426017450d80df143a02b491588090f9a201c3348151141218dc5058581142e03dc07583150202151c19241519436037c50e80ad072a274c91588090fbe1f3433488c3142d037e06f8a1a81d7286c06bc6690b360174056922b101e201c36991b502a217f4a7e86a50c5a0e441cb84c701d6035c4278a2481af054402e922b101e1b4c40391b50bfa52bc316859d015a0e442cd80eb0d3e030c4c885f501ad054602e80ad270605443e689e314ce030c962823b0722040c50c415187260a7c2cd805d01d5038e01b80e281ab035491840b78b0202da0a0c369145d04f623f83ec827301845df41318d7240f2097c6b50f9d04a601d9033038d047e1c8810082372e842058ba3173604bc094811b0bea416c08f412f9736030c5d140158e661ebc00a4129803a089a08dcba316ba1d345d286690236102a08fc74d1749046e5d0811b0bf217f438c8ba4823b13b4126411b8b7e19fc6108056820750c41d4836707ce0f240dc82be820331a463780c3019331bc636832911de23c4635874d18e2544491585fd101e25948db86d31271031e4f28a95022e2b82037c2170b6a137c037886b0d6e0f3a037c1010e9a0d8c35b80c9017a031c10b85b509aa1b5c25e806e8203040475981ab1336247a080c6b70ae2479c2b68b7309f646fc6db40ff8aa2152469680ff0202152429c86850d7233546528d4104a61f146a2410180ba04040814119803a07da081c549171104060fa8549298a4cb207fc0ff0aa2007207fc05d03ed03e61ca89e481df03bc4f240db8aa6036c2a48a4a81b7154c06d8549149103a61c880e881ef4b141c88a1681df0e5407440db8aa215242a98a430a92154c29c80ef144215fc06d40ef906e20ec341880f0b12204206dc5530a92036c526805d015a198c1ca87d313ad03ae0568395003a274a074c05d0159037e0348a1281b714e42a4855301b620dc52386690cfa201c8da860910121f7c3e692c5004a1eaca57886f136a53b4265822306ee162c39d40db8a92154c52240d78d06201c8da880f0da620243ef87cd0b7e4c6c962891704764774056839501b62c1c06b8a6281b720bc62d8a2c81af203c36988090fbe2c1c42682ae815b27d405689f681a315ec62e40ad93fa030c056874d13fd02b64fe9437101e1b4c40487df081616fc061882b1052273c306829f0bde09fc30989fb03e227a2055c5fd0815029605284af096e464a052d1910962467204ec72914e9024e34e864b07110246147812c80fb17f42c185f5045101ce8cc951926fd01be8018a8d0ca204ba035c28f07560e32030c061170d01a63a680c280c32ecca1b8bab00c22e840298b77176616f440487cd0b2e1e8c5b2406180a62ddc29d859b1756189c3418b6510121f7c030806907ea102c2df85dd1a9901a60298b770a7627e45d5406180a62ddc29d8bab0d0620243e680598476312a029cbab170e014c5d0854b13f6150434188090f9a52ac1fa931b0815015e936840a80a72ecc5d58933170d00fe1cb9342804b17f49c0401986e621f410885830136072c1b9833f25e90056272901c802719ac85e85e2802302846a0400b99ee00240618cee801333dc6798329125624bc67a874d19f248aca8885fd101e25948db86d303ca0b1c31684a901c2188497983a3072201745b740058cd6093a001d10b001644040088427220e000c882800508ea40b400490cd037242fc0098fe701b600542ae807c800b00940098fe7000a418401c801100164404213910701b601cc3728799000644142528015013a4422005c00520c2004c7f38039004a30cc0029061002a442428280250026) (q (ReplayFast.packedGroup 6 0xab415290f31e4a44b2058c1e910e1029625984af01de128ca11921d0a56136c43d80ae803712dc259807100a212bc052829f003602c405c842f226a414c1529150817301c402880b1053e12dc25984af014a006c824912b054a452a058c4b7096602c425184b7096612bc00680a5053e02e48b4919b01b600c401783f1052e031414440db896e12cc00d9049006e029c03a86dd0b1e128c2348471011902e6241829f00360034a1183eb243a12142958379003a2452052ce21085e0292058cfaf085e3e5a028c071096612dc02890bb085e42ba028c071095e39ec03884b30162426414f8050816310c4038409d8ffa0c7c7054071896612a403890b7086a42aa038c00d095e12cc25484b7053e02748b891a7233e46541f480db0a5214ac05c80b100e241f2058cfa501fa170c87a80b10cc20cf443491ce81630a7c8ff84f122620aa40de904e80e312a47d284af233e12dc8d3800d014e00e403890e501d219848ff84f1226204146ce8615065237c48894071807202c40b38070817312a48b880b10171036e25984a9232a12bc90e919e817305640be820d21c9027625984a901f2036c8b28c0b030602741a08e3f22f6431c05c832906863aa488786cb224d02e671f8115218d02766058183095212cc7c6800d014e128c293813b013a13c457c8107029e02e443d81f282770ca41a18ea9221e449c2209181007a37c208ad1a1122241cc6e190de81b712bc254852501b648748b540db801a12bc25484a301b503e600684af096612a425b84a322e6036c8cb405180a2424c792801b211a0ab48114051853e0a941509023211a01440bf40ef853e463c8a480ef208e0ab415290f11e4a44a2077c29f003503a619e81070e0d036e2928183243a10947cd802f1cde0552060c10503da060c1448e3f0a4a3cea04ec1831b39021e02e818a81073dec2fd8010805b00b402e80ad072a03e44f2402d81de021c016827f25e900b6043805d0136160c04184510b6e043410381f514f229a4056815f02f6131c2fa8583005a298453a805d013a29540608a7d0d720ebc0b281710dae04ea060c7ab245e16a204ec09b0b0616dc7a88c830add021e0418451013a03a449f80de810729e453a808304fe03bc0168a3d14c2017405680870fc21f943e4878f0722037c060828f14d2036c7788a2a81b7160c2fa85651fa608ec103926507ea1d82060c02d14c2022477f8860810f29d476e8a6881070174056839101be28f453a8a690b7e020c35c83af1e3e0e34329819d0d5e17e499481b114a9020e53c8a75005a298453e8fed11462952016c087005a044453482170afa020c5158a75147a0fec06080890396067406d8a552062481ca7f40db81060174016940514963a04a138eb2818300b4041805d280a41a45348a2b147a0fec08882170b3603041d39523247204dc8148fbd006a375a060ca2b14aa02740d09030805b29d453482170afa020c5158e95039202240ce802d01f228f40608a55013a036a060c2171496153406040f9800a292a06dc3fb1ed653fa016c2171d2a022453a8a690b7e020c515805d015a00b41c880df269e045404e85390ba62cac80a83048107017405680830aca03e2041c0ef0106044406d809b1d29036e02e80ad02be1a2406d87cb0f5a28ac041811101de1aec53a857d042e3a540e4934f056e067452a8e7129fe28f2041c23b0d76017405680e901be020c06d87d50e9e085c4319401140d020e07480df0d1203bc02e857b0d76085c04140db94d229d411d8a2b274228f4043c0db10b9021600a82cd0f82254a041ccd501363f4a040c081276220243ef89a501062024042808101862682042c7df010a53941c0408390121f7c0c0891701060e54122408390121f7c0c089170f5e020c043887302e6140c4b98ecf127600144ab417390121f340c081890fbe245c0b9418b82ea016a0c4d1dd04763e9c1c0418190121f7c4d0818111f24eec4d541818102021c0429335245505fe2438f7082e742e447e409f800a002a040c9bf00ba22e40408397010e02141c88905075e0ea44e688df0ce24f0c4e34081923e05fc4258181120a533c0438083010225ec04f89431d9e27340b989bf2106271a0c0c391030105ce040899312f616144af89cd2976062a04fc17f1096065c04f81730102264c4bd8083010e3c543d987dd010a06220bfc993010225ec0418087010a017445c809f02fe250c37b89cd1e2a1ecc3ee8189938e17c44df417f822e14f477c41738dee2732040c05d117205cc4df899302fe273400e850311be19c44e381b1139a020c0438081010a17f40c493c312420e5c04d850d071a2e14813418b80ba05cc45c4189810e02040428f351dfd060602e88b882ff017445c8b8b02e70e44482412f80ba2d5a091c8090f9a312a08fc05d023e0e546068138823f0a7c00e8069053e2a6208ec11f02350016097817502fe030ca55818102e6094c00284ed0a920a4c092805d080a0fd457d842b26ae14b43e586530c9e1efc463811d1166083c4658257047209fca0b8dad279e048a0b9c4ed0a920a4c2a58173031105fe0bf812f8a9213b4097417f8a9213b414981811c7a06240bf830e83130494a55840d080a38f40ba888f10b206f40db81850d260f3c76582fa82ff52ac2a484ed02fe10ac296417fa95601740928405118e) (ReplayFast.packedGroup 6 0x24e0c9869701260afc15d80e709221a4432186b1015e064c32484d30862111c29681ff0196081406c81f11e9d032e475927f0ebe09c40a4835881271a4432186b103261a6432286970c92134c06580931bfa10f4218844703ce14b40ff86490c8614b433181e31e6e3cec7a38f4f096a0d3474641e381b201d436d927703e60804163821301b247e40f1421383ca12dc09d420f9bba37846e293091b9103be06780750db60cbc93b81f301de3e4c77e84b7020903be02f84b5254603bc0f28f0a83e33cdc79d8ec926123bba067c0d9019e3832065c6910c861ac432480af019607c416b829b043e10f421884470a5a07fc10280d91e6e3cec7a78a0f1ddd081605781930c86192421e8431088e079c29680750db649dc1008afb02563e449518f0884033e5c7c388fb1f6107c634886430d6202bc17181ed84e20f2a065c4d30532136c34886430d6202bc0c986490196074421e8431088e079c29681ff03e23d1c0f68f4e83ff02bc6f681ed1be507c606c80750db649dc0f981f103fb3b5476b88fb1dc907ce7b68f6f11f63de20f8c0d9058e04ec07b8f2109663ca207bc0d900ea1b7439286db0ee20a84111824701ed079e0f38ddd009237120c9c2771baa064c136800308623cbc06c8f6925463d5a0f6c12b15f5064e348819283d307540a741e7807a00ec76a41e39f623c2c9518f9283b708f469a41d38c86192c3938356838b005c36d41c386d63d920e0c0af1ed106ee0578afb1ed101b6331804b146a104c51d806d02f6030a0d5c447088210d47ab8f5d1cce3d520d0c1a10c1a17ec6cc41a185b236420cdcdc91bc2177c6f940858a7a02120ccc5770bea026c2318403093d02162c28084832f1614272907482df17f40b7418b89ca1614172938882df1f8441088ae82bb034c0b7413182423c1c623805d07222dc2090c15d024201bc0988677009619d41d68667032e00b408b8d411a6a062c366846f1949065e09086770cea086a0c5cbfd1a8234d42c68af08263012c098416d872e247a0aec67500963372090c04b0262048433a88d1265904860988253024219dc33a8667075a057466e8bfd05ee05b497185c51a8105b665283fb1a69057633a813104a6048433b866702ba0eb466e8bfd1a420bdca21864125c61e6c3da83f50a1204442e894ee82bb16f42e28d928263017433a8b88824319d41a2807f0cee14e435c837302b903fe108821700960484a5d80fe824352ec025802d075e07d435c834d0d6617e46968ca50242351207fc90b00e703fc2ab404b80e61d34061805d04861d340398131031608440b681f50186012c35c86850d62190c33a86831f72202440887df0f8e065c6a58d73196635c4a828d6e832f34cc7f18c9e8317066c098c74d00e604c4108816d00ba0ebc0fa80c300961a0c40887c70316065c0a887cf04b20e4408d901900c1062e02e874d01860014608416d825600140b64131875e01cc3a680c3009601740988089013606643e78c170bf219fc404880f0f121b4c0c5839116c506665fb812b0d0220243c48bbd0317062c08d4197979a2d2c62f8c47142619b49fd418b971e01842058e5f16bd04c602583af039e1a6c1d783b724fa4b2a039ceb30316065c0258217298a01cc26b8130832f0ee448f418b8e9a030c02e891f075e251a0c0c0c3128d012e0c58b8b0e9a030c02586510cce19d4095867d10121f7c501845107220602025c18b1716065c025874d27e217e40618b8b00de0e440808bcd186a19b433f880f0da6189463b418b832e2e2c0c5804b8aea012a0c5c74d018601745c0818b0a9e3f320cbcb8b0e9a030c0cac05d128d062e3a68306831305440c0cc7718e64bdc63a417f82e645720bdc6030b7a0ca40b9801327d6295ca2291b7101e071c3ed86d30d8e44bc2e484a701c204120b9c17302561a0a0b9c67f0cd648ac0b9817502f60fbc58e805d166505ee3a6817302ea19fc335922b163a047c6c7417382e61a0c33f866b24561d3468c41739af61a0a0b8cc4f0a7e037a07cc0f92529020604091f482cb020462d40178102005a0afc0810b31051e040814682ab0204130414f8102498a09dc081265d04560408e1a820f020494841058102413207cc0810d8103be040877c81d3020496a40db81024a9a053c0812469006e00d8f6080d301c403480a71ad1031602e86bc817b319405dc05d177502e601b8fa281632e3c1c88c5e814f1d340618d5480d301c403480a680e702ec05e821480d301cc058839100d2317a058cf070162030c32986751e3e04ac13f8d531e063542053c07100e635940538c65075e137401480b118120bdc78386510ca6199c33a8f1f04a609fc2e294e50fc21f641d680ff03fd02c633b8f06814f0e4403940a5872a23b2039c05d172e01a45c740719ada01c4a288d5900e608ec061810318cd01ce0398809083219fa039c7cd258a359a038c05d1731014602882a9055a3c4a028cec5054a3b2200dc2091c69003603880510036111c006404f8d220f3a006c00d095e12cc053829f01de02948b68f9f229a02e482580e7009e1c2c83c917d27564384058912d054243cc9c681c309260f1c34e404f853e02e48258b010eea013c0de8f7129b6444403990f3054244b416d9203238901ce0bb80fd230600f418f87fd05da42b4039822b065237c489640b9853e)))) (q (q (ReplayFast.packedGroup 6 0x1b40498dc9037e356c6d8402f80da01dc6f4862b1be6010434c86910cc61a5c7548dcd2872371415d82a1005e128403780791bc210d46f689db041216e40df8db480f31a5c020869900ee00bc250806d1bd218ac6f98ea91b9a13040498dc900c60384253807901ca06fc0a18db51bb206e45be8dbc80f301046ee83d500ee37a4253806f0d2e1a6401784a100da18ac6f98ea91b9a50e46e282a101260aec0f38dc9044a0b1403180e10cc6199403c8db52a4606f407880fd1e8a053a03cc4c10cc61994063804b1f16013a037c0412872079c049827d1b9201b403b8de90c5637cc7548dcd044a3774162806301c201bc21a818d0322060c6f08db51b8236e425383d501e607a2037c093287209f41b5806d00ee37a43158df31d5237346e282a10d2e0aec34c86910cc637b40a582091b6a061c2dc831d01862c0a017d439012609f403680771bd218ac6f984c10082190c348866306e611aca118469015e01bc227802f054e47b42ab4041a87201dc03680931b920b140318de901c211042158de1094e010403c929b1bca37b433186650412233c6da92d11f8a06f40df80e901fa3d1203ccded012637146e4806d00ee1a6432186910cc61a5c32482bf1b620ab456d89db20b2071c2dc832927fa3fa2020c093085601e40cd8dc91bc2177c03b8de9088209f46e283f500da0b14070808d08a24a6c7548fb71b62373402086ef044226e43928083050d023603b8de9094e37b403680931b920b1403180e11bca0f6c10490251b6a4b440c38177015203a203cc093085637846e48dc5044201b4a1e90f90e6236c43bd807880db01dc7a18dd1124e032c370871f0dba163c36d80931dde02340608f2f019e00b40698ec9007603647a385eb00d903663318665088210d479b8f3b1c3e0f54706810701e2548a069c2771e5d033e0c68177030e3d1c72d8fc11d49030603b8f431ba2024c7778927011a030470680cb0dba163c19786990cc607343fc89c301c6035414f8f3708e23cfc1f1825f27aa3d2c02884a9020a0e1479940c180ee3d0c6e880931dde249c06083731e5d03060468e3101961b6c382832f00be030472d845902b639fc0dc8ea481833cbc71880cf018208247a340cf9e5e033c9a6408d81961b742c786db00be3cbc0468e3102ce3a94067c3c31e660b440a38f4a8183191c322933901823ccc25381051e9502360ac86630cca50140678e0d006e387c0468f3708e241a2067c1590cc61994a9181bf01fa3a940b08e5a8197198c332837d1e6e37ac5c9807526163b24706803902b238c4797809d280a026c83440a99b7207546e040a1812601dc6f48f051e863b7c4938353289d024e03b809304e23d72049c27104da01dc077892701261d7c0508f2f1d9a3c5c6f582c30dc61d146d940a184da03bc03b892701261d7c7668f2f05423c5a049cf2f1d9a024c1558deb0dc61d1479782f300963cbc31581c081271d340dd4083a5fe092203cd29b254a379203bc4470c8e190c32586910c9201dc25d84b9097a135c4e2852d0d5a01e40958aff15f63ec203cc0a100ee190c32586490c8e12e44e284d7097614b425e86910d5a032c06c81931dc63e447cf803b0df901de050819300ee3b8c21e84311f0600ec7a38e9b0db649dc7c888fb1f5501de0508093032601dc218843d03ce01e405480cf010649dc94380d31d824b6c76240a981521b6c93b928703fa034e0738f3b1dde3cdc1ea80d281cf513c0738efb11f63c2a03cc1930126028403b8431087a079c03c8271019e02a436d92771eae3d5447d8f64815302a474d8ea4819f03b441c407980f2020e36d8e9b019d01e621e927703fa01e478e8f2111f63ca203cd27701ee3cec9d38f3680ef10c405080930326198c21e81e700f205249ee834d00ee1b6c93b8083040105260c98093014210f40f380790142024c34c86430d22192429686ad0b6607ac41682dd040a04ac06c8afb1e9d01e634c86430c923e2c025852d080e17e42638663069a3dec03b83bb0db649dc03c8ead1f262ec47c040798cc6076c2de866500f20d1466e862d04ba1fc447d85010386510c5fe40a181261a6432186491bda10c405081491f16012c6f7852d0776101c6e0859f1a59052621880a1029203bc0cd40a19bda191c321864b0c9212e426984d71bca14b44e280a105f90526218843d0326024c129804b1f1637cc10780ef84e23752073cf3b289e3bf2067c075015201dc0678ea502d606fc71840d384424cfa049c0930d22190c35881930d3219242188447131a14b42d981e701a603bc0738f4b1f260b1c0a481d103c207744168e6d1d2642cc71f826503a505267a580d9027612d40578fb081cf07940738f371f02036416384b302bd03be79981f301b23a9a073c1e501ce3d1c7c880d9058e12cc09d40e781ce01d436d927711f63cec1638213015e3e5a073c0d9019e06fc1048e3081a737446ee8dd91bda37846f782c700ca12cc47d81e504124b440748db501a606fc6d840938d22190c35886630c92024c5fd8ee1087a111c218852d01ce37746ec8ded1bde37cc0ed86a11f0a06d2073c193087a079c21886910c861ac45fd8ee101ce257406780750db649dc0f9820105aa03bc10982711ec9039e21886490c86111c29686910d62191c32589c5019603640f6820481973d1c7a5812b15fd) (q (ReplayFast.packedGroup 6 0x30c0b988110f8e01740258071006e046c01c823b0aca2d6c3138b6d000a256c53b94df0fd22e5201cc05d0056030c0918172806f00ac061817310121f34017803704760e449628c60806f00ac017856507220404618862718860014628402f80021a2402e802b009601c4017922b10121f3401b80c30c260ea41b381030612260402d867915ba0a3c03d823b04a2021c059813718964b1467387c30c6e32aa01bc02b009601c49158807236a203c369802f053e259c6a8860f1aa651948db8397123e352c099800519c614ec0b28d54805f0174015802f0612030c57b402f8056012c038801d1bce48ac35d8809100e218c3ef91b5018635449408d52805735a40628d57005632bc01783fb19d60014690402f80d2355c0158caf1aca211426384c91d66353a015cd691aae02ec632802b0d2600dc3ef802f1aca22c42df9379013609fc15e4037817a1fcc01b809b018900de01b802b0d2600bc2c1849d1ac900de01784c729f6359201ac20727e900be03880bd0d7200ae00087fb1aad008600080d080372a2408f8b8e802f0484783400d80ba2eba003c0e103f216aa000c0010896001c29c86430cc60004006804d0c9214c400385390cc6000403f85af0689003600080070a7209ec00d400780021134000827b1ec100060008373000d0006003800100ee00ac03680930cca003400b827700423ad476f816701d50086493803900ea1b8c3a280211d3a3a641628036804318ac0b3802d009605fc40487cd004229ac9d591b68043198c016804b0cca02b41ca86f5236e28fc53989e7076a15945164017800e09dc0068007000201dc015892700da024c3318665002e3a740178ec11c5601d436e858f0d7e381ca9180fd1b8e395200bc2c5004218ac4938691002e0f3c74c805f0d322a9c7288ee5038a4c3a00bc2c500be1a646f58d5b0db61b84371871f0e8a013c55382e90542005c0a28ebd1bfe3a847548eb11d724a1471381bd1f85005e72680171cd9008634c8eb51dbe00ec0278aa71b8e39a2006c007005601b4049807700423c140068e41006a06fc76f8d5b1c39003603680770126008478282c5000e00ac493803900ea1b6c3718277082e4a1c3a28edf014204a433983c305d205747ba8e1d27360cac0dc8e8f01ea077408a813b034608242e38455001a13a47324035924e198c04e81bf053e010470e402180da0004315800700ee00ac493805f012609dc02180750db6008478782c507863df40a38fb08043249c03a86dd0b1e1b6c20b80211d8200d435f8046806b3b0433186970cca1afc70381b91cf203d401a8eeb05760a84063804b015d00d67548f011e16077c0474021924e01d437187450db6017c1628021006a00f47018e29082e06e473a80f500a23b147548edb1dca077c94240519c860f0c768403d858a249c01bc2ab05d100d616280750dc61d1436e858f02ba00d2010c0750dba163c36d92870042356c01ac08b00a203547548eda804306fc701822102520ca41e18054800f01dc015892700da024c7ae8003058a1a64348869720123d9425480070db62e4c03a8e11007206fc0b4400780be1a6434886970c363a0c0db8169007206ac00d4001804240240108665027201dc015892700da024c3488663006a0b141b38373079e0bc400083970e820bdc19786c71bd601d40038039007a50f4a0086730e921d4419a930f1d32389c7559405013a04349ea4035924e3c1474e8373005e01d4372879910063c2a017c6630cca00d401c803d006e00ec7158efb1c0e3b0409b81bd013a24c4173402180ee00ac493806d01261994017836707860004037829f00423bdc16382f10e820cbc5c980750072011a010c665058a0bc43a0832f0d8e37ac5c98075000e00e402a8e291c72008419687071c4501be493805f05e61d0439e832f0d8e2e4c03a80070072011c16280551c8238e40a38e4480ab1bec0df8dfb05163852023ce07037e38aa021c039006e00ec71481bf1c05010601b8c8c805f01dc015892700da024c13e8003058a00bc0ac86de805f199409c86990d221a5c017816900720e547d1402f8cc6199402a8137004206fc14f80b91c2100ae0178db5005601046ee806d01263724162806300ee37a46f784a902aa37040df8db108f2010c066402f8cca00ac09c806d01263724162806300ee37a4070866300de14e401792270096011c04084a900f248940f2839501b501e66ea806f0082024c03c40818cc600ac3328139005e489c02580471baa01bc29c804101261b6403cc43504ee083a023ca7b022e3452017c06f008e00ba037c0411bba01dc6f685051bda37a43318def0b5e1674005404783223752017c02b00da024c6e482c500c601dc6f48dc102aa37ba015c0411bba01b40498dc9058a018c03b8de9005e37942398083008237740158db5008e01bc03b8de9005e379423983d7012637240318dd504ee06440be8dc51bda36e4110850501e60202015c06f00ee01040178de500da37a46ee80931b920b1403180e11baa06340c381771bda37046dc85a303aa00aa037c0771bd201046ee802f1bca11cc1eb84a50d2e1a6424b806d01263724162806301c2375413b81e71b8a01e46da806f010737040d38dee80f3088403186630cca0c645ab8b5f015a27245b085050226012c07c814f16d20e849f4406f9b8a) (ReplayFast.packedGroup 6 0x30e46669431033a000465b92a900a9012601e8009009205cc40487cd009601649629331047647741c88b6880b305cc40487cd00960164666823b15bd012601e800902e620243e6804900b208ec56f8cc902f6331202cd1dd217101261ba800902e6201c8da880f0da620243e68013053e4b1411d91dd00ce04741c8853b00c201640b24009801200f464b8049185a0e4409740498096326c334817310160c240b78c94801305cc40487df0012012468685bf0a06006c959827f0c250126004804900ab140c00d404980120c241ba804b02e620243ef87af0f9a004c14f806300aa251468885bf2636114c959804907ee09fc167838f09d6528202ac173101e1b4c404817b00aa3412031c17310121f349628fa71a09002602e8173101e1b4c025905500ce00240318b7b29fa102a031c173101e1b4c02e905500ce00240258391189e53f4624403d80c6004ca078013007a030c0b980651011018e01e80c302e62024009806300ee019608880650c3d01de2c1809b039a01d60d481ad013617d497a81850121018e009803b007a030c0b9880907221f7c3e680df00c619a446180750c3e045c62440758026019611d856480c700f406181731012004c1c880df0076012c3ef87cd189e05c408b85e91186322202cc06300ca179445240158a76005201ec05d018605cc40487cd002601642b2401380ba004c0618173101200f403a804b164e1f7c537953904fe184c94c403d80ea2c7c009c0750186012c01e804b00ea030c0b9880f0da6004c03b92d90c59004e0258075018605cc40487cd1f4e004c01e407780ee0e44061836700ea05cc40487df0f9a012c03c807b15862af496287ab1f76544203dc3a9004e0a7203cc05d1d1501de061805d009601d454b817b151d01d6025839500ea01dc02e840b0bfa225203bc39502a501d61ca815700ba030c0b9880f0da618bc31680e110120e543ef87cd0816312c140937480e7309c61194a917c501be342868b00de09ec7af83ca80df01cc34682bb25820afc2b2868b053e1cd4142872f00c60b140378255079e175c0878619014d01be34383c3037202d4389846b0caa4b5c03740738d1603ec13c828500e61c4405a845105de0194343829f0e6a0b1c32a80752a2611ac3ad84a30982069406d862b0eb901d634786870d1200ec04d92f528261ff405f40738d1e1a1c344829f0786073c1348aa704aa0ac439a8e9f021e175c10586851f1601be25180a680db4dac6c7406980da01d402e8bad00f201bc0348d7500f600b400d8d351b360014039807680f734d40a08c1b0036152c1088d0109ca01ec00e80691b3640146c9801b1b2e0c3ca818931103e0674aa9406980de1ae403480218042020e026808181fe5312034c05d00d22eb203ac05d175a01d49cb407b80ba2eb403cd46312d2306c35d829f012a01746c98cc1175a0bdc03683750042365c6cd891f072e34d4436801b0daa17f433881ef136a4f0c40f8821044a0b2c3d787df0ea64b0c2f683350e7218ec947921f237501b663c839100d901de2cd830f00eb21b469a4073810a3402010c3af004203fc1e7406f96260174abe406d80ba2eb2012c04b004a3074661866d00da19f440786d30b4a1892036c5390a761504681806d14d500960128a11186a01bc2fe86d90b0a01c6436801a80df14e429d85411926035c036c4ed0ead0096012804b07220032012c06d07260092036c5fd259100962cd8bdb154a00142648beb004901a61c8804b18f1010e27f804302ea0c240348d751aee05cc09585fd12ca20249e481330fbe0e5c842899e80d334dc02f891b061d017e0958c9f09920092021c05f061200ec0988d030bfa01a400d8d0102e6184c4048cd704fe1f7c02185bb26f101a60988d03001616144b28d0080bf33fc0ba8d3280b7160c04d80350d1201041c48029012101062fa857b008101563ef87cd0b7e2c1c98d40078fd2189473b84b70592001a028c53d022e0c0a000c0010f75013e00087d2809b00044c4404780023ee2021c001167101060008ed8807718e401d804b007615fc20480430a42528c71e8072807715fc20480430a3e13cc27185210a7200ec71e80470082006c09f80bf0136049c0618037101220443d787c71a4a158ca4c85a68087013409a8409008e00ec021804f030210240268043009e04d402381f6809f00c42bf809b02160afa026c04d008602dc223814c8087011c2fa81350085013609a809b008e00ec0c081f6808f010431c80470812067c2bf845b0099011e31c80470afe18e4020804f024a00740288035025901460cf894b0579013e204819f0afe00c4026d41d008f026c00e40438076010a020cf8f0aa200ec02e804101360074021c1810231010671e803b1f1e017409e84090aa214e4020801d0086126422881190d02030c40487df0311010e2238f8e8083026c2fa84090ae6066410e8125030a00ca01dc409294638f401d812b00ba0d9c550805a80771024a518e3d0c7201741b3874d00b61a1c57f8f66802717140b9880f0da60ca47cc85fb13be407c111801301c200ea01ecb17163e2c3c0bd8b228077063c3794039822e17a418d4037a42a4192003c7e91fc6001c0ec80a6805f20fc51282af14b100ae1cb84c7109d006e02e802f016200ac06183670c3a00ac017805d006e029400d40378056))) (q (ReplayFast.packedGroup 6 0x1d4013c583013600d4026893100d60f14420884e8033009c264801880e701bc02b807280db01b400340438722010a03cc0330bfa009203bc4e50211005e00b801b8ad6006a039c56d003501be0d8801a80af15dc00d401789ea006a007c00f002e000a007c03b0102000e09c800f0006006c033806f0235000e00180390aea17d404d82bf0332061412888b309fa06bc2b540038006019c08d847100d201cc02b804315e611443f187870fae156c0034073800a010a038c4c9007101be0038069295201f401c406d8b7e09fc9594001800201ca034c00100d101960008118805b000401640638002232a030c00104a5017e00081b480b300040fb40578002272202ac00106c9014e000948880a300046a2404b80023162024c0011a59010e0008b888083000464c403d80022f8a01cc00116cd00de0008ca4806700046674031800232ea017c00116a500ae0008b78805300046c34027800236ba012c00119a1008e0008c8e803f00046a440198002362200ac0011a2d004e0008c3c80230004626400f80022f0a006c001184d00260008d12800f00040038001002a332c009801b001a019c6c180091b5a0174205800f005a36a426480511a1e00146a0400f81f6000410880091b5a004c0068067279e007c00d8695001e008c008819d0032343c56780971365006600080091b5a19c493787b5104a2bec3514011800200641cb80671b0600546658da909921a541088013003600246d6838b039222b43bc865f0ca620f40888d0f07920c0ca998f270366004200cc00104221a54007802300ce360c00a8ccb1b521324009801b001236b49e7805d0816007c17b8671241e2b3440f8789003206740e588ad0ef202246878011006611f4240819708a20fd42dd951680330004009801b001a019c6c1801f001200646d640238002004c00d800d00ce360c00f80091b5a008c018802902f20e5c0ce80199a822fcc0028d0e802b00040068689003e0ca400c80150059007e0008c23003e00b402e840b0026006c00680091b5a019c6c18da9004a00146878051010a132466540258002350200fc0010752004c00483690282009c04c40158002004c00d800d001236b4020803b1b06021468740138002004c4368d4080270004003400d80ba0004a1f4007800e321a004c00100ba102ca0380670d72020a003c05d2171000e0008bc3015604e2000c0130d12000c02e800d00ce001400083a91302007a000c003001a0014033829f0096000401d8bb912b6080c340880f10221b4c3e38a45001226a46bb8cc3000e3662004c04b000600340028067000200ec4ad820317721a0440887c7148a203c369829f001200046c88d71133a001c65f400980960004001800d000a2ee4033895b04061a0440391b5101e1b4c699829f00020594004897e801b000c81b8003002621fc4ad804b1236000c01d800100ba006c00a8025166e014c0068b5f015a19b42c284c90a8247ca012c0030076005400d805d000252141ca8b1113ba2b945654015800201747bb40138002065400180050026017400081508027000462a4003800600f414f802b009601740008067146a004c2fa858301361594683823b03ea1a0c404880f100e204436991b50e1e005401c88d91a0633fc0b28cfc802b000c033804b000229ac52c80d714c9004e000800300ce28d401b8173002600bc5334013806e05cc40391b500ce202400a87df0002000c51a803d053e00ac02580250a060c2402a8cfd00264a0467d402582e620443e3880f0da6000401280c8806f00040018067146a012c01b88090092010c533805519fd010e02480010096000c0338a35006e202402b805514d6296451280431489015e02480010096000c0338a351a06002c649804319ad0156399802b022e51cc95a84e31e72006a024c0670002012c0018a35006e005440887c7101e1b4c01e829f00ba04745098025986a23cc0038c76802b0e44015400380560e44025800106e608441e48397000605cc1d4880718f631dc63a91b51fc1000e01e837304220f241cb8e0f004a056402580010032327403f826d02fe02bc00188110f8e00547f890d1228608340d081d900d9005601e829f00960004162801521b63f640d090ea802b00f414f804b0002037417487430e3e028c0fd853b03b2075c00a4025807a00ac0008391123a002c1b98c47042233fc1e483a90032335c0128cfc807b00ac01e89870002553201ec02b0002007455c402b80960174030800104b6003444f803d023614ec0158b4b242a201c8da880f0da60174205839302c900ae000805d02362e0429d921510221f1c40487af0e66010c5af8049033e00aa024c05d0236007428180090815010e26489ad00e100f60258001001a0174030840b0bfa05b48db402b8316006a00accc30fd23662004d22b100e46d440786d30cd253ec4da802b0011004e00080671aee006c6cc8d9502e620241c887af18f650c4021819d1a0653fc00a8cc280130004012805e8003004c03780c30002256c0434001818600240b988090e661f34000816307f6165c56f81110c6a0c644ba8056800301240b988090f9a00f400980550476000496282b30c2630e202ac173100e46d440786d300960a7c03381031c2630e461d88e302ca30fa000c03d009605cc40487cd001201243d7823b258a) (q (ReplayFast.packedGroup 4 0x174001400580ba0014006c00900b1002e08d807102710026033801d0003000435c80208003019c000807300120e5c003801508a251fc03040098002015c037838b0cbe006a000c0070016000400b801500520024a18800c801300cc229858500d216fc33880090c7e0bd497d838b0f6a0e5c412907a8017005c0134001802e009c00a801700d2001c2fe80010062114c2ad80490fc200143e4879f00aa002c9d090310476044418c8f53001d000600385fd00d216fc2c294a9006e001402084e5000209fc92393f9007e00f2000c585071a0e3c1cb82f5061241d43388000802f0054034819d002e00a403a8031000e16fc13785fd08a6014c994809e802f01a400a819d002e017400780070b7e01d40038585000219c417b80092952540c40f80370f5e00149378040801300cc2298e6509ca01440028008802f01a400c80170f661f740368612802f00640ce8015002e001a00cc019000a00ec01b4019861206b40ce801500d200641d4805a80330c242c2804124de1ecc3da87dd104a001c01980790f56429c354401788a63c54a7f809f0091005600a8057009a005c00f4015806a009400c8069000e0174007801f000a005402f84e508f61e2c3e4879f12aa4e82026c06f033a00d40348007009a001400f404d804a005402f8076806b) (ReplayFast.packedGroup 3 0x19c02e8007000200142bf800a8003019c02e8065000201740018391002e001e004805d00b2001c00780050b06013a003c007000a0c4c34286b9008e0032003c01b00020e44008802300ce00540348007002600641fd8ac100c1001e034801b00020e44011801500fa001a00dc3130019006608084c90025005602e800900c5002e0278064800b005402e801b00ba00540218015072201743e785f9000a00ac00c859b001600e4030850700d1001600a805d000a010a00dc37500c5006602e801900ce046a00cc391002b019c02e8081005e004c0808061008a00b400a8011002f00140254015822e14f47448068801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37146 : (runProg 6 (evenMask 217) (s37146,get4 s37146 0) p37146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h64 h69 h78 h84 h88 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s37146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3837,Z6884,(R u1 Z3 1)⟩,⟨(R (R Z782 u14 14) u32 32),Z4802,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z1736 u36 36),(R Z5482 u114 114),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2829,Z6044,Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4251,(R Z7178 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5194,Z1032,Z1032⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5579 u115 115) u124 124),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6252 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4411 u120 120),(R Z7589 u28 28),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z5291,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2138,(R (R Z5777 u114 114) u124 124),Z2138,Z2138⟩,⟨Z3413,Z6426,Z3413,Z3413⟩⟩,⟨⟨Z580,(R Z4650 u114 114),Z7798,Z580⟩,⟨(R Z1473 u61 61),(R (R Z5384 u43 43) u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z5847 u117 117) u120 120),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3665,Z6602,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3883,(R Z6907 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4850 u43 43),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1793 100),(R Z5502 u115 115),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2873 u115 115) u117 117) u120 120),Z6100,(R (R (R Z2873 u115 115) u117 117) u120 120),(R (R (R Z2873 u115 115) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4290 u114 114),(R Z7253 u28 28),(R u7 Z303 7)⟩,⟨Z1077,Z5214,Z1077,Z1077⟩,⟨Z1976,(R (R Z5721 u43 43) u117 117),Z1976,Z1976⟩,⟨Z3231,Z6302,Z3231,Z3231⟩⟩,⟨⟨Z469,(R Z4547 u124 124),(R Z7648 u28 28),Z469⟩,⟨(R Z1336 u94 94),(R (R Z5308 u117 117) u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2188,(R (R Z5794 u43 43) u124 124),Z2188,Z2188⟩,⟨Z3475,Z6466,Z3475,Z3475⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4679 u114 114) u117 117),(R Z7834 u111 111),(R Z620 u14 14)⟩,⟨Z1572,(R Z5400 u120 120),Z1572,Z1572⟩,⟨Z2463,(R (R Z5865 u115 115) u117 117),Z2463,Z2463⟩,⟨Z3712,(R Z6664 u111 111),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4026 u114 114),(R (R Z6998 u28 28) u111 111),(R u1 Z41 1)⟩,⟨Z882,(R Z4868 u43 43),Z882,Z882⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5542 u43 43),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6150,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4313,(R Z7358 u28 28),(R u71 Z328 71)⟩,⟨Z1129,(R Z5233 u124 124),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R (R Z5741 u114 114) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3319,Z6350,Z3319,Z3319⟩⟩,⟨⟨(R Z515 u43 43),(R Z4582 u124 124),(R (R (R Z7694 u28 28) u88 88) u111 111),(R Z515 u43 43)⟩,⟨Z1373,Z5329,Z1373,Z1373⟩,⟨Z2261,(R (R (R Z5812 u43 43) u117 117) u124 124),Z2261,Z2261⟩,⟨Z3547,(R Z6512 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z691 78),(R Z4718 u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1605,(R Z5416 u120 120),Z1605,Z1605⟩,⟨(R u57 Z2515 57),Z5970,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3759,(R Z6738 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4225,(R Z7097 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z4887 u124 124),Z943,Z943⟩,⟨Z1899,(R Z5562 u117 117),Z1899,Z1899⟩,⟨(R u121 Z2964 121),Z6200,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4365,Z7475,(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z5275 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),Z5761,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3355,Z6384,Z3355,Z3355⟩⟩,⟨⟨Z551,(R Z4618 u43 43),(R Z7747 u28 28),Z551⟩,⟨(R u96 Z1421 96),(R Z5368 u115 115),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5831 u115 115),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3611,(R Z6554 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z722 7),(R Z4780 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z5461 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2634 u52 52),Z6002,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3805,Z6794,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3859,Z6888,(R u1 Z7 1)⟩,⟨(R u78 Z788 78),Z4815,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1749 100),(R Z5486 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2833,Z6052,Z2833,Z2833⟩⟩,⟨⟨Z247,Z4269,Z7198,Z247⟩,⟨Z1047,Z5200,Z1047,Z1047⟩,⟨Z1956,(R Z5583 u117 117),Z1956,Z1956⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6264,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R Z7593 u28 28),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R Z5295 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5781 u115 115) u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3427,Z6434,Z3427,Z3427⟩⟩,⟨⟨Z585,(R Z4658 u117 117),Z7814,Z585⟩,⟨(R Z1495 u94 94),(R (R Z5388 u43 43) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2409,(R Z5852 u124 124),Z2409,Z2409⟩,⟨Z3672,Z6628,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3985,Z6938,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z4856 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1846 100),(R Z5507 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2877 u115 115) u117 117),Z6114,(R (R Z2877 u115 115) u117 117),(R (R Z2877 u115 115) u117 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4295 u115 115),Z7272,(R u7 Z309 7)⟩,⟨Z1082,(R Z5219 u120 120),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5725,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6316,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z479 78),Z4558,Z7669,(R u78 Z479 78)⟩,⟨Z1341,(R Z5312 u124 124),Z1341,Z1341⟩,⟨Z2230,(R (R Z5798 u43 43) u117 117),Z2230,Z2230⟩,⟨Z3500,(R Z6482 u111 111),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z628 78),(R Z4689 u114 114),(R Z7847 u111 111),(R u78 Z628 78)⟩,⟨(R u96 Z1580 96),(R (R Z5404 u114 114) u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z5869 u117 117) u120 120) u124 124),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3729,Z6688,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4042 u124 124),Z7021,(R u1 Z45 1)⟩,⟨(R Z887 u20 20),(R (R Z4873 u43 43) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1862 100),(R Z5547 u117 117),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2952 121),Z6168,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4329,(R Z7392 u111 111),(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),Z5261,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,(R (R Z5747 u117 117) u120 120),Z2044,Z2044⟩,⟨Z3323,(R Z6358 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z525,Z4587,(R Z7714 u88 88),Z525⟩,⟨Z1378,Z5333,Z1378,Z1378⟩,⟨(R u100 Z2270 100),(R (R Z5816 u43 43) u124 124),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3563,(R Z6520 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4727 u120 120),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5423,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R u57 Z2525 57),Z5978,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3763,Z6748,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4231 u114 114),(R Z7130 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z4892 u114 114) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5566 u114 114),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),Z6214,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4383,Z7508,(R u71 Z365 71)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5279 u43 43) u114 114),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u57 Z2100 57),(R Z5765 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3373,Z6400,Z3373,Z3373⟩⟩,⟨⟨Z559,(R Z4626 u114 114),(R Z7753 u28 28),Z559⟩,⟨(R u96 Z1426 96),Z5372,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2342 u111 111),(R (R Z5835 u120 120) u124 124),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3633,(R Z6566 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z736 71),Z4785,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z5466,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2735,Z6010,Z2735,Z2735⟩,⟨Z3821,(R Z6818 u88 88),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,Z6892,(R u1 Z12 1)⟩,⟨(R u96 (R u78 Z796 78) 96),Z4819,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1763 u114 114),(R Z5490 u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2838,(R Z6062 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R Z271 u14 14),(R Z4277 u43 43),(R Z7217 u28 28),(R Z271 u14 14)⟩,⟨Z1054,(R Z5204 u117 117),Z1054,Z1054⟩,⟨Z1963,Z5710,Z1963,Z1963⟩,⟨(R u126 Z3200 126),Z6276,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R Z4530 u114 114),Z7619,Z440⟩,⟨(R u121 Z1280 121),(R (R Z5300 u114 114) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,(R Z5785 u117 117),Z2171,Z2171⟩,⟨Z3441,Z6448,Z3441,Z3441⟩⟩,⟨⟨Z591,(R Z4666 u124 124),(R Z7820 u111 111),Z591⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5392 u115 115),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2422 u43 43),(R (R (R Z5857 u114 114) u117 117) u120 120),(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3689,Z6638,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4006,Z6978,(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4860,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5534,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6126 u88 88),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4301 u120 120),Z7278,(R u7 Z315 7)⟩,⟨Z1108,Z5225,Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z5731,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3260 u111 111),Z6326,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4566 u114 114),Z7678,(R u78 Z483 78)⟩,⟨(R Z1362 u28 28),(R Z5318 u43 43),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2238 u111 111),(R (R (R Z5803 u43 43) u114 114) u117 117),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3506,(R (R Z6496 u28 28) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4699 u115 115) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1584 96),(R (R Z5408 u115 115) u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2502 u111 111),Z5954,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3737,(R Z6706 u111 111),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4191,(R Z7031 u111 111),(R u65 Z67 65)⟩,⟨(R u84 Z902 84),(R Z4877 u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,(R Z5551 u43 43),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z6178,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4342,(R (R Z7434 u28 28) u88 88),(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),Z5267,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u36 36),(R Z5752 u124 124),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3333,Z6366,Z3333,Z3333⟩⟩,⟨⟨Z541,(R (R Z4598 u43 43) u114 114),(R Z7729 u88 88),Z541⟩,⟨Z1386,(R Z5337 u120 120),Z1386,Z1386⟩,⟨(R u100 Z2279 100),(R (R Z5823 u114 114) u115 115),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3572,(R Z6532 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z705,Z4769,Z705,Z705⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R Z5428 u120 120),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5986 u88 88),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3780,Z6757,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4238 u117 117),Z7141,(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z4896 u115 115) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨(R u57 Z3031 57),Z6232,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,Z4395,Z7548,Z387⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5283 u43 43) u124 124),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2117 121),(R Z5769 u115 115),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3380,(R Z6408 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R Z572 u28 28),(R Z4634 u117 117),(R Z7759 u28 28),(R Z572 u28 28)⟩,⟨(R u84 Z1434 84),(R Z5376 u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2377 126),(R (R Z5839 u114 114) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3642,Z6576,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z748 71),Z4791,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R Z5470 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6020 u111 111),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3826,(R (R Z6829 u28 28) u88 88),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,Z6896,(R u1 Z16 1)⟩,⟨(R u96 Z801 96),(R Z4823 u120 120),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5496 u114 114) u120 120),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2849,Z6076,Z2849,Z2849⟩⟩,⟨⟨(R u78 Z291 78),Z4285,(R Z7241 u88 88),(R u78 Z291 78)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5208,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1972,(R Z5715 u124 124),Z1972,Z1972⟩,⟨(R u126 Z3205 126),Z6294,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4538 u117 117),(R Z7639 u88 88),(R Z461 u14 14)⟩,⟨(R u30 Z1305 30),(R (R Z5304 u115 115) u120 120),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2183,(R (R Z5790 u43 43) u114 114),Z2183,Z2183⟩,⟨Z3447,(R Z6456 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z597,(R (R Z4674 u114 114) u115 115),(R Z7827 u111 111),Z597⟩,⟨Z1566,Z5396,Z1566,Z1566⟩,⟨(R Z2427 u43 43),(R (R Z5861 u114 114) u120 120),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3696,Z6652,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4014 u43 43),(R Z6993 u28 28),(R u1 Z37 1)⟩,⟨Z859,(R Z4864 u117 117),Z859,Z859⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5538 u117 117),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u57 Z2941 57),Z6134,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4307 u124 124),(R Z7287 u111 111),(R u71 Z320 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5229 u114 114),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u71 Z2007 71),(R Z5735 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z6338 u111 111),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨Z493,(R Z4574 u117 117),(R (R Z7689 u28 28) u88 88),Z493⟩,⟨(R Z1366 u28 28),(R Z5323 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2242,(R (R (R Z5807 u43 43) u115 115) u117 117),Z2242,Z2242⟩,⟨Z3522,(R Z6504 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4709 u117 117) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1589 96),(R (R Z5412 u117 117) u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2506,Z5962,Z2506,Z2506⟩,⟨Z3753,Z6719,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4214,(R Z7050 u111 111),(R u65 Z71 65)⟩,⟨Z935,(R Z4883 u114 114),Z935,Z935⟩,⟨Z1893,(R (R Z5557 u43 43) u124 124),Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z6188,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4355 u117 117),(R (R Z7450 u28 28) u111 111),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5271 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2067 100),(R (R Z5757 u43 43) u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3341,Z6376,Z3341,Z3341⟩⟩,⟨⟨Z546,(R (R Z4610 u43 43) u120 120),(R Z7740 u28 28),Z546⟩,⟨Z1390,(R Z5364 u43 43),Z1390,Z1390⟩,⟨Z2295,(R Z5827 u114 114),Z2295,Z2295⟩,⟨Z3606,(R Z6544 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z714 7),Z4776,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),Z5457,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2629,Z5994,Z2629,Z2629⟩,⟨Z3787,(R Z6783 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4245 u124 124),Z7159,(R (R Z166 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z4901 u120 120) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1937,(R (R Z5575 u114 114) u124 124),Z1937,Z1937⟩,⟨(R u121 Z3060 121),Z6242,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4403 u115 115),Z7574,(R u1 Z398 1)⟩,⟨(R u57 Z1242 57),(R Z5287 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z5773,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3386,Z6416,Z3386,Z3386⟩⟩,⟨⟨Z576,(R Z4642 u124 124),(R (R Z7767 u28 28) u111 111),Z576⟩,⟨(R u30 Z1450 30),(R Z5380 u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2386 126),(R (R Z5843 u115 115) u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3649,(R Z6590 u111 111),Z3649,Z3649⟩⟩,⟨⟨Z776,(R Z4795 u117 117),Z776,Z776⟩,⟨Z1720,(R (R Z5476 u43 43) u115 115),Z1720,Z1720⟩,⟨Z2825,Z6032,Z2825,Z2825⟩,⟨Z3830,(R (R Z6845 u28 28) u111 111),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3840,Z6885,(R u1 Z4 1)⟩,⟨(R Z783 u32 32),Z4803,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1739 100),(R Z5483 u115 115),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2830,Z6046,Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4253,Z7179,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z5197,Z1038,Z1038⟩,⟨Z1951,(R Z5580 u115 115),Z1951,Z1951⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6254 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4414 u124 124),(R Z7590 u28 28),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5292 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2140,(R Z5778 u114 114),Z2140,Z2140⟩,⟨Z3415,Z6428,Z3415,Z3415⟩⟩,⟨⟨Z582,(R Z4651 u114 114),Z7804,Z582⟩,⟨Z1484,(R (R Z5385 u43 43) u115 115),Z1484,Z1484⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z5848 u117 117) u124 124),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3666,Z6614,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3884,Z6910,(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4852,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1796 100),(R (R Z5504 u117 117) u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2874 u115 115) u117 117) u120 120),Z6102,(R (R (R Z2874 u115 115) u117 117) u120 120),(R (R (R Z2874 u115 115) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4291 u114 114),(R (R Z7254 u28 28) u111 111),(R u7 Z304 7)⟩,⟨(R u30 Z1078 30),Z5215,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1977,(R (R Z5722 u43 43) u120 120),Z1977,Z1977⟩,⟨(R (R Z3232 u61 61) u64 64),Z6304,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z472 78),Z4549,(R (R Z7649 u28 28) u111 111),(R u78 Z472 78)⟩,⟨(R Z1337 u94 94),(R Z5309 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2219,(R Z5795 u43 43),Z2219,Z2219⟩,⟨Z3488,Z6468,Z3488,Z3488⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4682 u114 114) u120 120),(R Z7837 u111 111),(R Z621 u14 14)⟩,⟨(R Z1574 u32 32),(R Z5401 u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2472,(R (R (R Z5866 u115 115) u120 120) u124 124),Z2472,Z2472⟩,⟨Z3713,Z6672,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4030 u115 115),(R Z7000 u28 28),(R u1 Z42 1)⟩,⟨Z883,(R Z4869 u43 43),Z883,Z883⟩,⟨(R u100 Z1859 100),Z5543,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2949 121),Z6152,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4314,(R (R Z7359 u28 28) u111 111),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),Z5234,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5742 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3320,Z6352,Z3320,Z3320⟩⟩,⟨⟨(R Z518 u43 43),(R Z4583 u124 124),(R (R Z7696 u28 28) u88 88),(R Z518 u43 43)⟩,⟨Z1375,Z5330,Z1375,Z1375⟩,⟨(R (R Z2264 u36 36) u43 43),(R (R Z5813 u43 43) u117 117),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3548,(R Z6514 u88 88),Z3548,Z3548⟩⟩,⟨⟨(R u78 Z693 78),(R Z4719 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1638 96),(R Z5417 u124 124),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 Z2516 57),Z5972,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3760,Z6743,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4226,Z7103,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),Z4888,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,(R Z5563 u120 120),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6204,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4377,(R Z7476 u111 111),(R u71 Z361 71)⟩,⟨(R Z1177 u88 88),Z5276,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2083,(R Z5762 u114 114),Z2083,Z2083⟩,⟨Z3357,Z6386,Z3357,Z3357⟩⟩,⟨⟨Z553,Z4622,(R Z7748 u28 28),Z553⟩,⟨(R u84 Z1422 84),(R Z5369 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5832 u117 117) u120 120),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3613,(R Z6556 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z723 7),(R Z4781 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z5462 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2635 u52 52),Z6004,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3806,(R Z6795 u88 88),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,Z6889,(R u1 Z9 1)⟩,⟨(R u96 Z790 96),Z4816,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1751 100),Z5487,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2834,Z6056,Z2834,Z2834⟩⟩,⟨⟨(R Z268 u14 14),Z4271,(R Z7199 u111 111),(R Z268 u14 14)⟩,⟨Z1049,Z5201,Z1049,Z1049⟩,⟨Z1957,(R (R Z5584 u120 120) u124 124),Z1957,Z1957⟩,⟨(R u126 Z3195 126),Z6268,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4514,(R (R Z7594 u28 28) u111 111),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5296 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5782 u115 115),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3428,(R Z6438 u111 111),Z3428,Z3428⟩⟩,⟨⟨Z587,(R Z4659 u117 117),(R Z7816 u111 111),Z587⟩,⟨(R Z1496 u94 94),(R Z5389 u43 43),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2411,(R (R (R Z5854 u114 114) u115 115) u120 120),Z2411,Z2411⟩,⟨Z3674,Z6632,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3987,Z6955,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z4857 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5508 u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2888,Z6118,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z310 7),(R Z4297 u117 117),Z7273,(R u7 Z310 7)⟩,⟨(R u30 Z1087 30),(R Z5220 u124 124),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1987 7),(R Z5728 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3255,Z6318,Z3255,Z3255⟩⟩,⟨⟨Z480,Z4561,Z7672,Z480⟩,⟨Z1352,Z5313,Z1352,Z1352⟩,⟨Z2235,(R (R Z5799 u43 43) u120 120),Z2235,Z2235⟩,⟨Z3501,(R Z6484 u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z629 78),(R Z4691 u114 114),(R Z7850 u111 111),(R u78 Z629 78)⟩,⟨(R u96 Z1581 96),(R (R Z5405 u114 114) u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5870 u117 117) u120 120),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3730,(R Z6690 u111 111),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4043 u124 124),Z7023,(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R (R Z4874 u43 43) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5548 u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2953 121),Z6172,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4330,Z7407,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1141 7),(R Z5262 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,(R (R Z5748 u117 117) u124 124),Z2050,Z2050⟩,⟨Z3325,(R Z6360 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z529,(R Z4590 u43 43),(R Z7717 u88 88),Z529⟩,⟨Z1379,(R Z5334 u114 114),Z1379,Z1379⟩,⟨Z2272,(R Z5817 u114 114),Z2272,Z2272⟩,⟨Z3564,(R (R Z6522 u88 88) u111 111),Z3564,Z3564⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4730 u124 124),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5424,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z5980,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,⟨Z3775,Z6749,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4234 u115 115),(R Z7131 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),(R Z4893 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5568 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3020 57),Z6216,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4386 u43 43),(R Z7518 u88 88),(R u71 Z367 71)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5280 u43 43) u115 115),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u57 Z2102 57),(R Z5766 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3375,Z6402,Z3375,Z3375⟩⟩,⟨⟨Z561,(R Z4630 u115 115),(R Z7754 u28 28),Z561⟩,⟨(R u84 Z1428 84),(R Z5373 u43 43),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2344 u111 111),(R Z5836 u120 120),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3635,(R Z6568 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z739 71),Z4788,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),(R Z5467 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2738,Z6012,Z2738,Z2738⟩,⟨Z3823,(R Z6819 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3864,Z6893,(R u1 Z13 1)⟩,⟨(R u96 (R u78 Z798 78) 96),(R Z4820 u114 114),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1765,(R Z5491 u120 120),Z1765,Z1765⟩,⟨Z2839,(R Z6064 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u78 Z287 78),(R Z4278 u43 43),Z7231,(R u78 Z287 78)⟩,⟨Z1060,(R Z5205 u120 120),Z1060,Z1060⟩,⟨Z1966,(R Z5711 u114 114),Z1966,Z1966⟩,⟨(R u126 Z3201 126),(R Z6282 u111 111),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z444,(R Z4531 u114 114),Z7623,Z444⟩,⟨Z1288,(R (R Z5301 u114 114) u124 124),Z1288,Z1288⟩,⟨Z2175,(R (R Z5786 u120 120) u124 124),Z2175,Z2175⟩,⟨Z3443,(R Z6450 u88 88),Z3443,Z3443⟩⟩,⟨⟨Z593,(R Z4667 u124 124),Z7822,Z593⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5393 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2423 u43 43),(R (R (R Z5858 u114 114) u117 117) u124 124),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3690,(R Z6642 u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R Z6982 u28 28) u88 88),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z853 65),Z4861,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1851 100),Z5535,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6128 u88 88),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4302 u120 120),Z7279,(R u7 Z316 7)⟩,⟨Z1109,(R Z5226 u43 43),Z1109,Z1109⟩,⟨(R u7 Z1995 7),(R Z5732 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3261 u111 111),Z6328,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4570 u115 115),(R Z7682 u111 111),(R u78 Z484 78)⟩,⟨(R Z1363 u28 28),Z5319,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2239,(R (R (R Z5804 u43 43) u114 114) u120 120),Z2239,Z2239⟩,⟨Z3517,(R Z6498 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z644,(R (R Z4702 u115 115) u124 124),Z644,Z644⟩,⟨(R u96 Z1585 96),(R (R Z5409 u115 115) u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2503 u111 111),Z5956,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3738,(R Z6708 u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4197,Z7033,(R u65 Z68 65)⟩,⟨(R u84 Z904 84),(R Z4879 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,(R Z5552 u43 43),Z1879,Z1879⟩,⟨(R u121 Z2957 121),Z6180,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4346 u114 114),(R Z7440 u88 88),(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z5268 u43 43),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2057 100),(R Z5753 u43 43),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3335,Z6368,Z3335,Z3335⟩⟩,⟨⟨Z543,(R (R Z4603 u43 43) u115 115),(R Z7736 u28 28),Z543⟩,⟨Z1387,(R Z5338 u124 124),Z1387,Z1387⟩,⟨(R u100 Z2283 100),(R (R Z5824 u114 114) u117 117),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3575,(R Z6536 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z707 7),Z4770,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z5430,Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5988 u88 88),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3782,Z6760,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4239 u117 117),Z7153,(R Z163 u36 36)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4897 u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1925,(R (R Z5572 u114 114) u115 115),Z1925,Z1925⟩,⟨(R u57 Z3033 57),Z6236,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4397 u114 114),Z7553,(R u1 Z389 1)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5284 u43 43),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u121 Z2119 121),(R Z5770 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,(R Z6410 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z573,(R Z4635 u117 117),(R Z7762 u28 28),Z573⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5377 u115 115),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u126 Z2380 126),(R (R Z5840 u114 114) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3644,Z6580,Z3644,Z3644⟩⟩,⟨⟨(R Z754 u111 111),Z4792,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1706,(R Z5471 u124 124),Z1706,Z1706⟩,⟨(R (R Z2744 u54 54) u61 61),Z6026,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3827,(R Z6835 u88 88),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,Z6897,(R u1 Z17 1)⟩,⟨(R u96 Z803 96),(R Z4824 u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z5497 u114 114) u124 124),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2850,Z6080,Z2850,Z2850⟩⟩,⟨⟨(R u78 Z293 78),Z4286,(R Z7244 u88 88),(R u78 Z293 78)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5211,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1973,Z5716,Z1973,Z1973⟩,⟨(R u126 Z3207 126),Z6296,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4539 u117 117),(R Z7644 u28 28),(R Z462 u14 14)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5305 u115 115) u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2185,(R (R Z5791 u43 43) u115 115),Z2185,Z2185⟩,⟨Z3469,Z6460,Z3469,Z3469⟩⟩,⟨⟨Z598,(R (R Z4675 u114 114) u115 115),Z7829,Z598⟩,⟨Z1568,(R Z5397 u114 114),Z1568,Z1568⟩,⟨Z2454,(R (R Z5862 u114 114) u124 124),Z2454,Z2454⟩,⟨Z3707,Z6654,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4015 u43 43),(R Z6995 u28 28),(R u1 Z38 1)⟩,⟨Z864,(R Z4865 u120 120),Z864,Z864⟩,⟨(R u100 Z1855 100),(R Z5539 u120 120),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2945 57),Z6136,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4309,Z7289,(R u71 Z321 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5230 u115 115),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u71 Z2010 71),(R Z5736 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z6340 u111 111),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z496,(R Z4575 u117 117),(R (R Z7691 u28 28) u88 88),Z496⟩,⟨Z1369,(R Z5324 u120 120),Z1369,Z1369⟩,⟨Z2254,(R (R (R Z5809 u43 43) u115 115) u124 124),Z2254,Z2254⟩,⟨Z3524,(R Z6506 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4711 u117 117) u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1591,(R (R Z5413 u117 117) u124 124),Z1591,Z1591⟩,⟨Z2507,Z5964,Z2507,Z2507⟩,⟨Z3754,(R Z6720 u88 88),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z87,Z4221,(R Z7058 u28 28),Z87⟩,⟨(R Z938 u20 20),(R Z4884 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,(R Z5558 u43 43),Z1894,Z1894⟩,⟨(R u121 Z2961 121),(R Z6190 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4358 u120 120),(R Z7452 u28 28),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z5272 u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2069 100),(R (R Z5758 u43 43) u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3351,Z6378,Z3351,Z3351⟩⟩,⟨⟨Z547,(R (R Z4611 u43 43) u120 120),(R Z7742 u28 28),Z547⟩,⟨Z1391,Z5365,Z1391,Z1391⟩,⟨Z2306,(R (R Z5828 u115 115) u117 117),Z2306,Z2306⟩,⟨Z3608,(R Z6548 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z716 7),Z4777,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5458 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2630,Z5996,Z2630,Z2630⟩,⟨Z3789,Z6788,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4246 u124 124),(R Z7160 u111 111),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4902 u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5576 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3069 u115 115) u124 124),Z6244,(R (R Z3069 u115 115) u124 124),(R (R Z3069 u115 115) u124 124)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4406 u117 117),(R (R Z7578 u28 28) u88 88),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R Z5288 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R (R Z5774 u114 114) u115 115),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,Z6418,Z3388,Z3388⟩⟩,⟨⟨Z577,(R Z4643 u124 124),Z7777,Z577⟩,⟨(R u30 Z1455 30),Z5381,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2388 126),(R (R Z5844 u115 115) u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3651,(R Z6592 u111 111),Z3651,Z3651⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4796 u120 120),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1729,(R (R Z5478 u43 43) u120 120),Z1729,Z1729⟩,⟨Z2826,Z6034,Z2826,Z2826⟩,⟨Z3831,(R Z6847 u28 28),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,Z6886,(R u1 Z5 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R Z4808 u115 115),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u100 Z1740 100),(R Z5484 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2831,Z6048,Z2831,Z2831⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4254,(R Z7185 u111 111),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5198,Z1044,Z1044⟩,⟨Z1953,(R (R Z5581 u117 117) u120 120),Z1953,Z1953⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6256 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4415 u124 124),(R Z7591 u28 28),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5293 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2151,(R (R Z5779 u115 115) u117 117),Z2151,Z2151⟩,⟨Z3422,Z6430,Z3422,Z3422⟩⟩,⟨⟨Z583,(R Z4654 u115 115),Z7808,Z583⟩,⟨Z1487,(R (R Z5386 u43 43) u117 117),Z1487,Z1487⟩,⟨Z2404,(R Z5849 u117 117),Z2404,Z2404⟩,⟨Z3670,(R Z6620 u111 111),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3885,Z6920,(R u65 Z23 65)⟩,⟨(R u1 Z823 1),(R Z4853 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u115 115),(R Z5505 u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2875 u117 117) u120 120),Z6104,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4293 u115 115),(R Z7256 u28 28),(R u7 Z305 7)⟩,⟨Z1079,(R Z5216 u114 114),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R (R Z5723 u43 43) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6306 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z473 78),Z4551,Z7656,(R u78 Z473 78)⟩,⟨(R Z1339 u94 94),(R (R Z5310 u120 120) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2224,(R (R Z5796 u43 43) u114 114),Z2224,Z2224⟩,⟨Z3489,Z6472,Z3489,Z3489⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4683 u114 114) u120 120),Z7839,(R Z623 u14 14)⟩,⟨(R Z1577 u32 32),Z5402,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5867 u115 115) u120 120),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3725,Z6674,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4034 u117 117),Z7005,(R u1 Z43 1)⟩,⟨Z884,(R (R Z4870 u43 43) u114 114),Z884,Z884⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5544,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2950 121),(R Z6158 u111 111),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4315,(R Z7367 u111 111),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R Z5259 u43 43),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2024 u111 111),(R (R Z5743 u115 115) u117 117),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3321,Z6354,Z3321,Z3321⟩⟩,⟨⟨(R Z519 u43 43),Z4585,(R Z7701 u88 88),(R Z519 u43 43)⟩,⟨Z1376,(R Z5331 u43 43),Z1376,Z1376⟩,⟨(R (R Z2267 u36 36) u43 43),(R (R (R Z5814 u43 43) u120 120) u124 124),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3550,(R Z6516 u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4722 u120 120) u124 124),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u96 Z1642 96),Z5420,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 Z2518 57),Z5974,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3761,Z6744,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4227,(R Z7104 u111 111),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),(R (R Z4890 u114 114) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1908,(R Z5564 u124 124),Z1908,Z1908⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6208,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4379,Z7479,(R u71 Z362 71)⟩,⟨Z1186,(R Z5277 u43 43),Z1186,Z1186⟩,⟨(R u57 Z2089 57),(R Z5763 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z6390 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z555,Z4623,(R Z7749 u28 28),Z555⟩,⟨Z1423,(R Z5370 u120 120),Z1423,Z1423⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5833 u117 117) u124 124),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3620,(R (R Z6558 u28 28) u111 111),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),(R Z4782 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z5463,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),Z6006,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3808,Z6802,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R Z6890 u88 88),(R u1 Z10 1)⟩,⟨(R u96 Z794 96),(R Z4817 u43 43),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1753 100),(R Z5488 u114 114),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2836,(R Z6058 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R Z269 u14 14),Z4273,Z7208,(R Z269 u14 14)⟩,⟨Z1050,(R Z5202 u114 114),Z1050,Z1050⟩,⟨Z1960,(R Z5585 u120 120),Z1960,Z1960⟩,⟨(R u126 Z3197 126),Z6272,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4525,(R Z7596 u28 28),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5297,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5783 u117 117) u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3430,(R Z6440 u111 111),Z3430,Z3430⟩⟩,⟨⟨Z588,(R Z4662 u120 120),Z7818,Z588⟩,⟨(R Z1497 u94 94),Z5390,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2415,(R (R (R Z5855 u114 114) u115 115) u124 124),Z2415,Z2415⟩,⟨Z3675,Z6634,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3990,(R Z6961 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4858,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1848 100),Z5532,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6120,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4298 u117 117),(R Z7275 u111 111),(R u7 Z313 7)⟩,⟨Z1088,Z5221,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5729 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3258 u111 111),Z6322,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z481,Z4562,Z7674,Z481⟩,⟨Z1358,Z5316,Z1358,Z1358⟩,⟨(R Z2236 u111 111),(R (R Z5800 u43 43) u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3503,Z6492,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4694 u115 115) u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 Z1582 96),(R (R Z5406 u114 114) u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2498,(R (R Z5871 u117 117) u124 124),Z2498,Z2498⟩,⟨Z3733,(R Z6692 u111 111),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4045,(R Z7024 u111 111),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),(R Z4875 u43 43),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5549 u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2954 121),Z6174,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R Z4334 u43 43),(R Z7413 u28 28),Z334⟩,⟨(R u7 Z1143 7),(R Z5264 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u36 36),(R Z5749 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3326,(R Z6362 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z535,(R Z4594 u43 43),(R Z7719 u88 88),Z535⟩,⟨Z1384,(R Z5335 u115 115),Z1384,Z1384⟩,⟨(R u100 Z2273 100),(R Z5819 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3568,(R (R Z6524 u88 88) u111 111),Z3568,Z3568⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4731 u124 124),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5425 u114 114),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5982,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3776,(R Z6753 u88 88),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4235 u115 115),(R Z7133 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4894 u115 115) u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5569 u120 120),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3022 57),(R Z6222 u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4390,(R Z7527 u28 28),(R u71 Z369 71)⟩,⟨(R Z1205 u20 20),(R (R Z5281 u43 43) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2112 121),Z5767,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3376,Z6404,Z3376,Z3376⟩⟩,⟨⟨Z564,(R Z4631 u115 115),(R Z7755 u28 28),Z564⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5374,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2345 u111 111),(R Z5837 u124 124),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3639,Z6570,Z3639,Z3639⟩⟩,⟨⟨(R u71 Z742 71),Z4789,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5468 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6014,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3824,Z6823,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3866,Z6894,(R u1 Z14 1)⟩,⟨(R u78 Z799 78),(R Z4821 u115 115),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5493,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2842,Z6066,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z288 78),(R Z4279 u43 43),Z7234,(R u78 Z288 78)⟩,⟨(R Z1070 u69 69),(R Z5206 u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1969,(R Z5713 u117 117),Z1969,Z1969⟩,⟨(R u126 Z3202 126),(R Z6284 u111 111),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z450,(R Z4534 u115 115),(R Z7627 u111 111),Z450⟩,⟨(R u30 Z1293 30),(R Z5302 u114 114),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2177,(R Z5787 u120 120),Z2177,Z2177⟩,⟨Z3445,(R Z6452 u88 88),Z3445,Z3445⟩⟩,⟨⟨Z594,Z4670,Z7823,Z594⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5394 u120 120),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2425,(R (R Z5859 u114 114) u117 117),Z2425,Z2425⟩,⟨Z3691,(R Z6644 u111 111),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,Z4011,(R Z6986 u88 88),Z35⟩,⟨(R u65 Z854 65),(R Z4862 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5536 u114 114),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u57 Z2939 57),(R Z6130 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4303 u120 120),(R Z7280 u111 111),(R u7 Z317 7)⟩,⟨Z1112,Z5227,Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R Z5733 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3263 u111 111),Z6330,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4571 u115 115),Z7684,(R u78 Z485 78)⟩,⟨(R Z1364 u28 28),Z5320,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2240 u111 111),(R (R (R Z5805 u43 43) u114 114) u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3519,(R Z6500 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4703 u115 115) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1586 96),(R (R Z5410 u115 115) u124 124),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2504 u111 111),Z5958,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3739,Z6713,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4199,(R Z7043 u28 28),(R u65 Z69 65)⟩,⟨(R Z915 u114 114),(R Z4881 u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1882,(R (R Z5553 u43 43) u114 114),Z1882,Z1882⟩,⟨(R u121 Z2958 121),Z6182,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4350 u115 115),(R Z7448 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5269,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z5754 u43 43),Z2058,Z2058⟩,⟨Z3337,Z6370,Z3337,Z3337⟩⟩,⟨⟨Z544,(R (R Z4606 u43 43) u117 117),(R Z7737 u28 28),Z544⟩,⟨Z1388,Z5339,Z1388,Z1388⟩,⟨(R u100 Z2286 100),(R (R Z5825 u114 114) u120 120),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3579,(R Z6538 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z710 7),Z4774,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z5454,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5990 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R Z6761 u111 111),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4242 u120 120),(R Z7155 u111 111),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),(R (R Z4899 u117 117) u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1928,(R (R Z5573 u114 114) u117 117),Z1928,Z1928⟩,⟨(R u121 Z3056 121),Z6238,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4398 u114 114),Z7557,(R u1 Z392 1)⟩,⟨Z1235,Z5285,Z1235,Z1235⟩,⟨(R u121 Z2121 121),(R Z5771 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3384,(R Z6412 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z574,(R Z4638 u120 120),(R (R Z7763 u28 28) u111 111),Z574⟩,⟨Z1447,(R Z5378 u117 117),Z1447,Z1447⟩,⟨(R u126 Z2382 126),(R (R Z5841 u114 114) u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3645,Z6582,Z3645,Z3645⟩⟩,⟨⟨Z758,(R Z4793 u114 114),Z758,Z758⟩,⟨Z1712,Z5472,Z1712,Z1712⟩,⟨(R u126 Z2818 126),Z6028,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3828,(R Z6843 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R Z6898 u111 111),(R u1 Z18 1)⟩,⟨(R u96 Z804 96),Z4825,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1791 u43 43),(R Z5498 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2851,Z6082,Z2851,Z2851⟩⟩,⟨⟨(R Z296 u69 69),Z4287,(R Z7250 u28 28),(R Z296 u69 69)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5212,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1974,(R Z5718 u43 43),Z1974,Z1974⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6298,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z465 u14 14),(R Z4542 u120 120),(R Z7645 u28 28),(R Z465 u14 14)⟩,⟨Z1322,(R Z5306 u115 115),Z1322,Z1322⟩,⟨Z2186,(R (R Z5792 u43 43) u117 117),Z2186,Z2186⟩,⟨Z3471,Z6462,Z3471,Z3471⟩⟩,⟨⟨Z599,(R (R Z4677 u114 114) u117 117),(R Z7831 u111 111),Z599⟩,⟨Z1569,(R Z5398 u115 115),Z1569,Z1569⟩,⟨Z2459,(R (R (R Z5863 u115 115) u117 117) u120 120),Z2459,Z2459⟩,⟨Z3708,Z6656,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4022,(R Z6996 u28 28),(R u1 Z39 1)⟩,⟨Z871,(R Z4866 u124 124),Z871,Z871⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5540 u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u57 Z2946 57),Z6144,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4310,(R Z7304 u111 111),(R u71 Z322 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5231 u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u71 Z2013 71),Z5737,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z6346,Z3317,Z3317⟩⟩,⟨⟨Z499,(R Z4578 u120 120),(R (R Z7692 u28 28) u88 88),Z499⟩,⟨Z1370,(R Z5325 u124 124),Z1370,Z1370⟩,⟨Z2255,(R (R Z5810 u43 43) u115 115),Z2255,Z2255⟩,⟨Z3545,(R Z6508 u88 88),Z3545,Z3545⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4714 u117 117) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1592,(R Z5414 u117 117),Z1592,Z1592⟩,⟨(R u57 Z2509 57),Z5966,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,Z6723,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,Z4222,Z7078,Z88⟩,⟨(R Z940 u20 20),(R Z4885 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z5559,Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R Z6192 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4362 u124 124),Z7467,(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z5273 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,(R (R Z5759 u43 43) u124 124),Z2071,Z2071⟩,⟨Z3352,Z6380,Z3352,Z3352⟩⟩,⟨⟨Z548,(R (R Z4614 u43 43) u124 124),(R Z7743 u28 28),Z548⟩,⟨Z1392,Z5366,Z1392,Z1392⟩,⟨Z2310,(R (R Z5829 u115 115) u120 120),Z2310,Z2310⟩,⟨Z3609,(R Z6550 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z719 7),(R Z4778 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R Z5459 u115 115),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2631,Z5998,Z2631,Z2631⟩,⟨Z3801,Z6789,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4247 u124 124),Z7163,(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z4903 u124 124),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5577 u115 115) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6248,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4407 u117 117),(R Z7584 u88 88),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R Z5289 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),(R (R Z5775 u114 114) u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,Z6422,Z3390,Z3390⟩⟩,⟨⟨Z578,Z4646,Z7783,Z578⟩,⟨Z1461,(R Z5382 u43 43),Z1461,Z1461⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z5845 u115 115) u124 124),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3661,Z6598,Z3661,Z3661⟩⟩,⟨⟨(R Z780 u14 14),(R Z4797 u124 124),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1732,(R (R Z5479 u43 43) u124 124),Z1732,Z1732⟩,⟨Z2827,Z6036,Z2827,Z2827⟩,⟨Z3833,Z6869,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,Z6887,(R u1 Z6 1)⟩,⟨(R u96 (R u78 Z787 78) 96),(R Z4811 u124 124),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1743,(R Z5485 u120 120),Z1743,Z1743⟩,⟨Z2832,Z6050,Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4258,(R Z7192 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5199 u43 43),Z1046,Z1046⟩,⟨Z1954,(R (R Z5582 u117 117) u124 124),Z1954,Z1954⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6260,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4417,(R Z7592 u28 28),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),(R Z5294 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5780 u115 115) u120 120),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,Z6432,Z3425,Z3425⟩⟩,⟨⟨Z584,(R Z4655 u115 115),Z7811,Z584⟩,⟨Z1490,(R (R Z5387 u43 43) u120 120),Z1490,Z1490⟩,⟨Z2405,(R (R Z5850 u120 120) u124 124),Z2405,Z2405⟩,⟨Z3671,Z6626,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3939 u43 43),Z6931,(R u65 Z25 65)⟩,⟨(R u1 Z827 1),(R Z4855 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1845 100),(R (R Z5506 u120 120) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2876 u115 115) u120 120),Z6110,(R (R Z2876 u115 115) u120 120),(R (R Z2876 u115 115) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4294 u115 115),(R Z7262 u111 111),(R u7 Z306 7)⟩,⟨(R u30 Z1081 30),(R Z5218 u117 117),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1984 7),(R Z5724 u43 43),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6308 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4554 u43 43),Z7668,(R u78 Z478 78)⟩,⟨(R Z1340 u94 94),(R Z5311 u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2225,(R (R Z5797 u43 43) u115 115),Z2225,Z2225⟩,⟨Z3498,Z6476,Z3498,Z3498⟩⟩,⟨⟨Z625,(R (R Z4686 u114 114) u124 124),Z7845,Z625⟩,⟨Z1579,(R (R Z5403 u114 114) u115 115),Z1579,Z1579⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5868 u115 115) u124 124),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3727,(R Z6680 u111 111),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4038 u120 120),Z7018,(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R (R Z4872 u43 43) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5545 u114 114),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2951 121),(R Z6160 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4327,Z7378,(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),Z5260,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,(R (R Z5745 u115 115) u124 124),Z2030,Z2030⟩,⟨Z3322,Z6356,Z3322,Z3322⟩⟩,⟨⟨Z522,Z4586,(R Z7708 u88 88),Z522⟩,⟨Z1377,Z5332,Z1377,Z1377⟩,⟨Z2269,(R (R Z5815 u43 43) u120 120),Z2269,Z2269⟩,⟨Z3551,(R Z6518 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4723 u120 120) u124 124),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 Z1651 96),Z5421,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u57 Z2521 57),Z5976,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3762,(R Z6745 u111 111),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4230 u114 114),(R Z7124 u88 88),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z969 u115 115),(R (R Z4891 u114 114) u120 120),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R Z1919 u69 69),Z5565,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3018,Z6212,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z364 71),Z4382,(R Z7491 u28 28),(R u71 Z364 71)⟩,⟨Z1198,(R Z5278 u43 43),Z1198,Z1198⟩,⟨(R u57 Z2093 57),(R Z5764 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3372,(R Z6392 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z557,(R Z4625 u114 114),(R Z7750 u28 28),Z557⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5371 u124 124),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5834 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3632,(R (R Z6560 u28 28) u111 111),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z733 71),Z4783,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z5465,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2731,Z6008,Z2731,Z2731⟩,⟨Z3809,(R Z6808 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R Z6891 u28 28),(R u1 Z11 1)⟩,⟨(R u78 Z795 78),Z4818,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1756,(R Z5489 u115 115),Z1756,Z1756⟩,⟨Z2837,(R Z6060 u88 88),Z2837,Z2837⟩⟩,⟨⟨Z270,Z4274,Z7211,Z270⟩,⟨Z1051,(R Z5203 u115 115),Z1051,Z1051⟩,⟨Z1962,(R Z5586 u124 124),Z1962,Z1962⟩,⟨(R u126 Z3198 126),Z6274,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z436,Z4527,Z7613,Z436⟩,⟨(R u121 Z1279 121),(R (R Z5299 u114 114) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2166,(R (R Z5784 u117 117) u124 124),Z2166,Z2166⟩,⟨Z3437,Z6446,Z3437,Z3437⟩⟩,⟨⟨Z589,(R Z4663 u120 120),Z7819,Z589⟩,⟨(R Z1498 u94 94),(R Z5391 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2417,(R (R Z5856 u114 114) u115 115),Z2417,Z2417⟩,⟨Z3677,Z6636,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4005,Z6975,(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R Z4859 u43 43),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1849 100),(R Z5533 u43 43),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6124,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4299 u117 117),Z7277,(R u7 Z314 7)⟩,⟨(R u30 Z1090 30),Z5224,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1992 7),(R Z5730 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3259,Z6324,Z3259,Z3259⟩⟩,⟨⟨Z482,Z4563,(R Z7675 u111 111),Z482⟩,⟨Z1361,Z5317,Z1361,Z1361⟩,⟨(R Z2237 u111 111),(R Z5801 u43 43),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3505,(R (R Z6494 u28 28) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4695 u115 115) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u96 Z1583 96),(R Z5407 u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2501 u111 111),(R (R Z5872 u120 120) u124 124),(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3735,Z6698,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4046,Z7027,(R u65 Z66 65)⟩,⟨(R u84 Z901 84),Z4876,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1866 100),Z5550,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2955 121),Z6176,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4338,Z7430,(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5266 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u36 36),(R (R Z5750 u120 120) u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3328,(R Z6364 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z540,(R Z4595 u43 43),(R (R Z7727 u88 88) u111 111),Z540⟩,⟨Z1385,(R Z5336 u117 117),Z1385,Z1385⟩,⟨(R u100 Z2277 100),(R Z5821 u124 124),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3570,(R Z6530 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4768,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R Z5427 u117 117),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5984,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R Z6754 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z141,(R Z4237 u117 117),(R (R Z7134 u28 28) u111 111),Z141⟩,⟨(R u84 Z1004 84),(R (R Z4895 u115 115) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5570 u124 124),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3029 57),(R Z6224 u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z386 u88 88),Z4393,(R (R Z7528 u28 28) u111 111),(R Z386 u88 88)⟩,⟨(R Z1206 u32 32),(R (R Z5282 u43 43) u120 120),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2115 121),(R Z5768 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3378,(R Z6406 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R Z571 u28 28),(R Z4633 u117 117),(R (R Z7756 u28 28) u111 111),(R Z571 u28 28)⟩,⟨(R u96 Z1432 96),Z5375,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2346,(R (R Z5838 u114 114) u115 115),Z2346,Z2346⟩,⟨Z3641,Z6574,Z3641,Z3641⟩⟩,⟨⟨(R u71 Z745 71),(R Z4790 u43 43),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5469 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6018 u111 111),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3825,Z6825,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,Z6895,(R u1 Z15 1)⟩,⟨(R u96 (R u78 Z800 78) 96),(R Z4822 u117 117),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1788 u36 36),(R (R Z5494 u114 114) u115 115),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2848,Z6068,Z2848,Z2848⟩⟩,⟨⟨(R u78 Z290 78),Z4282,(R (R Z7238 u28 28) u88 88),(R u78 Z290 78)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5207,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1971,(R Z5714 u120 120),Z1971,Z1971⟩,⟨(R u126 Z3204 126),Z6292,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z456,(R Z4535 u115 115),(R Z7637 u88 88),Z456⟩,⟨Z1296,(R (R Z5303 u115 115) u117 117),Z1296,Z1296⟩,⟨Z2180,(R Z5788 u124 124),Z2180,Z2180⟩,⟨Z3446,(R Z6454 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z596,Z4671,Z7826,Z596⟩,⟨Z1553,(R Z5395 u124 124),Z1553,Z1553⟩,⟨(R Z2426 u43 43),(R (R (R Z5860 u114 114) u120 120) u124 124),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3692,Z6650,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4013 u43 43),(R Z6988 u88 88),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z4863 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1853 100),(R Z5537 u115 115),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2940 57),(R Z6132 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4306 u124 124),Z7283,(R u71 Z319 71)⟩,⟨Z1121,Z5228,Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z5734 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3293 126),Z6332,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z490,(R Z4573 u117 117),(R (R Z7688 u28 28) u88 88),Z490⟩,⟨(R Z1365 u28 28),(R Z5321 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2241 u111 111),(R (R Z5806 u43 43) u114 114),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3521,(R Z6502 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z679 78),(R Z4707 u115 115),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1588 96),(R Z5411 u115 115),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R Z2505 u111 111),Z5960,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3750,Z6717,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4213,Z7049,(R u65 Z70 65)⟩,⟨Z917,Z4882,Z917,Z917⟩,⟨Z1885,(R (R Z5556 u43 43) u120 120),Z1885,Z1885⟩,⟨(R u121 Z2959 121),Z6184,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4354 u117 117),(R Z7449 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z5270,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2061 100),(R (R Z5755 u43 43) u114 114),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3339,Z6374,Z3339,Z3339⟩⟩,⟨⟨Z545,(R (R Z4607 u43 43) u117 117),(R (R Z7738 u28 28) u111 111),Z545⟩,⟨Z1389,Z5363,Z1389,Z1389⟩,⟨(R Z2291 u124 124),(R (R Z5826 u114 114) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3596,(R Z6542 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),(R Z4775 u43 43),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5456,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2626,(R Z5992 u28 28),Z2626,Z2626⟩,⟨Z3784,Z6764,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4243 u120 120),Z7158,(R (R Z165 u20 20) u36 36)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z4900 u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1931,(R (R Z5574 u114 114) u120 120),Z1931,Z1931⟩,⟨(R u121 Z3057 121),Z6240,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4402 u115 115),(R Z7568 u28 28),(R u1 Z395 1)⟩,⟨(R u57 Z1239 57),(R Z5286 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2123 121),(R Z5772 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,Z6414,Z3385,Z3385⟩⟩,⟨⟨Z575,(R Z4639 u120 120),(R Z7765 u28 28),Z575⟩,⟨(R u30 Z1449 30),(R Z5379 u120 120),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5842 u114 114),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3647,Z6584,Z3647,Z3647⟩⟩,⟨⟨Z765,(R Z4794 u115 115),Z765,Z765⟩,⟨Z1718,(R (R Z5475 u43 43) u114 114),Z1718,Z1718⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6030,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩,⟨Z3829,(R Z6844 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,Z6900,(R u65 Z19 65)⟩,⟨Z811,Z4849,Z811,Z811⟩,⟨(R u100 Z1792 100),(R (R Z5501 u115 115) u124 124),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R (R Z2872 u115 115) u117 117) u120 120),(R Z6092 u111 111),(R (R (R Z2872 u115 115) u117 117) u120 120),(R (R (R Z2872 u115 115) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4289 u114 114),(R Z7252 u28 28),(R u7 Z302 7)⟩,⟨Z1076,(R Z5213 u43 43),Z1076,Z1076⟩,⟨Z1975,(R (R Z5719 u43 43) u114 114),Z1975,Z1975⟩,⟨Z3211,Z6300,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z467 78),(R Z4546 u124 124),(R Z7646 u28 28),(R u78 Z467 78)⟩,⟨Z1328,(R (R Z5307 u117 117) u120 120),Z1328,Z1328⟩,⟨Z2187,(R (R Z5793 u43 43) u120 120),Z2187,Z2187⟩,⟨Z3472,Z6464,Z3472,Z3472⟩⟩,⟨⟨Z615,(R (R Z4678 u114 114) u117 117),Z7833,Z615⟩,⟨Z1571,(R Z5399 u117 117),Z1571,Z1571⟩,⟨Z2461,(R (R (R Z5864 u115 115) u117 117) u124 124),Z2461,Z2461⟩,⟨Z3710,Z6658,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4025 u114 114),(R Z6997 u28 28),(R u1 Z40 1)⟩,⟨Z873,Z4867,Z873,Z873⟩,⟨(R u100 Z1857 100),Z5541,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z2947 57),Z6148,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4311,(R Z7322 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5232 u120 120),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z5739 u114 114) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,Z6348,Z3318,Z3318⟩⟩,⟨⟨Z514,(R Z4579 u120 120),(R (R Z7693 u28 28) u88 88),Z514⟩,⟨Z1372,Z5326,Z1372,Z1372⟩,⟨Z2258,(R (R (R Z5811 u43 43) u117 117) u120 120),Z2258,Z2258⟩,⟨Z3546,(R Z6510 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4715 u117 117) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1594,(R (R Z5415 u120 120) u124 124),Z1594,Z1594⟩,⟨(R u57 Z2512 57),Z5968,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3757,Z6725,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4223,(R Z7079 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z942 u20 20),(R Z4886 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1898,(R Z5560 u114 114),Z1898,Z1898⟩,⟨(R u121 Z2963 121),(R Z6196 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4363 u124 124),Z7469,(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R Z5274 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2074 100),(R Z5760 u43 43),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3353,Z6382,Z3353,Z3353⟩⟩,⟨⟨Z550,(R (R Z4615 u43 43) u124 124),(R Z7744 u28 28),Z550⟩,⟨Z1393,(R Z5367 u114 114),Z1393,Z1393⟩,⟨Z2313,(R (R Z5830 u115 115) u124 124),Z2313,Z2313⟩,⟨Z3610,(R Z6552 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),(R Z4779 u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1675 1),(R Z5460 u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2632,Z6000,Z2632,Z2632⟩,⟨Z3803,(R Z6790 u111 111),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4249,(R Z7167 u111 111),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1023,Z5193,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5578 u115 115) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6250 u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4410 u120 120),(R Z7588 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R Z5290 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2136,(R (R Z5776 u114 114) u120 120),Z2136,Z2136⟩,⟨Z3412,Z6424,Z3412,Z3412⟩⟩,⟨⟨Z579,(R Z4649 u114 114),Z7793,Z579⟩,⟨Z1464,(R Z5383 u43 43),Z1464,Z1464⟩,⟨(R u126 Z2391 126),(R Z5846 u115 115),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3663,Z6600,Z3663,Z3663⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4798,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R Z1734 u36 36),(R Z5480 u43 43),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2828,Z6042,Z2828,Z2828⟩,⟨Z3835,(R Z6878 u111 111),Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37146 ok37146)
