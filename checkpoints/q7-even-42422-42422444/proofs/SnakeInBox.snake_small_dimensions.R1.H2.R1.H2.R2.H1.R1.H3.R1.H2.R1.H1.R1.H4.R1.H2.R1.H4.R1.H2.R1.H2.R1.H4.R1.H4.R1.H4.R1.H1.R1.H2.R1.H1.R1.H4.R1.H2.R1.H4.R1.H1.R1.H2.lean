import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s35704 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 53328528793629) (lf 7527028272577902870556) (lf 53328528793629) (lf 53328528793629)) (node (lf 12752126112) (lf 1035940071327137868) (lf 12752126112) (lf 12752126112)) (lf 128108474179749)) (node (node (lf 81000834017446539126980612) (lf 83572212826136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486285992611741450374) (lf 810740296735686696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 58829979623499) (lf 7453367386077380771848) (lf 58829979623499) (lf 58829979623499)) (lf 131407411962059)) (node (node (lf 12013723795) (lf 12214952056) (lf 12013723795) (lf 12013723795)) (node (lf 24741897609229) (lf 94566053642284) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 7674728322658879438870) (lf 53331750395977) (lf 53331750395977)) (lf 2023655)) (node (node (lf 720660063086346376) (lf 819749700382326808) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094074917) (lf 12214796360) (lf 4094074917) (lf 4094074917)) (node (lf 12765570287955625001034) (lf 8191291228506517274698) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162411))) (node (node (node (lf 1335435) (lf 3457393) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 7527082315773431414812) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 1026937271326900308) (lf 46734412161093) (lf 46734412161093)) (lf 135805726957799)) (node (node (lf 385055) (lf 92363808899083) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 92365419773992) (lf 26940786647049) (lf 26940786647049)) (node (lf 8634004080183119200394) (lf 6493920523659648335884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315693645)) (node (node (lf 99516339626131) (lf 126453166161992) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 1026915281094344748) (lf 3288719403) (lf 3288719403)) (node (lf 1745107) (lf 8560172043696106668064) (lf 1745107) (lf 1745107)) (lf 3227907)) (node (node (lf 120409073885339) (lf 8412526029114077249560) (lf 120409073885339) (lf 120409073885339)) (node (lf 135801968320663) (lf 128655075131488) (lf 135801968320663) (lf 135801968320663)) (lf 6241869853) (lf 3522869))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 918820090991411228) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736542807803314182) (lf 666609718516678668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9076843046387410583718)) (node (node (lf 1695903) (lf 1035922481624170540) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 981877084186689576) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724033677) (lf 8191075021639542636556) (lf 114912724033677) (lf 114912724033677)) (lf 131407076245678)) (node (node (lf 1252017190694215686) (lf 119856096542810) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 16040452267) (lf 954862082686779444) (lf 16040452267) (lf 16040452267)) (node (lf 117112082825364) (lf 8560054953404329705510) (lf 117112082825364) (lf 117112082825364)) (lf 3244303)) (node (node (lf 88521223397525) (lf 954846689523990552) (lf 88521223397525) (lf 88521223397525)) (node (lf 11584834534455804051498) (lf 112156629106760) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6510338129) (lf 3162439))) (node (node (node (lf 92368641532038) (lf 100065759813656) (lf 92368641532038) (lf 92368641532038)) (node (lf 56628003282983) (lf 981870488727535644) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528713) (lf 8560009900915381501960) (lf 4899528713) (lf 4899528713)) (lf 8121032777)) (node (node (lf 14026940557) (lf 98965375615028) (lf 14026940557) (lf 14026940557)) (node (lf 129204361732267) (lf 837769597792239660) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 7453178241490100633620) (lf 7449862223) (lf 7449862223)) (lf 13651122103079349665842)) (node (node (lf 1677910025) (lf 819740904289173528) (lf 1677910025) (lf 1677910025)) (node (lf 11879653521) (lf 1035926877187604532) (lf 11879653521) (lf 11879653521)) (node (lf 6510256201) (lf 8781587021274110623786) (lf 6510256201) (lf 6510256201)) (lf 3375389)) (node (node (lf 6375596059) (lf 8634031073187070640152) (lf 6375596059) (lf 6375596059)) (node (lf 4094009373) (lf 128649974775880) (lf 4094009373) (lf 4094009373)) (lf 15369789603) (lf 3375445)))) (node (node (node (node (lf 155659) (lf 3359079) (lf 155659) (lf 155659)) (node (lf 10805829789) (lf 756690507358601244) (lf 10805829789) (lf 10805829789)) (node (lf 5033746499) (lf 8634112166567665778764) (lf 5033746499) (lf 5033746499)) (lf 125909249589412)) (node (node (lf 112711552966797) (lf 100066027339787) (lf 112711552966797) (lf 112711552966797)) (node (lf 1384489) (lf 8412526037910170271784) (lf 1384489) (lf 1384489)) (node (lf 99740291233317385788735498) (lf 8560181037701221892104) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 130857656139978)) (node (node (lf 7748434236364146507923) (lf 102263910498362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 90673421238057828838834188) (lf 8633995055385167888428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436416017) (lf 8560199059796312801302) (lf 5436416017) (lf 5436416017)) (lf 991337)) (node (node (lf 87971199090824) (lf 8043555118842196099096) (lf 87971199090824) (lf 87971199090824)) (node (lf 93091568025196665124454420) (lf 112162400829516) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610245066955) (lf 8781650092559614853200) (lf 122610245066955) (lf 122610245066955)) (lf 3440941))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 810733702887145500) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 1053962166686449754) (lf 117111747289283) (lf 117111747289283)) (lf 135805324288167)) (node (node (lf 1187979) (lf 1053934681110429736) (lf 1187979) (lf 1187979)) (node (lf 57727112224777) (lf 92367030386728) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 7453151215494289850380) (lf 1679437) (lf 1679437)) (lf 7449960551)) (node (node (lf 117108525703317) (lf 981896878281670732) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 100067638313012) (lf 3154468903) (lf 3154468903)) (node (lf 1794259) (lf 6494001601647080685604) (lf 1794259) (lf 1794259)) (lf 3350935)) (node (node (lf 8043492070650799079562) (lf 100065759264792) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1107986125593821334) (lf 126456051990630) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6241820749) (lf 3277113))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 1035913683047874588) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486173379) (lf 1044949470611832912) (lf 127007486173379) (lf 127007486173379)) (lf 7047274597)) (node (node (lf 2214731789) (lf 94567329103916) (lf 2214731789) (lf 2214731789)) (node (lf 792726454291169416) (lf 1035920280117837864) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 112713499443340) (lf 7453250294686092181516) (lf 112713499443340) (lf 112713499443340)) (lf 7449747505)) (node (node (lf 100615985504407) (lf 9060679776) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 1053941275965325364) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967005335) (lf 8560181054193896308774) (lf 14967005335) (lf 14967005335)) (lf 3162391)) (node (node (lf 720662262378037388) (lf 1035911484024619032) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911211163) (lf 112158239719496) (lf 105015911211163) (lf 105015911211163)) (lf 53332555735073) (lf 3293511))) (node (node (node (lf 221195) (lf 918817896196046872) (lf 221195) (lf 221195)) (node (lf 10847144907794660253702) (lf 85769960816668) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535120437257) (lf 6272640657369000624136) (lf 44535120437257) (lf 44535120437257)) (lf 15638249700)) (node (node (lf 11879587985) (lf 12214952008) (lf 11879587985) (lf 11879587985)) (node (lf 102816082649251) (lf 981884785868357676) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040730831) (lf 8191075026037589147668) (lf 16040730831) (lf 16040730831)) (lf 1859795)) (node (node (lf 1677893641) (lf 6346436649659320827928) (lf 1677893641) (lf 1677893641)) (node (lf 12282405043) (lf 1026919679140855860) (lf 12282405043) (lf 12282405043)) (node (lf 5704851481) (lf 8781695110963702595632) (lf 5704851481) (lf 5704851481)) (lf 3244321)) (node (node (lf 10805829787) (lf 1026904284635856920) (lf 10805829787) (lf 10805829787)) (node (lf 1432179320012783646) (lf 125352379449416) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 15772442819) (lf 3277145)))) (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 10805813393) (lf 774704902646890524) (lf 10805813393) (lf 10805813393)) (node (lf 15235326147) (lf 8412697198885266473044) (lf 15235326147) (lf 15235326147)) (lf 61029942616103)) (node (node (lf 7527046286980976582794) (lf 85768349646859) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 57727112241189) (lf 954863187835650088) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410282221763) (lf 8781587002582412951560) (lf 120410282221763) (lf 120410282221763)) (lf 1071985919098699946)) (node (node (lf 29139004497941) (lf 116557561364552) (lf 29139004497941) (lf 29139004497941)) (node (lf 95119232770189) (lf 8634031084182186917932) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912791199888) (lf 6272631660065350516762) (lf 114912791199888) (lf 114912791199888)) (lf 1711431637323710524)) (node (node (lf 50031738724379) (lf 774702706844860440) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517749035156) (lf 1035944474742407252) (lf 99517749035156) (lf 99517749035156)) (lf 122060489244874) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 954863187030343708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 116561924366530) (lf 1053962167626055770) (lf 116561924366530) (lf 116561924366530)) (lf 127008828350631)) (node (node (lf 1695889) (lf 92368305848360) (lf 1695889) (lf 1695889)) (node (lf 7046766601) (lf 8633995053186144632872) (lf 7046766601) (lf 7046766601)) (node (lf 44535388872717) (lf 8781316788803793485836) (lf 44535388872717) (lf 44535388872717)) (lf 909359)) (node (node (lf 954848893111279762) (lf 112159515148364) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468967) (lf 1026920782679015476) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 8560054952304818077732) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 18143888236565) (lf 100065759461400) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120606761) (lf 102262635036730) (lf 8120606761) (lf 8120606761)) (lf 6510338139) (lf 3473723))) (node (node (node (lf 79790579942186610048679940) (lf 756688309341978648) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229469349) (lf 8412634117704157593628) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 7674476113383164837896) (lf 44535120453701) (lf 44535120453701)) (lf 8121032807)) (node (node (lf 3288473609) (lf 98965375221812) (lf 3288473609) (lf 3288473609)) (node (lf 1044931881915941000) (lf 1035920281325846568) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436465223) (lf 8560181039900245147660) (lf 5436465223) (lf 5436465223)) (lf 1657385143260282928)) (node (node (lf 12282159251) (lf 125353654681700) (lf 12282159251) (lf 12282159251)) (node (lf 3288702993) (lf 918833288083767348) (lf 3288702993) (lf 3288702993)) (node (lf 16577716375) (lf 8191147095726255112234) (lf 16577716375) (lf 16577716375)) (lf 3293463)) (node (node (lf 87971467526284) (lf 8043699234030272217112) (lf 87971467526284) (lf 87971467526284)) (node (lf 104466155389082) (lf 1035944469373550664) (lf 104466155389082) (lf 104466155389082)) (lf 6913040483) (lf 3195211))) (node (node (node (lf 1269899) (lf 83571944194072) (lf 1269899) (lf 1269899)) (node (lf 127004935774371) (lf 6862963506918730334248) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047094345) (lf 7674593206973476683784) (lf 7047094345) (lf 7047094345)) (lf 15638249640)) (node (node (lf 1204243) (lf 12214919264) (lf 1204243) (lf 1204243)) (node (lf 8633913991695816810634) (lf 837764096744439852) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972615) (lf 8781505944386189901844) (lf 14966972615) (lf 14966972615)) (lf 991349)) (node (node (lf 2214797321) (lf 756688305114120216) (lf 2214797321) (lf 2214797321)) (node (lf 12550856883) (lf 102266796179514) (lf 12550856883) (lf 12550856883)) (node (lf 8120967193) (lf 8560181070686570725444) (lf 8120967193) (lf 8120967193)) (lf 3309861)) (node (node (lf 10671579287) (lf 8634103130781108699160) (lf 10671579287) (lf 10671579287)) (node (lf 12819292335) (lf 8043735291414593568844) (lf 12819292335) (lf 12819292335)) (lf 55531981545509) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 774704905868115996) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1035944469373648980) (lf 14161633475) (lf 14161633475)) (lf 108203214782563847118798886)) (node (node (lf 647185) (lf 774711504212951080) (lf 647185) (lf 647185)) (node (lf 2751782921) (lf 837761897721184296) (lf 2751782921) (lf 2751782921)) (node (lf 129206509461699) (lf 5903624713299868942348) (lf 129206509461699) (lf 129206509461699)) (lf 7315742765)) (node (node (lf 46732801187861) (lf 9328918600) (lf 46732801187861) (lf 46732801187861)) (node (lf 96768634470540) (lf 1035922479141093420) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027423888) (lf 8560226083593100328986) (lf 14027423888) (lf 14027423888)) (lf 210014640521278)) (node (node (lf 102815008792731) (lf 7527082313574408159256) (lf 102815008792731) (lf 102815008792731)) (node (lf 100617327796375) (lf 1053962171786805338) (lf 100617327796375) (lf 100617327796375)) (lf 999919527894007962) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 100066028093468) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 128650914381920) (lf 1630279) (lf 1630279)) (lf 135805189808295)) (node (node (lf 1302663) (lf 837764098019508268) (lf 1302663) (lf 1302663)) (node (lf 128104447402149) (lf 8412670153098246389800) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939107644646129676) (lf 6051225687487578062860) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 131407344877774)) (node (node (lf 1237015) (lf 116556286296075) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 837768493180338228) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726246480931749908) (lf 8191210142822503530532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3195149)) (node (node (lf 85837127663781805736280084) (lf 7527109335172172431384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 171531867422744) (lf 102262635233338) (lf 171531867422744) (lf 171531867422744)) (lf 14967070927) (lf 3277119))) (node (node (node (lf 79791760605869320014209030) (lf 810731504870522904) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1026919682362613922) (lf 8412670146501176623132) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5436416071) (lf 6272559592575707807752) (lf 5436416071) (lf 5436416071)) (lf 7047258185)) (node (node (lf 5436219409) (lf 1026919680415924276) (lf 5436219409) (lf 5436219409)) (node (lf 90067113590792198824411146) (lf 7527082324569524437036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 8781695091172493295628) (lf 6375989323) (lf 6375989323)) (lf 974899)) (node (node (lf 1677910037) (lf 128650914381831) (lf 1677910037) (lf 1677910037)) (node (lf 11879702697) (lf 954862085102796852) (lf 11879702697) (lf 11879702697)) (node (lf 135254830104726) (lf 8560181056392919564330) (lf 135254830104726) (lf 135254830104726)) (lf 3244315)) (node (node (lf 4228128799) (lf 918817894920978456) (lf 4228128799) (lf 4228128799)) (node (lf 4094124077) (lf 1053962166686400584) (lf 4094124077) (lf 4094124077)) (lf 7181492323) (lf 3457357))) (node (node (node (lf 42334217707533) (lf 1035911486507892760) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005338427555) (lf 8633850937998068514856) (lf 127005338427555) (lf 127005338427555)) (node (lf 99135754491495030974873608) (lf 7674638242969750470664) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 13355938164705535475786)) (node (node (lf 10403094675) (lf 128655075131403) (lf 10403094675) (lf 10403094675)) (node (lf 26941055131685) (lf 94564443029548) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 8781695095570539806740) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 84122774184073) (lf 8486258962213521129496) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 12214599752) (lf 12550824083) (lf 12550824083)) (node (lf 52233044189259) (lf 8560199086184591867974) (lf 52233044189259) (lf 52233044189259)) (lf 3260711)) (node (node (lf 14966579351) (lf 6346436651858344083484) (lf 14966579351) (lf 14966579351)) (node (lf 12819243169) (lf 981896875395989580) (lf 12819243169) (lf 12819243169)) (lf 107598678076771388835266596) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 7822176177757792567324) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 1053954470105055308) (lf 1597507) (lf 1597507)) (lf 127558718603460)) (node (node (lf 95118293082253) (lf 756690508633669660) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486322021408760414342) (lf 7527082322370501181480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 7674728314962298044424) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411962027)) (node (node (lf 14161207443) (lf 102263910105146) (lf 14161207443) (lf 14161207443)) (node (lf 33538393350181) (lf 7822338316140471222316) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436448841) (lf 8560172038198548529174) (lf 5436448841) (lf 5436448841)) (lf 16577781943)) (node (node (lf 87971199107220) (lf 6862963498122637312024) (lf 87971199107220) (lf 87971199107220)) (node (lf 4094074901) (lf 954875283403079756) (lf 4094074901) (lf 4094074901)) (node (lf 12765570287955625000986) (lf 8560226109981379395658) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195179))) (node (node (node (lf 1597579) (lf 3482023) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 7822230220953321111580) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 1035944470581657684) (lf 55530505183301) (lf 55530505183301)) (lf 131407277777095)) (node (node (lf 647199) (lf 92368305455144) (lf 647199) (lf 647199)) (node (lf 57727649128485) (lf 1026913080728682536) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478226456714) (lf 7010429357724455305228) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7315693613)) (node (node (lf 117108525670547) (lf 128652189450312) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 1035922480349102124) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 8560181050895361425440) (lf 14698586323) (lf 14698586323)) (lf 3252619)) (node (node (lf 120409073901723) (lf 8486313005409049673752) (lf 120409073901723) (lf 120409073901723)) (node (lf 855784546461073558) (lf 12214796384) (lf 855784546461073558) (lf 855784546461073558)) (lf 6510321749) (lf 3178809))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 99517145063587) (lf 954848888547246108) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736546106405347334) (lf 936825696159399948) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 9076870068535266164902)) (node (node (lf 1695919) (lf 1053936880133685292) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 8486484150990983086120) (lf 128104984289445) (lf 128104984289445)) (node (lf 114362968260804) (lf 7674584201973245181964) (lf 114362968260804) (lf 114362968260804)) (lf 1076488969238724782)) (node (node (lf 1252017190627065862) (lf 125353654517856) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819226791) (lf 98962489540660) (lf 12819226791) (lf 12819226791)) (node (lf 117112082825364) (lf 7674638259462424887334) (lf 117112082825364) (lf 117112082825364)) (lf 3260687)) (node (node (lf 88521223397517) (lf 981868287690866712) (lf 88521223397517) (lf 88521223397517)) (node (lf 11584834534455804051482) (lf 1026932871938015304) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6510338081) (lf 3211591))) (node (node (node (lf 92369178402950) (lf 837753102903230488) (lf 92369178402950) (lf 92369178402950)) (node (lf 10846892702916925472774) (lf 1026906483659112476) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57729259986953) (lf 6125057697579801018376) (lf 57729259986953) (lf 57729259986953)) (lf 8121032745)) (node (node (lf 10805715081) (lf 102266795671563) (lf 10805715081) (lf 10805715081)) (node (lf 102815948431523) (lf 100067101442092) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448523) (lf 8781343814799604269076) (lf 14027448523) (lf 14027448523)) (lf 2023651)) (node (node (lf 1677910025) (lf 702645109585575960) (lf 1677910025) (lf 1677910025)) (node (lf 797232803100295312) (lf 1053941275965521972) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8120967253) (lf 8781695107665167712298) (lf 8120967253) (lf 8120967253)) (lf 3490077)) (node (node (lf 4228112407) (lf 954846691940007960) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 8053850184) (lf 1564735) (lf 1564735)) (lf 15772475619) (lf 3391829)))) (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 6641602571436743295004) (lf 10805829785) (lf 10805829785)) (node (lf 13356277955) (lf 1035940072535146572) (lf 13356277955) (lf 13356277955)) (lf 127558718357668)) (node (node (lf 774704907479523466) (lf 85771235688476) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26940786663461) (lf 8486313014205142695976) (lf 26940786663461) (lf 26940786663461)) (node (lf 113813212455107) (lf 7674755336560062316552) (lf 113813212455107) (lf 113813212455107)) (lf 130857656139946)) (node (node (lf 1220629) (lf 112155286896647) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307602444) (lf 918828890037256236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6510223377) (lf 8560226081394077073430) (lf 6510223377) (lf 6510223377)) (lf 893021)) (node (node (lf 1269787) (lf 774702705234247704) (lf 1269787) (lf 1269787)) (node (lf 99517816152213) (lf 981901279213862996) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066907) (lf 8781695128555888640080) (lf 122610245066907) (lf 122610245066907)) (lf 3457325))) (node (node (node (lf 873787397950750854) (lf 3252619) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15235080355) (lf 837769596718497820) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 119854821277786) (lf 125907840311491) (lf 125907840311491)) (lf 128108608413863)) (node (node (lf 1187975) (lf 92367030124551) (lf 1187975) (lf 1187975)) (node (lf 3288670217) (lf 7822338313941447966760) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921925) (lf 7674512144379207122956) (lf 44535388921925) (lf 44535388921925)) (lf 909419)) (node (node (lf 117110136316053) (lf 112159514951756) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 954863188640956468) (lf 4228243499) (lf 4228243499)) (node (lf 1728707) (lf 8560036937906308562980) (lf 1728707) (lf 1728707)) (lf 3482023)) (node (node (lf 8043618172539944263818) (lf 918834389742878744) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1107989974220062870) (lf 128655075246186) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6241820701) (lf 3309881))) (node (node (node (lf 1122313) (lf 9060286475) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 85769960620060) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503777987) (lf 5460866824533992112136) (lf 15503777987) (lf 15503777987)) (lf 66527500755045)) (node (node (lf 3288473613) (lf 100067638149131) (lf 3288473613) (lf 3288473613)) (node (lf 1044931881915957412) (lf 92367030583336) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114362968211596) (lf 8560054939110678544396) (lf 114362968211596) (lf 114362968211596)) (lf 7047094321)) (node (node (lf 10671562903) (lf 8053850123) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 98964100153396) (lf 1450033) (lf 1450033)) (node (lf 14161600663) (lf 8560199068592405823526) (lf 14161600663) (lf 14161600663)) (lf 3211543)) (node (node (lf 87971467575444) (lf 1053925882802536472) (lf 87971467575444) (lf 87971467575444)) (node (lf 102816351084699) (lf 981901273039798344) (lf 102816351084699) (lf 102816351084699)) (lf 6510223393) (lf 3342663))) (node (node (node (lf 352267) (lf 954846693215076376) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 1035913684256079900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028805) (lf 6494001586253917896712) (lf 7047028805) (lf 7047028805)) (lf 128108541542568)) (node (node (lf 14027071633) (lf 112162400469003) (lf 14027071633) (lf 14027071633)) (node (lf 129205167022243) (lf 100067101638700) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 8781370836397368541204) (lf 13893198023) (lf 13893198023)) (lf 1859763)) (node (node (lf 1677893641) (lf 6641584554839210524696) (lf 1677893641) (lf 1677893641)) (node (lf 12550840499) (lf 1035926878395613236) (lf 12550840499) (lf 12550840499)) (node (lf 8120868889) (lf 8560181067388035842110) (lf 8120868889) (lf 8120868889)) (lf 3277089)) (node (node (lf 10805829783) (lf 1035911484024815640) (lf 10805829783) (lf 10805829783)) (node (lf 12819325111) (lf 1053968763756265544) (lf 12819325111) (lf 12819325111)) (lf 15772442787) (lf 3342681)))) (node (node (node (node (lf 548899) (lf 3391851) (lf 548899) (lf 548899)) (node (lf 10805780625) (lf 7822194192156302082076) (lf 10805780625) (lf 10805780625)) (node (lf 13624729795) (lf 8634058127770183745620) (lf 13624729795) (lf 13624729795)) (lf 57731273252903)) (node (node (lf 918828892453707914) (lf 85771235885084) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288670247) (lf 100066833203240) (lf 3288670247) (lf 3288670247)) (node (lf 129206375243971) (lf 8781695088973470040072) (lf 129206375243971) (lf 129206375243971)) (lf 893035)) (node (node (lf 46731190542357) (lf 119852807815175) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390243469) (lf 954857687056285740) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791199888) (lf 6493992588950267789338) (lf 114912791199888) (lf 114912791199888)) (lf 7449862207)) (node (node (lf 50031738740763) (lf 819754098428903448) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148048020) (lf 1053958873251922004) (lf 12148048020) (lf 12148048020)) (lf 122060489244826) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 981884784794615836) (lf 1351717) (lf 1351717)) (node (lf 125358017388738) (lf 1053967664244621408) (lf 125358017388738) (lf 125358017388738)) (lf 135805726941383)) (node (node (lf 1302667) (lf 810742500255236140) (lf 1302667) (lf 1302667)) (node (lf 89464347790445215167578120) (lf 918826691014000680) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 51132458639373) (lf 7231799293808627335180) (lf 51132458639373) (lf 51132458639373)) (lf 7449960551)) (node (node (lf 954862087250813074) (lf 116557293027412) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449600047) (lf 100067638706228) (lf 7449600047) (lf 7449600047)) (node (lf 6241820741) (lf 8191147092427720228900) (lf 6241820741) (lf 6241820741)) (lf 3260681)) (node (node (lf 18143888236557) (lf 1026920780799967256) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606745) (lf 954865382027067450) (lf 8120606745) (lf 8120606745)) (lf 6510338127) (lf 3522875))) (node (node (node (lf 79791760533807327459983364) (lf 756688302966505483) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 918820093944234012) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 8559919828922833928200) (lf 4899528773) (lf 4899528773)) (lf 7047274569)) (node (node (lf 5435957257) (lf 954862086377865268) (lf 5435957257) (lf 5435957257)) (node (lf 1400875) (lf 1053934679835361320) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 7674755338759085572108) (lf 6376005711) (lf 6376005711)) (lf 1657384043480219696)) (node (node (lf 12282224791) (lf 1053968765970890854) (lf 12282224791) (lf 12282224791)) (node (lf 11215841098488869093392) (lf 8043735278220454035508) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577519767) (lf 8560081977201117233194) (lf 16577519767) (lf 16577519767)) (lf 3326231)) (node (node (lf 1302559) (lf 918817893310365720) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 1053958868151468104) (lf 102816283967642) (lf 102816283967642)) (lf 7181475939) (lf 3244363))) (node (node (node (lf 1400971) (lf 83569326358539) (lf 1400971) (lf 1400971)) (node (lf 100617059377319) (lf 774711499716657192) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436416009) (lf 8560036922513145774088) (lf 5436416009) (lf 5436416009)) (lf 15638233256)) (node (node (lf 1543675923) (lf 12214599691) (lf 1543675923) (lf 1543675923)) (node (lf 8633913990596238000266) (lf 918828887084433452) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714439) (lf 7674755343157132083220) (lf 16040714439) (lf 16040714439)) (lf 958565)) (node (node (lf 270361) (lf 7822176175558769311768) (lf 270361) (lf 270361)) (node (lf 12282388643) (lf 112162400469064) (lf 12282388643) (lf 12282388643)) (node (lf 8120770585) (lf 8560199085085080240196) (lf 8120770585) (lf 8120770585)) (lf 3162407)) (node (node (lf 12819095707) (lf 1026904285978066968) (lf 12819095707) (lf 12819095707)) (node (lf 12819292319) (lf 954875277631717452) (lf 12819292319) (lf 12819292319)) (lf 57731139018789) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 819754098697338908) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1053958868151566420) (lf 15235375299) (lf 15235375299)) (lf 131407277777123)) (node (node (lf 253963) (lf 810740301231980584) (lf 253963) (lf 253963)) (node (lf 7046766631) (lf 918826688061177896) (lf 7046766631) (lf 7046766631)) (node (lf 129207314800843) (lf 6051198665889813790732) (lf 129207314800843) (lf 129207314800843)) (lf 893029)) (node (node (lf 86321931657363) (lf 125353654517832) (lf 86321931657363) (lf 86321931657363)) (node (lf 95119165653132) (lf 1053936877919010860) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728595) (lf 8781587012478017601562) (lf 1728595) (lf 1728595)) (lf 210014103650366)) (node (node (lf 120407194837147) (lf 7822230218754297856024) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 119858982223962) (lf 105015642742935) (lf 105015642742935)) (lf 6510321755) (lf 3391797))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 837755299040804892) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 1035953266674679908) (lf 56630151028807) (lf 56630151028807)) (lf 9076870068535266394310)) (node (node (lf 1433735) (lf 94567328710700) (lf 1433735) (lf 1433735)) (node (lf 97318121824393) (lf 8486457129393218813992) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114897932) (lf 6272586616372495335436) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 131407344877742)) (node (node (lf 10256524826167014998022) (lf 116557561659476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040468655) (lf 8412553066105004310580) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 8560226089090658467876) (lf 117112149942421) (lf 117112149942421)) (lf 3244301)) (node (node (lf 85837127663781805736280076) (lf 837753100017549336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 171531867324440) (lf 1053944575440011322) (lf 171531867324440) (lf 171531867324440)) (lf 14967070879) (lf 3309887))) (node (node (node (lf 92919001391241) (lf 810731505138958360) (lf 92919001391241) (lf 92919001391241)) (node (lf 1026919682631049378) (lf 954848890963263516) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874311) (lf 8781316786604770230280) (lf 57729796874311) (lf 57729796874311)) (lf 7047258153)) (node (node (lf 9731940489) (lf 1035926879670681652) (lf 9731940489) (lf 9731940489)) (node (lf 90068884478223274941366282) (lf 7822230229749414133804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 5903633724897170210836) (lf 7449731147) (lf 7449731147)) (lf 811091)) (node (node (lf 18143619768329) (lf 128652189565034) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879686313) (lf 981883681256456244) (lf 11879686313) (lf 11879686313)) (node (lf 135254024700054) (lf 7674755355251759988778) (lf 135254024700054) (lf 135254024700054)) (lf 3277083)) (node (node (lf 6375612447) (lf 954846690329395224) (lf 6375612447) (lf 6375612447)) (node (lf 4094124061) (lf 119854821228616) (lf 4094124061) (lf 4094124061)) (lf 15504023779) (lf 3490125))) (node (node (node (lf 42334217805837) (lf 1053925882802143239) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875298467) (lf 774711502937882664) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 8560081958509419560968) (lf 1663051) (lf 1663051)) (lf 13355938164705535475754)) (node (node (lf 12013707411) (lf 12214796295) (lf 12013707411) (lf 12013707411)) (node (lf 33538393350187) (lf 1026915279751938092) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412361) (lf 8560009908611962896406) (lf 53331750412361) (lf 53331750412361)) (lf 991351)) (node (node (lf 88520954929289) (lf 8633832914803465977880) (lf 88520954929289) (lf 88520954929289)) (node (lf 6863008549520194945170) (lf 125356540198984) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52233044189211) (lf 8560226107782356140102) (lf 52233044189211) (lf 52233044189211)) (lf 3309863)) (node (node (lf 14966841503) (lf 6641584557038233780252) (lf 14966841503) (lf 14966841503)) (node (lf 1564849) (lf 8634058123372137234508) (lf 1564849) (lf 1564849)) (lf 107598678076773038304034852) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 286725) (lf 286725)) (node (lf 10625473221738958618640) (lf 756690505747988508) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294659) (lf 112158239883340) (lf 4765294659) (lf 4765294659)) (lf 127558718603428)) (node (node (lf 112710479126669) (lf 774704907143184412) (lf 112710479126669) (lf 112710479126669)) (node (lf 8486322024707362447494) (lf 7822230227550390878248) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 99740291179273090748661770) (lf 8560172030501967134728) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411765419)) (node (node (lf 12013756563) (lf 981886982677020730) (lf 12013756563) (lf 12013756563)) (node (lf 26941055082509) (lf 918828888426643500) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 8560181045397803286550) (lf 6510223437) (lf 6510223437)) (lf 2023607)) (node (node (lf 84122707067016) (lf 774702703623634968) (lf 84122707067016) (lf 84122707067016)) (node (lf 3557072917) (lf 112162400632908) (lf 3557072917) (lf 3557072917)) (node (lf 12765570287955624935450) (lf 8781587038866296668234) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3506545) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 810733701276532764) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1053958869091172436) (lf 55531042054213) (lf 55531042054213)) (lf 131407277777063)) (node (node (lf 647215) (lf 918826692289069096) (lf 647215) (lf 647215)) (node (lf 2751766537) (lf 1035920280117641256) (lf 2751766537) (lf 2751766537)) (node (lf 8634058123378647646346) (lf 7231790286609372577804) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7315497005)) (node (node (lf 117110136283283) (lf 9060679752) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 1053936878858616876) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 7674755349754201849888) (lf 14295916739) (lf 14295916739)) (lf 3318163)) (node (node (lf 120409073868947) (lf 8633886957998994522136) (lf 120409073868947) (lf 120409073868947)) (node (lf 1107989974220161190) (lf 1053967669344944228) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 6510321741) (lf 3211577))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 125905424130211) (lf 85768350007324) (lf 125905424130211) (lf 125905424130211)) (node (lf 12027736546106338197510) (lf 792727000757698602) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 9076870067985174806694)) (node (node (lf 7600842271574581133446) (lf 94566053412871) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 128104447385737) (lf 981877085797302312) (lf 128104447385737) (lf 128104447385737)) (node (lf 936861435992506508) (lf 8191093036038052151308) (lf 936861435992506508) (lf 936861435992506508)) (lf 7449944145)) (node (node (lf 100615582834835) (lf 126450683084811) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 1026919677798449204) (lf 16040452263) (lf 16040452263)) (node (lf 14295793812) (lf 8560081975002093977638) (lf 14295793812) (lf 14295793812)) (lf 3293455)) (node (node (lf 86322065875085) (lf 83569326751768) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584825526706189451290) (lf 1035940071326974024) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 53332689952801) (lf 3227975))) (node (node (node (lf 1138699) (lf 83571943997464) (lf 1138699) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 1035913683048071196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 8560027915313891016712) (lf 5436416069) (lf 5436416069)) (lf 7047028777)) (node (node (lf 11879456905) (lf 12214919240) (lf 11879456905) (lf 11879456905)) (node (lf 129204227498147) (lf 918834391085056044) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 6272613642368306118676) (lf 14027448519) (lf 14027448519)) (lf 2023635)) (node (node (lf 204823) (lf 702645111196188696) (lf 204823) (lf 204823)) (node (lf 1466419) (lf 98964100350004) (lf 1466419) (lf 1466419)) (node (lf 6510256153) (lf 8560181059691454447664) (lf 6510256153) (lf 6510256153)) (lf 3522845)) (node (node (lf 6375596055) (lf 981868288093667352) (lf 6375596055) (lf 6375596055)) (node (lf 4228341807) (lf 1035953265466703944) (lf 4228341807) (lf 4228341807)) (lf 15504007363) (lf 3424597)))) (node (node (node (node (lf 548875) (lf 3424615) (lf 548875) (lf 548875)) (node (lf 88521223381137) (lf 819749700650762268) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624713411) (lf 1053954471044661324) (lf 13624713411) (lf 13624713411)) (lf 1892455)) (node (node (lf 918820095555379338) (lf 954848892238331932) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 2751782949) (lf 810740299956912168) (lf 2751782949) (lf 2751782949)) (node (lf 120410416455883) (lf 8560199052099731406856) (lf 120410416455883) (lf 120410416455883)) (lf 130857655943338)) (node (node (lf 29139004465171) (lf 112159514787912) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390292645) (lf 8043735273822407524396) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 6272613645666841002010) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 892989)) (node (node (lf 32437673631771) (lf 8412490000317058220056) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148162724) (lf 116560447144020) (lf 12148162724) (lf 12148162724)) (lf 122610245001371) (lf 3522861))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 100066027700252) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 1026940569861783642) (lf 125908377182403) (lf 125908377182403)) (lf 131407143526599)) (node (node (lf 1302673) (lf 92368037412904) (lf 1302673) (lf 1302673)) (node (lf 7046832169) (lf 918826689403387944) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 8191020978444014092300) (lf 44535388921869) (lf 44535388921869)) (lf 909415)) (node (node (lf 117110136348821) (lf 1026932874555457612) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 981884786405228596) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 8781397866791225835556) (lf 1728659) (lf 1728659)) (lf 3178761)) (node (node (lf 8043618172539877081226) (lf 954863186761908248) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653868811560468630) (lf 954865381221662778) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241755165) (lf 3359035))) (node (node (node (lf 40134926016521) (lf 702645114081869848) (lf 40134926016521) (lf 40134926016521)) (node (lf 99517413531813) (lf 7822338307344378200092) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503843527) (lf 7231754255613330292744) (lf 15503843527) (lf 15503843527)) (lf 57731273498697)) (node (node (lf 5435957261) (lf 100067638861876) (lf 5435957261) (lf 5435957261)) (node (lf 1044928033423917192) (lf 8486529186987256873000) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 8560081960708442816524) (lf 1695823) (lf 1695823)) (lf 1657385143260479568)) (node (node (lf 12282175639) (lf 9329115232) (lf 12282175639) (lf 12282175639)) (node (lf 3288719405) (lf 918833286473154612) (lf 3288719405) (lf 3288719405)) (node (lf 16577716423) (lf 8560226090190170095654) (lf 16577716423) (lf 16577716423)) (lf 3227927)) (node (node (lf 87971467575436) (lf 83570937364504) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454634) (lf 116554675683400) (lf 104466155454634) (lf 104466155454634)) (lf 12986944728738600452128) (lf 3424585))) (node (node (node (lf 614411) (lf 981868290979348504) (lf 614411) (lf 614411)) (node (lf 96218610196643) (lf 1053928082765594652) (lf 96218610196643) (lf 96218610196643)) (node (lf 4899512329) (lf 7305658325498614562824) (lf 4899512329) (lf 4899512329)) (lf 128108541542568)) (node (node (lf 14027202705) (lf 116560447045643) (lf 14027202705) (lf 14027202705)) (node (lf 6862972516324592599178) (lf 1053942379906416684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 8781388850795878055956) (lf 14966972619) (lf 14966972619)) (lf 1728691)) (node (node (lf 204821) (lf 819747501359038488) (lf 204821) (lf 204821)) (node (lf 12148170915) (lf 1053941276905127988) (lf 12148170915) (lf 12148170915)) (node (lf 8120967241) (lf 8560226103384309628990) (lf 8120967241) (lf 8120967241)) (lf 3293473)) (node (node (lf 12819112095) (lf 1053925882802733080) (lf 12819112095) (lf 12819112095)) (node (lf 12819325103) (lf 126451891093576) (lf 12819325103) (lf 12819325103)) (lf 8634112179769926238370) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 725166411895472272) (lf 774704904257503260) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14161600707) (lf 981901275053113428) (lf 14161600707) (lf 14161600707)) (lf 61029808136231)) (node (node (lf 253969) (lf 1035913685531148316) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 1053942379637981224) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314784459) (lf 5534689831825006821388) (lf 129207314784459) (lf 129207314784459)) (lf 7315742821)) (node (node (lf 46732801155093) (lf 119856096297032) (lf 46732801155093) (lf 46732801155093)) (node (lf 792728653582860428) (lf 981879284820557868) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912791199888) (lf 7674755346455666966554) (lf 114912791199888) (lf 114912791199888)) (lf 210014640652382)) (node (node (lf 85231410240267290920763402) (lf 6862999526919656341528) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 116560447340628) (lf 105015642841255) (lf 105015642841255)) (lf 122060489179290) (lf 3260721))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 29140078370853) (lf 100066027896860) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358554259650) (lf 125352379449440) (lf 125358554259650) (lf 125358554259650)) (lf 135805726941351)) (node (node (lf 1433739) (lf 100067101212683) (lf 1433739) (lf 1433739)) (node (lf 97318121824421) (lf 8043735271623384268840) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827939109294114947140) (lf 7453160222693544607756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 131407411994831)) (node (node (lf 954862087519248530) (lf 1026937272601968724) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 837768491569725492) (lf 11879702699) (lf 11879702699)) (node (lf 6241820693) (lf 8560081973902582349860) (lf 6241820693) (lf 6241820693)) (lf 3293449)) (node (node (lf 15944730714125) (lf 1053942378564239384) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120508441) (lf 954865383637680186) (lf 8120508441) (lf 8120508441)) (lf 6510338079) (lf 3162431))) (node (node (node (lf 79791760605864921497911300) (lf 756688309610414104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 810742502202319010) (lf 8043735265026314502172) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 57729259987013) (lf 5534689829625983565832) (lf 57729259987013) (lf 57729259987013)) (lf 7047274537)) (node (node (lf 3288604689) (lf 981883684142137396) (lf 3288604689) (lf 3288604689)) (node (lf 58827831877675) (lf 6862999537914772619308) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 8560226075896518934540) (lf 7449747535) (lf 7449747535)) (lf 974947)) (node (node (lf 6715326495144419672198) (lf 126451891093515) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 954862083492184116) (lf 97318524526761) (lf 97318524526761)) (node (lf 135254830104774) (lf 8781442906086034505770) (lf 135254830104774) (lf 135254830104774)) (lf 3162395)) (node (node (lf 2214846491) (lf 8412634115505134338072) (lf 2214846491) (lf 2214846491)) (node (lf 855786745484361882) (lf 116556286296136) (lf 855786745484361882) (lf 855786745484361882)) (lf 6778806339) (lf 3342667))) (node (node (node (lf 1663115) (lf 83572212629528) (lf 1663115) (lf 1663115)) (node (lf 127005338443943) (lf 7822194198753371848744) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 8781397851398063046664) (lf 57729796874249) (lf 57729796874249)) (lf 1925227)) (node (node (lf 1812127763) (lf 12214952032) (lf 1812127763) (lf 1812127763)) (node (lf 8633913991695749628042) (lf 954857684640268332) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040845519) (lf 8560226080294565445652) (lf 16040845519) (lf 16040845519)) (lf 958549)) (node (node (lf 204809) (lf 756688306724732952) (lf 204809) (lf 204809)) (node (lf 12282388627) (lf 116560447045704) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248956157976) (lf 8560226106682844512324) (lf 1549304248956157976) (lf 1549304248956157976)) (lf 3211559)) (node (node (lf 14966579355) (lf 1035911485232824344) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309471) (lf 8634031101774372962380) (lf 105015911309471) (lf 105015911309471)) (lf 107598678076773038304280644) (lf 3318163)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 6862999529118679597084) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 116556286394452) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108608643271)) (node (node (lf 385035) (lf 100066832744459) (lf 385035) (lf 385035)) (node (lf 57727112241161) (lf 954855485617012776) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314768067) (lf 6124985642184786214924) (lf 129207314768067) (lf 129207314768067)) (lf 893005)) (node (node (lf 99516071190675) (lf 126452897726536) (lf 99516071190675) (lf 99516071190675)) (node (lf 96768634421388) (lf 94566053838892) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107603027) (lf 8781650062872800903194) (lf 6107603027) (lf 6107603027)) (lf 3187075)) (node (node (lf 102814874558611) (lf 8043591147639215128600) (lf 102814874558611) (lf 102814874558611)) (node (lf 135802505322663) (lf 125356540199008) (lf 135802505322663) (lf 135802505322663)) (lf 6241869909) (lf 3424565))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 55528894275589) (lf 8412553052910864777244) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027628456416746422278) (lf 1053967665184194660) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 9076870068535266394278)) (node (node (lf 1695879) (lf 94567328907308) (lf 1695879) (lf 1695879)) (node (lf 128104984289447) (lf 8634031081983163662376) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724082885) (lf 6272613637970259607564) (lf 114912724082885) (lf 114912724082885)) (lf 1076488969238724782)) (node (node (lf 10256524826167014998022) (lf 119856096346202) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11745452199) (lf 837768494790950964) (lf 11745452199) (lf 11745452199)) (node (lf 14295908548) (lf 8781587017975575740452) (lf 14295908548) (lf 14295908548)) (lf 3162383)) (node (node (lf 85837127663780156267462668) (lf 837753101628162072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 954875276826345544) (lf 1531963) (lf 1531963)) (lf 122610177917086) (lf 3350935))) (node (node (node (lf 756688309946753158) (lf 100065759780888) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1026919682631073957) (lf 981870487116922908) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 44535120453641) (lf 5903633718300100444168) (lf 44535120453641) (lf 44535120453641)) (lf 66527500738633)) (node (node (lf 10805715085) (lf 1053941278180196404) (lf 10805715085) (lf 10805715085)) (node (lf 90068884532267570048622602) (lf 810742497369554988) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 6272568606372032331796) (lf 6375989319) (lf 6375989319)) (lf 811059)) (node (node (lf 2214797335) (lf 6346382606463792283672) (lf 2214797335) (lf 2214797335)) (node (lf 97318390276241) (lf 981883682867068980) (lf 97318390276241) (lf 97318390276241)) (node (lf 135254830006422) (lf 8191291210914331230250) (lf 135254830006422) (lf 135254830006422)) (lf 3293467)) (node (node (lf 2080595991) (lf 8412670144302153367576) (lf 2080595991) (lf 2080595991)) (node (lf 4094074925) (lf 125351037239368) (lf 4094074925) (lf 4094074925)) (lf 15772459235) (lf 3178833))) (node (node (node (lf 80999653353768227677749252) (lf 1053925885017407512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005875364007) (lf 819754099502645288) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 8781442887394336833544) (lf 50033081294923) (lf 50033081294923)) (lf 13355938164705535279146)) (node (node (lf 14161191059) (lf 12214919288) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131661) (lf 1035922479140896812) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465225) (lf 8781415873493153955862) (lf 5436465225) (lf 5436465225)) (lf 8121147495)) (node (node (lf 88520954912905) (lf 756688308335345688) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 126456051843144) (lf 1482805) (lf 1482805)) (node (lf 51133398212635) (lf 8781587036667273412678) (lf 51133398212635) (lf 51133398212635)) (lf 3326247)) (node (node (lf 8191210140627843104918) (lf 6862945485923151052828) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564833) (lf 981896877006602316) (lf 1564833) (lf 1564833)) (lf 128108474425541) (lf 3375461))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 10625756950164884619280) (lf 8633832917002489233436) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5033730115) (lf 1026932873280389196) (lf 5033730115) (lf 5033730115)) (lf 1044961022799544484)) (node (node (lf 112711552868493) (lf 810733704162213916) (lf 112711552868493) (lf 112711552868493)) (node (lf 8486322024707295297670) (lf 810740298346299432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 7674737322161552801800) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 129207851638955)) (node (node (lf 14161240211) (lf 1053944576715079738) (lf 14161240211) (lf 14161240211)) (node (lf 90673421238059478307651620) (lf 8412634126500250615852) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6510223433) (lf 7674755344256643710998) (lf 6510223433) (lf 6510223433)) (lf 991351)) (node (node (lf 87971199107208) (lf 7527046284777389129752) (lf 87971199107208) (lf 87971199107208)) (node (lf 33538661720085) (lf 1053954475205410892) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765561280206010400794) (lf 8781650089261079969866) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3391789))) (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 8412526031313100505116) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1026940568519573594) (lf 55531042086981) (lf 55531042086981)) (lf 135805324288199)) (node (node (lf 81605370723245044590002182) (lf 1026913083346157608) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7046766629) (lf 1053934678895558696) (lf 7046766629) (lf 7046766629)) (node (lf 8634058124478159274122) (lf 7305577262904345001996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1957999)) (node (node (lf 99516339658901) (lf 9329115208) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 837769598329110580) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 8560226086891635212320) (lf 14295916691) (lf 14295916691)) (lf 3326211)) (node (node (lf 6862900449933387776138) (lf 810731503863889944) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1107989974220161174) (lf 125356540362852) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6510321693) (lf 3227961))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 1026906483658915868) (lf 99517413499043) (lf 99517413499043)) (node (lf 13893165251) (lf 936842188833816618) (lf 13893165251) (lf 13893165251)) (lf 1908841)) (node (node (lf 1187857) (lf 94567060668460) (lf 1187857) (lf 1187857)) (node (lf 128104984289417) (lf 1026913080728879144) (lf 128104984289417) (lf 128104984289417)) (node (lf 114362968260748) (lf 8560027917512914272268) (lf 114362968260748) (lf 114362968260748)) (lf 7449944113)) (node (node (lf 10268893331) (lf 8053850119) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 1035926877187407924) (lf 16040583343) (lf 16040583343)) (node (lf 14967005383) (lf 8560172046994641551398) (lf 14967005383) (lf 14967005383)) (lf 3326223)) (node (node (lf 88521223348365) (lf 1026904284635660312) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 1053954470104891464) (lf 105015911276699) (lf 105015911276699)) (lf 6510321745) (lf 3260743))) (node (node (node (lf 106507) (lf 83572212432920) (lf 106507) (lf 106507)) (node (lf 10847144904496058220550) (lf 1053928081825988636) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874309) (lf 8781388844198808289288) (lf 57729796874309) (lf 57729796874309)) (lf 128108608659625)) (node (node (lf 14026940553) (lf 12214403083) (lf 14026940553) (lf 14026940553)) (node (lf 129205167038635) (lf 954863188104085548) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966989007) (lf 7453205263087864905748) (lf 14966989007) (lf 14966989007)) (lf 2023603)) (node (node (lf 2214797333) (lf 702645112806801432) (lf 2214797333) (lf 2214797333)) (node (lf 3959857203) (lf 8634103146174271488052) (lf 3959857203) (lf 3959857203)) (node (lf 8120868937) (lf 8560226095687728234544) (lf 8120868937) (lf 8120868937)) (lf 3178785)) (node (node (lf 6375858207) (lf 981868289704280088) (lf 6375858207) (lf 6375858207)) (node (lf 4228341791) (lf 1053967664244621384) (lf 4228341791) (lf 4228341791)) (lf 15504007331) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 10805813401) (lf 6862963500321660567580) (lf 10805813401) (lf 10805813401)) (node (lf 14161584323) (lf 981901273442500692) (lf 14161584323) (lf 14161584323)) (lf 61029942616135)) (node (node (lf 918828891648401546) (lf 85768349646855) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 22542605918217) (lf 100066833006632) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 8560226073697495678984) (lf 129206509478091) (lf 129206509478091)) (lf 129207784521898)) (node (node (lf 46732801122323) (lf 116557292929096) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390292621) (lf 954857685445673004) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027440332) (lf 8191075029336124031002) (lf 14027440332) (lf 14027440332)) (lf 761917)) (node (node (lf 50029859676187) (lf 8633850929201975492632) (lf 50029859676187) (lf 50029859676187)) (node (lf 12148162708) (lf 1026937275487649876) (lf 12148162708) (lf 12148162708)) (lf 120410684874907) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 918834390011314204) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 1035947769116541018) (lf 125908377247941) (lf 125908377247941)) (lf 131407143526567)) (node (node (lf 1433745) (lf 92367030124555) (lf 1433745) (lf 1433745)) (node (lf 57727649128457) (lf 8412634124301227360296) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 8559955859918876213260) (lf 42336231399437) (lf 42336231399437)) (lf 909391)) (node (node (lf 810733705035423890) (lf 1053954472319729740) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243495) (lf 100067638509620) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 8191120070829955956772) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 1286173) (lf 981884784526180376) (lf 1286173) (lf 1286173)) (node (lf 3557105689) (lf 102261024423994) (lf 3557105689) (lf 3557105689)) (lf 1826911) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 756688302966505479) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692598437) (lf 918820092333621276) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035941177349128326) (lf 7453115184498247565320) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 57731273498665)) (node (node (lf 2214731785) (lf 837768496066019380) (lf 2214731785) (lf 2214731785)) (node (lf 1044931881915957384) (lf 1026913082071089192) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465227) (lf 7453376395475658784780) (lf 5436465227) (lf 5436465227)) (lf 1657385143260479536)) (node (node (lf 100615985488019) (lf 1053967666459263076) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288703017) (lf 8412634130898297126964) (lf 3288703017) (lf 3288703017)) (node (lf 14966907031) (lf 8781695105466144456742) (lf 14966907031) (lf 14966907031)) (lf 3277079)) (node (node (lf 86321998758028) (lf 7822338305145354944536) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155454618) (lf 1026937269984591944) (lf 104466155454618) (lf 104466155454618)) (lf 1859683) (lf 3162443))) (node (node (node (lf 1155211) (lf 83569326358535) (lf 1155211) (lf 1155211)) (node (lf 100616656707747) (lf 6641602578033813061672) (lf 100616656707747) (lf 100616656707747)) (node (lf 57729259970569) (lf 7453232278088559411208) (lf 57729259970569) (lf 57729259970569)) (lf 128108541542568)) (node (node (lf 7674638256168252833928) (lf 119858981978123) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8633859947400709554314) (lf 100067101835308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 8781442893991406600212) (lf 16040714443) (lf 16040714443)) (lf 135255098540210)) (node (node (lf 2214797321) (lf 6862945483724127797272) (lf 2214797321) (lf 2214797321)) (node (lf 12148170899) (lf 102266795786298) (lf 12148170899) (lf 12148170899)) (node (lf 6510157849) (lf 7674737355146901635140) (lf 6510157849) (lf 6510157849)) (lf 3195173)) (node (node (lf 14966595743) (lf 83570937561112) (lf 14966595743) (lf 14966595743)) (node (lf 12819325087) (lf 128650914381896) (lf 12819325087) (lf 12819325087)) (lf 1876069) (lf 3391835)))) (node (node (node (node (lf 1138823) (lf 3457387) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 8633850931400998748188) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1026937269984690260) (lf 15235342531) (lf 15235342531)) (lf 108203214782563847118798918)) (node (node (lf 385041) (lf 85771236081692) (lf 385041) (lf 385041)) (node (lf 57727649128487) (lf 100066833399848) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416439491) (lf 5682263784414951669772) (lf 120410416439491) (lf 120410416439491)) (lf 7315742797)) (node (node (lf 29139004465157) (lf 6443040779) (lf 29139004465157) (lf 29139004465157)) (node (lf 96768634470564) (lf 1026915279752134700) (lf 96768634470564) (lf 96768634470564)) (node (lf 14027440272) (lf 8781559990880253329434) (lf 14027440272) (lf 14027440272)) (lf 210014640652350)) (node (node (lf 85232590957989897410068490) (lf 810731500642664472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642841239) (lf 119858982027354) (lf 105015642841239) (lf 105015642841239)) (lf 120410617757850) (lf 3309873))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 55528357437477) (lf 1053942378832674844) (lf 55528357437477) (lf 55528357437477)) (node (lf 125358554316997) (lf 126451891093600) (lf 125358554316997) (lf 125358554316997)) (lf 131407143297191)) (node (node (lf 1695883) (lf 100067101990956) (lf 1695883) (lf 1695883)) (node (lf 92919941079177) (lf 954855486422417448) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 7674521151578461880332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 131407411994799)) (node (node (lf 954862087519273109) (lf 116556286296071) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702695) (lf 7527109350565335220276) (lf 11879702695) (lf 11879702695)) (node (lf 5704818709) (lf 8781442902787499622436) (lf 5704818709) (lf 5704818709)) (lf 3326217)) (node (node (lf 18143888187405) (lf 100065759658008) (lf 18143888187405) (lf 18143888187405)) (node (lf 171527303921688) (lf 981886981401952314) (lf 171527303921688) (lf 171527303921688)) (lf 12913153249393756454942) (lf 3244351))) (node (node (node (lf 79791760605869319544422404) (lf 774702708119928856) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1026915284316102818) (lf 954848889352650780) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 40136939708425) (lf 5903624711100845686792) (lf 40136939708425) (lf 40136939708425)) (lf 8121032805)) (node (node (lf 5436088337) (lf 98965375418420) (lf 5436088337) (lf 5436088337)) (node (lf 58827831894059) (lf 810742495758942252) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 8781587004781436207116) (lf 5302214727) (lf 5302214727)) (lf 974931)) (node (node (lf 1253401) (lf 126453166309478) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 8634031088580233429044) (lf 11879702701) (lf 11879702701)) (node (lf 122059885166742) (lf 8560172049193664806954) (lf 122059885166742) (lf 122059885166742)) (lf 3195163)) (node (node (lf 2214846487) (lf 8486421091800106762264) (lf 2214846487) (lf 2214846487)) (node (lf 4094124085) (lf 119853210615880) (lf 4094124085) (lf 4094124085)) (lf 6778806307) (lf 3375437))) (node (node (node (lf 1155085) (lf 1026904287253135384) (lf 1155085) (lf 1155085)) (node (lf 127005875314855) (lf 774711501327269928) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047028745) (lf 8560054936911655288840) (lf 7047028745) (lf 7047028745)) (lf 61030076604459)) (node (node (lf 10134659219) (lf 125356540198923) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 981879282807144492) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 8781650059574266019860) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 958517)) (node (node (lf 88520954929301) (lf 8412471985918548705304) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550824099) (lf 119858981978184) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 8781695121958818873412) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 12819095703) (lf 1053925883742339096) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 954875279242330188) (lf 860289795624386718) (lf 860289795624386718)) (lf 107598678076773038304280612) (lf 3342687)))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 810733699665920028) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8634103163766457532500) (lf 1613893) (lf 1613893)) (lf 128108608643239)) (node (node (lf 385031) (lf 92363808899079) (lf 385031) (lf 385031)) (node (lf 3288670245) (lf 981877083783888936) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 6272559594774731063308) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 892973)) (node (node (lf 117108257235091) (lf 126450682888203) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 8634103141776224976940) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 8781695098869074690074) (lf 6107586579) (lf 6107586579)) (lf 3195139)) (node (node (lf 120407060603027) (lf 810731502253277208) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802505322647) (lf 126456051843168) (lf 135802505322647) (lf 135802505322647)) (lf 6241869901) (lf 3473717))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 837755300651417628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 1053968764695822438) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8781695141208057757862)) (node (node (lf 1433759) (lf 1026915282369413164) (lf 1433759) (lf 1433759)) (node (lf 128104447402121) (lf 954855488033030184) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 7453205258689818394636) (lf 112713566560397) (lf 112713566560397)) (lf 131407344681134)) (node (node (lf 1252013892092182534) (lf 1053962168632688730) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12819226795) (lf 918833285130944564) (lf 12819226795) (lf 12819226795)) (node (lf 14295908500) (lf 8781695104366632828964) (lf 14295908500) (lf 14295908500)) (lf 3211535)) (node (node (lf 85837127663781805736230924) (lf 918817891968155672) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638576050203) (lf 981896874993221704) (lf 34638576050203) (lf 34638576050203)) (lf 6510338141) (lf 3547567))) (node (node (node (lf 83572548509830) (lf 100065758871563) (lf 83572548509830) (lf 83572548509830)) (node (lf 1368103) (lf 8634058096983858167836) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 8559964864919107715080) (lf 7047028807) (lf 7047028807)) (lf 57731139051561)) (node (node (lf 11879456909) (lf 98965107179572) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267569981440010) (lf 810742498980167724) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 6272586620770541846548) (lf 7449731143) (lf 7449731143)) (lf 679987)) (node (node (lf 2214797335) (lf 6641530511643681980440) (lf 2214797335) (lf 2214797335)) (node (lf 11879686289) (lf 1026919677798645812) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568218308758) (lf 8560226092389193351210) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326235)) (node (node (lf 4228112411) (lf 8486457120597125791768) (lf 4228112411) (lf 4228112411)) (node (lf 4094074909) (lf 126450683084872) (lf 4094074909) (lf 4094074909)) (lf 15369789635) (lf 3244369))) (node (node (node (lf 81000833945388945089052676) (lf 83571944390680) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6715398561535624495238) (lf 6862999535715749363752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 58829174317131) (lf 7305793433487435923464) (lf 58829174317131) (lf 58829174317131)) (lf 13355929156955920744490)) (node (node (lf 10403111059) (lf 12214796299) (lf 10403111059) (lf 10403111059)) (node (lf 33538124898341) (lf 1053936877918814252) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223439) (lf 7453367393773962166294) (lf 6510223439) (lf 6510223439)) (lf 974951)) (node (node (lf 720660063086346376) (lf 6641602569237720039448) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3557187621) (lf 128655075131464) (lf 3557187621) (lf 3557187621)) (node (lf 52232909840411) (lf 8781695123058330501190) (lf 52232909840411) (lf 52232909840411)) (lf 3408169)) (node (node (lf 1318945) (lf 756690504137375772) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 1026932871938179148) (lf 1450145) (lf 1450145)) (lf 125909316706469) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p35704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10d2030c04300c13c160f580c49e07087c12b473f8e7e0b7a6d5c0731b5509ae01f826a9e03038c02f47438ca61462053c743014d3bfe0768efd89ca031277dc0ed1df3139c0624ef7858e018273fc03b014e00ec73f4ef580d63a92779c7c10e591c9601d806d0e4a3b7a778ceb9040d3b6e2048eda9d033a040534eef8652395a776c0ed1dd13bae3e187d190621f42774c073066a0312251c07509451f1614c873d8076029c39e882f0e5a01540028e5a8e83029c39e8741105e20ac39687c500a6001c21e4ee787360fda253c075094d3b96023833701893aa602c8ea9040d3b8e0ef806901ea3a9276bc0d109ae3b5a76fc4cf0076102476f4ee180763b7e22e843e9dbb029c3a0873100a91d1e3a380a6827b00ec0ad813c9db719dc2444ed98e621f7a76bc2af08c61c8e01d87229dab0be41a94ebb82b63aea769c73d014d396e72d82649da305843bd4ecf80760a3c01880509d9b0efc1f44ecb8e621e4a764c15b019e0a54191877a9ccf00ec019846f00a51dee01d87910fea1dec131800f000a399a3c8c03b0e6a1d443c84e819d0209a23dcc8190f7139ae0538e6b040d3b1e74287589d8b0964761c22106311f2e3de87ca9ce3088412a4195877e029c73881949d83087c12a4ebf8e621cea16cc3bf05b137f60238dfc9d7b01ac16c47af906e1eba75dc03b019e075c102813b1d733a143b4408b80de037c189808a9c970cdc13f4dfd866e392a3f7c8370fdd1d163a280a68fc720dc3f147818f0237f41a94eb783e60fda73dc0dd1cf53ad60bd80629d6713a40624eb189ea16f23c1c0db0e511cfe053873f0f053abe41787809d5b087430a826a9d5720ac3bb4ea98ed21cc641587309d4f056c1024ea5807a3a0e0538e8302851eb642187ac9d4703041fb473990621ce2750c8410e3136b63788e3710831c446d688409d3f365c3fe4e9580d600fc10e8e9505b61dd474ec8310f053a0674087769cfb00fc74a47738846379a394c06f01151c963e580a70e521d1a38ec7730ef61c74392872d0f9239f274dc741014d1c8e053873d0e821c74391872d0f8a39f673e80549d3320ac3e24e978ef61fd43e44e95843a0992749c40908893a460b08e529d1f00f406882ab02c21d36053873d0e821c74391872d0e9a1e460288003027501f603e83530e7220c43c84e8d80ea3a2e27180c49d133a0c0534e879cfe029a742c82b0e993a0e3a68e8190561d0273fc7431bde04ea3cbc7250f2d39f6003843e9cf701bc0e3808a8e9320bc3a44e79807a00c4067815b1ca701440538e530e591d6e40c875a9bff37fc1a94e639cc61dca73bc1dd0275017e021805e9ceb20bc3b9405d808601723abc8310ead1f0641787c09ce7029c738c7570e7f20c439f4e6f840a39b60538e6b9ca61d9a0d5c071035539a607b81548e9f1d3c40c87789ccf04ec0288e658e92398e417872c9cb301cc72c4ddf80ea377a730c7250ef5397e1a183a89cbb2114409c8371025396e3bd80a70e4a1d1272cc33f05e106b603881ac9caf087413141ad81fe06b272ac353014e1e3c729c82f0e7939460568e4f815e0fda726c0470686392e10f827e80c7010c0314e49808e0d0c10f828090431b3c395c72b1041391e01482549c8b09441c64e4380e206b2720c705029a0dcc1d34e3f845208ac3774e3d80b6061a71dc14d075138e604284ca837306440dc4e378df61c623cdc8370f3538b61b4838e8b9b1c442e68e2d106938d66f0802a9c67049c7174e31825a14fa717c36b071d38b641b87f89c5704a40e54de38a4204a429f479d8e22378c3ce47e5905a1f92714c1050ddd1fb642187ec9c4f0f3c1e8837705dd3896416879c9c47009401385ec9c4308bc1a082ee9c3f084404281cc9c3b0cfc1764e1b867a0bba70cc42f0985385e24a84c28a331c5436688411086206a287c50f0162146270ac0270861384e111822107a538461e783d300e6088419f82ee9c1f153c2a381089c1b010c07282c100b9382e1c580fb025d37262098dc89c1301d42758413094d381e0bb80f7025d38166fb8c8f08be321a701c12f1c03009412c4dff8ee637f6417878e9bf702b405885bc8f6b20bc3da4df98162030410a4df788e211646444df580921c042274df38086038c0be805e9be31f1c6f7c8190e9d189e227861d0c4e1bba6f6c36b071937ae05b80bd005537a634d8de78de617ec6f2c7111002378e41688389bc3088c11286ee8aaf1c042ab804909d6113a6efc4ed094d377627a80c49bb71b8c37485589bb316c42e64dd781c607ac0bd82149bab03dc0984dd389ce145a6e8c04301ca0b040304dcf80860b140304dcd823a091c0154dcb86761b026e4c07509d6127a2aec55d0dca155a6e3c4e70a2e02b42de4dc583de08526e1c5590aae1c046e04db580ea10346da4dc189ca36fe024840b089d36f627285169b77010c07380609b7307bc27385bc9b6f010c073805e9b6b12f4271849e9b6714ac29686ed071a36c6125802a9b5f1c443f68dad908620ca6d5c34105e136a611382ec9b4f1a5c240867c8fff20dc3ff4da5860e368e388878b104620ea6d0c6ed0dca09dc1d44d9f8dda1b940f881f3074d36762cf84810b0d366e31b8d909b33166c2c14d97908621026cac1070351364e292852700553646113833d050d363e34e85a50969363628185071809) (ReplayFast.packedGroup 6 0x3fae1b48fd69fd31c141d34fe78a4215027f2c25107253f8e2d787149fc320a4407867e9fbf148429f4fdd83423f6e24a85969fb310bc3044fd78e0a05341d349458d5619f248fc91f12893f562ee86889fa712542c84fd1883e14f27e7c705029a15627e6c1a10b25247e2b6891e9f97178401545858b6216127e4c24d1edd3f1e2828fc58d3a12da7e1c41f0be93f062f085df00553efe3fb88329f7b148c2c84fad8b3a3eb27ddc2e70d153ee62ee86049f6f20cc1b387ad07893ed61b583cc9f670d9c1e24fb184420bba7d7c06d00ce141425b4fad8a3a161a75bc33f07923ada7d5c03f0f923a647308e9b001609927d4c06f01ba03127d3ce1f018a01bc0e64fa58812118c7d1c43f1f433bcc02a4f9f83de03ac77c4837807a20dc6f881429f3b0c941f44f9b80660344157846f00a93e662f186889f2f0c943a287bb07d13e560198457087e3e4e779805299cf03fc6734f918b723e3e29485909f1b07c407f81a69f1702c40578f411f13178c35f4f3981ca3ce27c3c1e302753e160c481549f0703e40f481c1034d3c5e0d381ab020e1642319c5eb1e2d18b631686330ddd3cc61948f309f03105c20a86ee9eff1f2c21e419580d60cac0ca473f80d60cac1df873e9efb0a3410c82629ef70a647774f79882210c27bbc4e5089d3dd627486c09ee7148429e4f39858e0182798c21d077e3cc416f4ecf84323ce47674f7189e6113a7b7c36907191e763ce83889edb0b0c1b14ebf808a07dc062407f805a11a425880531d7e01fa7b5c1f902a93da62ee86029ecf0cec1b14f05808a3c1273cce79014d3d9617b83629ec70fbc0624ddd83f637727b0c6c10d7e3d7e2f1868e9ebb039402f4f5b880a10f27acce751ddd39a60fb80451cd13d5e306844e9eab104421a4f5389ea3d027a8c39f072e1bba6eec3471bb93d3e3a782689db33b642864f4d86ce0f027a5c4b100fd3d2627285109e8f102c2184f45805210ca7a1c7cf0e8e1cb43e58055000e10f27a0c3470d813cfe70982549e7b1a3c2ee85eb04b53cee23980589e731cb473a82629e6f378412d4f358e620152799c4f31b7d3cc675487849e5f101421f4f2d83ee3cae07b81549e530d1c793c4f301893c966f285f89e470094080838f04b53c86777874f1ced3bfe30084349def1d2473b4ee381b60182770c40b08691e0617e832100d601f400287809daf01ac17c8ed69db739940284ed784361e02208c411081e1bba769c0511cca39da01ac0cb006a0c1403e4ec98fb620e20b5c16b00a13ab614982629d533aac7774e9582b639da1d5c70507490e8e1d186e707553a4e1348e97087d3a0638483ba9cf31ee478f4dff807e37fa72dc03b1d511e06190878080fb019c03e4e05807e396a6fbc03f1d01189e02486269b1f01b476b472589ae1c9238ec0410e39210e0eb8e788aaf155c2ac42d980d60b6241fc06d1db520f61978ee290770104756483789b23a4a41ac6471c0920c60248ef6905f012477f482d83ae04f2415c1d71d91208e2688ee090330ca474a481788e637da02ac03b00a9014601d805080af00ec02b40538076014a02cc03b00b117e637985f884c700fc131408180ce020216dc06b05b5065e034819688830104220443f808210fa242c06d090910f6020843c888b010422244438082110a133c03f04cd099601f826484d300fc1344143807a050a09fc03d027d050601e8140827700f409d448380da120a243c06d090d01fe033807e902314146c743898dee0e2229cc6f50a710b7e03582de891301b424442dd80d60b722fdc6f30bf517d637985f48bef1bcc2fb480d905a20323e6c82d0f99200641688008ff720dc41a4787906e1e1a390c82b0e411e9e41587a68f9f20bc76947bf905e1f3a3d9c7bf0f651e863df87a08f1b1efc3c647658f7e1d923f9c7fb0fe51f9e3fd87e68fb71fec3ed47638ff61d8a407c823102d2026411880e8fb3208c3ec48039046200a370c8430dc11fde42188108feb210c40447bd8f7a1fda3f5c7bd0fd51eae3fa87aa8ee31fd43b847e990321fa23d4c8190f511dae40c876a8e3f20c438f476f90621dba388c83f0e2120e641e8710906b20d4388483390661c42414c83b0e211c9e41c87108dc320a437040158e4e0052390c72100291c7e38f80149e3f0efc0ef832b07d13bbe01f8eee9cef03d401e8e769c97011c7254e2180e6388270dc0731c3538760398e1c9e3b039c6de449f80ea127a049c06f0125023e037808e9b37011c6cd427f808e09fa250c0750941129603a84a4850f011c1434283808e0a0a140c04705010a16023828485eb01cc17a42ed80e60bb2177c07305dd0bc603982f09b5301cc6d442f380e60bca227c049089d05560228154811b01bc046409180de02426cac0711b2906a603881a8834f01c40d34f1b81ce373a6c8c0471b213c6606d805e9cd30d1c759417783d601140bb8e689d53172c2398ea89e2f17a4015478b90461e2a78ac5dd0d1d339e02281eb02f6055265fccbf036606c46544cbf997e06d46734f13864a3c4606a83528f031e0416d4eb99d720812787c019004e113a766c2951d991ede74287b69e1b16f4785c5290b2d1eee3fa87ba9d9b03447684e57865e00fc0ef8ecd1cae1dde3bb882b0f6d1f563de87d48eab20bc3aa4dff9cae0b546ff4f0980e207d477d4f07804e)) (q (ReplayFast.packedGroup 6 0x1141d083991c7e1bbc20d802a8d77087c14346b98d72030c35d513985ce0c5a808c5d1208e1ab480851378dc61ba415e8e3f226b0cdc1404ec79d8e065a899c76f0ee944c635085f490e321c42b1887ea1bb185486e50e584324392897c1af20a944b62c681a8a257075c06a8e86a253079409d4d719ae211a42378d7a9ae335bc23a8d70a24f180c892c6e90a85115622d84548c2f1ab430b51238092011437486e30abd4486068829506461d3288fc45f08d631fa88ec46d08ee35c288dc21d1c0939f61948e7c9d9f0a3c767506b8e0a41aa88ccc8908a6321288bc0110889439614590e498a3322c2578c50a22b11cc23b8d7aa2271f1c74c91119bde3a6c004813a88ab1154641510f8ba61a542fb510d8bb61812885c6e90dc6156a884c6730ce2176c3044643865e1dea31fc6430dc618fa77fc01d1dfd441e2c881a89fe314847f851058df61c52881c4950d1144061978e88a1ff022426550fd8812120a87dc1dd20b943e611d86a30bf543de00980051f450566022804302b143d639687c108793e562028f9498bb02f405c8049008a31742de4f8980920114290855a99b719047c4864298bb14a42ad4c5782ca31720acc16902b2059c0ae8c5482b301140b4804318ba056462b416982de05a40b08cdaa1e709ac3a78142a1e306840e54ff99ff20e32877c049008e43b62ed8640a1d702f40558516a1d31ccc3e3845d087a001c02950e78d0a1a1c31d4f9d83b23e72872c3231c09438e38e8264a1c30bd41b883cea1bf086486ec33104c93cd62868f350fbd436e00e8023005215066c98540a1b337ac22750d78bc61a4286ac62b20c5434e35a85e30c753b9e1a18ee6a1a312fc867c40d093d39be0ec8e6e8b17162c72150cd9c7e09fa865c57f032d43260ee80f50285431e295841b0ddd431607d836d025d430e194826aa183078c0a150bf891a3e4285ec18b08f6165285dc2d308f61a4285cc047050200840624961930201ec4b050b78d4a12d285ac52121671c1437750ad8d4242b2858c5d30be942be0a687050a521644802855ea15b108c32e85f4a15707b481b501f8d2616c480f86db0dae19e472e8714a03f16c4349901f0b0142961f090a4a153023c0e650a7892a13224aac9550c054296352807b214720a43ec84baa1431c142aa50038d361aac2e990030cf116062cd85b10b013b262d28ec91021427e35485d90cf142760448318a13701d40398f5ea133200440f509792ae1954458509580de01cc18d509380de01cc129831aa10301bc0399080a123093418a507f80ea01bc2634d01816e02a403a806f20fd32de28186cc9967340465b84ab1965340625684af1a0141e66cb871691a701bc0389078919b1a94469486190c20ecc466508f8dd60e324a7c07500e61a3c4a788a911ba094430248c3886a132245fc07500e61a8434b88bf1e2a230a846c5ad0b4224a2689c8030f3d344608581ce997b1c443b281bc925b174c2fb41b785aa06c603981b7036206cc0da8ce4836306dc0378073193e06c465e48d380ea01cc34c86a31259223632d85f690d701d4038908c82272234089885b023221aa089c1130222234a446c84d110e04544464cb980de01cc0388cb91a220bf4689508d8a46165a30dc61b0ddd23a64748900a11720a439586cc9a1b1a6416a83c50cf6203c3d84821904220a266fc829100617d20dbc06f00e601c465d8d0d036e337a844c80f0cf53e9626b8fa4a10f3efc33d484190821c5a497c3d9078124b64978f1512594216349869f1185420e34d8693129d4206126831aa0ff145c26348e991d223d283ec5b10b0541ee03a80711e1523a62b688e8a0f3083c0e6507780de41d603881cca0e701bc03881cea0e30cf411382809ccf399c837ce65027541b619b821f056a0a0255ccab91556108c54e506b829a148429e85590ab613c46df50698d321acc3fd884520a50f0634c82d510661eb41e05067845a08bc37750658dde08bc1e95063843e0ae4140506189ae10242228eeb0911417e26d84090c2a111282ec0f51d0d416e80684a6a0b301b426c87ce82c7058c0a0505781be0c3c047505583e60f240d350538dfe1c5a828c0e903da0312827c0e9209b07bc062504b866a0c34824c22105d931ee8248c7b05323512824c2ad05260aac63950478d36404a822c52b0a9a105c377503d808a40f27e6c5291f9938c62908e30a087174c2fc5041895a12ac6524f939f2610f281fc163192940f6024855ca07703ac06e8caa9f43134422e8fa1088540e631b8286a06f01cc19f80c4a06b03cc07a8c969d0f00f47434ebd85fa087475e50338bca1c0c3775031816202bc35f502f86be021c18c502d8642086c17c82daa057137c307843ea05302c4030500589d64012744c1d71d120502813c3c91c39409619b82bb06c5408e33d902187c60b4c1e6501f8fe621243f8880f0d5619e480ec6d50e29406e1f583710799406604481d0a02f13d46e550158a0e1462809c5d10bed404630c87f50ff9403e093838ea01b14a42c9500b81f2069a804c6ab0e2d401e291853ca00b104c22750038bea400640088149fff022418e4ffd90521cac3694ffb897e25562068430923f247c4aa4ff98dd618227fbc5230a7d3fd61b583d2928b1a4c4a24ff38a46150a1c8c25307213fc621785429fdf05347f6c7050abd) (q (ReplayFast.packedGroup 6 0xecc4d9527d8dbe160293dc6df0bf149e61b890b4a4ef09ec322527587c60f42935c6eb079917e67128801071249ac2fc526d8a4649b2939c5e1048a1812938c56d167d49be38086eea4db14f42068432a4d7107c0858542a4d32d942d38a28a4cf499c52985a514d1499e2d685a71809294693385a50b4e2942933cbff0b5a298a932c7032295498e40a880d0c3149869308b4d0b5a2892930c5a50b4e28824f0c57123e2278272ec6b3213e397482951c7a38e0bba92fcb8b0b362e3252aca550b36168452b4a55981e169c52a525d8cf23974882525b8d461fea929c5ab24a5496610781d0a38f17848e352578dea158c59283dd23c149562ce85a31851494e2ce85a314b948be1f58277245d491e1ee924696b716742d18b5a97f316742d485a317f14946061802905dd493e2b18b1aa49b2c74925c561160149260c583d0a48f08ec90f52459002404a921ce1b074949062d18a349f973f2c302523f8ada2d02911c5670ac62912106d223091a06848cd85930dd21bb470883cf0c120cfc25f82ef039a083400d90aaa47b1bac708523b8e060ea291cd01b07d648d2106c085039a08340e752378d662daa91ace1b231d4686414880f213d46568d09195034207340e7820f026548ce1b883eb079d48c61f5922f8e06463a916cda3061146860128027234148ae03d88390fb612e2526d22b245a29342d28a56a45b169c2d68bf2a45716a42d185ab149d48a66898388a44f093c18b5225883617b2675c2d122a60c72671cce319d606cc65852238a6206942c95221882613ac250521f8ba61a5490ecde50bed486e25e84e30a7a149429184a6a31b46342ae521989c6145a8f9c0af016247ca90bc7010c8948561ed8a1ea42701d46c9853d0a7e1034091802aa423129c27184ca93e30ecc4f8520fa41a2f742b989e8a41b15b42b889c6a417195c32c8beea413205440090b0a40f009472151fb803a47ea902c35b0639480e295802aa3cb47945b252018c0618241278670a3ff1fdc40d51fd884a2d2a106c20d026547ee05e84a6a3f31c042aa51f7851a18628fac22f044218128f9c2f50052129a8f8c14d0ab947be1d391ed83e203fc0d451eb81d6145a8f4c6570d9d479e27786bea3c3478461851e5a03e2d728f1c5d10c921a6c66f51e19b5e47528efc81d0d9947761ad824f0639476e37f86ad0e2947662e9888ca3af0cbc76851d58a3a16028e9c02b06f2459629686ee906b20d48b251d181ee0ea28e7c52d02a23fb27d9c3d71f6525ee1d983b112f547361da899ea3970d7c18e51c9902a19fa8e3c2210c1147164a286ab101e211c38b51c38de21bd45ac51c18d5a414a8dfc3d707be28ea744c03d1d1146f61868400a00340042fb51bb8ac2158c5f451b98ac2158c5f751b7823229b27dfc6931f7d46d61d983b112d946ce0ff8400a363089c19e82f49fc31a547f051af8fee25127dbc3d71f6d3f862e98fe0a35b1a6c61e4b3b86821afa513cb3b07b6289a8d5c5610ac62d2a7dfcfbf12893cd60698f34a14b16b48524f8583f23e120cac1df03291cfe0ef873e9cb7034c72d4f2381ee3c8a03ec0cb00f9404632490108c2f1bfc30b50e981a643a2768c2991da134361ec8d0c9f43034c7d0483783ca20da3c0c0cb0f013b361918ecc8e4b034c392488d8d3622328b5c4f922d506e61ed81b882d700bc0b5445588c6115288ec4612239407e355901ea19707848654f4b83ca050a066c0cd1e9546a60768f48a0a30ce48284f6d81da3db22c2c59b0b093ebe34e8fae80ff033403f42d986560b6241fc4d7107d20ee196883a9bb3166c6ec4483899e120a89fc1f5227d44b60fa912ca0871a548214ee783ee3b9a8d3c693213d40960729024a08f19248235039868a40e2418c0e51061465e1eb91968b1707d42c551378c3e44da45fc6a5117d38863418e209b530cf46d45195a32a023a8d2c4a30942148c2068542a34710cc29e51a185de030c250519f8c2a438a8cec1a10b29466e0d091998b261bb41e9519780d201ac7d95195815e02c417780290941464e0d0914ea3231fb42c3518f86e20e92446c239111946368508176904b1f6c412464f8c9e08dc3519012a3170cdc14247418e8200040068f92a313087c14151878d3617d28c2d0f704cd460e3758640a3030344871517f9cca014a8bec6ed075145ee1b583ce9bfb0ad46fe5179880a11028bbc2f91e2545d627783410d0a1af2871d0f721c545ce27a917183f616f2861c21d218545be34f8b10a2db0f7c1f08ade82d305a40b28c5582da31528b0c65922c130ee32c86530cc230ea8b5c45d1ae145a635686ab17d5445638185db0c75195632a86510cc62a9232acaa90caa2fb241ad1151069459e1e9830d1c21459688a8817191d44562309114a2c745845f48663154545863328661159d457e21384251535457632486590cae2fb25f2cbe90ca22f922c5c1070b15456e13191598e9e05028abc45f0c26099c3bc877d1bde1f2c0a080a308853ae60ae80f50366032475c515584320cbc131515381b602328a8c2c3061a18041108256a29f148c2c9514d83ea402a0dcc5a10371452e37784112293179c0154483880e12ac241514787a60fda8a2c6231ee1386e1138e1aa2870cbc6fb514182de033c0284eb983ae3ae409d513f89da16342de513d8bd2124c344513b80ea) (ReplayFast.packedGroup 6 0x166c37b88331b2e441435585b10b3636b41f1856d17a62dfa4dac12924b126be38182770bb6199c31e493f95d215e470c84c901c215f44da83b324a2378c4d7457b927e15ec5cc49b58b6226d46d383dd07060ecc928898102521aac67b4da78b62166c37b8d9d9066365c68bc6ab22092e1e1ee9298936b0ecc92889b5025215122bcc57918560ecc6f189e48af32c342c38b870af210bc58685870d261bdc68b842f2521361e2f085db21b115e6586858715d215e468ecb870d261bdc9488d17905220cc4078d970fda301435584811b4e30a433c82d307c61b6c1e8818b1b3915e637b8579170f0f7458e45799c321324070857d09f21a4c3558579038a3fc22bcc57910521cac36686470c0648f4305457d89d2145a2bdc06f2466406c0e291c70a860ba46c945798af2361c2bd8d168af315e42be8d1c8b0f1a4c5c3841f085e161c38783dd160a2be435584810a06198425a88250d99161e34986f707663efc240859f1f5a20a44198371101e365c3f685869f7f2e144e9901b07d604a410781d120ae10027d6c4810b3e3efc414883305a6203c6cb8fad07992e1e92783dd07662bac5c3898aa4ab146c29e524f8df62ba437b92550766493c4148833101e365c3f686ab0e2e0f8c5e98b850902161a927c59f249e2e1c4e95255899201bc1d983b124a22a4c47889b10252150c3748d93048a3f62928d23320360fac0e191c7066a1002586cc39161a2f828f0c6ad0ca21b32586c573252d2ba603a8ae909da44fc2de80bf03f6389a574c37d15d101e603c847b15d208348f08b0d203e2c3a8f0c07915d2465434c83dd0dee11ec33f8c13171546566098b8c95d349448f0919300f249548ca8ae8a4ab11ec80f467f8b3619fa928c07923c249448c9869907ba1bdc23d92570cfe495293ec6470d9d19fe41987ed1052203c2d885850b02062c36d86d70cfe3a8493ac2d324e9495e2cd92559bc62e6c1d989aea4a3464c8ca45878b0e2e5a927cb970b3e2e128f0d193232a378c8f052359bc209528f0cba323370ecc4d85195a036465425192510949465621791fb2466406c0ce91c7015e030c17484a70832145c94045878d562514614867905a60f8c36d83d10316161a7d6c3e3185134461b8928898531aac33c86d50e2d304e1f58bd3a0361c1491a4a5f8dee1c9c4148e250f160e2418480771a2101e603c8a5f17a5285e2b18a1697a7306c5f085671871297e8dc8a1797a615b461244b78a0a01ec25b49e1982601e44f0924322de1a7c92749e19852297c50b86f708f627848f08c249853285c37b847b183630a458d92551f59304e03c8c13041b466c1069194982701e494d927d2486304c23d925718494a6e03c927d13c338242b189e11725304e2d1859b182549f660d8b1b08f630a492a83dd0dee3eb634f88330fda3eb40c58e13a4662e82584c02b06ee452a03cc0792326384c93e929b1612107c50b8a6d0b4e2c7c5928c3d24164a7e11d8de6a53b1c0c91c529b9c2630e293ece1300f2464c50b86f708f630e4584841f085e06547648c0ca4871a7c5924e1380f2148c6d785710ada272c7e78b7e9b5f0ecc5d089ed07d6406c70d8d5d829a0e8a619c50121492c268038078946f148c4acc42f0a7901e64ac841f146e01e461c8b25187a30c41ee823b2416166c6f44959946e01e44ac8b090a8630c40858b1f08f6166c37b8b25187a0f7411d8727106638943f6927d07112c2658f847b1862146c37b859b0a3e36ba4acca37187101e603c842f081a129203cc47b187230cc25184a501861334271802917f630c417786f7032a01e428fc3dd1649065634e869f161101e641c87db10661fb45928959181a14142d885810b0a12dc6ae86d70a3e01e403d81951d4130ce61c8c311866384c2a1810b164a1a7c1ee86f710661fb43938e2508f6160436f83890466490c7ec4e13a3f6382403a847b0a361b9437486ed0a4a182425380c309de471c6c9821f1c260f34322818b07c6161c3f98849238230fa619c59b186128de37b8c33146e2c7c7b9841f17b2166c94c83dd0e4e200494a90f90ada2f9a94ac6570cc22f9a5ecc56d17b12c7e34f869b163d2e1e80d83eb0252386c2a186e5231d28de61986f708f64a5425184a517f6030c01482ef20360ecc5c38aed136a141434e83dd10721f6c25b807b1bc628da94cc56d15fd4a5621783b10a7a10bc8fd80750dd2149430484a70186471c80d8a95048a364a921c42f0a8647ec37585e1083649fc25380f90182138c94081a898674a546198b1b0476195c1ee8c292486107c6f485a10766299c94bcde313d9490e92184a7083214f2921c0c12486150c1d98ba113da48cc08f81290351490e37286ed1742406c1f59242a52b4a5c25184a5018600a41779294a52f10bc94b84a70052009c20c841b0a863f64301825517420b0c91983eb080207a40e081a8a52f10bc06191c7252b406c5d052938c8e180a5fdc5a50b362fea52fc5a70b36297a50bc3df07ba285a53bc23b047229da948d2910b3e166c6025291985616945fe528f9c4a4a3636e8388a5170f7450c5289a46a0f328c8c8332322397672e8c2ea50f1c0c2f386eea50b30b42cd8c34a507298461585a114d129862cd85a714c136be6d78580a4ef1ba43729276a50301d4015840d099607142a1527f87a60f3c19f82ee9367)))) (q (q (ReplayFast.packedGroup 6 0x146e349916e80f3178412286088037006c70f80c91a0201e47e68529217e16ec2cb849125460fb41fe80c51d7e072c00c8043254101e6680851b003648cc06485b50cce01e44f0841f08564a8c1f183fd0396042c8c8923f255e371c5d1851d0a721f842b08d9723822fb24f0cd010b6a387c958860923f6384416186ed0dce21ec4f08e27080202fc061924f0b7a38242aa49e187da0fbc062848b1c7101e6333864700f2471c68e45b5a562180c302842b1c224a8c43d83fb15d1146e00d92b10192146c294859709223cfc951860907fa3fec0e6451b803648cc95880c91e7e1814323851b238e41a49558b588a37006c91980c9152248fa00dc071034206640ce85b500361814301842b0a3609146f5893f0b7a40f228dc0c9247e06842da801b00e2180c215929b2036181428d8e4d07da40541f180c90dee479c8e39281255e2e8c2b091b917da27845805281957e2f543328d1ca3cf16d400d80710c0610ac94d901b1521405638086410c7a38242268f608037191c0d080c90036199c6098bd9238e41a468ecc23183a30546128bd50dfe1acc2d8901497b3464403c401b803616d468e8647019219c491f81a10b6a01c42158701033a4a0437683cd17b203248f391c725564ab49538e4120d14ab62b285698ad22f8a955c6f7157e307460a8bd51626166c954c50707ba4a661a78ffca4a30ec4550524d869e0c1a8f3c07108564a64380918f152134760d080710c12146c161824523f6100449f81c324a2347228dce7104aa0ddc1e6401b8192006c333923f07d60f8c28d919120d32e8c72ec5611701371e37b8c31162a30bc4f0c3dd20d1146e37b81a100f22c4c1ee92a880f34ab45c6401b819248fc00d842b00e219c438085b5033a4a0428d841f07fa0fac0cc81a101921bdc03c8a91238e4abc4f081d1021614e43f3883919ef0f745774a9187624acc2b68a8e93c30714771818902aa05a4953407987d603245ca83b11521006e1f685b50332068403880c90c12006c333824523f624fc2958cf71b8e38e491f847b07d60f8c0d0818b01921bdc4f080791cba46462b192aa9cbb471c9578e5d0a3a46441ee924c9c7333dc264841d010a3bf267bce390986122c06245b5833a06640d080710bc2177c6f58cf7127d006e1f583ed03320684038860904aa393400d80290b6a021406291e70ce2113490b52b387622a4a8f3c57d23ce130a958c6eb0bc249fa957c5a30b3a30aa951c3cf07a24a8c1bb8bd8a553307460a8c2516264aa4611523fa47e2d2c5b2856116b148fe95791ab247d4abe5a1856716a94ab62b68b74a5572e342b38b78a553166c83452a793de27342b089e2891b139c24684c2a54b0ff41e752a380e2005c4e852a1830e04ca94dd1f517b14a660238e1b252f21ec1e65289803608c417480c4a50315ec5848deb008e012405d86bf0c8949662cd8c1497b32f6449f525780e2008493f525181d638e28fdc0ab23f534769278d1d0995493e26484c30386145c0618e26a3f702f48fd851709852ba60218047059d032670c8f730192148c8c981a10b2e13b428f40c981923dcc2178ae92493378c921cfbf242315c48f2c56d132d448e2828507167d3efe4cf857316853ebe2ec86a90cf53886330865316d538661b58da7825a0e3a6c0c5050d993476245851699ef16f48914bfb890219fa5ecc0bb05dd2c361a5840095ef0cd406f836295d32db45ae8b51090247924e8c3cf07a201cc43d498980e201cc1e8493f90f600ac489c19d24fd21ee1bb8379005516d690884c88af30f3471086ee8193032429181a10b2e464c276853d0a3f10bc23ec40d0941032657480c908fa378c2bc8587032a16d443d901f0a3d21ee4ec856f179116d61de8cf70b69161e49f89f70ade2fba2bccde30af230ac4f2857317ad15e65868ae9019211f42bc457b86ee178437745798b0e347223ecdc71c3103262bd842f032a15ec2bc8913019211f428fcbdb0ade378c4f3447d885e1bdc23e83dd1f7d11f62d8859b105220cc4078d970fda2f62064c9130af610bc2bc8ae917f630c4217850f083e1bdc0d785b10a3e20cc6cb87ed1312141485185cd1b02019c03b80c903fe11f40e681d1031604a42c186d71d421c54199817310f639ba4c4c42f1819244e2bd842f131215e22dac9d10b6a0f742b68af68b6b169437b88331b2e345c2da85b30dee16944198d9710521cac3ec86fb0d5615b42828faf0da21c5c57b891306a23e5a67bcda707ba33da80fc481203d48f62ec86b32046414a49fc5710ada378c4e5457b8af624fc8e3c6932485415e82b86970d322c2a82bcb250d4a303249fc93f0af62bb66098b9a927f15ec2bc8ae915da0f7428f893f1f7f407c2408b0a95db16c42cd86f7105220cc4078d970fda24fc5768bd98d561c5438d86d517331b5c1f1867b1b322e1e169924895db166c37b85b1181a14142e681730a8a04a44fb493f899214f42a286e90dda07147088fd88af715e4574893f15da15ec0cac693032915ee26486930af52bb657692510992065434c8cf695db1a4c34f8aec927f15e449f8989970e2e641ee8de3076626225cccbd90d562e624e8c57113a12e6637b83b313a2169428288290e561c2436649d19bc627425c3cb9907ba2e1c67bd01f0ada12045794b87970e2e625e9c6fb0d5a194428c4b998b62) (ReplayFast.packedGroup 6 0x95a2c1cda7022915a637c8aed0b3615a42b88563130216c42c1898f1bc62c422c1c6fb0de61a8c11d83dd1d421c9c41c83e310021fcc1e7818b0b061b6c38485f693031be42b185710ad22bb42cd89ad1302378c6098ae69303304c4c04b258e02452a36fc6df0b0526b63798b24934b042c4d645698df215a42b88563185626946f18b5698572bb437c85690ae2158c615859b1b331aac8104c2b95b6378c4bf4b258e12491a576cc130df20c0c79f4849864a036472a46f98ad204544248c130a42166c82b86f30b622ccc37c818b15de08ec1ee872710721fcc5768d988df3415c37983cf07a630ac1f182d30df21c0438c8ea1108a0f744098b2516461acc67b4c318ade2d2a576c6db24f526b620f854490932bb4181d257060515a66d381150ac615a23f8c243005515a608a85711826403c4d64115803604542b486d986e22e9a2b4c01b022a308437a8c3d16421a6461a85a30db230b43f88b6907ba20cc3f689e1031615a23f8d00f0aca27ca36cc115003606842b4d233174d045608a85690cff0dc45d14569822a2c742b48b6507ba30e482b90230de619fc95787fb106621143fb923d17464a7461b467f834248cc5d14115a0ae408c08a867f06e22bba33fcb250b4619fc58a86d9031627843f887f3101e212491e8b23253a2bba36cd23315dd19fe464830383420f4c708927f1c3606841e9822f00520f3c1f78fcd0a5216e42cb92891c3e128208ad0230ad21b641b883650b46415c3798b3307ba08ec38888330f421fb41c4810b022a3f841818c3113ee27841078f2686071bcc2d183dd173638e433f867706053f8611d83dd0de61c443d08389021606840e5820f136d1b6681185a30ad2415c37986d91fc22db461883dd10661fb44f0818b24662eaa7f0d0570ba63f8480d82d31c3638e4919818b20360b4c2d18b5d13c21fc4407867b246248da7f0d0570b461bcc8d583dd10661fb471c82d317322e6a71cc6f30b460f7441987f70ba6297e355867a8db306849198bab03420f4c16983cf07c6168c82b86f321120f743fd8a5f1fc2211436c847b1c721c62844c1a124662cca83ec44d0c8938ee3828e3a8ad3408c83e836b201e15a44f7507d9826408c1b5900f0aca26da83cc52b0bca49ba832c52b2065415e35186951649408e6098b94a043195c17fc6a30de60bec3fd8833243e20743fb86cf05f233da17dc2fb103a1ffc409892d05fe33da80ed20919ed40062118b429f5b41e440d4913804a244a793c18b0395384e80e867a973316c42cd83cd07a60f8c0c58ea10daf1b5c6cc43038b621bd43fd8303108a40725c3c59b0de61fec41988450fda1fdc2d885d30d561c6c5cc8714860716c42cd87fb106621143f687f70e36278433d83e3170d0bee2e986cf05f60c0c8008cf6963f1a4c58f4a5f8476297a6cec5a324bd33de2e9867a9857419493f4c299bca42c2608c3dd047643e4184878d100d303e248887a97af168c2cd8c1096a7168c2cd8b5297970c0c3674b8b9052174c8444b8380923c9a25ac48109692ba63799246942f1bcc90f49498ab2156c27885bc927f140c25a40c9868a433200dc01b019206845c147d78ade2f5223fc52b1b61083627684a2819311fc10680c90a37285c5f08567183511fe10680c9184a2fbc2b08c38841b083423f80c90a362f5c2b38c0e8da30d3c367451b819215b42b18bca88ff08340648c1517b6158461543518a561bba106cb8b06d63914064820d06a211fc55b83b5201e276a23fc36b0ace2a841da900f13890d461b585b10ac6146c2b68af5153a1aac1a7866306a21b3a106cb8b06d6391492b820d08fe252449f8ae90ce21c046d986ee88ff471c5c5836b1c8a03242d8847f0ac22afc28386ab0cca0d44366447fa38e0dac580892515521aac574834f08fd08365c5836b01922fc482b8c29180a2c745f18c1d08421bd424085030d563eb410690b70da21f5c17d91ae98530324614901f17ed30a62b0901f17912ba61b58ae9033a495c49f86030c0a10ac6d84b8386d638446f648fb8fda160a23fd27d06a3207440d88131b2e1c5438d86d52045083640e881b1026365c4a290211851006e064923f003603245c581a1246608342d78b83174633dc37b8195077a2e542d191b910661fdc3fd8845103a2e2447d8aef11fe141435585cd0e361c5436881d90daa0d447cb847f0cf12fee3fd88450e292e0e0648b8b041a16bc00d8bfb17060f742b1856d15e92e0e0d09233032a03242b186f7170616946ce8b9297f72e2c0d0923317f62e2c0d080c90036065483e86f7041a16bc6ce8e12a0fb41f45c581a12466006c2d48b84a0fb2e2c0d0923301922e3281ec4ed094108360d0820d0b2938e62d7919c97f3365c8824bf58bb6181a5f8cbf917e12e2e5c580c9247d2e2e609801b01922e2c5fc8bf51c720f742b1924a9c73158c82b8e390ac22f6a80ac07703a138e637b88390fe62e242b08e3917dd3cfe2b68b7697eb03245fa8b8a97f70f745754bf5a3222e8a5c5cb8d17162c0c5fa83dd15cd2fd637b8b8317f62e4a581cb030d4a1a5c5884b0397ea1a645814e3989024752713c1cb039e03740474dc78d561b3268ec02908612fc668e85a50b362fc268ecbf30b3e303a574d2b11c2218124f0c51d20f924fe2f085df127d1f8695692a68b6b158c2b3856b1389)) (q (ReplayFast.packedGroup 6 0x1c403a8596a59b054488552cb82a24b262ad91990ab14b1e0a883a8a58b3f3482b52c3828a0ea2960c14d1f9e4afe3768fe8a57b1b943738108a5771b9c4a452b981b6023a95bc5df256b10b430152b38816180a958c60b0c0a177c21852ada55a15b42b88866a55b21d42b98918a5571bac37183a6a54f18d437752a38b22165c7c881f501894a86381864098d7052c0c34bd997b231aa94fc5230a4e390a94ec5e1049218128fad1f505e94a6e0f48e42a51307440e680f902654a161ba8e42a50341ec8b7802a833b00ac0ce89d0a4ff14ac20e43518e0a0d4293ec25524f7087c71d4fb785aa3eda92ac1d1039a048492a525f8ae22fca92ec2d5060d495e540856d150d2c962908b24a1b710b486d51658e02459292ac0710055493e038807307a530166028c1d0b4a2fda602c5a30b523012903d20705d92ebe03a8baea49707ec1e752479f9a42ca806c5af201948de2ef842b0c052e4e0cf8b92a4630cd417850b38a5242ca914c33506761a2a066c33505d900de01b80cca43f088c12a5211875e2cca904c1f101fe05525d9c1f31c852ebe206802a975b2eb45d7856717652eb62b18baca3f70ec454e4f4d87ae3d328f3c33f05e9477e33b82daa3ab106424f447fa326415c23f4c2d985a1c628e1c6a70d1546e637b91c2a35f053471d8fe923570d0c140519989e2113a8cac4910985464e1b490b2a2df14c40cf916f232340f42cb516f8b22164c250819f1bd5452e06291498b76066c2c9512196ea2de42b18b80a1df2aa455f8561159542de3818fcd0ddd42b680786eea11f102c86c50898816403a5d6c56d175941e61d481030ddd41a659e82d516d9415e3829164a047423c3025021824200aa57acaf90ac62bd280ac5dd0d1e39c4302500f86da0dbc0154fcd86e63f327f0cb01163a15845894fd18e0a05344a4855b0182113a7e6c37500553efe27385109ed70d141404f639ec627042b88bcc9ec715ac2b189c49e4f00fc89047e182aa15723ebc7e1254e1f5c60e4e398e0a14b41ba86ee9c33364c01581230a7d1c6e38d9053185e16c461b4e138112131a6d7c1270725369e8508d9d8e0a1bb41d24c7b8dee3eda635d069172930b637f8ba88e8301043a04c2b8336165a60fcc7b05620ab414d8c6a81f703ec07e86ee981f0dd41d24b878a062e1a5ccc08303992e4e2988592970f1a747fe401d8bba0b9c345868f09de01d45b38b870dce2e4c00e82e70bba1a3c34584ef16ce2e1c373807501124274249831b10f6372c87786010a2e132a00ec2e70bba1a3c34584ef16ce01d424f801d07da0f440cc80c506ae0c640e1840087db0fb47b14b9396ce06848cc83d118ba37725c7c19907a12e1e03a83d3079a06640d083ed018a007424f83fb21392d9e041835f06312cc61ee929e95db266c2b98b4093e33ec47da49dd8ab63dac2aa49138342244a4d9c5d3215926b6591823b16d5244e376886b181e165a47dc23b047229ea33cc5d30cf1237e02f82ce918f1c0c31e46d98fe20e3217dc42705f519fe08590148b0f08dc6f343038ffe477a17fc8fb10650bee2128bc8822b192435482fe8037045417d801b18262e7217dc01b022a0bec2c38b67060630f46f189f08b0f38641814583834248ca181c01b022a0bec61e8563183d0bee1818de30036161c1b8836b05f604542c145879826161c00d830305f604546f185828b0f369c181cc130605160e4d98b3086070bec08a801b060515a62b189dc8a671c1483343038ac62e3a17dc01b022a1b6408a801b16420bec5b483dd0dee1a641818c2d250a16c43fd88291066211440787ed17320b4c3558e1285f70dac2c141158ad20dc417d8ba105f615a41b286ed022a14cc29f853d021604a420f858711be262c2b98af88b0f04542b486ed0a7e04a429982fb06d63efa299c2fb0cfe15a208ac587022a0bec2b4837106ca231c4d68b8d0a6614d446f48c78ad20bec1b88aea8b0f0bec2b4836b06e22cba17dc5690dda0bec463853f0252161a463c2fb0ad20dc408a88718ac62e4a17dc56906ca1bb417d8871118e378c2b685710a7e14f4085841f130a237e11d83dd2452410a463c8c705f615a41b8856315ce36746cc487185f615a41b58871118e0bec2b4836b16a6158c6cc8ada918f06842b486ed0b2e11ec7e685af05f6174c34a86ab24b921c66f1921085f70bec43881150ad20dc41b286ed15de174c34a86f312250bee2b4836b10e22d7456f869516962e1c355865905f521c608a856906d60ddc1b286ed232606842cb85b910e2042c46f8aed118e484a576c23b07ba0e243cf88031fa2410a46fc8df2425244e11d83dd0bf21c9c2cd8b9a90e3150c0e784bf234915a660989131bc62bb42b4919b10e12bb62b48c13174524ce38086ef125b17948a4491390e215a408a8daf060604544388569232a24b42ce89ad122524b66098b969227304c575487190e22bb42b489131bc63efa489cda710e315a44388c13174121c6576856910e22d5456e830316b63662438c69515da15a448992571826403c1818e39071a08cc7938c2b10e224b43fe8d970fee48f4499856b13ca16746cc4f27876a26c271ccb0f0ad6262a438c64b126615ac4388e3913d524ce4998c191c7341e43f84c2b956e15ac4ba4b57883e4952588c4290a852bb62b4858316c9260621986f98052) (q (ReplayFast.packedGroup 6 0x1ab437f8518a6c701cc1a092daa33f0cbc1344e938c260cbc7494d4589be467a694c34105e90ab66a282ad054e0a6c6944d45a6c60a3414f8d44a6c734d41498d2aa6c309dc16546d78b62365c3f686d70e294d6e2119130959b2b349ad535f959e2a3411d8a7aa6bb08d411b8b68959b198c32b865115994d6e9ad8aa90cb22b3a9adc6650ca94d664a888c9047623829abc67712454d060189340a6ab0abc02c5353868e1afa3cac76b0f294d4614a90e88877010421d87cea69f008c219534d81f604ba9a5d06705d93c5e0f983c91e2d4d2627690cea68f189414053458f2e0d4a9a1d0671c393b2e7658352a6830a84028533f87c646ca57dc69f0d362bea23ec4e308f94cf60fa81a6a6770e6c20053399942326c76b8c9ea66f009c2194f319946325c64e8f31193d4cd6014802706f61042778c1d71de14cce0eb815d1de33bc409d53318c060962997c227067a09fa996c0ed26570aec03053299f5610fc98fc00d0026381233cc5db263d120e36684830cf11abe78c82c88b671abc2d98714a64f0d1414253238b26165c276840d07da274293dc14d030d295e52b8b0a9ad70ecc56c4cf9949e33e2533c27501892996807802b023a0e3a52bc66115e5293e2f2844b0c8128ee1b4927b235d106e37485930b2e106c81e49658dda1b9c2ac48938d560c0c88747898a06108c366909922610c1e1838789144922463569047213247a2413c27707451e265228a690ae6159c4b28a570a6b04ac7ef4307860e1e2429a48099ad635946688e1d05fa356229aca3b06ce46fc1198893140a23c453483b3146a259440488271122298c1278a150d3e14d41f18a6704e60ad413b9321080229941098651018a1c147eb814d0dda1bac7e68603088e10ac522855f0a1e293c27a85031b15299e53483b312ca357451a45358df61bdc38b88450f361fec1c4853502163f7c52b48919012209c37d82330cae299c1f1871711222912533c2331aba097c13b901114c9209e35386ad0d56299453382770e06178c31e48098466224c47886470572209c53286670e06298c52288090d4e1aac53385e31f3219142098cf99f9a38ea404c6fb1122202438b48918d36211442387ff0e5617ec23286cc904f0b1451d8367237e08cc41388450f360e24085888f829a0612413c2b9238220261f18d5c8f1329a41d98a3512ca12ce1f583711fad0c1e5028a690de233e453193230d36195c404834b06b60d841ac8a15146a3dbc51283b30476259425983dd20360b4c18387890f1a200441390f90da6119452244b3942a1a6c51d84b3103a1b3c35386ad0d56299453382770d160bb41168e3a89670f6411d869b0ffe1e1c3fd90f9221e0c2c20f8a6700ee12cc52784cb0a2e123c264480999f2298c5028809146a0b241659329264e0fcc9958a69112623c41d9896500b6291433480c50e06159c52b8521029a11342ad480994d2195c34d86fb11222814447825f146a09dc53285d10d5a404430c8809101a211c40f91db2382478436781e7064a4c5411d932b9ede2892994d32904e628d2994c2c9146a0fc4993c3a31bae1002991ca690dd60e3451283b3146a259499186eb1c754c8e5028cf914d21bac1c68a25146a173c53186fb1122223c12f827714ca192c34d90110d5a08ec30c8809101a211c40f91db23824784367884989a6079c42453218416414e1f984009fa30f8c12f83a499f3281453486fb112623c499093231fa249cc30285cf0dd6176c2ee85df1c8a299435c8a250ca234fc1c28a3519f200ac07b83a9074e097c1f1861920a64c9640488469fa34c8c5028a690cce4c9437486eb0bbe17f47228a25076628d44b28a450ace295c8038fd0a64b2914304889311e2159c52b8521085a1bbc7e68a34a6471c1451a53218d561ab45338a650bba4c7e3338604a63b09447b7531ba3823a7c8235319841e100298bc3db0ff54c5606c84d31ca94bce2e98803101e4bcc2fb4b8b8de62e2a8c0c04513a203fc01547e3864646021c3c7ff0fc61fec2fd83870a714c4e7cf84e50aa93a2e0f4807101d63a2a76ec03b1db94c463158dbea61f09547178e1ca61b0adc10f827e9df3039c02181fb1df14c2e039833d01894c2626b8409087908be17882ed045e1a22896c0ff22593efe0738fbe96771a1459d53078bba1a2a982c0d100a94c0e2f18fba9d931a747645301865e0fa282ec4cf20b94bfe23d8688a5fb115c6ba52fb8e0a23f438288f10ada239297cc0450086006409a8133041e061a478d2f90e0a23c297cd2f90dda011c02283a911e14be602480450ab54bde023804525eb1bac37183a8a5e733dc11982d3062d4bc68928608a5df3eec173926aa5db0d0483390e0a5d718dc7b552539c5a0962808c6ff2021440604484c88cf31a5433c4cf78d2a33da52ad25314a942c634a90b09f2f00fc8804dff83b23e5a16bc2d71bfd444e01e91129d2f185482f8e9704d14ba6234803300a543a63bc873300a200141324f9382b643a422e8def105a00440018f92a5cf01a487d525b8de6496a972c6f30ff54b8e1af835701894b8670a8130a5bf093c88652dd849a0e3296dc0eb1d654b661268deca5af0cec82752d58d261a746064a85863a0c6c1ab82f492e725cc1d983b5150925ce4cd83b112e5472e04191caa5a71a2c6d48644a5a301bc03a84c8a59f) (ReplayFast.packedGroup 6 0x198c32881c91136236c44385db03624ddc16a88b2836b005c3c081b3036a14540dbc661122906d6454909302264efc3fc87810366191c3318651037206d2089c0170f02044c7fa89050a2a229a089c01711524efc3fc8781016e02d4037807111aa233c46e886b0a2a43c4089888710c606c433b86bf19c5005e0db801703663fd43308902802f005c0dbc7f910d9005e3c08017115217bc0d990930cc63f9403780710392220c44c81b710e906e62ed909300de01c40e485ef221a253c1288883036e22620dac06f00e2072444a8953036e230200bc1b90ff21e040d9801700de008c00f80210cc206d4468812d111506e608588a9277e06cc378801f035e16841ed8191025e04c484990850f3a198c41c8763037206f4101886900f6215a101c79d040622f403d88e9263a229245ed093117922a60d986570366198448d48a79c5a23a2442c2d500ea01bc039807100f6332465d84810322241a43ac8a9277e229a431c07500de01c465f8ce090c30f7444247f98c8e1e040d986610ca21fe4331806f00e207341be801f025e222c9df837d00e206c443083b3246621f442a887910c6176c16a937710ad219e84d90828f3b10bc96847818f021e7443681b30c8e195c330865110ce21dc1d981b290cf219c49085db0c0610bc2b5891090db06cc33088d08ff306cc32b88be8f3b06cc3ce865710ee15c44a1479d8f021fe4436806f23ba06cc331879c90db06cc03786570cc623648ee889a8ff306cc3c08071119a1e6483d892903661e040ff88d711721fe41d988748ff31bc43fd87f9076621b443485051bb1235e46b857110b524a649e892b0b3624a249ec59f0b4a24f245cc3d707ba22e2466d23310c122fe1d988768f3b0ecc42a4799919a22fc52b478191d238b405980a9042a04b43c081b30cae21dc4a1856512691e06474931d03661e0433088a28f03198c0d9c1b320f6250228ac86b002e01bc011801f004206d60989255026506ce0d9878111c231649eb41b380e206cc9198900836723244a681b3110206d444b85150f3a23841ee907700ea01cc484836720e6042c4ab83890f321eb49c7895b1e7a0ffc65c4957921225340d98881036a225c28a879d11c21bdc464859b26b24efc4ad86991f6d14560da8897036622044a685150f3b23a4716812d0aca24ea3c0d09321024f3228ac1b5112e41dc4ab890911c2253405b80a900ea01cc3c0879d18b2232416a8d011262145424085051ab531660d9888106b60ebc458479d8f0219d40da889712ae242447083d706ce1bdc4a6859b00de01cc62c909d062a4b54839823302161e7262cc781016607fc4708577016e16f44ab890911920b5434c83d70dee25342cd80730b6217343658d508f0306d405989570aee253405b806f0042256c9df9115116216f42d88c5927ae1e049ac825b19893166484807300420fe41ad935904b634bc1df8d388f03256c9df807300424f5c9ac825b1a5e1e046994957a7a224020dac577036622044a680b7016602a4037801f00e206bc10182150b7a16c46608d0f036a064467489091fea04ba0d9cd01126231644358941129a255c03a806f004601c46b889270a0214846f18fdf0a7a225c21993bf12b6120468a8cd308ee06cc645817d1a4935c60548f4898b324ec4a68561124d21360378071039201cc4268c5899b71b9c375863a92af425c05b80b50c8e24044ab870304ee336a672c277059d337632384631ae1213603981b119ca33740ad884ca22b4efc9e5895092af255c3298926a12f425c47493d50c8e44549df80b7016a1afa9ebc06f00e60c629eac9510cb2249a8c1c6e7230517ce64d85f319494f4e0548060a7a30dc49274c6998d219dc63a53cf816601d40388f0ca79b254445893cb8cbe249a7fac07300e23fd29e4c5db0c761914333932ea78f09346d753c5823e051c0c25125885e44947ec53c3804e14bc99ec597267a164252cca5b0b4629a22e3c5a70b4629622dfc70b0b7e171c28c53c1841e04a480c52a5a54a0b8c94b52a5805606944e84fbb8852124426449138342244c95281cc86f3177401382e706f23eec78a83d309de069424f53bf80e601d478a513985ce44e49dec31b01bf037c04653bb849a0c5a3c4c6590f114ee61f085a70ff547a634d91e8a76f17140ed8206a76b123c34453b384ee19a29d8c6450cd14ebe1d88b2e81e703cc09f53ad84320a3c1334b17950e2d7c11b8adc94ef29dc58b8235158d4eae7718dd106314ea61d88974a74f0ec44bb53a58ace15ac4cb524587060e149228726a7470b9c80d53a18ba2337a9cfc0d325d14e7695c818898531a5461451bb984246ec61a53998ace4e629cdcbdd23762f3a9ccc56d182d277e60c857113bd4e5e2b1856b13d54e561078188a7273b8c0c45391889a15721d6c70307594e3e1b382d5078940268048e9f221d4e362f1868aa7170d7418e52f386964bca9c4c645270a0e5437753878686393413f822907194e161a190cca70703ec01553818a4614fc9bfc597229a164292ec3d924b94df617183d2a6f7108c4e25379a336267a9bbc24f0c094dd60718214a58b4b1401552d789ea4b5a8cec49523394dce27a84ed1f31492e0fa924aa6e34d041508ecaa6df14849b6c705029a156a9b5c5b122094da62908fcea6cf13d49a9459381f203f42c953658c92))))) (q (q (q (ReplayFast.packedGroup 6 0x32ac018860d27c23e8465353e181da32ac018862b195e11d43f4860d0e5a39d49ea8c9d0c6e18ac65893df8d8a32ba9eac21b06520a3c1324e639cc601529e5c0e5189600c40748c9901da32ac06380af03ae056c9e58c9d27aa4f34140828927bb01449ecce6510c14f5606380e5189603a464c93cb193a056c0eb8031015e4f6465393d505020a2402893db8e5a1d240a053d981d232640728c4b01da32ac0638f92a7ab00a4058844ea79b13442698ca7112a32b29e5c1d706523b429c7c15702b6055464a534786420be49b84ce783ca07840ed8c95192e32646738d391895473e1a18025020a473c37790570e020a1a8e7c027004a0d0c31782871ee23d4c8e752df8f821d248f9839b24ab058c64a51f39b363644653860d0c4a110c896c463195d446e8648c94a22f05d4384897c9c53153c656415f8092057a2a6ced11939057e1e4858b09e207ec81b815f195216348f9854d1c861a1c714415f89e207ec0af9036a22b19d417a415f818e00f4267806d014e1dac0af85cb040d43c6198915921e218446578f1b1efa326a878c33104d1425e008801302761d3c132508d8f8e1f246f78e61027642160078264a1070a246dd50818c5640a42275077808603940624cc18736330464a5073877a06bc0d34ef383b20c943e74e6f88c60ac421f8ef300b11ee60ec806b0656029c73787b9035e3c7c1f48c97077a069a7dbc06b06563a6a776c323065232847768c9e9ec718343604f3d882200aa77cc0472682014464d821f006600ac2088ca49d9b116406b81ff08120104267806d00863ce46508d5b1c0a1f4c74d81d903b6075c0ea8ca3195a325464b8071099e1b246588ddd206219d4244857703a247b275cc39b19393a9e27a86be9c0b3a649844dd99ea632c26adc31f06420c8c1938c9f193a32c411382bf268d0a2e1458219064613bc6ad8ca89ae3055c1034d5b88b24c243e48e6104c5354621f8613195d34e622c8ca101b20a8401880550e5a1f043c78cb11a6713bc9848ca89a5f0be464f4d2b80623e92692c21f056e0a024abc4dd12ae32b268accf31962038c0218439068a189415f8281050a00841b9805d1d6a15746ee8fd699e7233c64a8f39194233cc0ab8d15193a0afc68cc0e300c1345619384df18b2185413487790efa37bc3e59117027d33ce6db87ea99c71b2465847eb8d9232aa3f4c0d300a915d600b80e308b2010c67984091952343c3f484ef1a2a184c64e83451e0a031464a81ef195a17043658ca119c61d4c38481650fd615d268ac45909a2110a679ccf31a1f1b146584cf388b2134421e87e9802e1f1c6f787e919c633a63658ca099c7038c021833b25ae03147828cad03d2325481a8f4a8fd31f2473087c70fd2038c22c84f5195a17043658ca10e1215d40ab8e0d00ba326c14482bb193a4554670c3f9194533261588056998b183c33b90609983057473b4cbf807e1d1c70287d50026122265dc06b223532e6035806d193e32a4271903699173c6c631c6c7195d316614b828b052a32bc64d8c4b0d923c6c6554c578c2a137c74c8eab087e004c86e4a5781b20cc414a89d588ba351223ec4bd08f9263614582f91031255e26b84d1195232ac03a8ef892a71634704494f83ce077c656858d192d24f67668c9492533254490d03f0ef5241e0ff81d703aa325464b81d1225924167a98ca303be44fc64b48dd8542326a3c7c6c9194110ee21d845908c232ac6db8c4a887701a40fb804508c2312c0bd8c9908b2117c0ea8cab195e039c78d8dbb09ce3ce481b8c9b05120afc6508c9f05f2327419180d51e2239f421d878e91b737441468c9a91af1c4c65148d5802e1b143638cab19420ce441748cf81c623360bd805e9183185420284df088922fe2a786218e2632b230dc6210c3522f604181d0917304a480547d78fae22ce7b185b50ae615b44ed471b826238b238bc7170df61c6a454c98d114f1a944ea48a58d42261a44cc56b0ae2305a44ac5470a9a38fa43ac8750509221e0ba8c569107033c75348758d760b42436c5530ddd21a67e68fe890c71c142ac44af90c633cc2578caa90c712c42558ca890c3056c0a0485783ae05023fcc29900b11e66838906d06351e062068434854f0a9c69582b118c50a9e15282a718e519ee1e981f30799198e5978aeb04762e7228ec291053a319a28ac5a30b4e280a1e2c5bd20f603121e0c105034d080e37b90a4839311742288c84837334646858d271d7233520d9c52124dd005e00b88a8836322e446783d91165005e9df81b3002e198449141138d7e26ba00bd3bf039242140d88113002e06cc37886470cc2194410185150782240c7fa886d11a60f7441c87e7037224821e0c64703661984328851d0466044c00b86f107b20b5441988290f5a1fdc3c5925d06961b1c33d86dd07820f141f181912632222a28ed10d124114562ce8910840706cc33088ba8373176c44586031222107c28e81b7823214e20d8c1c9037206dc00b88d3277e248c089879d121a120445d81b30f3215dc37881b1040620a43ec888b096e2462101d08d111507260d986470372198c32888a325be24820dcc661036506de00b812b114d06d61288678822741ec08941b183620f7c43041b1910e0f844594113836e06ca00bc1b300de01c432387810ff222a49df8017022606d446a88dd0a2a) (ReplayFast.packedGroup 6 0x42ac0fb81f31932325464b815b07ea456e64d803105523b4a1facdfd07ea412a73fc0691cfd455e0308c4aa2230cb465883211942086c9e55081802e420465190c9193e029404b831f01da3b9441784e909c6329c6588ca90c1e10249968c4b220a4cbc6fe82891a56326a882c39b192a05847375081864a0ccc84050c986420cb4840cca1196203b42748ee49ed7118c14e861323093d8e8368f31854a326a699c0e91e09343e687803108ea1fa439687c11a6534e60698f3099d30a2415f82bd057218946258ca1193633a46538d391e413cc60b793b69e430d143604ce98062189427c84f31b7e33a4652867508d21fa43968eaf0f7e40b464f9175195212bc267840709093a4e36286c919e732bc15e8ca099d30d1427986bc919f0afc840485785761e3a3b0c6cb195d17261348c9902ba010c3b0860d0c2a184c6588caf1d9a32a442b80e519420c8c2e48f7c90af13bc03a8347018a07cc64b8f210f5b45d464f47618432099c2e4c8cf0ef10ede1db8269193205740eb85c9193a456410c90dd1efa099c658831f09d23d8a2e4c269193205740eb8dbb057e32bc0a087510ea61eac3e583bb0ca21984221455781ca4caa0dec557195606f41dbc289053e3284102c0e500c106f602082691932075c0ae84d101ae254c64e83e30872233c3e388570ea23a143dd87ab0ed23edc1dd83b7040e081464f83810b8a1724113833d037a062c03480a7064a0ccc6508cb10576392c7b5863521c2183431290e7195e32a422d8409087d06f60de87611b2e1eb47d983e90666441242bc26910ae3262467c269193205740eb88ce92a70864146832f04c61de475591108aaf09a464c815d03ae155c64e8219051a0cbc8ad48cf9bde05022abc0e707c6155a466c2bb0801155e134932b080109a613482891a3109a64678557195e325413480bb27d2328c3d1874919e515d63898cb084d3059474040bba2ae254c1448c9d0aae32bc00b80e3008602ec652846b04d232ac27488cd194e10142ba8c9f21560d046518f9f195a13747494575993a155c65788cd194e184c05d8ca508d6254c1448eef0efa1f2c8bc4269a2ae254c1448c9d0aae32bc00b80e3008615d465384f304d2327c194821d19d2031478281ed03d2325464b8f31219219d49f7c60d0d8533a68ab8557195e0cec67448cd81c62334071805f193a455c1348c9f09e6254c1448557195e005c0ab93ef19423c8419d8c9703d241da05dd157193a155c6578f010e1202ec655857508e2329c1348c9f27de32845c083f91ab902ee2ab8caf1e021c2464e80bb194e184c22f8bed1702460c71d40bba2ae3c040bd8c9512a6055c1448c9d0aae32bc00b82691b82327c30693ef1cfa456465081d3017620ba8abc557195e3c0464e817b192a254c0ab8cb105124fcc64d821922ae329c3628f1d19554fce2ab8caf1962254c16093f18d8e32824a9c9531962155c6578dbb1a2b1b146554953993a038c4a98ca11a2a329c1348c9f00ba4fbe10e83230aae32bc14b815704c61de475ac7a91d0134562ab8caf0aea36ec6554953993a254c1fc8eb492a7155c657829b0e122a5a2abcd15194e155c4a98ca2a7db3ce46504eb59d6a0e8a68ac0e31a2a32749b1c2bf00c134560718dcf19364d8c6518d19051245543bc8def00be05ec64a8ca319e705940f1814092a7345464e89531a31155e6798cb127d2327468c82c5058e326c650855709d20a2c65553e981c601841a181ed01c6010c15d82bf194232bc00b93e9018a329c9f584e90aea32aa9f5c6c719614fa602180e303da005c1a180c509ca32ac2798d0e9e9f3d3c0a05363a7d6155a88dc46f1c1b113c2058ca49c1318dc360426989e6038c021807321560d0465180c51e0a0cbc0f781e9192a32b481a8f4b0ea239847be8c9b1c1232841498f6304d138261058e0c92a7038c6e78c9b0512455475587930ef237bc1638ca1065e33cc6588953193e38240f481eb2236325a704c34100e6038c021936319560a2c062495399e632c40718dcf19360be41a980d90afa32aa2abc0e31b9e326c10c804303da42ac64f83291a320a2413187791bde155c6538cf319620d1c062807111d2325c02f814d2235155e02180e32156327c6e78c9b1a320b1c650832904320a240f682630eea3a74816867527d232c433b8ca91c1214a4802860d0826233c64a90c9192e254c2ab53eb89ca010c07181ed27d232c43f5883119414fa61a3914509e6008c0624f29802e184c3088ca71e5232c2466c8cd19294f9e0f1803d21e63a6c7528eab001e09aa879c009001643ca9f2c31f066e327410e90c984d61d3c86453e3996202bc26a84e1195626366e98cac8177183464e821d192a4f9465183470e02079465680bb0dd2151c32240bb992a079465681dd192e183410e93e519460ce4650834719621c0406180bb016a156c22593e312a632a433b898d1936378401581050c4e318a9f2c31f015e078c13587791bde05040b1815700be312a9f1c2d30d6e4e329f0c31505f20a845394fa18a2e32aa3b7c1d703b21cbe64a839b1945086e3128caf016202b405780a90436312c07390770be733a4655421b843608cc31b8ca70c4a32bc30680c7016200c423182a900aa3e94396872f19523abc7d0876f19420be4816823f0cea17cc365840d195612f42504fa181da)) (q (ReplayFast.packedGroup 6 0xa7439e832f03f9035e05d8c991daa32ac06981bd194e004464e80c101ae32c43118dbf194a058c19783291946327c0fd80f522ea32b497484af0b8a3b620b1ced51956034c1308011193a074c3e240d79daa32ac0698261037a329c0088c9d007e074c73f83311d361cf4398828f25d2326c65286011fbe3b8205dced51956034c0088c9d03a602ec0f581ed189632548eb8ca281a7034c06b816284c318341308c4b04d232640de8ca71daa32ac0088c9d018202b422790050816105465484c500be01b48208157029632547cb8ca303e607ec64b8599195a15fc5df42618c1a06f46538011193a074c0608261089e40142058ca9194a01b401982991db909860088c9d065e09840fecca301ea07f416c4f6d8532438a2e4c4511eb506f676a8cab037a32540f58c9903f232b42e285c908b2052c4e245c9837a4edc64a41bd9daa32ac7b68c9901ae13440de8ca303e6325c2e4815d25cd17260088c9d064632840de8ca31daa32ac7b68c9909a2035c7c98c4b002232746e88c9b051a17220deced519563db464c84d101ae3e4c6258011193a02b419793e70c2632bc6e781bd19353db676a8cab09a2004464e80bb03d207b46258c971946034c41e4ef3996232a4209914488df0c347b641fd9cca016207ac1ed03ee32640ad8c948173419c17a4011802202e464c826903d640fc62540b9802202e40ff80f518960aec0ae8c9503ee100207ac16f002302e423787490022328415e82bb195e312c07a81fd195a1ccc3b59177193234e46558ed5818202b428b401180221aee06a80d102c732641348c4a802311bc3a480110f261cc40fe8c4b04d20d2c8bc840080230d2c0b180b900223bcc35d8ca727f2326c168862b1b22327c1908ed4a7f3087c15c93f7a0724cb69f58cae8d773bcc62581fd0e6200ec237874902c602e40e980bf22f2328c192932d05721aec657860d01ea32b426e8e9b001a39ba996cc4b08de1ed40e9814f19353bce237874902c602e400880bf04d20afc15b8c99195e326c3638cb12282327c1138d9b194e01048bc8ca31e260bdc1778685195201b426b8ef2a2f3074c0fb81f3192a40d409d446f8e5a07f42378c4aa2830c8417c8f1088df02e415f8caf0576328406080ad0d963e820fec0b903fa32bc15e82b91942326c068934083fb02e4008917919420ad464d803108de450402b8c9908c607ac6538c950c6e07f4658517981a23d9623b935482c702e413b816318963d9415a82b9194232bc06891790e5a3e6c9aa8ca508ea118c9968caaa2f302e47b282b50e9245dc8294f6582c6312c05c82770022326c0188f6519420af4657846f22f21cb2237c05100ae034c237846319564fd6652932d9b82329a8bcc1630172326c7b28ca1057a32bc625803100221d248bb8c9922823ad675a8732a2ef07ac0f48c951cee325a7b2c163189600c400881d301a2014439687b50e920b640a78ca285b307b40fb81f319324cb464a414f81a20c949b883e905ee0be40a74163817209a415d9052829f327c1de8da8817302e48bc8c4a8173058c0f58c9902de02e40b181eb1932033c0f88c9703ee328c00880ad017e014439687351d5e1e5c0a7827f265e085c10f8c9f193645dc16c8f651941053e0a981628173058c05f80b9016600c40198c9b194a087c140827f0e060e640a78f3c82c745e40b143d58c560a020b1cc950022074c05f8c4b1cfe0f5406781631bde1ccc02c805108ee11840188caf194e435464d53f382c2312a9eec26912df057464c43d5993207b465181ef195a00441ea93dd0ae90f5664c81ed194607a464b80110452089c64f83d5077e082c4b753f18062326a008c289015a00440ab805d1cfe312a008c289015a018400853e9851245e60568060809b137c6584011817e312c9f48caf0022418c7984011a7d232bc3128cb1002232540fb81f922f100469f48caf0c4a32c43158ca709be312c0088c4b017e09fc10f8f308023329c658860d03a605043a987cb08861114026800d00223a1c19983f319454fa61588c4aa7bb02fc1408625195e4bac65380ad27ba0174625846312e103d60fc81fb03de325407a8c98a7bb02fc13f8149192a32bc140860d03a605043a98def0f961ccc9ee8c4b08c6015c0038440a7bb02fc13f855726414ede0f58173193139fe0b78c9903d640fa679c16f193107f673f81ed193207f40ad8cf3189539fe6798e7ea2b71cb43a48f869cff312c0b08ca31cfe32640f786209cff07fc07a8caf057a10020fec1fd19e70afc15d83f5a7e232ba0fec1fb195a13840f98c97206a074c62580cf1cfe0c9c1fa8cf281eb312c1588c4b019e074c07a8c9b00624f7207ac0f51962312c0678ca322b6329c23181fd00b232b439681f50e924cb674a8c96a657312c1578ca3064a033c8c28c9b00624dc417b82f9193e089c6cd8d9105de329c30686851f4a32a207acc4b019e03d464b81f522f31884651515b83fe18dc733d06d080107f606781d3015a02fc23184dd0e820c941958ca1193e0ad409cc30d06c503d61fa80f5194e137c8bc40f583fe04e40c581fd112a03d41fa8c4b22f2135426d8cab1952456c20981d30172005c62591851cce32946e08baf1f9a18c482b518583fe37f4200517981ea01a4855c1d31d0d0fd606080ad0172312c04b832d06660c9c64f8ca31942) (q (ReplayFast.packedGroup 6 0x1c8610d860d09de32a427a8cad09e6329c04f831f01e2009417a8c9f0656328c77386c3906e325210dc09f014a025c18f80270032007c0128011018a1b0c17a8c9f06420cac6508ca320ee03a46258c990d7a1834312862f0c6e086c6578ca7193637f485b839b220a05bc1588107192a001c7698c968d87007c18f8019013e009c43d852d0d8616de31792a6813f0c7c64e83311962027c35f8c9d0652327c1978ca30e420f24013801f003221ec1988cb1004a1a0c2db8cad0a5a474c2a881088b6f32741948c9f066232c43428ca9065e328c39083c9192e0ef41918ca1003e027c00c9051193239b465580a5014203c42e2857f21961d7c3de85b68e4332741918ca10022007c18f809f065e328c00c80c50652327c012835f1c39027e00c8c9d1cda32ac1948c9f064632841978ca3066232c404b831f01e2009400884f5195a027c1fb83f905ea0dd464c86830b8a41e41cf93331929027e1988cb109de32a42798ca7081213d465680191cda32ac1948c9f064632841978ca3014a027c04e80f1004e007c1de887b0792325c2bf90cb0eb21d7c74c87d5091219d48b38c9b04321c840188c4b1e7211646a84e6d866232c400884e91dd92f86864832919392256277868120b508ae44a8cad0456089c014844f1962327c05884eb19521a4433b8be126c6312a5f0c5c108e62f825dfc37324ee4a1a533c03d007e3ae464a490b89aa137c26d8cab194e32a403a882e90470a2400882bd195e005c41183611dc920c61958c9e904713cc6878ca68f8b078c0ad87c527b21f76069847300a51f160f1803d01a600040038003006204ec64d87531d0a41b43e5860d1046329c31b8cb109aa0ccc74d478581a60a6439fc1751e7511be19a846e8d8b0a54982462989e6004419d9077002e20c4657461d802e32ba22fcc9d0432329c86e877d1d561f2c22f44fb99561b243628ca11e7232ba22fc4df0662185401f84450886003422f8cad02c61164655445f84d232640ed8e9b018e03540308ca1058e117c657441586763aca16ec0cf02e2014a16dc2c7057618fa148c4df00820cb4035829103ce07f465142d9995e343c64d429188ba034c26f8041065a01ac3e7872d05220b6430a8c9d20da326c0188f6300a90b66035832d09be0a4402080d30e8a398422e87231ec620ec64e42918082034c3a387cb08ba0986306844283fb034c1fc8c9903b639b469c41f9866e0af41b182f70d4e44dc21c84ed03a632a476f87c31d3a1f440fe862903f2327c1968677107e1c9416e83bd07ce064c6518c970b164e220fcc4ed19523b7c3e5873708ba034c1868c9b006207e20fed071050207be64f8217065a477a0e9c0d3002218340e98c4b08ba07bc64e8337057a41b483890b905020d8c64d8c9f09ea13b410b82f7006232c4654832d0cee0b6c3c2873103f30a9402a41ef83a6312c30684d101a601040088615196213d419d86bd1ea619d465181ef1dd2031464f8071043a1cfc64b41ef865e011464a81e31da1074e0088269058e32649e98ecd195213b47729077193a0cec30a8cb082c7039c6e940bb8176102c20981d3195e058c0f6c8311942356c1348c9901aa104c654806d0816329465584c5095e133c2e584650a1a242c3ee87cf03ae153c64a41d38176104c2058ca503a613142578cab08ce09a464c85cb1781074e05d840b0826058e2648fbe817713c40218011233202ec64e86370c5632c465780170d8a32ac0738a671b75057e008831f064e07b205dc4f10a9e32542a391990c1a09a464c8043002202ec65581d301a6058c657861d0c46189c658833125ce4f9c0af8c9719460a2403883c700c242dc727416383a602ec65584f104d23264008801702c6057c18f832303db41dc650415fa33218342a78c9503ae06f465180d319764b9c64f815f192d074e05d8cab04d232642a78c9503ae466430680a509aa32c48a28caf02c63d3a0ded159233d058e14882971936374465040bb84d23264278854f192a075c8cc860d0086004407380bb196245146578017018a05041a08751193e03d673090c2817709a464c8c9503ae420c878401183a6004464e8ed51956034c05d8163189609a464c80f5195a07e40fd81f5192a328c64b9035065e01a40de8e8709f63bc20dec0f5195a07e464a816327ba312a07ac163189602b407a815700bd03d676a8cab02c6312c1348c990b8a134c0698011193a00fc0e980f5192a07dc0f88ca3192e0cbc0348e6a81eb3b5465584d302c6312c1348c9901a606f46538011193a07b40f98ca3065e03d43069005195201b474441ed802232740b18c4b03da0c8c6508dd11936086464b8ed5195609a464c85c509a606f465381d31cee0a343a887531cc21ef4133860d200a32a42bf85b683db325c03490351daa32ac26980d32155058e05d8ed508e632aa06bd145195d02ee76a8cab0176134c65681f9192a07bc64c81f5206a034c2e5933281773b5465580d30176326406b8ca303ee32540ae81fb195a17140f990351de1035e76a8cab01a6098406b8c4b01eb004464e8ed51956034c07a81d3065e4fa46fb40f59daa32ac0698011193a01a404e8c9703e207cc64a93e71945035e05d8c991daa32ac06980d700d200040048c9703e207cc64a8ca302b645fc7c340d79daa32ac0698261002232740e980d7195e) (ReplayFast.packedGroup 6 0x138c6538cab0c2a16dc00990dd18b20fec65045b7899a116421f443b81fe325c034809f099a057c64e803f014e1d6c3a387d5065632c474d8e990e8a39841db8ca301e2009465485b705ea0ef48658cad09e2329c30a8409087610fa2dbcca919621334034809f007e1d1c3ea8e9b1d3219d47ea85b70afe32b427884e7194e32ac30a8409087e140c24245b7899a009c2448487080e12a42198ca486571334078802509e613d42778ca7195a32a42bf90cb08120caa1dbc15f193a00fc07f8c9700d2040404f80f1004a0f8c0ef83b710622f843ad85b7099a13cc27a84ef0e8e329c6568ca90faa15fc8658409077e215c24445b797c21d6c1db883101fe325c0ef83e302be327403481030202027c00f8025112a1834316861b194e32bc14b8d51193e16dc66286750d0a32b465484dd0afe32fa6a8c1df013e03c4013821d077e32ec73e819709ae1dd42bb8ca91d3a129c33a82de852f004414b829d194241dc6254cc58b6e1a0c2a886ee912b1b041db486d912a21b25f0c3b7106203fc64b81df02be327401f80690206040404f8027014e33146568be109a234ae2a78ca697c3009c0808103076e03fc64b81df00d2027c0af8c9d007e20c4053801f0032004426680c5198a32b43bc83e3004a32ac77d80e71942312c14a8be1194e135c65486c10c1a39f464f86850b6d331626e8ca717c318b47b848318032007c00880c701a603142748caa876f006400f8011196220c406380d3076e031242bc6750b6e327a418ccb101fe325c0ef815f193a00fc034809f0c421d1474d8e611d3222fc6538615088a004c135475f9ba2312a310c10101fe138426f8cad1c1e329a2dbc3cf05e90fd63dd8f1e876f32ac27386208743137c144885718961e3c22e82bd0e46183c657415f82a2040c0808025050e057c653821b8c6218e4377415f8206040401282870b6e32c4306827f01fe325c04f843902be0b6c62583b70436078465684ed09ce32a465583a10f1d0ede26f80f1004a034c0688cab1942138c27382bd195232b465784090afe118c21f8cc50f86327c3ab87d121960cae24483bd2229086e2db82db189632c426f804105121834034817504350b6e658843905b60afc1fa415f8206040401282870b6e32c413f8019003e0044062815f1896215c0738caa82bf007c00c8011018a031c0818101004a0a1c2db8cb109be010413f82890c1a03fc64b8069013e05d40af821b8e46394c2318031195e0ae464d415f803e006400880c503c207546568c992076413c3c7409f804a0c7c04f832b19620edc143815f192a040408185b682bf007c18f80190022086c1958cb1004a027c1db82870d6a03143128caf04fe0284078815f0ebe312c3dec16102751d7e15d85f381ce17ca0afc01f063e0064008821b065632c4012809f076e0a1c35a80c50c4a32bc306815f194e029404b87531bde1f2c399862f08b6110a317ccab207603b40738c991942312c0ad846326a90ede1958cb1013e0dd41db862f20ad0ede1ba832b1962057c653821b0cea027c05280a1012e0c7c07880270032007c012828105121d7c6508321064a327c65186830d0a0e6c1ce86ef195232546c981070812325c3de8c4b04d20afc15b8c9919363ee4660874b0fa20edc21a8485208232aa3dec16102763b4c6f780310e66326c02c906322591d7e008906d05760af464d8c4b195e208c8408caa8657057c653821b013e029404b831f004a1a9c1998327194632841958ca908120e841cd8c951f320a0415d82bd189632bc0b0860f1cdd0e86653828704fe37f4306828905b60af464d8c4b1a5632ba195c32719420cb464f833319461a9c0af8ca70436027c18f801f004a0044195828704fe37f414482db057a326c6258caf21ce420475b92bd19560d846878ebe82bf086c04f815f19521c841d08cb08e43009481c86811c710e8600f831f003200440af8ca909d6031404f8025064e32841d0836104fd0e860af8ca90657086c1968c9f0d0e38e20afc21b013e028404b831f01e2009423d83a106ea0cac651839b02be32543908cb1065a0c9c64f8ca12096326c7cc82810aae0a24625816100623b6c09d47218a5a473c084432b86ea086c199832b1962327c341905682bf0ef41d0809f014203c41cd8c950e42312c1348c9902ba04ec3a5875702be13cc2788cb1195a0cb48658c9f0792325a0afc09f004e007c0af8cb10c6e113a3acc019003e039c77e47218742027c1cd8375003e00443908cab17c2327c1e487558a5a0422390c0a10742027c1cd8c9501e2058409d8def0e6638bc23d80270e4232c431b8f708e43086c01286a7065a3f5464f82e70fba096c9f843a188f6086c04f831f004a0a1c81c8f988437027c18f80f10032007c0128011043632c4199832d064e328c64f8ca12362386c1e483bd061a325c64d83a104fe0a2415e835d057632bc0628c4b210200c465584751a1e1fa4653872d09e213ac3aa8cad219632a21d0c09f043632c41968c9f23620ccc1f58ca2843703c410d84e909e613d42778cab194e32b46548459074232547a58df126110e86012809f063e1c8414380ff02060e841cd8ca325da20c2390c21b09e6329c2778ca9081213d465684e91956027c05280f1004e006400f860d0c4a32bc22d843f0f861d5c39083bd10f6432c2db8107192d)))) (q (q (ReplayFast.packedGroup 6 0x31439e84cd21f63ce41fc816890af18343aec005194e040464a80f10032007c00880c701a6031465584e709c632b441b8ca88eb304040c592bd004a1d7465787590d76328415e8e4b06ea0e9a3acc101192a1d7465786251962001465384df0eb120ee0808c9500d2077404f803d1cf11d760c58005194e040464a8019003e0044323873d068a20c43ae84cd09a20314655903b0c5e039c64c872d18961d2474a475d820200140c586470e7a0d14418875b992a1d660ee8069007a027c3a7c0f11d051cf695e8cdb0c761ba4084472189ca32aa1face931961077e14c8c9c83ab1b246ec4005800a13c46568101192a13340f284e51956034c078809f09d632a40368e8702ae02c402f93f2800b040464a809f004e0044227860d000a32ac0ea8c4b04d21d640738c9900c2017c0eb828904ea055c7a78c9c83ab075465086bb004e113c3068101013e40fc1fa8def0e664d4464e862b1eca32ba0eac0051956006400f801103be03b4417841527c50016013844f0c1a040464a809f01a61c84656874f18961cf41fa903f08e632843a88def03aa39843998c9d00a60014135474f84d225bc05d473d8202027c1fa87511bde40fc73084730e661a043108c9c8e43034c013844f0c1a14b40808c95013e03c40f284d31d4a01a48798c97193a041410d46818d764ba49aa8ca5262232ba0eac01f0022077c19b882f1216075465546278b6e0152310c2950d8a16de002826287eb040464a80f1207e04fa0efc101192a03c401381df066e0ce419a8c9d1946327c227860d21820e7e3a790c283bf040464a809f01e2009c00c801f002203144179077018e03a46558c4b1932056c0eb813b1d0e37bc03480010e66325c0298105020e11d43138cae83ab133c6588ca90c6e1c8435e415f8436113a081c3f50eb9040604f80f1004e03fc0808103192e01a40af81d503be32c419d834706820d146508ca3193e327435d83bf007e0e7c653854f195a21b465490cb09b239ca1cfc15f03be32c419d8ca1068a32741498341193e3bbc0af81df19620d1464e803f01fe325c1a38ca30682327c1df821d0676328435d81d5018601a404f80f1004e1dd47558e9d0eae3a6c16f819709ae19d41cf41df82be077c6508335066e327c64e85b70eea188430690c28c4316dc3ba815f03be328419b8c9d066a327c310883b194d18860af80c31e1d16de07f8c9702be077c650833919460cd464f83bf066e327410e81d50186027c07880271d3a1d5c16f81970cea19dc1cfc577094e32a20efc103020200940ef8c9d073e329c2db821b02a20a0a2dbc39f194e077c64e815f0186009c13a844e873f03c407f8c9702be077c64e834319460cf464f83bf03aa1aec034809f073e312c01d84df014e1d6c0cb857706961b243898cab080216666dc8cac873f057c0ef8c9d068609a458641df82be02bc0ef8289052a455a0efc6bb03aa057c06180ff192e01a404f802703be32b4270839f189616646538f570d7632ec64f833f2286328a2ccc6bb0c2a439464d86c9191632aa1cfc1d501fe325c034809f073e329c30a8df6873f075407f8c9700d2027c0af80c302060404013839f0c4e11dc657439f8e7a3b74306832b806638320efc1df09be34aa0efc03f0d7607540af80ff192e01a404f87451cc2077c65181d501fe325c034854f194e18548a141df867e327c10e90dd1a5507560af80c3015e03fc64b8019003e07840ea81df195a32646518ddd04d241441a18cb11896328464e854f194e295c7d0415f803e0064008832b018a057c64c903b073e32c4699878e82bf0e7c658862101fe325c0ea832b0b6e329c0138f5702be327407f8c9700d2027c00f801900220cac06280c70b3237da2dbc39f1962166400f801900220cac06280c702be327407f8c9700d2027c30a84df0b6e32640ea8df68b6f031c134903b076f11646a28c4a873f0cac360801101fe040408183b71946215c1cf8ca90c1a18b42db8ca6873f1a04342839f0ddd215e19586be8b6f166400f801900220cac06280c702be327407f8c97013e135c2db81d5193209a481d845921c6312a2dbc0691bed166600f80110656057c64e85991962316465090770875166608081030656007c0af8c9d052e32bc30d86c0873f0e7c8a3432b86560a240af8c9d0162018421dc29918950cae0af8c9d08760cac64f84cd007e03fc64b8069013e166465384f1195a07843a28e611ddd16662cc8cab02be327421d832b193e133401f80ff192e01a404f85b7196213d42778cad1952078422c8e051d3516de10e84cd01fe325c04f90dd0c2a1df465d87cb03c216dc656840909da32a22ccc43b0656327c26680b1076e328c0af8c9d01fe325c04f801f09ca39a42738ca7196232b430a81e1197510ee1db8ca302be327407f810301a620c46558cb109ce138c2cc843b10ae312c06880cf194222561fc8c9890af325c0698cab09c632a42738cad0afe139465882691932035465088571e7218fa42bc269193203546508c9d01a632ac2728ca70c2a2b0c160845f193510ee62c8ca10532236c625432b899a057c64e80ff192e027c19581e103aa32b464c84f509e2139c1348cb1194e32ac625861508b23db2195c4cd076e328c0af8c9d007e03fc64b8069013e029c3a28e9b0e8e1d6c7308e990faa0cac658843b09d6) (ReplayFast.packedGroup 6 0x6400f826925ae11646258ca1027e1f243e58e610e6e188209fc005194e041c64e8459003e00640a18cb1020632b496b8ca1027e09a462587e30c1a040464a809f007a03d41cf813d1e864c244828ca8827f050c6588107193a040c6568019003e0a2409f8c9904d24b5c6258295194104fe07a8143196204f40818cad073e00146538101192a027c07881d71f2604fc7434143820632b407a839f009e325c0028ca70202325404f80f10032007c008814319423c2465582d905120e8464c81d71f26312c83b80e509da0174654815700da3a1a1d0c0f5020632b40a18ca1020232540838c9d073e027c0028ca70c2a4f9c67042d981ea040c6568019009e325c0a18ca11e1232ac0028ca7020e327430a839f0202325404f80a703ae326413483b6828700146538107193a18540818cad01ea0e7c0808c95013e006400f8c59014e075c64c82691f3e312c52b8caa81eb041c64e8005194e040464a809f05b203d41d08cb10c2a4f9c6518339067e328464f8c590d9239f4655877d0f96417c4608ca91b6a329207ac107193a00146538101192a03c404a86bb19420cec19a81431962327c3a8861501e90e860808c95013e03c41a383411946327c0f18ef485b3040c656804f192e040464a809f01e21634654806d05b20e8465883471946078c75243a185b2013c64b8103195a16346548577020e32740028ca70202325404f861527ce41846518677067e327a16cc103195a040464a80f1012a1aec650833b066a050c6588c9f0e961f4416c413f82ae018c6254107820e0cf464f806b013e0cdc65086bb020232541a18ca303c603c409f84a719310b660278c97000a329c2bb858d107e32a209fc107066e328435d8101192a0d0c65181e3067a327c0358345196202bc0818cad009e325c04f80f11d0e055c6e2878f033e36e46554107820632b40278c97020e040464a809f01e20e7c09f8cb1027a3a940f191cf194504fe1d08103195a0e7c0028ca702023254078857518963e4c22e8c9905b2183422187c71bde058409f462f82c2016216cc575189600146538019003e009414082890f1e41b415e82d9209d15d62ab878e8743040c656839f0202325400c801f002232ac7cf84e7193203140eb80e71896056c0818cad009e325c0028ca70202325404f80f11d0e1d040368457195232942c68db4873f006400f8011018e034c06284e71955040e0818c9d073e0d0c0808c9503ca0014653804f192e041c082809f01e200947a587530f960e84752806b00da003464f8ca9088a0f2430691b1050e1a1c1ce86ee8743001465380250d7620c43ae8ca1074232c21cfc103193a00146538019003e0094008839f018e034c35d8cab1942105419b8cb10eba0e86307860d195e0af4140439f994603c40808c951e963a140818c9d03ca00f404f8ea51f6e327c19e813d0ae9040e0818ca1000a329c1d08cb10c2a0e7c0808c9503ca027c078875d21e63a921cfc101192a03c419a8c9f073e3d2a1d0c1031942040464a81e5013e03c419d8831027a3a920b4cce1193104f60278c97004e0094035806d193e04f46544103820232540f2809f01e21aec0818c4b04d232641d08cb102d2129e0ae8e8682d30094035806d193e32a40b486851a510e8635d8101192a07940028ca7013e0b6e30a8c59014d05a60278c970202325407883bd0792328c7a587b71f39040e35d8102827b13bc34282f5034a129a081c101192a027c0f28ed0814f3eac98f8444809f040c0278cb1014e32740808c9503ba027c00f8011067620c409e90771da2312a09ec04f1962040464a81dd00d20014653803d013e133427784e90e8e32a465587cb0812116421e41039942040c0538c9d000a329c0808c950032007c008816919460b6c26684d112ae04f406242db99421aec080875a82d3040c35d80a7193a040464a883d000a329c0808c950032007c00884cd09a2031465580e7027b40ec625882b1931040e35d804f1962040464a81dd000a329c0788011068e0d046518c9f077e040c41d819709ba15dc7588cac809f04f465086bb009d04f609e8005194e029c64e86150202325419a93e5193d04f60028ca7014e327430a875d009f001465384df020232540ee809f00d200f43a387cb0e8a39840538c9d0c2a03c47438df704d631640098219194210fc64d804f0ebd029e0028ca7020232540788019003e009400880a7027a031c06986bb1956328419b8ee5082a3bec14084e3196232b415e8ca9195e183c41b413d80d2040464a81dd013e00f40c580a70e9e00146538101004a137c6588345027a0a1a053c18b020200943ac8343014e09fc09ec3750ea9029e0538ca103161d641a18857020232540ee8069000a329c01e809f027a32c439e82db09be0ae462587cf19361cb40b09340827b05a465587590686215c0808c9503ba001465380f10032007c008862509d24b6c65780c5193218bc073872d18961d2409e4169814e32843ac834310ae040464a81dd00d20014653809f074232c43128760814f1d641a18857020232540ee8069000a329c04f802502d232ac0538e4b1bfa0e8415d8c9b1962208c62540a780d2040464a81dd013e1d641a18857007a00146538169195613440538def198222520b4c18b0eb20d0c42b8069000a040464a809f0032007c00880ed082a)) (q (ReplayFast.packedGroup 6 0x32b42a78ca71d9a241c65440bb89de0cec83b4041a7da10646ad826901a6010465385cb02ae02ec65684d304d232640ab82070ece356c1a5814d0aa6152c39787cf007e327420082bf27091cbe0358069193e325c340ceb70801172e64c80d30a9e32b40b984d310e621bc735404188b2010420cc2690b963262020c26919323b3465480050d0232940218baf042e13440208d5b0e5e3aac20c8ead19391cbe06989171d351a06228826919323b3465484d10082356c06985cb02e61a041038c9d0ed21d9c1498c570f9e4ca4658806b0c1a1eb2340c2691932172c7668ca908a2106613482bf00ea010c0028aa1053e326c10f8dcf005602bc0318419261a44ec0c1462789a21144797428b994e32743138c9b0516338a313c3230082034c26680b10d9232c427784f5195232b403684590d024ca43a287cf0c2639843968caf0c4e373c625468183b632641348c4b26121f243e58e610e6e189a30ec1db19310f561a58cb109de32a427a8cad08b21024036804101a6133410f82271936327c19083d51d363a6421e43d599ce08ae0f281e70e5d026604c84f319624f7c15e822b07a902661fa80110131050600884f102820cdc1fa80998eb6026430e414188e613c4650854f192a40fc340872d0e9205040f181d519451d6e00883f51dc9033e0b7876f019e00ec00280110eb6328419b87b912161d746588cab1cb61d7e15882a5195e326c312906c8ebb03b419b8011099a242c772809f19611d6e1a5933e8eb30ef47ce404b994246cc0b7876f03fe1aec025800506860e6c1ce83950eb232540bf93db1df2215413b88788eb30aac0b7876f03fe1aec025800507360e741ca8c9502fe1e443cb87ab07761d6464f884d1df21cb439987490ed639dc441912f192d1d6630691410ca2326c8318cae87eb03a464c816f20da326c0768cab0eb2462c41183f48eb341b464d803101d232640768cab0076031c057876f0eb20a946578051057a1cc41409071279a327c7db93cb0e5d1d660768cab20da326c06382a908ea3ad402c4757a68e327a3aacca1055e1d5439987a902ea3a023aac0c705ba326c8368ca102ea4d523a9c0b11e410b7601880c705ba015464c82a101d23282310c3230e623aac310474f88161b2c65786c9228a32c23a0cc9503c624a239ec46108da4fd22c6cdc1194915d62ee86088a23188c6df91450cd2105c30444a7993e415464b43b7868a189485c439f873e0edc65744158c020b221dbc4e90afa039c6258415193a328415584a7193e0edc77744a78afa039c2748c4b082a327465082ab015e1b043068623194e11843f184d719521a148184415815e189436043b785260c8c35d8eab1cea1e4c396835305f2326c78d8c4b02ea01642368461194a329c2059144874324f4625439f89d204fe076851681330af485c40978736235a04ad03f192a005c35d8ca101a632ac008804b028620bc65384630132025404b813f195a3bec2738047193a0a5c3099097211a10fa09fd03f192a005c35d8ca101a632ac008804b028620bc653846301320e7c09f8443008e184c64e439f88c61f1c3e58def0e6e44a40018cc885b31aec65080cf07fe32620a1cc4b0d7632840698cab018e030c19d8337066a32c464e8c9f0c220a7473e877d0f96050c65380f10812101465481bd994a065e25e85108287312c35d8ca1067632c419c8ca3117e325435d8ca1066e327414e833b1962184419c8ca3012a05840de413f8022031c0698cab002e1aec6508415196220bc0628ca709c603c42048ca8820f0cdc13f839b192a05840838ca7050218340088405027e32c44858f95019e225209fc60d008e00443128caf027e005c0278caa827f034c2689104820f0cdc00892eb07aa32c446a8cae82073abc35380110686041c64f86770206329c31590d5193640b465082bd05020084115882f1955041e26d813f19420af40839070827f089c1a1806d06961aec08390631b220e6c5338c950f9e077464b813d863a409a083c7c10c1a18ac65384090889040e1a184090f823abc26d8677020640b464d810720c5040e26d87bf081220fc2bb87c11942040c083c60d0889040e15e867706861d2475780050022462c140821705be0ef472183f9192e330464c41018f824c2207ace43192d03c6231902a809f03b420a40199896026405180a5009e027c008801906763bea04fc0050042008c03a8017195232bc26b8ca70c464362027c0470a99006664c8c4b1942027c64e804f194603d464c8c4b0032028c26680110b7a03c438285770a5240d464b88610e961d443ab87bb0f2e065c78f83bd193e4d2c17b82ab1e2503d6625801902b60264052932b230a32bc64d862526e2364469740f1899a44fc65484d71c12329a027cc991896027c64e84cd009e44fc65484d7194e18dc7a0404f802200640ad8099000a40d464b804f077a20b41fb8def072a0e7439982ab1df1027e04c80a3014a3b42027c0a322e615dc763882c80330d144158c9c800b0014653804f192e006426e84d7195a44fc6544019809e325c0808c95013e03c400c801f0022040c65680f5028632c409e84f5018a041c655903b1e12039c64c8ca11896056c895410781ea040c6568143196204f41cf8101192a027c07881071932075c2534107828632c40818cad020e32740028ca7013e) (q (ReplayFast.packedGroup 6 0x138c6588363195a32a404b80330062329464d86010ce5025e17b8097193a058c64d846f193e19dc40c4163a1be44cc0b14097881200f462584450f861f1c74e8def034e08ac04b9254834f392c99781ee82c70bdc10c823f01e317bc3394095995e00f4625828905860af464d8c9d0062025465890df0efa39d43e5872d01ce32ac271905f1951039e22e87e8812b00f4625839f1956034c22e8094809f013c0738ca6809f18340278cab2352370480284c8809f00f4625803f195e03c41618c9b00620a240278c9d02c6133427884eb09e632b46548cb10662069c6528f9108e601b4069803d189600140088edd03ca07840f38c95192e328c2a9854b0b82390c1e3853f1e6a1bbc25485fd086d069e27c8469095e101c3f486a90e5a1efc2424163807a312c01f8caf01e20b0c64d8031009e3274144860d002236fc65284690fd21cb473a915519460ce402b40e7807e013c64e80f106b2039c655803d189632bc1618c9b00620a2422e81d30fd232b439687331cea1dac8aa8d3902d1050e9c78c9881e3013c64e860d007e32bc0788f6706c632c406183350c2a329c6df8ca50cda401478a8143195613248d44143807a312c234916881e300fc0278c9d06ae039c65582f70c1a32bc01e8c4b0cda17bc0788ca70c2a1174658814319360c346e586b909de3c520a1c28f043200c43f4823f0ee21cd2078c03f0c1a013c64e80e719560044802805709e203c42798cb081e332b465484cf00da00f4625803b066207f446b40578092015c06240e78c1a00441cf8cb10c2a329c272882f00af008c227404f8c1a00fc65782bd066e41b4838831b06c500fe01e8c4b0022005c01f860d02c6015c64e80470eb641b464d80e7194e183c658804f04d1039e19b803d189602643904057807e005c00886110c2632c4653833b170500fe01f803d189601246538463123a00fc0248047008a191c8c1923b00ad02569d680311cc5015e01f8049007a312c653846311c900fe01e8c4b056200fc65880170c8e00f4625801101ce015c64e863f04ce3ba40628c9f02860ce473e8ca31cea1cb404a8059117e40fa04ac03d08ee312a02bc0e7007e32c400b8647007a312c00280111dca13340d38ca719b6118c0f68cab09c6139c8408ca9195a102407887cb0e6e0b646fe8c9b00620aec02b809502ae055216cc03d189601b4231822b0e46025c04a41ed807a312c2318017000a034c15d8c9b1bfa087c3818f3d194a189c01987cb0e6e1fa20d3c337002e00440f640e7802e00f46258011034e32743ad833720da326c07382bb194e20bc04c8caa858338fc14042bb807a312c0188fa51952138c134cd0f1955069e01f8cb1002e00f462580110662099c77480c5193e050c73e8e750e5a09a465384df034d09a601e8c4b223600f4625832b00a9099e1988017007a312c00880c3099a039c0d38ca703db20bc68a41a788c6438a073c03d05b2312a01fc017007a312c008804f067632ac06280d3099a13cc2778ca719523b7c3e48e6101ce058c7d28031193641b401f8c9c82c700f4625829d055232748368c9a81cf004400b804f195600f462584ef195213cc6538edf0f961cdc3e48e6109ea32b4266847501a600fc64e863501ce1d7c02a40e7807a312c0028003006600c46528c9b1bfa087c79e83990d8500fe01e8f6b189500f601f8061007a32bc07285f2817738a464a404181ca3b9201fc0411942039401f80d3195636f4144804119420b0464d82bb002200f46578017008600fc0698cab009e117c658403f808232841608c9b0576327410c80e5051200f46578017008600440739077099a00fc7368331065e32ac6588ca30c5202ec7948ca71952116c204843f0f923984133403f807a32bc00b8011008232840739077099a0aec64e828904d23264021803f1962013c31484f51956329c656845b0c26076c994403f807a32bc00b8011008232840739077099a0aec64e803f0582326c14482691932184486f8eab02c63a6c0ed8cad09ce13ea0b1ccaf193a1844353806d123e32a4275863e81cf010465082bb193a0a2401e8caf04d2326418f833b06720cd46588ca3193e18440ec8cbb09aa138420c8caa80bb1d640d34041808232ac073803d195e1b1c2be8cb080831d8401ec2691932010464a803d03ae058c65580d300ba0b1c15f82c51942327464d815d1ab63df43bc8e611bde1dac09d875d001213fc3a2405d82c632ac06982691932010464a81d7007a01746508d5b0b9632c43428ca70c46451480281ed1952018c65690590b8a1d9c6b8468584d232640208c9502ba09a464c8041192a058c65580d300ba32846ad84d11d1201746508d5b008232540b18cab09a209a464c81d701a6444c2e58cb11d9a32a4277806b001a327c22283410d0a4fba2e5c05d1942058c3f5405d84d20104072818300b9058e9f68647073e32c40208c9504d23264073815d02c632b42708f1b1936075c01e804300221aec6ad8dbb057e32747be89531d56328c65c8e9a8083191c0208cab073e32c40738163195a172c78d8c9b04d23264021801102e6170c39784e51e72328414f875d0eda1e5c8a08c9f0e2640dc651472f80821cbc655475d8d76081a397c647073e32c478d8c9b01ce018414482bf08bd172e1348c9903b610660b18cac808309a464c804103b6) (ReplayFast.packedGroup 6 0x40dc64f8677009e327410e8055007e0c8c01e8c4b052a001473e87751d3a1f4416f83bd0a2612a42438577032603d204cc09f195201b409c803f009e327419186bb013e32a4036803d189600ec02a87470faa32c40038ca709ca18342278403013104e602a803f009e3274191803d18960a5435d8df68207328c05dc1e303ce02ea04fc007194e40143068cb1013e328c0038ca700aa00fc35d804f193a0c8c9f388bf1929040601e81751895027e0038ca709ca012401e8c4b007e013c64e8295002240dc64f90050c1a065c73e8ca51cea00cc396846d0d89015602a809f195501560808cad007e013c64e83230d7600f4625829500aa1d046518007194e012426a84cf196232a403a8ddc813f00440038ca70092027c65884db19524f8c746409f820232b401f804f193a0c8c35d803d18960a5402a87411946001c6538049013e3772080c03f009e327419186bb007a312c14a80550e82328c0038ca70092004426984e109b232ac6588ca9068e3a3202ac007194e012401e8c4b007e013c64e8295000a004402a81550a96153c65684d309c213646558cb119520e7c04f84131d1a0d0464f8eef1cea1cb47cd8ca51f9a49946e04055800e329c024803d189600fc0278c9d052a1aec00881570a9e32b426984e109b232ac6588ca9073e3a3423b935506821cb47ac8c9e800f0154051800680ab013c64e80551956029c01f8323007a312c14a86bb08c2438a069c4e3032d029e30a8100800f034c02280a709ae137465480071959029e02a8cab007e013c64e8323007a312c14a86bb014e0b6c080c613073e32c2003c0551956139c01e8c4b00223a3400384570379001e02a8cab007e013c64e8323007a312c14a86bb1a8a32c41cf83410c26327c73e877d1cea1f2c3968441000e1b12069c03f009e327401e83a080ab10e401f804f193a0c8c01e8c4b052a1aec0088a57051611742688cb121c6183402a8c9f00e60d040628045192a034c425803b1d363b7475585b681a7078c65181e51ea632b202ac04f193a0874268803d1896117401f804f193a0c8c14a82630efa39d439686c5000e3dfa027c04f068a32c401f80550fd502560a08cac80ab013c1a28cb1007e318c027833d193e01ac1a18ca3068a32c418f803f007a312c02a8ca70c563ddc80284171952136c33b8095057246241a88399192a078c7474095993e1aec01e8c4b19360a8476b4055809e0cf41a28055012a32a423e840d097a4c1c2194095809e0cf464f8345196200fc35d834b0cee025414482b926710256027833d193e0d14658867700aa034c01f86bb0696025499c821f0c02494c8c44055809e0cf464f831f007e1aec01e8c4b194a00cc22b8139020632a4080872d0556015209cc6bb007a312c14482b900aa326c39a82f92689040e01e8c4b194a115c069804f067a327c01f834b020646249f08c9a820700f46258ca508ae00cc02783451962137c19e8c9f00d60d0c651831f007e033c64c82ab0d7600f46258edd0456253c2cc40d3809e0d1465884df067a030c01f86bb007a312c306861f04ea09f40698ca9032e3294019840508ae02547d140d39962327c23d86770d222a5404ac03d0556312a027c047007e00f46258011009e32ac7468ca901a6329c155809481a7013c6558047002213940628023002e32bc3158f76812b013c655898d007a312c230809481331aa428784a90909025626b806d009e32ac023803f0d7600f46258095195e0e7c658832701321c8c76e860d0062418c64d4099807a312c00280110456079c0f28ca3192a040c0aa872d02ae016204ac03f0022005c06284e927d5013e01f8761007e013c3128ce2809f013c653803f069600443c7809505020f5485c4095807e0d2c3c78ce91961013e01f8ce30c5600442798056807f00f46258ca1007e32bc04a80d31956013c64e83370c560262027c03d18960a640ac8c9b0272327c650804f1cfa39d439680d3195600f43c28c4a8273058c09c8ca082b3034c6558ca1012a0124027803d189600440ac416381a632ac65080950092013c01f8caf007a312c008828905860af464d8c9d02b305643968e7527aa437c64f8cb109e63ba20acc03d189600c423987e881a732846de8095812a145c04a8ca7009e004465581631952074c64f80731dd23b9464e8045192a00f46258edf0f961cdc22e80d302d21c941978ca307f205643fc416983ae078c0b441d385a6058c6548ca7007a312c655845d012a00fc657801103a6327415e9137076e3b9434893571961074e027803d18963b7c3e48e61053239f20b1ccab012a004403a8ee5193a329c02781631962074c59d8c9e83a7134401e8c4b08ba034c1948f6c834f3aac8614139866a04e20b1c03d18960cc414c803d1896034c4ea4097807a10ea04ac03f009e329c04a80c3012e0d8c01e8c4b07fe32641fd82a50532328c64d8c9d061a37f40678c9e812f013c653803d1896025c65580d308ba058c2778ca91dbe1f2c39b805907fe33ca0b1cca7007a312c0278097195600fc04a8cb102c632a42768cad0522327c0d3830d193600c407383ff0e6632643b58d38834f030c1b14163899a329c027803d1896025c655845d01a643dc38e8cb121ba327401f8caf08f607e427b4097807e013c04a84cd018602f405b8caf007a312c008839f1df6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x312c003800f194203a464c815b0026328c0638dfd193600c4029884300a200248ad4053807a312c6fe8c9b0062001c0068c9501d232640ad80ed1956078c063803b05124cbc64f8fb70e621f72007c013007a312c00782a1052a026464d821f1939003e00380c7007a312c01d800d192a328c0f180531d363aac742809f193a098c00790c0813f004c0068c951946078c01e8c4b0076001c06380530f9e1cb402e8ca5013e00c464d821f000e02bc05580a9007a312c002828704fe18340158baf081632a415c8ca71b1e32ba04fc00d192a328c0f1803d189600ec00380c700a63a4202ec03d189600cc02e40538026328c0068c95000e02ac01e8c4b000a01ac03680010012327c6548053193608845d78ca501320174396874902c23e1a04cc007015e00f46258289052a09fc64e405d800e031c01e8c4b000a004404f80512076050a029cca3007a312c0068c9502c200f46258009001a32540f18007018e0172009cca30026327404c8053194a00140358c9f044e01b4654800701562eba02ec13b1cca4d02029c099001200040068c9503c6001c063803d1896017465080ed01d232ac64c846902b641bc029405d813201a464b8009001a32540f18007007a312c0028011017640ec64c815b02763aec3a881af0f76017205dc00d192a00f462580bb0e921ef205dc03d18961cb4155809e8133003464a81e3000e031c01e8c4b00761f3c74d87671d0a02640068c9503c6001c063803d189600ec0028011195640ec0768c9919423a546ff8c9720e6220a04cc00d192a078c01e8c4b01323a3c65040a7843e3cf204cc007009f00f4625800d192a03a43e28c98807f00fc3e78e9b1d0e1cb47558003001e4ba4029826b194a11743068dbf194d00fe00380ed1956003464a80c7007a312c0358009193e04ec8a88def194a1ccc9744013801a097c1d1400d800e00f4625800d01d232640b7804f193a00f46258299009e32740098e751dde327c003800d01d232640768cab007a312c1af803f019a085c13180a11cb500fe0278c9d007e004c3da8007001a03a464c83bd07d6328c0ec9300809f00fc0a680130f6a001c00680e9193200f462583f507361dbc13b8ca3009e0ef41f48333196218dc3af8ca708c225c2027c03d1896001c00680e9193200fc1cd8ca3019e327c1fa827b06be033201fc011000a0554003803d007e0032009c007007a312c0068013193a0fd4380872d01d232640768cab018e02ac054800508e605c416e92e9193632946fe821f07323cf2009c72d007a312c14c8007001a03a464c80ed1956031c01e8c4b08e605c402c400d9942003464e8323007a312c14a8007018e004c2398cab2076013c64c873d0ed605c430690e88027004c653854f195a00f46258ca1001a327400380c70c421da43ef804f1956134c2e0850d0e9e1b2c82086c91de632ba027c013194e153c6568ca1007a312c00380eb193205c40ed85c30eb9004e650800d193a0c8c01e8c4b052a013c39687c11cea026405d80a704ca004c22040bb809e1cb43e080991942003464e8323007a312c14a8e751956134421e801304c5026601e84611895013e01e8c4b1942003464e8295000e031c230810100b100366508007018e02a401e8c4b000a004402781550e0a0e64155800d0e5a05d477c400d8132329c01e8c4b1942013c1558007001a32bc2318755002200140aa803d189609dc88b400d802200140aa839b19460c941cc87050176183430f800d0dde152465640bb8f6a004400281550736328c00380af20c6326c01e8c4b000e05d43a9814f19621dbc364903b193102660088005009e05541cc8705000e02c42a58f8102bd013e6508007015e05340278ca70a96154c71f828720720156315932c809f05340ab8ca1000e031c057803d1896013c39693411936087c13f8289057244b402c404f8f8205340ab8ca1007a312c0278cad09ba01541938321196247cc64f4055807a312c6508007018e02bc006860d10ea418c6c887571935003626e87c1000e031c01e8c4b0076110c222845d001a40ec30e87ce809f001c057803d000a15242a88f851c7e40ec22c828709a2098201fc0e90311001e01f8007194e02646558103013232ac0038ca7009200f4625803f009e327414a86bb002202ec6519037193e01543068e7d1cea1cb439f40558176328c07a8099195600fc02a8c9503ca07546564055813232ac02a8007194e013c64e803f0d7600f4625854f195a11cc2e090050c4232a43ef850d0e9e410205dc0f5000e02ec65340f581ea327c03980991956001c6538049007e00440ac80c50682338a0acc03f000e329c04c8cab020713cc67140f5813232ac02a8007194e00fc0278c9d064600f462582950d7600ec0358cbb1d361834398809f194a102c7b88ce2813f00cc23487e8813301540038ca7009200fc0278c9d064600f462582950d7600ec00884e501320e7c00b80c50682327c035809f1d3632ec398860d1f36163204fc099000e329c02484e500220e7c00b80c5068e040a04cc007194e1394024803d189600fc0278c9d052a004404c8103206e327c04f8ea90fa5027e0038ca709ca03d4306844f0806027c6548cb10022012404c8103206e327c33b8055090a12a47a4413983ae326207ac09f195232c40038ca709ca004402480990206) (ReplayFast.packedGroup 6 0x41e2f2844b0c75040e015811d24a504061b48e3a81eb009c09740ed963a141458540e9a72e277a06bc07509da4132003c007199a331c17c8cca819f07a49ba40bba57e1c147f4855906e20dd40fa8e42814f158c4e040a586e24a12051c9cf13a6158c4ec40a1a13e1764931409f864e00d204cc1e72629025e2f185dd0cd102564c28af90ae22c02034c69b0c92174436690990be901760768dd280b305cc44340558a422562029c3e10d4a48aa028c3e10d4a01ec2d6922c809f1a4c7d7404d8cba17ea025c2e70d1d00fe8538429007b00ac2f582eb0077125434740338e5202bc0708e1705dd00c652c85ab0b4e307200cc02b1b262c42009d2af24b23072008c4c309920384394400f8dd61b8c1d2400d849e19e2004c16502ea3152003c0071aa60c0469a4007860a0bf46984005a2ba2f92001c6b90d8213bc347400180223274004800d192a00f462580031932056c0008007018e001400c8ca101de0c9c1908325001e32c464f8ca3194e0e7c113846326aa004c3968ef7192d00660088c9d0002003464a8007015602a401e8c4b000a0fd400c8ca30062327c888832d193632c46fe821f056a18d41ca803a806300646518011193a00240068c95007a312c0018c9902b6001c0638005044e004c64b8ed30062326c15a830d261d006600380ed195600440278c9c8027415445e90268023000c0008005065e0ca46518c9f0022325c0e890548023003464a80010652327c00380ab1cda32ac1918ca1001200f462580031932056c0638e771da637bc01980310e66329464d805922a211d46574009807a312c0ef8001007a312c0048ca3064a0ccc650875f1961002600080a5007a312c00980091e61000e00080a5000e00f462580e919420c8c1928c9d1946000c00982a10012326a001c001000e03a4650832519460c8464f832719620c8c64e80a5014200f46258003000e40ec01e8c4b01d232840078ca708ba003464a80c70c5d003e000832519460c8464f832719620c8c64e80a50142003464a8007018e02a401e8c4b000a366c1ca839d02c23be4001d2df0e5900060068c95000e031c01e8c4b0002028c0078003009640ea007c04d194200f46258295001e3272001c001007a013400380ef002232a464c8019194e003464a8c4b00a63274001872d0e9239d4802860d210a20b2008c00d192a00f426d84d90021000e64c8053193a003464a803d1896056c026800701de328401f80010032329c063805100ba000c6528dc10c1a4d446f7882c80a70134650803f000200646538007015e014c64d821f21aa4fda029c00d192a00f4625815b009a328400380c70eae0134650803f000200646538d911b360152007c04d1942000401e8c4b001e2372026c0010146003464a8007018e00f462580ed1956012e025854c807f000400c8ca70146003464a8007018e02c405780a9007a312c01f8c9d009a13542678cb11952104c02980e91932056c3bd829701ad014e000803f193a028c0068c95000e031c01e8c4b19420a54490404d801a3254003803d189632ac81d80ed193220ac650403f8146003464a8007018e00f4625803f1936012c655903b01da3264650815b27b64d02025c019194e00f462584d309aa32b46588637028100fe00c8ca7000e00f4625800f007e0ad413b804b193240ec2698094809700f40258c4a807f001c0578019194e4354657800f043e003401e8c4b050218dc65884d5207640fc0c0847712e100660068c95000e00f426884df09ba32ac81d801199620064656400f843e001c057803d18960a24140800f19420abc65790d50c4a0134653400f800e02bc00880ed121632ac65884d10c6e329a004c007015e087c14482810e0602ac054803d189600141ca8f3d055632940838ca08003001c05580a9007a312c002800900023274007828900260e541ce82ab054a328464d821f0077029c0838ca480270a240068c95000e031c057803d18960a147268c9b05420aa46508caf01da03a43158cab19323e4c653400f801a325401e8c4b02c2003464a800f0272003c04c872d0f823abc0068c9503ba325c0048001193a00ec0098ca1000e40ec01f8395073a014c65380691936025c64f82270279025e003902d0cea1b248188cb080d3001c81d80ab015200f46258005014e32942348f5a80a7001c81d800d192a0794656803d189605042a3821a807f001c81d800f001a32540ee8c970012000464e803b00263284063803d1896001401f8c9f268e326c72682b90ec100fe1089054801f00240008c9d0076003464a800f000d00ee003800500d601a464f8c97044e415481383fd1179000601e8c4b001a32540b080970012003464a8007018e00f4625803b188200fc65080010e5a1ccc39a809f0ed61e5c64c835303ae220c103869f0f9e169c1f080691979000604b8007018e00f4625805101320004029409f9cea1d240068c95000e00f4625800504223dec73b84a68133001c0068c9503ae326481d80c7007a3cec6254053807e32840068c95007a3c9c625403f801a325400380c7007a312c0748c9903ae3b42009c00d192a001c0748c9903ae003e063803d189600ec3a64009801a325400380c7016200f4625803b1946078c0078ca101da03a46558c9902b6002464e8643053a3b3c657803f193500260068c95007a)) (q (ReplayFast.packedGroup 6 0x1cd449280bd0156011c02285170a0e1cc41fd83a311f91cc639880470086350c14c8c788e6b0ed439a84af0e6e2f6239ec6710c051cde1d88047020248fa39ac73507624bdc42c8047008a0ca48c9473591fa0ed442e4731808e010c155c2ab0e610166022804300b11cc61498c708e5f174432485f48e5b08445cc47298de6478a392c3d907b628620e4c1c9191e4bf46bd46419a820a6463b40c98dd61b9c37686410192336a391c2b927610d06344868f06824d2a19fc33f090907268b581c919111c8657083e114551c7621791268dcb1a7465b46df8af6474a365c0fb0a7638d235dc5e1043e181231cca77162d189e32c8bb08c234a549058c3c88bf1e3422f41d383a6195c8b141d3a2c2458c32d8aa8800f102c31382b7008618442ab86df000e36448cc844f200a02dc06180c1050e009411481d3067a451c18acfdf02fb05f420040078dbe18442ab8627056e010c20586bb0c721484365811f1c7e00ac039806f002e0c5400388b68dbf102c31382b700c6017c05480b11bea113c31882710c1e1b2e7ef86bba21a10d2308c61100be1844030826f081609dc86c852d23323f3a308c40b008602a40588fcd089e09ec3188344856f010c10f82b700c2184403180a9015e349436586270c621aec20592c48d771c0c05480430d760da47c08a648d97087c15b861100c202a402186c7056e087c308814d00c516262c484ed23a91b1e382855b22161bb41a243518de61bd4610434586a24b1213fc34504fd1b1637785318a6214bc01546c38ac628c235dc2590bb64cc20deccb3037a32d42588d068d53177434ac4db04c91a1634e8423127d19b612786790bba4802321cb6504322ee231fc3db07ae28a231dc5a50b5a0c1a31acd91059118be2f582e50d1518a612683928c4f0afc467862b0052018405782808c4307cc1e383c08c3b17a42f584748c3735dc6ab86771ae5137e26f8dda8c27159c2b18af88c230184057827e8c1f010c9c1460d87ae283a303c5290ab117f62f4849d0d210bf66af8cd505fa359a2f9c0bf015a0d8a2e5c1f702a911162228eeb2611162e2c5914d0a7d172637386eb0c79171639484c68b8712547cc45b792b21ba47ec45998bd608c22c6c6711f7115f6379869b262d153e3798c288a9b141c5a545498a0a1b4a2a3c5211fbe4dbc23a840b0a7914767e6802b0bd642d20eec5b103b91436037831489f7009c09a44e58dd61ba4270c1510211137e8cc910a89b71adc7cc41dd832216840ee4353816a3f3426d4207848200aa06ac0d506a61e5410344dd9c2a04d226dc7051cbe21a226ccbb90b4e28fa26bc6ad05dd13562d18a2489a715ac92f44d18d362aba267c495098d12f610d83a8896f4cdc2a144afa5f63e22253cd91050e0d1498344878dce156a209c55d0ab2104c2758df4890b1b9c37680b888ff2cbc2b68b2888fb46fc51291bf07b62ce223ac11f00550a3637f828c84d3192413440ff86ea03fa237c3231d79072622d81c888d312449e144638d26297a22fc69924b9115e34d936488a700948b7444589ae43f2221c4d10b9111061878af6820f1c04083443f8e02293a21ec4ef167510ee023930a8833071c0b441ad83e206b2204c5292545101e71b8c2c880b0dd483c43f58b4e12da198c3311d2d0f563518c10878716947e343b78d2a40721d0c5df1b0d0e7e2ce89e0873b0dcc943433d8a42378c883433384161002196c40d097e10ca195c3c9015a02bc5d9920701f222f2194c6e522f90c7e18f846108b2114c641431f863e11b42328c86863f35bc2398c7e86070d2c27c86d285f32d245b1856d16d90986356826085df1a746c042df8bb643b431d83451d4d0b7613d823085b716840c882fe85b3176c7ec42c181ea10ca15dc3e10d3e1c9a153c35b244d0a9634f924c853b08ec80942978bee344c10c42958d561ab461f4291892210ac264428f8e02156a146c5d90d661862145d2a30936452a142c3e100f616b46d1830a84d71a949dc42698ba2476c992861684cf1a6c355830321610996347868906821b02130cfad0d9908fe35680688457176c937421d85d608c210cc36707ae0e2210bc3a707520d0c16041fd86860a1a0fcc36908fd07be1f185af258107b67238fcd24f907a62e091da83cb1a8c11d87ff0f364a342fb41e3801e18f20b1c2d51f65057e0b1815e83c30d1c0fd81cd03c20fdc0d0917283c307340e880f907d62ecc0f181e100e21c140f28f531f1642cc1ca8a4f248d079638281cd07d6162c7a986230c360e5c2ad41e3868e07ec0e68eb103420fdc3828c5c83c341d46ee40338bba00ec2ba90a704420c4401941df8c4a4c9a0eece37108a1ebc3f786df0785076e1f083db15e10766024908883af320c2568c80837b32cc67f4197832e06f455741d5804a04c20e9c02500523f2c21a41bd9572065c2108aa2824304844964197a2be2ae20c9c6ab19ed05ee0bd83a281cf039c26890f4809f0b5402740fd81fa480a0c0c8cd074505d61098e3c82e709cc1f88d5c82e303e40d4416981ba02320b2c68f063613bc868416385360a9a002cc3b0009057e1538299051a31920adc02905da0bcc1a0913c82b3009412b414f9f82181a0a1c695171505060a08d4f1a7e0a3c64941418a3a31d41548d2c81ff0fac91980ff074d04f62139130827714ac09cc44b0ab5) (q (ReplayFast.packedGroup 6 0x46aa26fc5df09bd242e35d8e3a920f1a5c24091a0920b388c71c45698ad227a247eca8b076625e2478c5210abd23968a784ed11ad066e104819b215123762949148845f08bc34648db80c2061a467c8cf07ba0f5c53848d78a464dfa46ac5a30b522ab2467ca7f07b229ba0ebc8cf076a075c4bb48cfa74e2682466c5230ddd231e3ba87f0829305241d148c18dda0e642af48bf8eea14fc29e842908e922f6374854b2541221e2918f3689ab16ac26a487f86e20fac8f7923283ab1c6c0ea81510d8d0a16352828490f70494015433986c210020f1c3f104fa100438183390676078a3e4c37525851df61b48e2d23a212aa3b3c2330caf042c10c45c187e6052441345b58f7a0d12255c7b91edd118e2e385ab14c50f0e3be838c812b025432b8b7a824338bc1b5838d04864b6407e83c3105604842f18125023a221a1e1c0fd24dd02562e08ae316f615f404a8b7f1b32006c2554095812a1d9c2e08ae315f62dec2be8bd91bc628b436584ab0ece1bc415d887b10523894400881d0fb2118c11d88d10a420f0c29e8fdf083e10a408f87290f6e1f245be43c396862cfc891887f00f60f0c8f086a708f63e645be44639bce17dc20f86dd165221641c440958afa37b41198b7b0df602545bf85d3221e40243fe83e30fee3ed41698462812b15f46f68e2f04663fd41b585c115f62dec37885b517b214d40928095145a18cc1f081b316fa404c40184ab105116d62be8e2f025a2dd471985b4912314ac415488786d60e347088e2f01f204c2441ca4907c22bf23aac755177917065bd86fb0de21a6c44885c116fe1aac3ac88290b7e2de243fc6f116e62de428285a5211517064488b7b0d3615f443f88870de2220c5bc84ab211620cc2e08bf890ff15f44488b7b0d361bc443f81cf10521cac4418b7305de2de2448c57d112221fc45e4891a5b238bc426812b2241221e173869b110e42743ad8b7d069608cc44848bd945a0f7c59448b78d560bba443d09b110d22b628290a4912b0fb43f4488785ce4c0c5b386b50d6e0fb45c780c491071a9c35686ab16fa4c0c5bf41dd87b6077243dc3e124b521a61ec925a8eaf12743444585811207322becb810eae21fc43d886917b22dbc5bd86f1145a2ca434d8b79095615f43938833108a2004290858516ee3fdc803937f083e49b424a90b116fd16163f681910b621b5c63d85851a2e476c35382d308f62dfc86b8b7c90ff2f6443d8de30ecd21ee5ec8535135215c45bc487985aa064a436c35b0d5e4812434cbd916de21a41eb8e3116511d66355875890d32dbc1ed8a2c8eaf1d5c5bd48658d6a1adc06244eb8d6a434c2758f9890c3419c179485d8de6337a25bcd95035205c425b434984e60d2242cc10b1fcd215e200885186c20d64062484d93520ed4547484b8ffa1fdc67b4843824a20fe290882a907b107c6f3483b8b2604ba255ca2d0b4e2de20e7c1cf0b5a169c5e041cf948a1694520419983321f8a0decff70a7e149c0e74161837a058402cc05918a212ac2588c4e8e6f0ecc4b841cf8e6e073a181c30321fd20de9368fbc8e7f1cfc5ef4831859a3d7416546cb87be0f8456b400980121b2a2a0c0090a811b1e00486c68d8b00243624531801214c21a2c00906891876004861c8dbf002436f45478012151a28ec0090a3920be0048e34840f00241034475801211d21a9c00906a507b600481ec85170024145414f8012053a081c0090205035e00480d681fb002407e482d801224b2415c0091265048600481209047002467c4819801242b2408c0091e79006600480188ff3002443447f1801242da3f7c00912251fae0048fc0878b00241e247e980124a5a3f1c00925c51f7e00492da8fbb002499147d380124c4a3e7c00914c91f2e0049280833b00240ce4409801210223e4c00916491f1e0048bae8f8b002492341f9801207e21f6c00907d91f060048e188f7f002480747bd80123f323dcc0090fe11ede004887a8f6b00244e847ad80122c223d5c0091f951e5e00492128f2b002481b479180123ea23c7c0091f4d1e160048ddc8efb00246e6477b801236c23bcc0091b65031600480c48057002401547758012364a3b8c23b052d1dbe0048089203243fc8808e8b039d1db68fd8b408ed749445a147698db604f23b3cb290ec30ecc4d4475f8bc64b4a3aec3d72429117e22f910e8eb7022418d47598e561a6c97986ce8eaf195c5c0445f88be201a3aac50517991d4e3228dc90d1100f6214803c8ea30b9c935804a8e9f0024952403f801200fa3a4c74907923f6a3a6c4f51e191d2624a803b0d1a178c7a947479fa64674374849500763c5c2ca42fb97aa0bec5f4403d801210cc7ed81a500791d0631986ee8e7f20445e2441b90d6106c319c0090c651b6600486d88e6f4a6c0e84735885214f2398c3c9035512be0049020890f09ec46341d7959e0ecc544405983ae3132021cc5f02de33ea004c8f100b2010c004856d10c90166021887f001300241ff8058808b05840ae8c6080870024021804507fe061a05ec25320450026875800881573e0c200404987ee1002004c4af0e6223c40048563121d002600492f900920114021831f106a3bfc1c680478dda121a004c045008606140558049008e0114021800910a202f443247318092010c4928047015622b405ec2c9059e3bfc18f40ab91e2) (ReplayFast.packedGroup 6 0x2a405a8362982f143c41a4c118c8210025fcc4291a0221ea505c0750926282a37ac3ed0de92a265f48a4b17aa2c045448bc893ff15d43e38f148deb3874347445b93fe2a745398a9b0dea0a1214dc2990536116a5fac0030d152f96345868d00ea18ca45dc1c90af9116e636845b18e1177e6f086ef105e177c12b48859246243448188bb1116221448a404586b633aa021c04500852f5e5eb840084d7258c4c289c504d626fa320c0af0c812f5e5b78ed51c9e145a320c0bf0429012603080af015a0394024445d87f60e9222ac64108a90ac615887c688ab2f5c14d845485631034125843485330ac414c8d4908ba3532320c2b1053219046a786771a952f8614c8d4e805f00bc016800088ab31a463741c988aa07225ebcc8d18ee19dc6494bafa23a44625d2cd7f1af219dc6ac45278a4e14f429f8429024a1efc36c4b578a4e3f945ab853c973310bc2874b919bfa392c1c690c507252e3e375841c92371bac2f2891a97170b140314b838ca62b425bbc2d516252dbe0618ea296db4d9c9c44b639baa0e3a318c63107511af619d86bc96af1804233838c969337e48f54b418fd62cee3de90b496571e74217892c94bb16942cf85ad14b92c962918b11081a165a58bcaad0b5a28123add033105a1fc219acfff0eb60cd405c4053883e014a3b4c2330611168651a85a1172d17d63ce91251fb2047c3f545398bea1b6c29c43878ed20e1a555caab17ae167461346e19dc63ce418e41718252493c0b884748cf71aac37243d38ba617d45ab86e08723424c1c890db0f7d05c61bb82e307a619ec0b847aba46e1dec3d54b118a4646448a74b0f8b4227924cdc99b0ac6267a558cab1071d2c362ed81b293af27ac28289d69613442430544838d56120a57fc1230fd5296687f87c71c251abe006824f0d5d0c0e1818ffe931b141c5ff46af862e0c746c886ae91833f643ce898d22491f4e06187d289bf176c26f47318dce23020f2c3dd03c9179e1ec8a58890f179c24341f383e61cc2397c69b0e5d114e013845286a31bc41a84afb8a4a2c42241c69b09050e1e37b838695ef1bdc922480985ee20220b2c1650d15040e081825890471c1441147dda59e1f72050c6b30141014e2d680528a2313cc28847d3816e1f4a145c5290515039e22e80e6807f21ac01f47898d421e224c4c0d126e1224e34d88928d4b26248c046138c263f821fac6a507e91fa64c487e895eb1a6c3498ba48c272bd4309856d161d2b86164915324092ae622589dc8efb0f6c506433f8cce2fd20bec77d15724b7431492d9049a0d6c18b91b1067e05f41644ab98efa09346f68ab895ab021c9c54ab98efa0d6c55c487d8e021bac43e87be9573093418b91b125ba09341648f1900be4244057848491cb235c25080c120162392532cf1906391df60da877c8a771bbc208853b0861246e2f38a6490873fd41b588431c5d1df655c836904ee38ec55c83690e0609dc1d48f6f1e461df243ec44b0c891df67b7823306d21c0c13b83a50df60f8c384877d123615cc43e900910ed1df67b782431c5a03f43be491b9246402448d477d86d21c0c13b83a50efa20b422590a126ce485a3dcc3690e0609dc1d4815120ca1ee255ccab9158714d45ec41219fea048255cc0950ada15cc4d84ab18dda2c443df4aaf90f61ee41c94aab97ae305a505c7bf1415149e37685270a4a1b624c1c3d70766260a50ec9b107662cba0cdc0ad0335235646a8ab70b4a2aaa505c7cf004a1b622e3c5c714160f6450e4595965e158c59541a383462abc2ca86ed24952abe0d18596952b46c416743c386d60f0c717487590ea0b3a53cca0714f201ec558492d8dd224b43f5489991320f7c1ee89f894bf2e7c2b18b90913327ec1f08a6e8ad322642b446218c4207cc805838e895f297c12184ae83f707ec2af4a8b8dda0dbc4ee4a5f8f7e0e320fbc1fb03ee1572257c7bf095e0e3a2d5c5ab0b4e16b45c24a3194be2e342d38a309357169c2d28a0092c325844d54a89884e42920acc38d071e05640984a2f8416061a2e3c3e107b62b522d5ca2f0b4a28d2231c5c708c6305a28ac5ab0a2a2ada38ec42f0e39037606e831894fb29f4579869715fd29f634c86a5178d29de1288dae88cf10b41b6887a88ab337422a8c7f08ce321a538c4751fbd299e3df8a6590f60e3a4b6ca7d076625b21e0c5210b22165c46685bb078128462b18aa08d971b2c50883dd143d16ae2d585a3140927c605f83ef13e1297e2d5924094b30f841ee8a1c94af3c641684a4f8cba0252520c3b11689283e21687c093c309cc46f435d86ba016c168496fa0e225ba4efc0fb026124f629080170bb624f226ac4d51446169c5aa49d58dd6085a4e8c52d124124f61ce9293126710b449e471d8c8e1c7430581231265273e29389a082c70b540b190bd0cf9270695989a0881f1c1400b86470bba3ee47b4892926ee49cc4d087c71022103c1b8834093430914015498d8bbe178443d4977815e02324b7c281066e0c5a4abc6610ca9254e21585b4929f25c40b08a9a927b176c46349338c8e4adc00b86030dd21b8c417492d8246150a494c5dd1c712496140800e82930fcc0a449218e0a4b2a48ec08d0631243e375890e922f1bac48b490f8dc6243a0fcc77b0bbe07e23d5c60b08561eaa48bd21f0c09244e0c28d190305243e1d483a70d76)))) (q (q (ReplayFast.packedGroup 6 0x12ac319840322d233646bf8d8b005a324a05ec0591c5a049428788351f923dbc121931d0e0a02f415a933b080223c41f58e1d1ea62f940218114817b01641b48705074a0fec167408b9f924c747b7823306d238b413b922f0f72040491d8075002e2d8c46b8c5f110a05f44ad89511b1a224a02cc50f01a201641ac835b011602f40a780df04a20b0c1a8847101f5037e474838d01be07647fc8668829f022c05e900501a201641ad836106b223a40a7824314ce111c20b80c502d627c46e5868882d7034402c88e9017a053c1218a670816022c12880050586143c13a414f8a4202f4474838d03b214f207dc09518822a2205ecbd90116034402c83590a1e02f406f8251106a318206fc38d059a0db414340bd91d22d5c334408b80b223a4068850f0242022c22580bd01be03ec1288437190d03ee0908431067e321a06fc8e905860af4288887d071902f648d81b306de0db4557408b80b20484287808b017a06d421b88ba817b048428786670645022e474891b03661c0429a8a8a80b3034405e80df0ce201641c98e2f071e23a4375836f011607643018e2f11d20e3c0ec86710a1e321a045d04b011608cc8c58671069605ac1298c6f0e7a0ac478a86bd01f6116c22a8b7e81f719c428780fb05360a6422a8c8f191a32246298c9318e612b430a8c0881f719c42878c5d057233546af8d83061a362a02cc0d101be462c33880bd0696143c07d82330716022c0a790050fae04740cb8c2718de172c3bd8dcb081611c47ea865508b601648b48be0832f091c86c80231f02111c3f18553145d053e119918b0ce20d2c0a7811d02d6094c6378dcb032e0ac47ea831f0caa092c22d431f8ce2305a0cbc16b0ce2143c7b481c9032e1954125d16917c2324a0b5c4370cdd053e28792e1063e213207dc671071a053c375860502d5037e05e80d10e02037c1c9838f1bfa1bac3eb80fb0c7a032419d84f3030a06244748d3282bf426c35f40fb87260e3c3eb8dfd0ce6094c613887d1ece084c0c440df81a2057c2ed80df0716092c1298c271121037e1c680df089623a43df40df81a202f4380815f071a1bb419b87d701be0db46f685db01f619147fc84310f8e008c1b5835f150a21940a5855a86d70cec63780cd1ec10c3633b8a7882bf02f4068834b0ce605ac0a78dfd087e1f5c0af857d18763fd41e1415f8a1e11c20a7c38d02be0db472540bd817a0e3c474814f02c307647f3414f817a0e3c1b786e70a6a320a05ec3910ce203440928161017a309c3f5830d0716119c0a7430d8ce202f4613838d256a1dea0b0c3910ce214d428781610dce0dac1b688e90afa21ec642840b08d5058606880df024a0e4433885351722143c1c6846d200a172c186824721b23e042058447082e154c6e5826508d605822e5cc6f0df2113a236c3910ce203442878981061a0fec41a8fb50af90e46068846d07260e3c1b78c810192172c1c88c2718e1172e1c78fe7269e0762236c12508da0e2c474883e88db2ae41c64323886e0c7c2be42b992ae2e0a068c0d117b109d6236857c832f19c428781c9153a2844554416b8a1e074c21b819718ae31746ba40d18a1e14d40688323072638bc7f282430afa0ae413a816a857337e45b7840084eb0e4c474838f0f7e112c1b782430c5238bc2e582b91b5209d408381c90f8e3d822e5c38f06de1bac3738e2f0a4214d443e8fe70f8e0f042e584010682190435f45cb8f7e0dbc2e58c548647034429a832306da0e2c1648c2903fa30441434c2981a20c8c55cc8e90f7e1b9c09285210a6a2ae2191c12511d214d41c68e45107e090c0b5c6691851034629a80d1018603046fc840116de4e1c6288e2f108619c460f816b04a631fa0b5c125016e148463a84470ef6468a068c50f18ee0e4c717838f06da322c17b825303a631e4339857d14ce32548c48c1f18ba359c6a68c8f19ea0c8c0688ecb02d5325622580c899170e3c1b7839311d2322c3388c710df2113c4c04c8b871e148464080c903b2150a640c3930a4219cc300854298ef23a463b838b06da0dac37381250a6a143c43d8c810ce23214205814f190f11ac2be4c85824a320e29089dc99031b9c2908ab898ef049429a838d18ee094c3398c79107e462460f8c7f92fa315a63cc0730152247263bc38d024a1484474883f0bbe19c43718c75089e102c30186f898eb19c44c08c71a56e1dea4c0c9810cdd039e380882d0c8900b601680e68b0f16941ec8586866f0cdc8664c3b98ae02545f48a4b17922c043798c3a80b301645b94c6f818602c41b14477881637d2238c8351e8e11ae236847708d611c46414bafa23a447c5d74c6d8bc62242634c24b0bb622468b28891005531968028f711fa9318e86782648cdf19bc28781c918c302545c04c5f8bc606ca5b6c70116da157a236cc5f08da11946474c5f990a11cc6ba4c5d8a0e140c5564c558dce21f4225917311e125f662a897d0ada25d262cc4df0c11315e04a8aa898ab15cc2b78aca98a33dbc6f683f6989b021428b4c4b824e4e52620cbc90a0a2f8a61ec9bf0a0a271261dc237050930b603a840d14cd30a6167887503fa30425e3c5070a06274a5bcd32f03be4c1a4e5c50516f1253e24b80c4909b21345c0416182c211544a74161978e05844e5496390d63fd44424115938a272c4b189c7139226142d38114984f) (ReplayFast.packedGroup 6 0x35fc3648d6480b3016422184510f8645a40688e9d1ac6353c6b48cd905ae11ba02ccd471ae60cc46bb40498022012402c80631dc6083c09381d080b3004447484af0052009c02c820f1c6614d402d81271b5e29dc9e3857d1b9e08cc6e882b708022f5c0e8843f07c6387495c800503962dbc5d98f410bfa12448ca8b1f1f1e107c2d78407108a1ffc2fd8b9d0ada46ea02cc8e9095e009c0088f191e02017c05780ad06c2100462883f7039a093400d812103420cac3198bf48093004402480c9002223a472282511fca1de437386eb06da183c072817900b2156a072c9df085a1822024c0110092039406441039ace0a4c6a640e5802223a412692dd06b64b6431486e70dd60db46f9860f0802040c1658ceb27762dbc0fe8ad50f2a112c0fb404980220124064cac300c501260088049056e374447482c504860394717838f0dda0d9437386eb06de1efc21f81150a6a016c09283e31c3a04740ec8447200a1bd400287831e3a40142628a4d06a215f478e86130192363417e411d823a375c2ad411d800a15f45eb8b6f03061e0c0a585550b7a04742348436824b10041998dd70ab62524802933c822b00446e88f0100be394420040e580220124162824305120adc6e8823311d237cc07e840101ca2b0c08a411d87c6107430984ed07da1e54404845905f9045638083e31be61e0c6db805f1e5a02c47a08115089e009c205853d0261045608e8005022a04942638bf90f01049608e800525c230b403a8bc70ae6363208ac4cb0229047604a8bed26362fa208ac115178e04740ae8d2308a2348208ecd0308a2341208acd0b1a4e33540ae896081cb004402488e9048603f41c580e50f9e05e47c0855a81cb004402488e9048603f41c586ef1ba237cc20082c505120adc6db805f1e5a02bc05680b11f160fdc090800501ca113c2ad40e59f02104486385e909863ec463080e50c362e94228807481cb0394606856d180503962818074809300446f683931be60124474838d00220e4c3df836d0dce1bb46f98ded02060394165840103fa0d0c77383f7089607ea072c8e9020637b42be838d00220e4c3df836d0dd61b9c3768df30f0603942ab80cd00be10fc29a8179000a25942ad914d202e374c0ec9005098a1a440dc8d8d08ca186c28d4103871a00441c987bf1be637b415f82c70cd221f4200844b068e07dc1fb40d197ce4c6c5f540759b1635346c183311af501660ec86088023004462587d71c620042016cf331069004602c8f6f0022094c123802d1f921c141b48e2d00ea340407e80d114762d8c10b40d186d24194382810301a2075205ed09b18d901d602c8f6f0022091c0168e2d0a422fe429e401180b238b47b7802d00ea004438283691476045405e8b6309be277a08ac521024a37842ef879d04ad004603a80590e0a0da47b7802d263a090c08a8f55023a4b443828f55068a4894008411d8e0a0da498e8f551c5a004468090051416075208ac07500b24c747b7824306d238b401690b5024a03ec91285ed0852004207dcd010c6502f61b48f030202056203ac05906d23dbc01680751a0231a203ac3691ede01d478182570ce648ec45e839c80eb3dbc11983691c5a1ee40908277003e01bc03a80a9016e005c43381010a2e1c6c26288d718be107c0be928312a202f46f340c98a3624bc5d640bd8e4a076c51f408b98de04fa02cc05917b1017675380e680b300b402e80591a02022c3389005017a03240b0838e8193022c80281250f56032422790d91eee02c412385c4819310a437c8447098613240438516817b340429a8ded071a07643df844709862d2409f8bd68117112c48d87bf0365017601688e9156214d40168059011602f48c4884d024a19c429088351daa05547b98dc300ba307c4be40bd8a6a0e343738a8a8117022c05e8673019206cc680891a817b3fc41c58b0c81170e3446086730191016601688e90a4d00b602c870506d238b47b7850f005a3e0404580bd01f628ec8cc89df16c6376a07dc50f00b23dbc716802d011602f41b487051f0203447f58101023a0f8c1f5821f043600ac29480fb0c5611c207dc9271206222c48c81dd122903461b489df16c618c205ec3690e0a3e0429090b5024a378441783a121b201cc03a934f0ce6317c10d862d08d6228c22a892281170da43828f811ede4c747e48243011643648cc852d1e46218a016c0591c5a3dbc01680d1147602f42878059005a3dbc0688e2d0ce220d438283690a4242d40928de101f607e412993bf12c503ee7b78a3b0e0a0da407d864105020ff41d240fb9ede095c71681250ce21c141b480fb07d63924310841b07f631e460f8633153e2a6c550901f154d03ee73383a481a300b402c870506d238b47b7850f20ca034429a8101023a3de410f802b01f6072449389190ac6244207dc05906d241947b78e2d005a0344080821f023a37ac7f583f3029a187c85980df8b7a1572068c0bd06d2419428790b510862c3462f891b0ce6239441a89151246243480f8918805b016438283691ede143c98e8fc90486024c0458669000a00b429a8feb020205347bc83eb1c3a0ad40e486130d8e0bf44868505123100b602c931d011600143348e2d005a02f6098801f03a900b628780591c5a20d47e4809306d242d409280bd1bf21904360802d015202cc10a402d8512)) (q (ReplayFast.packedGroup 6 0x182429d8431039a008c06380a48b130ecc540456b87d6479a2b4c17b0591106e1648671253a106a298d08f26d90e968d891e7074906a609093bf0aea17740d4842d1675100e37886fb108105ee0bd8400835317742ba8121035219e413a87d7029a4db42ae8529257e16248b98fd483533ee409081a908063ce4293c4d10fad100e0d48403024113764b9856b0ac64ea44cd44d1841e49ea201c5751f721f5c68e8e150ce24c6429883eb09a2100a0d4c5751f72048400881a91e7210863eb84dd111d06a62ee85751f72048429381a9063a02340588dfb18c610848f887d68353149c090857503523ee22abd01b246641c48f683a283531f5c70a8403264206a491945278242149c18e915302d249ec3eb4527802204842ba8fb90ce21f5c68e8e1509ba149a298d1cb0aea4efc18e8ffb1faa2194288c20920a513467dc85dd09a2144498c45279f72177426885270426018444745278802144670e89fe89a31c0c1b883eb2466463c37786250b1e1a22201c5dd0ce2347420186b50d6e433c176868e898b0a9c1ad86af041e1a047154121824200445ec84bb88fe0ecc6f1919b0ada26a225cd1e5133d12be17a8d1d00f112b684a84ab085a1f04171831707f61fa2255c60915fe4bc2253c8dd2396034414587e305c20c5a24dc011247d11c619f84ba88df0f7c1eb8a2a88db0f7c1ee8a0c88cf1d7459a44658d96159c18a4121802204841f0445ba75e2a4a22ac07b19850f86548847e867f140c8918b428243048490282a7001a0d6c0ed4315862a0f7c1ee8a12824304845ec431595b60f845114121882e0044090819507160a24378863b067e21ac2918ff7200e10b459288e5034a1edc0aa87fb105220ac422880f247a0c52228c45107be0f744ae445192fe0f844af4417970a15b45b943c9a4e22d321c5c6cb0ada051c50a83dd1449051e1f08146867f29740aa86f110521f64407826b0902469c18a833f083e3b2449f84b915f201ec5224315973e15b45be42b5968e15b45b0426b9e7e2e5a0aacba10ada2dfa0a3c3df15b904865ec8fb90cce0484068814702aa3ee49df826b06b20d8416383ff18d60312135c5dd0aea3ee43338275062a0b240fb8f4100b61e5498341559f72199c09082b51fee0a2400886f1025e164c2d78155071611448ed8bd3108a09ac2b983b316510e2e7dc8667028e1bec3788ea1082e0f8c1638df30801051e2ee8d91094e09b45fa41218aea10b42ee8fb90cce107c9df870918c6030c5fa8d910242051c18a834b058e4f1401582eb0b561bc415a838b0ff620a440e87d907910c5618a82c887931b3c36986a70d5a3f5423d873f0ada140c60041478a4217749df8b6f07920bac36f84750056051c95e42b58d3a1a7c15a8af282430a240908155839e18ec2b6857313a504862ee8575085a3ee4333827502aa00940908c630162017c0618bf51b221c24221841708a20b24356834b0d9e206c6cb91db238216bc1f186a50ab91146441856d0ae627aa20bcfb90cce15d420f87090de21fec414881d0fb20b241a586cf0da61a9c7ea847b0d5a1cfc2b989d682ab177463180c102aa105c2ae84f51fa9110e34e869f15c909ae5e3826a819b419c9a180cd08010596173816481ab0c9406a44218c4637247ea40838106219417e441b950a25dc17a42e985d2225220bcc63269203043f0440794fa159c5814403a60e3f5417680c3219d0fde172816487871fac36243a194122acc03d8a7a8727212c88743918a0e4a621c7ca050ac6280a1c5c72107b21df21b7cab50ac62b021b6d32f27190dae34e84d086d31bc4410436593562c5a141c28316f21aea1a8c69f0d3a2c2a1a3ca6d0b4e30e21a1c69323590cee50c85a716390bee281898c8393072417d43378de63c92090c1210186318a199c26f04e604820eec1dd00550cc617281d4864700ac07e80f70ab10c7e5e38c3c83bb14c40ee430d804610d4968415b8c66056c01542fd97ca01cc319875700550b5e98d8fd120210b0e3348830857b174430c426589ea099215cd26d27010ad62b68b0485631bcc9d0429ba00a3ef482291988533259c2d389ee850f42fc24a826484eb4014799868884c3219434442578d5627da129c69f0d362c82080c5eb020107660ec85fa84a34864264424d8bba0482080c633020201cc5f2424b8d5a27d2123c1a10a5e12742cb4243984a2ddc5da421f8dda2e3a10dc5e902b7056c07241fd815e02c436041018d7218cc34180b5020107ee24e8eb083f34e6c9cc91ba83bb127420e41d5a77a0c5a0e4c1c903aa30820edd1530c690766821861083ab10842128c068393108c2128bf68373363462041b595f6047499e84972349065e4fa931b13e505f635188a682d71a7434d8c0682c317440a7415d8cd221d20acc6ed08ce14f20a7c6f3243904fe2278f71200a030c11741318bd2048208ec0270239049e9048f2d079d0496234907b005504861768bf4823b127499e41158dfe0982080c5e917ca37ac36040e589261a3a068c49b1f2103262b4904701d1031e46e894f081101d61ff81cc80b31a7c34e869b160d0126245841c802300440248f6f1c5a0da438282331ba20adc6f9840102020ea41f183eb1e32018c02f8b8b1b6e0544144931d1f92090c05480b1018e1b644088e1d068a1ee47a08f81218e17a4002807500b2) (q (ReplayFast.packedGroup 6 0x244142856d0ae201bc008860f0df60c548358094862b268c28286ad0a3216bc2d884af13390a1603780110c1e49845a6828508fa44e417c85d30d561e245a1428580221bc441c87db062a01dc90241cf8d5a47848e091db10920da2048c01107161154037814707660a142b68091137e016457981cf09ae08ec0b08bc481230a142b6806f028e12c404884d7812a09dc917814905721712048c4b100de016437882890c761c9c40087fb103a0a1422a856d00de0164334860d0122170426b8afc8b8308ec3089013149112c6008806f028e1484160428588aa051c14281b709372e14495817326d24dbc0a685af087213c40ba8269018a17046004285851201bc02c86f10c7620e43fd87270fb62074400828481ab1bc43fd881d10721d8c4198d970d5a478439485ed2382476c1b484b101aa06fa142c45505120c1c24d863b00de051c311828515d62be413b922f0e061a140a487c908f6148499e85c4850b1bc411d90f9050a107c211834b200e025499085c48c470a2418386690c1a02443088b1908ca2be224dc3b313164dec87c4455828e00441c5801107921154008926100de016437887fb103a126c310c56d0022448c46880950a9247840b9936f029a0d2c15a844d02ea4c84062449b8ada15c4238c011132d115600892610de201bc02c88390fb60a245a6830715ba01ec18acb4d200211c20dbc3b313a5051e0a3806f03f1051e384849b0512188434d8a4d0de220a441c87e70c461cac401869b028e0d6c24d87d7149a0a2409e81b70ada2f643aa8911029a05cc99091e102ea2f440628da1089a0a3a0dbcbcd0e561f64401842313664d6c60d85cf05b904f62b18427027a0c1c36d81b6828f00441448455062a158c0a3445589361f5c22a86238c462fcc2b68bbc8c47159c2b18bc088ab1bc40378059149a20a440186230a1e184c5ec814d047643e40ba84230122290c3aa84548c47109c87c86128c430f7c18392230ada290a307c69b0c1d187e9d28aec8c371ffc7e1461592d6268c327897e87a30f445134611847601ec663460f8d3a2d3a306c05b06c20b42305d1b512da0ed44c942c18a7e0b0429e40c78046031a10ec5eb04390476291811c8bd3009c4e840e58bd20392292c5250e69058e34c81628bfb1c8c33945ed8c962bda2efc5db121d172e0088f368b5321ac3a742db87b60b6a2c7c7490e8d14ce06186a886570cac0f940a18dfe0282257c83b1fed05f60be86a10d4635aa0a3c147060d12b684d93730fc512ae1ef83d713f90ffe20f8540870f16a435087ff070d0f461ef83d714790c3e2f188c7004e3e643e384990a82031420c905283330fec0cc83ff06ae18bc1e8830f0d164e3449243d1839a074407c82fd035a02ea0ccc2e70ea20f4497784ef03310ab6838866b0559119635686e488bb0d3c2a44387884e0e1a0bec8a902fa2292227c14d1bf63fb2210c86b0a46401c1ce893285e713bc90b42f18e0a0544296894881ab079c06a42dd8dca24fc0d4c6a725fd05a69df85751252101a090c6e913a903666ae8e41226902364bd82f880df06a409080d9011a05a41ad835f1612018429384ad085a17f4037830f0f820094306416981b2023409082f30fae149c81283fb1ab9023606c81a9024200440b4835b06be2c240468061084211742fe87990ce20fac2e5416981b206a4090801102d20bc495685e724620f9c16e85ed0b25106e290842d1242101a16ec7050a4217cc63789490b7a0544850841b0bb60b74225802a883719c4227842d0c15101e2168b4085e306a40b480d902420bc42f683e487cf4e047fb9007081a23921f2c52126d24dbc8cc842d0a790bc60d4816901b204842f9814d05e2137c93c4169802211940d4840701b20d2c3848a4d0a361aac1b440d9824203640b483e5062e01cc255842d0f82148429943e582420bce17992ad1ee63f7c216841a85e704a4107939d136905a606c81a902420bcc18b8169221a01cc2ed800d221210b42ef42f381b206a4090801107ca4ab42f385210b260bcc29e43e581b206a4090932118260bc69b785c524424e0206cc1a90242036418b82f123961f5c2938061095e4c62178c0d9024200443eb831d22a610840a68c5881b306a409080110de2101c06c851b0fae48fc30993190df60f7435583e310820ec42c788d481b306a4203812100221bc4232860f0c22152c35c8a4d0a361f5c91f8613175a143c388883302ae05340b9836705aa1aac3d987f705e224bc63d8d6119fa19f46aa919707ca0f9c06c905c8c2304840d4860f00221bc4526851b0fae48fc3098bad029a0d9c26f892f07c61004109860900c21082307c37107d63f5c3eb460d8fd600ac30282dd0ce117f61ad83570636117433891f48b97003c302445d863601cc2ed86090e0610b42e587bd236211722f6c7030cce09dc4d7835921da113435f45e786e20fac68886e321690bce2ed893305e60b722efc7bd0365172e17188c68b8f171c2f383df0c19152e333936085bb0dcc16e43ad912200ac376844b0abd0bce3818e591c360bcc6d58861045a2efc2a583ac8837048c5a04169863a454c18b81692362106a0b4c31d07d605a42004365a4c20ec41b245c58a421c140a689488b2714847ef80f5124204ba257c3f107d612ba2c7d321029a083c0b9870509a205d426f81832572) (ReplayFast.packedGroup 6 0xfe008803e834302240d09288853b14943e042698e4e4a3c0a7403f8bde00fc130c0950ae615b49bc403f97b2378c01f41e98186123c117848f09d2130a0d2c8dd217e21420d1ce43039a387c196826083430844104835b213a0b84062848f2202384c3ef913d086906762de8eb1276905c624a9103233a06840d1874c82ab00a412c40a389a6028a0a3c3d70ff50136134819c807f00fc32e85ef012900fe008804d17b214940a3803f0bde02547ef856d165e23d48cd87b702e20a720a3c03f03d20ad40d28bd90df61bcc0a387271066200423f81550de6285c1bf83d2856b06942f78af4834b00440268bd9007e0694680829d056a0f8214ec03f03d22f641c5829c856b3dcc7ef88bf0c3a09041fb429d8bde02547b9856d083e198c6f441a5943a15b42b889a8832306441cf403f809a0a7415a886b0a4617bc01e90071fee149404a841f0f6e15b42b98ba11362174c8588267023e1ff422c882b0fea185c5cf403d8a4621ac7e98fdb007a06946e980e1007d0ae61499010856b0c54008859505720ad41ef86c314690ae651882b915ce158c5754315809a0a7410e849500221bec3798a310d361654294846d1fa61fec2d788450e2a476c3538f9914bd0b7622d856d01290ad62f78af50de628c4414875905690a762f7829d17b24e04803809508f6107c2b6900317410ae66cc82b590e22e8214ec04d092a4e045ec426985d61fa201ec523007a385a0d4d36b0352160210ec49500961d44374858e828f11bc0a341e98b42169c2cd8a32809b17bc008804d082d05f63508772809b293c0be85ad0d420164119804d03d20f7c50b8de708462dfa0f4c059009a0be4119910f0ffe207433d8094809b05f42d686a100b208cc378804d07be379c0a78727083e109c21186dd1c4a0e24085854516e901360be81e90b5a016411980950d42108c02682b5100a1ffc2f187db103a0b720f4c09500b208cc35090130ffe2074232417d82fa0ec4183856d145905f615c8a24820f0ddc10e40d584de38ea048c5e30fe10166037809100b20c547b781d701aa12cc1e840d580b201bc048831514a2041c0378f6f07622d3c13480d4820f01640378091158e15b455140598122016418a8f6f020e05f41d883b5133228841ed84b3166d05f654183df1401041e18a87091ede016408383b1076a07a414e833f20364e8c0be433f862a01640838f6f07620ed40f4829d0ada119a15cc56d143d0a761d887091ede11f480d93a305a60be40c986ab10260e4c40e829f23d107a62e384b308a1041e18a87091ede01640488107113207a41ef84ab070244e42828893140d07a67b78899020e27ec1ed8a7f203644e40bec2d305f2064c8ff88b6820f2a1c1ef8a0480b30c547b780590762041c1e4413d8762265a083c091062a3dbc1b2817d00b2035638483b100de1bc4339850f067e3ff414f8d3a80b3024418a8f6f00b20da406a40598122016418a8f6f06ca05f409e87090ac6495c1d9829d00de1bc43fd881d057207a417785490d4e0d2c9eb93210ce6041c24385c508ea3fda15cc56d12e104f614e82f7012205f418a8f6f06ca1c243788a8707661c9c40087e5027a2adc37887fb103a1c9c3e689750e1201bc9b786730a1e2a8421c8c5d08461b9423c8ffd1a761ac44c4429d82fa024418a8f6f00de0a7415c83698ada2a6a15cc06f01220c547b7817d053a1c241b2856d24ae29cc37888390fb61fec40e8727100238942b1823b15d243e40a7841f0b9e1b741c4810b05de1a9c2a286f1071e2af41fa90bb00a10a761b287090de218e45568a870e4e053c6f38e250dba107c213838910b22ada0f4c56d153905f618a8f6f012201bc13440d5969a0ec45564059812201bc02c83151ede09a41b2870905ee03540be83b10de21fec0e782b482fb0bdc38486f10ff615b40be41cf908a20740f491e082fb211440e8aa51142227c0e740d586ca1bc40be815701aa0ec45b086fb0d5a1c9c142c5d1100220348fb901281ab2a1c5028aad01aa2b220bec6f10ff62074422817d076247320beca87076605f2134c60f07620daa0bec853109e073c4bc4059812201bc378817d159a016418a8f6f06ca0a141d882b90ada158c6f2829d26d24dbc2d7843904d22a92142cf6f00de016456682850ada1bc43fd881d15022b5c22e8b3e862b024417dc01107c10a7655d829d14e90ae63788de505710a1631c816116c105f6048806f0de20a147b7870906ca05f43938801057215c430a83b112d20a744bc42b98c72404c56483b116c10a1604880110c15051e59383db14350246384814700de004404882850ada0ae41ef8a46857300445a2428594c60f7c5af4147812201bc0a38bff0ada2f0a0a3c06f01220a1434e920f00de051c15c856d09ad0ae6037809114a2051c3788bdd05f62e747fe8277245e4da49b7834b0ad20ae42789170850b01bc0488147241e0a142b6906b16f50a16907906b173902463848315050a15b4048835b00de0da404a4285828e115424d809106b60c541428289060e0f7c03786f10d4218ec41c87fb0fb620741b480950dca1a1433d86a708f63e645d04455862a0a14048835b23360da613b8ae0862b0244037866900890a160488147002201bc37892610c1e0a142b8856d062a11c41e48621012a207491784670ff50c5600883c9028e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e41ad80eb0d360d2c04c870907f603c404685d30d5647a47b9861b103903c6290835f06b606644328153074618dc14740eb81720d6c02b84dd01720d6c2f7838b00ae02e41ad80990e061c242f786fb0a4203ac02c839d01e202343ac86ab108e1c547ef85250b5e0c8a078c5e3033903ae7018fde8173015c05c84dd02f6015c05c93d70a22026438485ef0a4203ac18b831d1ffe472c169839d01e202342b586ab076e100420f84190a8503c61708865061d03ae29080f08173026402b80b901d505ee02b817b27ae137405c809900ae06d20bdc0570172026407593d70a4205ec02c8317073a06742f185e5105a15ac1c7419d8a4238e419787f082f714842f780f081d74f5c0da409980ae02641ad84dd00ae02641ad81e30ba20d2c38486ad23d220743ff9187083e3dca04cc09900ae03ac2f78317055a25f439b925681d7026418e80570172295a04cc05701d60d6c04c40eb846617bc0aa836b03c61c1416b409981d6015c2f78241013202249eb817b03424a2448282070a56296438287d323d505ee9eb813784820a72084c24107fa3c041aa8109071e081a084cafb01460704870409981d61c2417b80b900ae026412093d70212009c0bd840107d606743968b6703fa04da0cec40107e21c143ba8511073e252499d88de82f74f5c288821113c21c140848241073e05ec3ba853d11be0e64208417b8e0a09043ba8948826f0cac17e91e6821309043e040eb80ae09641ad80b900ae096412085ef033a4f5c0bd813701d6414c20083eb07e2042436080c5010e40bc8f3913d040e38e434388c2821342fc0d58109040e1ef429684e08213111c245852b0e0a42842ad84e7072e104426140eba7ae09043208df90d8204240f9808701d6132c263840d0f8e0e3e0a887f883e737e432087051b8a3c144b283a6821337e432093d704820fac1f982150f2240bc07580e323ce0b3c89e839b072a081c2968109099e07ca178c3fd05e205447038afb040d0bc638283a70ff2382c57d419d80ae067412cc5ef1c063f7c26e41e391fa0ed41d889a2833b015c17b8709013205ee02b859281b308cc2fb832d0b9e4d3202bc0b901b2067402b820f029a05ec0f1835f11b5078e259820f212a078c381932123960c5c06284eb2362208a0bdc0d900ae02e42f7836b02f609620cec0d900ae02e42f7819d071e016484a814d05e20d7c1e4820b07f21f8c95f844d26d90f26030927a85e342540a69321063a0c5c0438ee31046061421d8135217e0bc21c7c0570bde02e406c819d029a380409a891286bb21949c6419d833a42541e4419da6de112c700836b005605ee13d882281e30e7412c40d980ae17bc83580f102f606741fd80d8833b42540a6870526424c647ff83eb07e210dc09091cb062e03148388e3b0f7a121424c844724fd05ee078805700b242541c783eb07e20fcc0bd83f90fc640a493d417b871e42540a6831d062e021c83887951c760ca497a90bf0f7a12140ce84471fdd03c602b85ef06d603c20afc20f136a04a49c9405781720d6c1e880570e0609dc672817b0f920fc421f8e3b104637ac0af85c8859705cc0a6817507a5015e0b9814d01720d6c1e893210596340402b835d07a7031485f833f8e0a17a44a4852b0055015e8358056859705cc0a68705017241ac1ad83d12642015c022835d067e0b2c98c8395073e0d14374894880af0d6c9908173029a17a40ba8057056e0614293813480af053471d832912ca4db48cc844700ad0b5e3de82d6836b09dc21f88310f7a06d410343d184de090416543c9904609ec2a3435584e60d54167439f8516031c3e5438f9fae35741b9896e865b08cc12083ff06590e2e1b5909481e305340aa87f90f7a392471d40b9817203c21c3d1bd27190dfe28a83b109a90dae0108258836b054491d40b9817206d43eb43699a0219a40fd8241002207840a88207065f04bc57d41b58bde19a405c81fb255a06d20fdc27710d906d629085ef0cd248bc1ad8705048206d409c8151105a081c22585fd23f202ae2888eb10f2e14fc2cb8f51015504e6290866904ee1c1491d81390f7906d61208521017217bc334922f0e0a00440f0815102a620b4103812f089606d42fe8eb123f107862908669245e09dc382882724764bd41f983750f7a382c1d6844b036a3ac42fe40b98bde19a4917827706b61c140a681732642357471d87c91b424bd41b981fb1a0207847ff8317024a02e40ce83ac83c319a410383ad089617f4758878508d2084404381e083f717bc1ad93d70cd20d6c9908311086e09dc71d8373029a4bd46d087050f9205cc917832f03f6472c18b80c501724dcc1d641fb8cd2081c1d6844b0bfa49fc0fd8ea6865f0d6c990831104ee38ec1b9814d25ea1c143e48173002201641628207026a0eb40c4844b0426035c93f40e982ea03a42ad431182e605349b7936902ea11341e240e9889a0312072c7bd258d03262f188c68147039421484930622132204cc0110d360a2438380a30c3e03a41d986ad0ba2032443789db10e6109c1c3823f10162074422861923d2476c8e0832f0131032607486ad0de617bc2d28505039e422c3ff838101910d961ad8633240a472c18b841d038e1264829879508010cfe039850c865b1a6c2fd4315848e086a132c2650d1105c67ee86e902e10ad65ad8b5316a9) (ReplayFast.packedGroup 6 0x6d209fcc390b4a303207dd0071e8a102c3e540ab8e0a00444438453035609dc05582c900be40c407340ab84ee23741b0835907f62144204800f05e5010e0748041008617bc0088013180a00c40d08583043610d40f44043808203a4055830f002217bc2c987050a420f4c334800507ea0394139802701120d6c9028319056e042499d8042804f148438280fb004e0dd40a880ff1c72048c272813f1fd2157c176913f1ea61a3207dc0fb24f2056a072c7050a420f4c00882c304b6028c072851c87eb4a441db88dd01a21ab442883c887a70dcc1378de120ce16621e4c50f037219a40028d8b03fa278436043b7986e1694605439b892a00f49c0438f96ba30bc5db8b150ba21dc2055c5ef04ee1c0c2f190b506e61bb4202922f01224a4493388dd01a2032441b88510896039c055828e812302441b7c5e30896124c1b7438b8bc648bc3818341093a0242187c11b061e14844f782990b4a166c4ec89e706ff0a1c7ed819f02010dbe214841c861f178c85a86ed13de1694048852513b107767f981230c66077214ec64d0de61a6c18741b1873a0a7208dc9ef0b46278a074c01101d2046c9e881b106ab0d6c9eb411b81d201041aa869b02350d5607480b300822534493831106a9046e4a680170046007c010892721b24dbc49d85a302350d562b0893a864719245b541f38de6379c393838510021f9429c40e983e60c8c074432f87020f7c5368a6b0c920e4a191c04109660044191432b8c7e2cf41ef8a3e8647060c008831507ae2d942b08b4a862b2ee42b08bb083072d641eb8bb48293052456f83d9167905261ee83d715e1046e21286f32742158461b40e9808207cc00885ef029a0354074800502361a6c91f81e30306042c063823b0c260d6c990833e823705cc06a84b3002230140188013041e069485f805b20321b0484e811b05fa0bd2074c173029a1c1413b8da1029203a202ec15b00560eb4225805c861f141c186c6ad211507a685381e9189a385a183ce9f0e5d0b5e5d882b58a0e224a13dc2e32035085e13b801119ca09ec16441f383e6085c83541f39fee07cc13b81490b890ab639385cd1c4a190a0d5c6b90a1e001433481aa8537419c0ea427b8c8e08cc50b819905f109a62e9823b0e16148c9bf84d908f60d9c16a85f92391085e06a936f089611d20dbc5ef000a0162063c6f31052200c809819916d5016606381b700b107ce06a85211fce17a429841b78de620a440180c7202606dc58584231601031e37980c727422c8a0dbc23b0be22d449ad8b4a83570a540dc8d8a82f73f4c24a8264818f1bcc07893a116d501665f684231815015e0dc8ffc8083010495680c70082015c00885ef0042096c469830d00b1031e0208063816621ac2e2404180221a6c03180411165018e0209243018e018c020805707620ecc228817b03561c2412c417b82f62c3c18340c78082015c06382ad0082015c1d981ab931615b44c240c780c6492402080570e120ecc1ee823b0356031c07841ab8e1205ec4f2859f036e14947ef810b024614744f685e70ba60a5c4dd417b8ada166c4e1408d933e0ed454340638a4601047fb817b0e0a018c07a812f0f7a1f1407b92cd097a085a031c057008205ec0f98ff70216401c20f85230aee1c242f78583035612a4292829d01d619cc03187bd073a0234355900304ce0a6c35c8d7f102e11120f9c1f312fe0ed453741f387620ecc4b441ab835607cc1da8571150d07ce4cf8999132a161c4b5417b9fee01040bd80f5025e1ef407b859304ee48ea0bdd007083e3fdc02080570e1217bc2c1826903e605ec0d4827b055b25fc2b88adc84f70ecc4c1854f131d09a62918525053a1f14137839d044a0b0a0f9c5831fee042c803841f0082015c38481ab03520be485887fd0fee12e42b88879167106ae1d9823b21f203c440387a1043226ec2d289b88353048c38285830a461474319849d068105ee0bd83b315ba169456c417b931616944c340418022015c0bd80410d46184a020c1f3008205ec1bf80570e1212cc2e38269247e1bcc41987ed25ca21141d881ab06de0e1450b8de7029e14dc2e786db157a06a455b426980ae12cc2e3814d0e0a1c1c1bf85ef04ba016438486f30c0e16bc5fd8dad10521a9c1f188032556440c91f83b1035609a453a811913f109a61d881ab21f22ba429b8abc84b308ec0af41f38d3605ec91f8057008205ec0f18183021612cc2e38a550e12066411d8612830703540a687050306082c19f8da11291078e382814d02e6181c0ba85b90b7603120bdc0570bde02620afcde7018f26940cc40418d36031c10780570e121c1c0af814d0966060c085804102f648fc0d5c5ef0762233c0cc86390476158c53a41998de609a20bdc17b07620ad20bdc36f0b36167455b4041841e05340c1810b09a21c1446e86070b5e16e402083e30e32211491f81e50c25010620080411ab901361078129039626d457d8ee302fe06b41f5804d0035031e1078705029a03540b984d1030605d40c0811b01fa0fcc01580c71291016e0b980d502f6046c015825b018e0d8402d417b829a083c0c1405b80b618349d982c881e31a8c59840eb8a423f6c18a819f0a3903561b980d48133026483588bf01730dcc13d8e3a813314846f187050b96016202bc01101720d6c02b84dd01720d6c2f7838b00ae)) (q (ReplayFast.packedGroup 6 0xebc4f740ab875e4aa44c840a585a6470c367408f8d560e4a042c69b0109021e11c8a16810b196c37f86ad050a207c367829f0571020e04380c480fb379c02ec537033101662908043873a151a01ac2510a1d00be1f9815307450006020800100e203a49198909129a0d5400888e1110217bc9ac88c90d460f5c00b8565127621ac4a0859b02da0662002c659056900060748011008201640028035008601041c083d700020fac02e400187be0e0c1eb838106b60bdc1448041080201741b8901b246648bc16982950d720cbc0e081c3075633bc6788ced00020c9415b807d005e316a02ecbb91776189c16b40438022010402180e900b3269c6188b64808700d40748041274600141eb89bd177215bc5d84035800a1c34008804122da05241b883eb246648bc0c5803516ca28a456f8b6b0646160c35683ab16ba097c36b901110362f2a01ad233031601041ee8381163a28645918583208e1ab458a86d70ff9009e5ac8219176900661ba92c6800b001407487d6800b00640208027000a406c91782d3052a050c61c8c3f053a2fba007c0f515f50016013801901d2010400280110b2600d42f782770e060d0c021800f07e2020c91d92f506e60dd402e400f84ee0044007819c808700441ad81fb046606d432382c5142e085c17c89f7022229b201ac5ef0a4200441604005808217bc0138343003203a437987270ff620344228043024a00d43828521120a00140d68bb3017500162f78669000a1ae414a8e1f1a3e017c02c835b152a427202cc2950d72004414485ef10c2172c38b8d631a7e0efc72b89ad051a2eea021c0270082010c2f781aa808b0c6418e82210ad5010e02c8027008200642f783430de61c9c40080e9008601141ad81fb036a08cc1628647142e085c0b689f6808b09dc381804501060ea497a837306ea02941fe81cd075a37ec04740838a4205441cb875a808b148413b8703104e003c60781ad1c4e1fc4085844b01ce40c402f808f00ea085a021c5ef068603ec05581b503f6191c1198a1703b230342118bee804f03a40138043008a020c1f58084810700442c9870304ee178c20290b50dda0dcc0ad836f040e07ea022c5ef0735010e01380e9008601141f98083010b48cc8f680ba810701641f980c1017e0044360808306b6414c0f592bf25561a24631849f01ea150a041c0c1017e1b04117849f005204c202cc3f302a6209a022c043004e17bc02284b7246501160218027003203a40208083010a0f8c02c869b0de61c9c40085ef000a19a402282332026065c61b856f17d90216290870507a617bc2f18f51010a07ec0f081b4810b178c7a88705010a0d048b98dc91fd9020e02080e90032009c04187050d3600443798727036e200406340838a421c1413b8c5f01061a6c200821501c60b3c16486470466382c41e8542818f00442f780050cd2036402240598d3600440db4043804e010c07480110b25010e291922f073a04740644027803203a402085ef0086033c1f583f107e601641fe80c70e0a148407283d3004e0e5480c81230e81031e38182770bc6101485a8e430dda0dcc3de878f0396056c0d180a308920d9202cc04101d2006406783f30086034437980410d361fec42283e301d2004414485ef0a1e06e400286690e2e016417b835b07fa359c69383271e221e4c3d383bb02ce05bc0638c8f04662992068c70304ee178c20290b506e60e5c1d685bd22e613c490b40cf819e17bc06887050a420f4c33480e504e6009c1ad909d1ffe042420040d18e0609dc6ce8c0f06de1472067c043019e1bcc34d8727100200442f780050cd201641ad84010422017c1688233065a042c06340cf8e0609dc9178827035a033c05682090a2207341ad808e819f178c0418401042221943a940858bc60d046e4875e8107178c1b0885110ca41f2021c04307e2148c2f780830e0a034414583d31e820214396819f05f902160d48ff68107148c2f18f51071604e40da40438a46020c24a8c2b00860dfa041c0830a220d6c0cd40838b061bcc34d8727100200442f7804301a2143c0dc80050cd2214402c8d6d07921004253871303fe08cc196810b0559010e291870304ee0e744138c0f01a221441c584010106084478282e1063100660748041008600640098c050062160c042835b213a3ffc8d88241026615ac17a83a30186054428b8a58810b00c40098583180a00443828529217e069446e80cf026e0fc404280c4826f100435c821110c20d2406240cf91ba42fc09980c507e2033a099c011010b387c1088085033e04cc0e840cf84ee069485f8401001e084428b80cf1e16070c26340cf89221f1200cc04301d2010409f80cf250600641ad81371ffd00662f392830a421c1438580110bde049435c8295000a19a42e58905058634fc12f826f135a006437f810b057a0e3c405859b102630e45dc804f1639049629081b0819f010c09f80e9002201042f7803504b60d6c008836907a206d4482812507d648cc20080cf05e20b4212dc705008249a41a39239067609a47fb40358a46160c38281a5006a022419a909d1f7609043de83a4806b06943828583035e148c008828910c2221c0d086b9052a00143348d6905a234fc6b183211e3200d466c41a18a4606c209fc0e9008204fc93392910bde03ec05581ab037207ec11988930c8e) (q (ReplayFast.packedGroup 6 0x3fc43b382d88087010c03e80c90ada020471085a50b46166c385850716d649a45ae8b5116b204542c188dd0a5242fc07581a50e0a0f8c09b40c98ada168c2d3859b010203246178a6b076e308c7f88b2b0f8a124414881c51e15032638585070ca61bfc35680410d9a16bc40e879b012214a4060c591200a4282052cc130bba49e2048c5a50b36004c5308bfd1fe210bc496810b0c1249e41198219176d01f6021808100fa024434f856d15bd02462b68e210a0e2dac35686ff0a3216bc2d88b5d215e023e2b789a68103199c2ed89af04ee4a842798081005e2142040c2770bb61c0c3338405254227042a5407d8ada010c03e869f06a20154309407d80861bdc28385610ade01f432980812116092c14a808581aa05cc259824c810305241ee84b3132101f64fa83e5184500f6283803c80bb14942db89cf12b1016e02d84628087000402e8277005e010c188800103f10176000804320d607e2021d20d0ade27ca020c6ad0e8500f6329830c80731774466811d0f7900de21587bc800b1ae414a8d4f17c20a4c6498dd10d720a546b440018022010400080050bde0dac47088b10472249c4a68017016e02a433985170a0e34ea013c1d3012100562f99320800b001400085ef03a5001600a8005004e378c91f4027800a12cc020801524d20004546869b0de60cac0138b59006e0a7c8fe8de8806f49a402e8b64804f010400a926914522d941958001151a00dc34d86f300ba0a7c0604015800a12cc34d8005006e005401c820f0002010401e8c05002601fc04490190472042c01385a31772190c14b879f0ba6200c0218c38804f2ed401382970f3e174c4018c25008717ec20f90a6807b001401b801500720104002803d07ae060c0208314807b0104000820f007a08e42f78de70332042c80c81c8807b1bcc55f8a9907ae051c38881f3103a1e8420f842715660c0c3b390188073083c71593c1007a1dd413d8038807b04a400080410bde150c3398f450372143c9298cf5070a34ea01ccd9f253d005634d80050966010401c8005002a29a452d85611495005602080310de60cac41488030ff621140ab80010bde00f42bb80430472476444681991bce1b542ea85d70232045c0868c1d126e24e461280150e3e16cc3ea874b091203cc0a6867303921254684404380820004877403d8de620e43f98829100600f411c888d03321b6c08c8c1d176a01f460a403d95962afc5628191153100e60208037000a000434d8039250600f402180810b4e02145354081810a30da021c523008500f656585a7141100e6020803902be0f7c195901b27460b4c0478a6c8073055c00080410de608e41c083850776282441487a50f4e203c74e87d10e7200e454c901b27460b4c0c98ad280731e4c37987110f661d94414880f0ff6207411c8acb115e22ac11e82f700723ff4367854909fe142c3588e9b010208040c681ba807308e41a593210b8a15dc01c8ad30906153a01cc34b04660bdc33a902d063a3d3403b8f13037d00de02085ef04a600f401c80a5035e01045b28b590b462b7c0008a8d000a055c04280cd046e1bcc97288291bce1e2c01b40a5808200e42f7825300820004546800502ae0ee43d187a9010a39d439980c8807300f40028041014a00e4066c4b3029100e6020820f000223ec2f7825302ae184c01c80130b0601fc1a780c70d9e20743c381e50cfe0c2a063c013180a1a9c35580c7184a168c61c40c7a206125437486e3019a1a3203fcacb0b462afa01cd2e5035e1bcc0cc8829029e379c01c878b0baa175c2e880c7006f20743bf834f054a1b4c185803700fe1cec0d382b2818f0eec45588af157e1e94087871e814b00f40028041019e00c40008157014a406c16980c6819f45b494540c791f617bc12980c70de60664414878b054a282408c8abe818f033c0cc40a5806223ec2f782530de605240cc80c7142e20a40a7878b0b9e033c15280a5236e090a052c03110521cac3c582a5069e0292067cb130232286201ec041000200f454685ef04a600140ab83b90f461ea40428e750e66378c064cadf046e2d941a786f324d228a48b693b91bce3ff46d2877f273e430c15940918ce634d201ec041000223ec2f7825d000a024480d83eb019200f44da84412631032691c87030cd61ae414a8d3e807b0fac064866b0aae00f40dc850f1a7503261b887030bc6233443f4091800a378c0488041029200040028157018e032447d80cf029217bc1298258819f13641a3834f08bd02460028de3008205240008005019241ac2f7825304b24a0c93385230121032647d85ef04a60cec0af40c791f617bc12983bb115622bc5658a7b14121e942d380f10332053c01c810d0baa175c38f40c18d361bcc0a78de9142e1b6c20f82f9200e4e8c5ae8b3d00fb16c416d4005808200140008a8d0176269c2b780be80bb15347fe4005818e010432d869b04720ebc00289e3023601744c880c1137a0f5c03e405d8cb61a6c11c83dd00ba03c2002c041018e02ec32d8239075e032406089bd07ae033c00289cc819f1a6c0af40c9875e01044c8865b075e010404289f5019216942cd829913b206844f340c987ba1a6c12c40c7800201044be8aa88183406c9d182d313ee095c1c940058b4a148402083af04722764002808513ee02444fa40bf96960ebc4e640bb96ca) (ReplayFast.packedGroup 6 0xac0a8801906a60a02022d053080201141f8808280931124024405b8c4a0e541c340598bc20924304404f81ba2472009c00103f2009c000804303ae004a01ecde10535009e0028027007a093c027806e807b000401e804303f100f60138001241d009e002803d001a1c14153804f004e053406a8173096641ac17a85dd125219b413a84310f8e14ac132855e804f013c1ad824f001a21b41378273004e14448e5839f0bd20cfc3f583990689009e127886d04e609bc3eb91dd054e0d6c127870502d2009c17a856b080e21fc20084191fe5013e153804f01aa05cc259805905e9013e127886d04de09cc02787d680b317744a9866c809f093c1ad8fff0e0a3fc40b48027025d00f600091bb0002010c4f98c350ade2fa200cc7050031009e15380ff05e900563298464802700f45674005800a004c00a8059004e1dac000804f0ac607b403785b70ed901661da8588804f04f44b840058026005455480bf09662ec45808b4b07ba08d437b800117d21a7c002834f1052369439582d305aa2fbc2ee93070d4e1b443238655127a009a027ca41154500160098b01002a2aa45a58235017e00045f48be30b4e168c2d28a4b17aa2f2438e8004802b0164027801500262be45a183dd0d3e0ecc4e2808117be1bf406a906b0d5a01fc378840303de2fea02cc04f002600045ee40578de2015a027c04f0102005400980590ae248fc835899680b3013c040801500260ecc02d85a50b4601e402c8bd080f341ac02e89be80b71bc402d80a70966158c3098bad17a21a7c0a381ce80b71c24835898513920f7434f807c80b31bec38486ad0b7d015e3fd81ce809f00040098015168a0ecc4e3856301322f3a00ac01317c6004c5a5801300ae02040098b0107ba015c37b870517da00545f7804f24722ec2027c5d90dfe1ab41ee869f0dee0d9c02782d51a1a20544079087031638944238091201a1c5200acb010d3e103c2ee80590b36168c5ed801517a901665f686ff0d5a2fec18685b103720a1c5ed405780022fa2013cfb9202a3da40138954808317745fa40398bb2421a013c0370c02242c12a40158e0a148c2ee8169125249e41a0849d1341004e00080390512004c1d88027011a2d7c00a923f200e108420d4015802a48fa018c5f500dd009e2b680138072199400080410e1e1c2c01380bb186a2d9458e8235069e001401880130b06083c5dc80c70d9e20743c3879b061619fc10c404d82160742002c34f05120134002870b0e1e06e493386d3136a207403b87870615001614485f5000a1c0c03c404da5060134948402780821c2c38780390cca000428385a3004e015c0188c0500262c4c5ac8583069e08d4369881d0f0e0a9416982430bba00ea02bc0390cca141c02085a500ae148c02c8001004e1c2c02d834f0da620743c3879b010a25645a84085869e1c2c3878235054a0c2c1698077203626d493384d9085e195c2a1405b92b22c2a013c2890ce60974590935d069e34ec045802680b30a24000803d0e0a01e402c89d9075e2d4202cc2d900b5015e2cd828914c24a445ae83af009a279a020c0390cca000402091b900ae30d45b28b1d046a0f741a7869f1b4a1fec169881d0da21a9c35593071871015e01c80410fae015c34f861280af46e43328613019a0e42020c0390cca010405d8001186a2d9437b8b1d069e0f7434f8059000a015a03cc5232469010601c8041008601e2002c2890ce210bc00285f480f3148c28386650512000401e8705246a05a48e38c1310c202140a48adf20d20d3c1c88c450116311a020c0390512010400ac0150b8901060008039007a1994020807906a2023c042c6f7015501e62ed852105123f6472387f08083141c33282890ce2016c1a8850f189202ac5b58b5d0dfe16c4020405b851219c42178b09000b3da47608004807b2da41d789f2807300e401e8acb150e0ecc4ba80430ace2ada021c05920d500f601c803d0086016c04080791166035403fc1e3029a29545f8820f0a4e0b2c1f9818080f300e401e804300b6020420d8f7280b700045af83b313d2026402d8aaa808700e40008c35007a020461b8653163a010c0188c05002614a42c18bb900f216bc0604079986e1ab437f8715108a204c027837f1871010e04080a5186e1ab437f8b1d16ca1c2c5dc804300ba06e493386cd0a3220742d787af1026058c7c78b93187212745a0404397722c749419291085e3fc459580790c12042c091823302b6190c61c879f101e013a01ec039000200f45658ac7150e0ecc4ba814d0ace07b426f8ab71fb201ba01ec039007a010c040807f247e41ac2b9899e80ff010c04083b300fe1a4c34f8b1b010a262a03fc08100fe184c1ee86f10fae03540b9814d09660bb42b38bad09be3064414880f009e2fd428d407f81021c2483589eb13160f7403ec6f1061a017418f404380022d7c1d989e9013207e201ec03916ca2c741ee86f7000230d458e869f1296251c04087fb106630dc40e88450fee194c18686ad0d9e476c8e081b90a1213f41a685af07c6079c3a287bb07d20ef40278c390bba086c1998c651b4d00e600080430072166c2d2856d159e01fc5628a37156500e62b68043151a00e42b08abe807300045678a7b07ba1a7c37b803d15a2176c3938e250e0a49e454c807d12fa00546f1936f0b8a0f0401c922080fb)))) (q (q (ReplayFast.packedGroup 6 0x13641a80bf012a01340dc806900fd035600082e118be0572068cde10bd60fda067c35b01210336761831c811700ac3db937c804b05048c5808a803f4cdc012801f117e3c1a00ed3bf0039020e0ef8082800b041400240c78b3e031a064c001097502d605a82e8818f1a5c25a40c18bc6040205fc00116f502f60008b2e811f000422d401d811e0072024c04915dd02ee00089b681734cd421940b7a65e393418b409980022eaa027c6f7009d02460088099012101260248ba6801f22fc00740b3862e0b8c01540458002011204cc15700220262055ceb7063102960ab80a38002028c0528ba300020ecc0088b2e814f000413040a5814615bc01b40a3800226dc4d4856d13610266000860b242200043058a968123000430589b6811f1774025824906f21274015408d80022e32045c08b011a324c1508d3e811b0abc1518c66811735a463e82a91a6d021603881c101f21eb48a640838d7609fa02ccfb9092a0162040c00105b901fe0008ba8805b00b4235407980022f6203ad1db181501be9af806f26ba23ec56f406f959e4d74590405b819e45b4514403ba60e3f546e493c8806f000401d805b006e01d4021809500de093c5718b73046601e4516807d9bc62f6203cc3dd0d3a1bdc2d6807b00a220a43ec872b13960b4c34e8fc508f63c543848b7f0cee1b3203bc00d054e47741ad824f098a076a03ac00118c201d4000912080eb00ec01b805d8f3a017202dc0010ec2010a01dc01100022ca200ec5dd003a0b9c2ba8165007644e2026c6ad17d900de01b804380022e0201bc3b100022a3a01ac249005500ce51a807b15d500be2358f77175d00661f683ce8027004c00c803314722e8c0b8805b15de004459980430b462e5401a8037005e0132021c019006628e40b88b7100b62bbc1ec8ba70092010c009841f0d3614a443483371fa6211436a8fe280b72e8c02d80639cba2e5202dc013083e010c00c8ba7006628e424a8e1309f201a45d485e300760b9448084290f81004e00c8033147212540094019803210bc5ec4033974e1a6c24a805b035e14a403a8fdb1fa600cc2d7841f00c61cbc1698eb71752178c7cc870100ee0b9c1e5857880ef3f6c0c5890116e211a463d8819166501d634d86f300b6200c400882905760f6c577821d16e1018e78a868f174e178c5d4830723b500ce7ed8fd303ea16bc24a8901091a00cc70b90a7174e13e407080c509b6115c5d4405b8b4e2e8a02ccf150a664122027c59f120d012611d804580222cca021c6a70d561ab45d585c3175100de34f83dd083e10bc5c08ba70cb208ec87c88070f4208641c48b710dba0cdc2d3859b006a28e43f78b9a806b01dc20f842f097e2e045d385070cb208fc13383d517522eac1698f5e805f2e8c57789010422082401780771cf6151420f842f17022e9c2838659047608fc44983d517522eac169835c805f2bbc5b881bd0422042c0e0802f174e10bc01a84ca805f2e8c1eb86f70d4608ec10c879f0f42203c388859b1736148c2cb849510f22eaa013c0011745006624a8033002705c488081e8800b0f1c1bd40018022004c000814d000a02a400c820f11b5006600080050152018400c814d003e04d40c2401980c60012000c02704ee001405b8001277e26bc9a98d5c8003009c00280b3000225444a183110031009e002814d20f6007c011802121b202dc05980de8033158c49a4013800a00640098011004d004e0028013277e02dc05a8112804f009c01783b50762216a017c881075e2382013c89b10aa0ecc4584019800a1f5c00f80230042436405b80b310d614842de90a080270044000800511b20014000887707662542002c011006e004c0028043004e00bc0a685df0032181441182b7253a1c149ca85b501fa112c85082df009e02f42568395263100de01780050026010c94e8027235e1bb40a685df0c061c1401b840b26d9010e0138043008a442401380050032004c01785db00b2053438285b50a56112c93f90a1009e13b402487e3093a2db498c404fa64207d41898074808b004c00c802f000a009c30086e109a1010e0138670805f004c01780430bb6013c3014043804e004c00280790fad00be3eb80050032004c013807d2212011402c86710bb61c1493c8541024600ac225927f112200bc46e81dd00861f8c02d8645087a4d4c18c81c70801016e13e91b116ce0e7a017c70500b600bc3228e4309de1cb443284a280b709f4398820d1bf6035c02d4045811243fc880803509c602bc1af82110ede011494481230146147203ec013004e19c42ed804f9c72101c3eb40498a5649fc2af84ed0b79010e02c802b0786112424b821e806f1ef403e4019800a004c0218037010a00640098049011614ac225936c803300dc0218013000a021401b870500860014009802701060064024814d1aba19c409083292562255403f81350c06102c7f782650ad6013c9d5817e8093010c3eb403780860014009802701021f5c05c8081006e12cc04085db011614ac22584fb08d2012422790a100c216f410581888117176c3de8890806f176c01b8890810319c491b85e90101021668e8058809f0fe40274083a0e20a0405783571239020694e802a80ff1ef4218805900fb00ac0a287c923560e9a021c0050026009c02180790bb614843f880f521b501e6338929d256e) (q (ReplayFast.packedGroup 6 0x2947958de30126036c0bc841f02ee040c077885100260262081cf73085e0004474842d01ee1fac0528f2b02f200ac114822d018a040c04bcfb9012e2194914808d0b19040e7b9842f000223a40ac842d01ee1fac0528f2b11721b9c290851f00d603b4290842f01b6378c20f85551b7e004c33c8098814b1b9c00081770a4202b40f8814b014a040600490a881ff03ec02d40fd9bc6007201cc07f011e034c01c40cd9fea033207dc0a31bc601e207cc521234503d635986ff007249d44204065802219cc287806504ba34ea074cde30145038e07180e900d50346068908a81e7004c06f4097812e1a2a02bc0c7104a015a052c81926990266052809d0132080c05d40f1856201fa076c5770b7903ae2bb84a480d7165c03540e9893a01aa073c5b900d503962dd806a81c714bc03540578d26371a011c4e300ad003e011800e8103020414140e18e0204ea05ac0010169005637b8015188500de01b8507004d029e00080a70b4e0252016c02d006d017605e823b017d00a629091f8801f00a400740318062017201dc03100750056018801480a300c4028401b8062006a024c031009101fe018807e80eb00c403a40df80620e82013c031004d016e018805a81bb00c419540db806206e206cc03106a1035e018816a81ab00c412940d380620a52068c03101d9033e0188930819b00c447040c98062225a060c031118902fe0188b0a817b00c45a840bb8062282205cc03114a502de0188a68816b00c459940ab80622322053c031174502960188ab2814300c456f409d806229ea04dc031145102660188a8c812b00c451c409180624b52047c0310131023620a82ce81133b8c6e88ec4805f00bc01b4031800200c2043c59100d5018e8a7806a80bb00045d3403f815e02d2019c41108650076053801c8063004404382fb014a00fc37880370ada018c064805d017a26c45c285ab146a143c01880330a061a741ef809319aa0c343338b9e810f198401b403f806e00fc2b68b9c81070d8c200408181060db203ec653006d01be32c803680771a9c356803a80db140c01b406b800209ac5cd406988c200da033c473006d0196040806e80c715b42b3808c80b3091413682c8808b0b1c200400b80163952021c1fd0d723dd427480d30d2900ee9c6807e802700ec1d8801280770a24008800107c20112009c001174600041d789b706fa00ec03180010026378c51c4013808600045d183df0b4e01645d382390cbe021c5d5801302fa2e2202ccff7023e0a240008ba30b4e0f7c02186f710d6016403283fb0cca141c05b8055200e2e24287842d170e040c01a86e105550196021800117461bdc2918aef200e256420f8c33171101660d7853500022e8c02186f71fee401c085811f083e0164217842d171214048528aef0b52017c1f340598b4e0f7c144804300022e9c32f823900cd00ee144800107c200dc02c828900ca01a400080450cca01ac01d807d147100ee28386f707be00ea035c00100aa2f6201dc59b1712407c34e8bab21160c34353807f0e0200ea034c59b051200040408ba70086011432f82390ac22e546f18a3907be019c4d28de880cf02040228001174e1a6c0cc40658002023c5d1405980022e6c1d88011165900c6127803080af486c250405180022e2200ec0a50175006e3558a6c802b2d44514807b15bd002e0058069000200fc47b88ef002a029442f801b0062239c2b388ec8037004446580690de2019c0358233049e22d434f83dd06121e34388859b11e500560088088801700440008089000201a401f80590036247c47b8015077a0a24294800b11f217740bd801d11d6110c47988b50b4a0f7402b400b80d2194437e800b01360274036806b0d26471405083e90eee098a00dc069002a000401f86f100ca01ac294870111ee003433c86670bb608cc36f9237116a23ac0288889048e006a02cc011017a01a42b68036802b000400888cb00d2000401f806d00ce01ac47b88e3232e0f5c3d8878b101e1cac4a288f9002a247c00686790cce016422187691169005647b8069006e00542b388eb00aa23b2044c89d00d200041d888ca809703040254069800223fa02fd3bf006a0cc4015404d881610ca00cc55d08ee1562004cfdf00be000400c812d0a4214f40268123018223a43808089266a0024253405f809a00046f180690a42017c29e80190246030413a89dd0dce02542be8669106a0244067850f01aa427204ac0010a4214f402688e900aa283c12480770b19022600085210e02317c068837a809b0064290853d1bc601a402f812d000201342929335085a102c380857d0cd2305a026c001003223a4290853d025a048c6f1802b009a20bc833833501720a9c048404d8e0214840348123000223a4015853d011205dc02640898e0214840348123000223a4015853d01120824026c585009902260348123000223a40158095162242fc04487e301990256380852102460004474802b0a7a02ac6e18413012902ae290806902460004474802b0e5a14f46ef8dd3012b384c026cf45253a131433840198a4214f409180691bc6000439687dd00321ed40458f2d07de4aec92740198a4214f420f8de300be048c0118525085a102c4ee86e70e02049c00c86690aba139c026405f9be6017c06d81cc80d33f7c0e081c51bc6000406780ab0801) (ReplayFast.packedGroup 5 0x37ac04980ab00e202a49df80cf0192144c035808f00f601b42408cd2800716dc0518f73085a047c00880e90006148400386e712ca011c96484f10026454c9e7802b045a0c6c33c800c8027000c051800712ca011c27885211ee610b437392c909be047c0c3820b0426021421693cf078a3c340158279207a08b404b40078006028c06d850f1ee610b426f811f01d2148400381870416084c1158013002a4f3c062802b007e162c786903d0b1a48a402c401589ea13c42768fd501a6013a009cf73085a047c290918d08263ccc6328087067a034c6c28d1b0afe3622003c0030146137c06d850f1ee610b420f811f002203a405380011be6454c00980b11bd6018403b805b01b2005400c855d2722001c632823105a600e200cc5210b5e13d407384f109da0a3c7ea88390ff6023c3ed8845018e01d2009d15301b63dcc216841f0022148400c93cf0056004c0108205063a0262010c4df02ea19e48cc8605008a0afc0fb87950461000e07d800301ee00042908f73085a00849df802b0f6e041c175822b010209b402040218002000c013802501ee023c01085e10fd601c401e40218002000c0138f73085a052c0bc802501ee148401080710f6e1b7c11585510aa60cf4250802309de034c06d804f9afa01a46484021811e000400180271ee610b40bc812b014e009407b8521007a00841bb857b011608ac2a8855300b6024c0ca807f00c603ac028807300a6013c04d4073817a1bdc07a4053890201ec6278069199d0146050804f017d00f67b9842d0a4229c43e38073019e03240358481007a0754055403d819a1bdc029402781ee4824796917b025d009607b879d0fd63f62006c41f1732036c00a801300a2009c04e88ad0175000e00088e901ee14847b9842f085a00ac001838d007a378c0bc800d0106024c115807f0b1a19c403e80d30d72336401280de81074a745868670801b000c7b9842f071a00f46f180dd014e03dc216808303aa02d402f800d05a61bdc0488038810700040bb80831ca20ce2041cf73085e0364001838d007a378c04980dd014e05e4041808d059a0d2c3238b9901b600547fe4083885e00f46f18f8d0296000447480f70fd610b4015822704e209b402080c50d7214ec2a8855300c603ac5cc84f6807b00040bb80f724123cac09780ad0201000e2908f73085e000447480f7085a00ac37387eb014a3cac6f1803d1ee610bc06d8b99000223a40ac842d01ee1fac0528f2b1bc603740538179005608a411681770126005407780c301622dbc04180d9059a191c333804101a6000c01c80d119ae0c0469e40ef9ee610bc5cc800111d2056421680f70fd6))) (q (ReplayFast.packedGroup 4 0x425445f8013011e153c06e87b705c60f341fd80b280274254172861d063612fc347400d800a000c008801d1bc6029c7b9841f006203fc2a7808f20fe22fc29086f301aa1ca403f87012116419c01d4007814e00c407f80491bcd00160518f730022107c6f1800b000e0012005c00301ad001e001803101fe037489c8267011d001620f8de3014e00340018005002a005c01440059bc6029c20f80030062153c04793371e8a1bcc00085210b5e00146f3885d05621b6c03f82ff0e02317c00b855b06f6052c89c867301da01741448ffd2116133485180cb060a027c19380c1031e002a002c0031e8a4d3c6f1800101ca039c7ef800701c6004c7c6855102ee44e40198065000a215a00bc0030099005607880308027000c00380e10cd1003600185211a76028c6f18fdf1ee614d4053804d083e35ec0348c8f02f20a3c018807f0ba21a6c42e83810169001e07c80039fbe028c00185211bc6015408f8f73083e10b40038249006a017c3e38071002e033c047806b00da015a003c5210006378c02a811f1ee610b400385ff0c0204ac04989171ce2003403080af016208ac5fa86c100fe034c03e80f319b100360018f730c0204ac2908de300aa047c2168007122e024c115807f00fa03cc629806700d233547bb8cd0800f091412789a10f8e) (q (ReplayFast.packedGroup 3 0x107c1ad80110012029c119800300624f5c45f800b0bf61ffc40e8de7016a03741ef804b017202dc00d82ee8003148429f8005000600440aa836b001a19cc05a80090062000423a8225044608840d9800f005e107c003808f0d16010c016400f80220222006c0110006035400282330062148407f80151bc6029c79b870102c201fa003c0a70a9e0f7c04a4005806e0044007800d000a00547b984c11ee6107c7ef80a7000600c468088bf000e0c6c00982e3011e03742a740079ee6107c001800101aa001a00ac0030039003e2878004801b000c07e400580060014008801d1ee6007c20f8de3001e029c7ef8031001a) (ReplayFast.packedGroup 0 0xf2000c018806f01463dcc002800d000209047ef811f0f8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35704 : (runProg 6 (evenMask 217) (s35704,get4 s35704 0) p35704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h32 h44 h56 h63 h64 h66 h94 h96 h100 h107 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35704 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z762,Z4910,Z762,Z762⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5733 u112 112),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,Z2602⟩,⟨⟨Z270,(R Z4044 u124 124),Z270,Z270⟩,⟨Z966,(R Z5076 u100 100),Z966,Z966⟩,⟨Z1879,Z6857,Z1879,Z1879⟩,Z2757⟩,⟨⟨(R u65 Z427 65),(R (R Z4364 u27 27) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1082,(R (R Z5256 u100 100) u124 124),Z1082,Z1082⟩,⟨Z2041,Z7267,Z2041,Z2041⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z594 u108 108),(R Z4769 u27 27),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u28 Z1299 28),(R (R (R Z5452 u27 27) u100 100) u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2316 u61 61),Z7834,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4941,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R Z5777 u124 124),Z1723,Z1723⟩,Z2644⟩,⟨⟨(R u7 Z314 7),(R Z4143 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z982,(R (R Z5131 u100 100) u112 112),Z982,Z982⟩,⟨Z1920,Z6890,Z1920,Z1920⟩,(R u62 Z2789 62)⟩,⟨⟨Z472,(R Z4496 u100 100),Z472,Z472⟩,⟨(R u7 Z1132 7),(R Z5301 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7466,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3321⟩,⟨⟨Z635,Z4793,Z635,Z635⟩,⟨Z1387,(R (R Z5490 u27 27) u112 112),Z1387,Z1387⟩,(R u62 Z2358 62),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z891,(R Z4991 u100 100),Z891,Z891⟩,⟨(R Z1789 u43 43),Z6029,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2663⟩,⟨⟨(R u71 Z331 71),Z4236,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1008,(R Z5165 u112 112),Z1008,Z1008⟩,⟨Z1963,Z6943,Z1963,Z1963⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4644 u124 124),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u71 Z1171 71),(R Z5353 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7576,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3385⟩,⟨⟨Z679,(R Z4839 u100 100),Z679,Z679⟩,⟨(R Z1469 u61 61),(R (R Z5656 u100 100) u112 112),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u44 Z2459 44),Z3642⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z3992 u27 27),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z924,(R Z5034 u124 124),Z924,Z924⟩,⟨(R u44 Z1827 44),Z6791,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u56 Z2683 56)⟩,⟨⟨(R u71 Z364 71),(R Z4308 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1053,(R Z5208 u27 27),Z1053,Z1053⟩,⟨(R u7 Z1997 7),Z7062,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u28 Z554 28),(R Z4736 u27 27),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1225 96),(R Z5398 u112 112),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u44 Z2253 44),Z7681,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3451⟩,⟨⟨(R u7 Z720 7),Z4864,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1520 62),(R (R Z5689 u100 100) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u121 Z2542 121),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3784,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z787 96),(R Z4919 u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u1 Z1672 1),Z5743,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨Z293,(R Z4063 u27 27),Z293,Z293⟩,⟨Z970,Z5082,Z970,Z970⟩,⟨Z1897,Z6867,Z1897,Z1897⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z436,(R Z4416 u124 124),Z436,Z436⟩,⟨Z1101,Z5264,Z1101,Z1101⟩,⟨(R u56 Z2049 56),Z7281,(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u44 (R u28 Z3091 28) 44)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4776,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1313,(R (R Z5462 u27 27) u124 124),Z1313,Z1313⟩,⟨Z2332,Z7847,Z2332,Z2332⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4950 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z5819 u112 112),Z1743,Z1743⟩,Z2648⟩,⟨⟨(R u71 Z318 71),Z4176,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z986,(R (R Z5136 u100 100) u124 124),Z986,Z986⟩,⟨Z1924,Z6895,Z1924,Z1924⟩,(R u56 Z2826 56)⟩,⟨⟨Z479,Z4524,Z479,Z479⟩,⟨(R u7 Z1141 7),(R (R Z5315 u27 27) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7490,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3328⟩,⟨⟨Z647,(R (R Z4801 u27 27) u100 100),Z647,Z647⟩,⟨(R Z1391 u92 92),(R (R Z5501 u27 27) u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u62 Z2365 62),Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,(R Z4997 u100 100),Z897,Z897⟩,⟨Z1803,Z6681,Z1803,Z1803⟩,(R u56 Z2667 56)⟩,⟨⟨(R u7 Z336 7),(R Z4248 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1017 u92 92),(R Z5173 u112 112),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6976,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u56 Z2888 56)⟩,⟨⟨Z525,(R (R Z4666 u112 112) u124 124),Z525,Z525⟩,⟨Z1177,(R Z5359 u100 100),Z1177,Z1177⟩,⟨(R u107 Z2228 107),Z7616,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3422⟩,⟨⟨(R Z699 u94 94),(R Z4844 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1487,(R (R Z5661 u100 100) u124 124),Z1487,Z1487⟩,Z2469,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4008,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u27 27),(R (R Z5040 u112 112) u124 124),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1831,Z6806,Z1831,Z1831⟩,(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨⟨(R u71 Z368 71),(R (R Z4324 u27 27) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1060,(R Z5214 u27 27),Z1060,Z1060⟩,⟨(R u71 Z2013 71),Z7079,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z560 28),Z4751,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1265 121),(R Z5406 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2257 44),Z7732,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3471⟩,⟨⟨(R u71 Z733 71),(R Z4883 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5696 u100 100) u124 124),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u121 Z2550 121),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u96 Z798 96),(R Z4925 u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1695 65),Z5762,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2620⟩,⟨⟨Z297,(R Z4095 u112 112),Z297,Z297⟩,⟨Z974,(R Z5092 u27 27),Z974,Z974⟩,⟨Z1902,Z6877,Z1902,Z1902⟩,(R Z2771 u125 125)⟩,⟨⟨Z452,(R Z4476 u100 100),Z452,Z452⟩,⟨Z1108,Z5273,Z1108,Z1108⟩,⟨(R (R Z2078 u100 100) u112 112),Z7308,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z609,(R Z4782 u124 124),Z609,Z609⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5468 u27 27),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R Z2342 u110 110) u125 125),Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,(R Z4956 u27 27),Z859,Z859⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5833 u124 124),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,Z2655⟩,⟨⟨(R u71 Z322 71),(R Z4184 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z990 28),Z5144,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1937,Z6900,Z1937,Z1937⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨(R Z488 u66 66),(R Z4548 u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u7 Z1148 7),(R Z5321 u27 27),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z7510,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨Z653,(R (R Z4806 u27 27) u112 112),Z653,Z653⟩,⟨(R u28 Z1409 28),(R (R Z5530 u100 100) u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u63 Z2404 63),Z3594⟩⟩,⟨⟨⟨Z162,Z3978,Z162,Z162⟩,⟨Z905,Z5006,Z905,Z905⟩,⟨Z1819,Z6726,Z1819,Z1819⟩,(R u56 Z2671 56)⟩,⟨⟨(R u7 Z340 7),(R Z4268 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1022 u92 92),(R Z5185 u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1984 7),Z7020,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u107 Z535 107),(R Z4688 u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u56 Z1198 56),(R Z5371 u124 124),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u107 Z2234 107),Z7640,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3428⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4851,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5667 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2509 57),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4022 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z947,Z5059,Z947,Z947⟩,⟨(R u44 Z1835 44),Z6813,(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,⟨⟨Z387,(R (R Z4342 u27 27) u112 112),Z387,Z387⟩,⟨Z1073,(R Z5233 u124 124),Z1073,Z1073⟩,⟨(R u71 Z2021 71),Z7144,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u44 Z564 44),(R Z4756 u100 100),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u121 Z1274 121),(R (R Z5429 u27 27) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2261 44),Z7801,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3495⟩,⟨⟨(R u71 Z742 71),Z4890,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1584 96),Z5709,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2570,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4935 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5769 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2635⟩,⟨⟨(R u7 Z306 7),Z4124,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z978 28),(R Z5113 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1909,Z6886,Z1909,Z1909⟩,(R u62 Z2781 62)⟩,⟨⟨Z459,(R (R Z4488 u100 100) u112 112),Z459,Z459⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5293 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7390,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z628,Z4788,Z628,Z628⟩,⟨Z1381,(R Z5484 u27 27),Z1381,Z1381⟩,(R Z2347 u125 125),Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z879,(R (R Z4964 u27 27) u124 124),Z879,Z879⟩,⟨Z1765,(R (R Z5848 u112 112) u124 124),Z1765,Z1765⟩,Z2659⟩,⟨⟨(R u71 Z327 71),Z4200,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1000,Z5151,Z1000,Z1000⟩,⟨Z1949,Z6918,Z1949,Z1949⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨Z493,(R Z4583 u124 124),Z493,Z493⟩,⟨(R u71 Z1163 71),(R Z5333 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2161,Z7536,Z2161,Z2161⟩,Z3373⟩,⟨⟨Z675,Z4815,Z675,Z675⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R Z5570 u112 112) u124 124),(R (R u28 (R Z1417 u27 27) 28) u32 32),(R (R u28 (R Z1417 u27 27) 28) u32 32)⟩,(R u107 Z2438 107),Z3610⟩⟩,⟨⟨⟨Z166,Z3986,Z166,Z166⟩,⟨(R Z914 u66 66),Z5015,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u44 Z1823 44),Z6736,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u56 Z2678 56)⟩,⟨⟨(R u7 Z344 7),Z4292,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1044,Z5197,Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z7036,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u28 Z549 28),(R Z4713 u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 Z1213 96),(R Z5380 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R u107 Z2238 107) u108 108),Z7671,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3445⟩,⟨⟨(R u7 Z713 7),(R Z4857 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1509 62),(R Z5683 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u57 Z2518 57),Z3675⟩⟩,⟨⟨⟨Z263,Z4032,Z263,Z263⟩,⟨Z956,Z5069,Z956,Z956⟩,⟨Z1841,Z6834,Z1841,Z1841⟩,(R Z2740 u61 61)⟩,⟨⟨(R u65 Z418 65),(R Z4355 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1077,(R (R Z5251 u100 100) u112 112),Z1077,Z1077⟩,⟨Z2030,Z7172,Z2030,Z2030⟩,Z3018⟩,⟨⟨Z574,Z4763,Z574,Z574⟩,⟨(R u121 Z1280 121),(R (R (R Z5447 u27 27) u100 100) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2297,Z7821,Z2297,Z2297⟩,Z3503⟩,⟨⟨(R u71 Z749 71),Z4904,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u96 Z1640 96),(R Z5725 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2585,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,Z4911,Z771,Z771⟩,⟨Z1659,(R Z5734 u112 112),Z1659,Z1659⟩,(R (R Z2607 u118 118) u122 122)⟩,⟨⟨Z287,Z4052,Z287,Z287⟩,⟨Z967,Z5077,Z967,Z967⟩,⟨Z1893,Z6858,Z1893,Z1893⟩,Z2758⟩,⟨⟨(R u65 Z428 65),(R Z4376 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1087,Z5258,Z1087,Z1087⟩,⟨(R u56 Z2042 56),Z7270,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4770,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u28 Z1300 28),(R Z5454 u27 27),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2318 u61 61),Z7835,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),Z4942,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R Z5781 u124 124),Z1724,Z1724⟩,Z2645⟩,⟨⟨(R u7 Z315 7),(R Z4144 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z983,(R Z5132 u100 100),Z983,Z983⟩,⟨Z1921,Z6892,Z1921,Z1921⟩,(R u62 Z2790 62)⟩,⟨⟨Z473,(R Z4500 u100 100),Z473,Z473⟩,⟨(R u7 Z1135 7),(R Z5305 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z7472,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3322⟩,⟨⟨Z641,Z4794,Z641,Z641⟩,⟨(R Z1388 u92 92),(R (R (R Z5492 u27 27) u112 112) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u62 Z2360 62),Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,(R Z4992 u100 100),Z892,Z892⟩,⟨(R Z1790 u43 43),Z6081,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2664⟩,⟨⟨(R u71 Z332 71),Z4240,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1009,Z5167,Z1009,Z1009⟩,⟨(R (R Z1971 u110 110) u118 118),Z6954,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R Z2877 u127 127)⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4652 u112 112),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u71 Z1172 71),(R (R Z5356 u100 100) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7583,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3386⟩,⟨⟨Z680,(R Z4841 u100 100),Z680,Z680⟩,⟨(R Z1470 u61 61),(R Z5657 u100 100),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u44 Z2461 44),Z3644⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3996,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R Z938 u27 27),(R Z5036 u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1828,Z6793,Z1828,Z1828⟩,(R u56 Z2684 56)⟩,⟨⟨(R u71 Z365 71),(R Z4315 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1054,(R (R Z5210 u27 27) u100 100),Z1054,Z1054⟩,⟨(R u71 Z2007 71),Z7067,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u44 Z555 44),(R Z4739 u100 100),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1231 u120 120),(R Z5399 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u44 Z2254 44),Z7687,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3456⟩,⟨⟨(R u7 Z722 7),(R Z4866 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1553,Z1553⟩,(R u121 Z2544 121),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z790 96),Z4921,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1689 65),(R Z5745 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2612 u118 118) u122 122)⟩,⟨⟨(R Z294 u66 66),(R Z4076 u100 100),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z971,Z5083,Z971,Z971⟩,⟨Z1898,Z6869,Z1898,Z1898⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z440,(R Z4469 u100 100),Z440,Z440⟩,⟨Z1102,(R Z5266 u124 124),Z1102,Z1102⟩,⟨(R u56 Z2050 56),Z7285,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u62 Z3191 62)⟩,⟨⟨Z599,(R Z4777 u112 112),Z599,Z599⟩,⟨Z1322,(R Z5465 u27 27),Z1322,Z1322⟩,⟨Z2334,Z7848,Z2334,Z2334⟩,Z3531⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3854,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z853 65),(R Z4952 u27 27),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,(R (R Z5821 u112 112) u124 124),Z1744,Z1744⟩,Z2649⟩,⟨⟨(R u71 Z319 71),(R Z4181 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z987 28),Z5138,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1925,Z6896,Z1925,Z1925⟩,(R u63 (R u56 Z2827 56) 63)⟩,⟨⟨Z482,(R Z4528 u112 112),Z482,Z482⟩,⟨(R u7 Z1143 7),(R Z5317 u27 27),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7499,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3335⟩,⟨⟨Z649,(R Z4802 u27 27),Z649,Z649⟩,⟨(R Z1392 u92 92),(R (R Z5504 u27 27) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u62 Z2367 62),Z3586⟩⟩,⟨⟨⟨Z141,(R Z3927 u100 100),Z141,Z141⟩,⟨Z899,(R (R Z5000 u100 100) u124 124),Z899,Z899⟩,⟨(R u107 Z1805 107),Z6713,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2668⟩,⟨⟨(R u7 Z337 7),(R Z4255 u27 27),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1018 u92 92),(R (R Z5176 u112 112) u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6980,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u56 Z2897 56)⟩,⟨⟨(R u107 Z526 107),(R (R Z4667 u112 112) u124 124),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1182,(R (R Z5361 u100 100) u124 124),Z1182,Z1182⟩,⟨(R u107 Z2230 107),Z7621,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3424⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4845 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1490,(R Z5664 u100 100),Z1490,Z1490⟩,(R u44 Z2472 44),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4012,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z943 u27 27),(R Z5049 u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u44 Z1832 44),Z6807,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R (R Z2714 u120 120) u124 124)⟩,⟨⟨(R u71 Z369 71),(R Z4327 u27 27),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1067,(R (R Z5215 u27 27) u112 112),Z1067,Z1067⟩,⟨(R u71 Z2016 71),Z7081,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u44 Z561 44),Z4752,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u121 Z1268 121),(R Z5410 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2258 44),Z7780,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3472⟩,⟨⟨(R u71 Z736 71),(R Z4884 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 Z1580 96),(R Z5698 u100 100),(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u121 Z2551 121),Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z801 96),Z4927,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u65 Z1698 65),Z5764,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623⟩,⟨⟨(R Z298 u66 66),(R Z4096 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u28 Z975 28),(R (R Z5095 u27 27) u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1903,Z6883,Z1903,Z1903⟩,(R u62 (R u56 Z2774 56) 62)⟩,⟨⟨Z453,(R Z4481 u100 100),Z453,Z453⟩,⟨Z1114,(R Z5275 u124 124),Z1114,Z1114⟩,⟨(R (R Z2079 u100 100) u120 120),Z7309,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u63 Z3231 63)⟩,⟨⟨Z615,(R Z4784 u27 27),Z615,Z615⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5469 u27 27),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2344 u110 110) u125 125),Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R Z4958 u27 27),Z864,Z864⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5839 u112 112),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,Z2656⟩,⟨⟨(R u71 Z324 71),Z4192,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z993,(R Z5146 u124 124),Z993,Z993⟩,⟨Z1942,Z6909,Z1942,Z1942⟩,(R u63 Z2836 63)⟩,⟨⟨(R Z490 u66 66),(R Z4562 u112 112),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u7 Z1149 7),(R (R Z5325 u27 27) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2147 44),Z7519,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3355⟩,⟨⟨Z654,(R Z4807 u27 27),Z654,Z654⟩,⟨(R u28 Z1410 28),(R Z5544 u112 112),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u63 Z2409 63),Z3596⟩⟩,⟨⟨⟨Z163,Z3979,Z163,Z163⟩,⟨Z908,(R Z5010 u124 124),Z908,Z908⟩,⟨(R u44 Z1820 44),Z6729,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u56 Z2672 56)⟩,⟨⟨(R u7 Z341 7),Z4276,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1023,(R Z5188 u124 124),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z7022,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u56 Z2904 56) u64 64)⟩,⟨⟨(R u107 Z538 107),Z4696,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1203 u32 32),Z5374,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2235 107),Z7641,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3430⟩,⟨⟨Z705,(R Z4852 u112 112),Z705,Z705⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5668 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u57 Z2512 57),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4023 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z948,(R Z5061 u100 100),Z948,Z948⟩,⟨(R u44 Z1836 44),Z6816,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,⟨⟨(R u1 Z389 1),(R (R Z4343 u27 27) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1074,(R Z5247 u100 100),Z1074,Z1074⟩,⟨(R u71 Z2022 71),Z7158,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u44 (R u28 Z565 28) 44),Z4758,(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R u121 Z1276 121),(R (R Z5443 u27 27) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2262 44),Z7806,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3498⟩,⟨⟨(R u71 Z745 71),(R Z4892 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1585 96),(R Z5710 u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2576,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z4937 u27 27),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z5770 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2640⟩,⟨⟨(R u7 Z308 7),Z4128,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z979 28),(R Z5127 u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1911,Z6887,Z1911,Z1911⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨Z467,(R Z4492 u100 100),Z467,Z467⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5294 u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2083,Z7391,Z2083,Z2083⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z629,Z4789,Z629,Z629⟩,⟨Z1384,(R (R Z5486 u27 27) u124 124),Z1384,Z1384⟩,(R u62 Z2351 62),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R Z4972 u112 112),Z882,Z882⟩,⟨Z1771,(R Z5855 u124 124),Z1771,Z1771⟩,Z2660⟩,⟨⟨(R u71 Z328 71),(R Z4208 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1002,Z5152,Z1002,Z1002⟩,⟨Z1950,Z6920,Z1950,Z1950⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R Z514 u27 27),(R Z4584 u124 124),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u71 Z1165 71),Z5334,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z7559,Z2171,Z2171⟩,Z3375⟩,⟨⟨Z676,(R Z4819 u112 112),Z676,Z676⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u32 32),(R Z5582 u124 124),(R (R u28 (R Z1419 u27 27) 28) u32 32),(R (R u28 (R Z1419 u27 27) 28) u32 32)⟩,(R u107 Z2440 107),Z3611⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,⟨(R Z915 u66 66),(R Z5019 u124 124),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1824,Z6747,Z1824,Z1824⟩,(R u56 Z2679 56)⟩,⟨⟨(R u71 Z361 71),Z4296,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1046,Z5198,Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z7038,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z551,(R Z4716 u124 124),Z551,Z551⟩,⟨(R u96 Z1219 96),(R Z5390 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R u107 Z2239 107) u108 108),Z7673,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3446⟩,⟨⟨(R u7 Z714 7),(R Z4861 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1510 62),(R (R Z5685 u100 100) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u121 Z2535 121),Z3677⟩⟩,⟨⟨⟨Z267,Z4033,Z267,Z267⟩,⟨Z958,(R Z5071 u124 124),Z958,Z958⟩,⟨Z1871,Z6837,Z1871,Z1871⟩,(R Z2741 u61 61)⟩,⟨⟨(R u65 Z421 65),(R (R Z4361 u27 27) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1078,(R Z5252 u100 100),Z1078,Z1078⟩,⟨Z2035,Z7200,Z2035,Z2035⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z577,Z4764,Z577,Z577⟩,⟨Z1282,(R (R Z5448 u27 27) u100 100),Z1282,Z1282⟩,⟨Z2299,Z7825,Z2299,Z2299⟩,Z3505⟩,⟨⟨(R u71 Z751 71),Z4905,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5728,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,Z2586,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z779 u32 32),(R Z4914 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1663 1),(R (R Z5736 u112 112) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2608 u118 118) u122 122)⟩,⟨⟨Z288,Z4056,Z288,Z288⟩,⟨Z968,Z5078,Z968,Z968⟩,⟨Z1894,Z6861,Z1894,Z1894⟩,Z2761⟩,⟨⟨(R u65 Z430 65),Z4392,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1088,(R Z5261 u112 112),Z1088,Z1088⟩,⟨(R u56 Z2044 56),Z7276,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4772 u100 100),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u28 Z1302 28),(R (R Z5457 u27 27) u112 112),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2319 u61 61),Z7836,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4945 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R Z5784 u124 124),Z1726,Z1726⟩,Z2646⟩,⟨⟨(R u7 Z316 7),Z4148,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z984 28),(R Z5133 u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1922,Z6893,Z1922,Z1922⟩,(R u62 Z2792 62)⟩,⟨⟨Z476,(R (R Z4506 u100 100) u124 124),Z476,Z476⟩,⟨(R u7 Z1137 7),(R Z5308 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z7474,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3326⟩,⟨⟨Z644,Z4795,Z644,Z644⟩,⟨(R Z1389 u92 92),(R Z5495 u27 27),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u62 Z2362 62),Z3582⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,(R (R Z4995 u100 100) u112 112),Z894,Z894⟩,⟨(R Z1791 u43 43),Z6449,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2665⟩,⟨⟨(R u71 Z333 71),(R Z4245 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1012,(R Z5170 u124 124),Z1012,Z1012⟩,⟨(R Z1973 u118 118),Z6956,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u56 Z2884 56)⟩,⟨⟨Z522,(R Z4655 u112 112),Z522,Z522⟩,⟨(R u71 Z1174 71),(R Z5357 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7586,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3388⟩,⟨⟨Z683,(R (R Z4842 u100 100) u112 112),Z683,Z683⟩,⟨(R Z1472 u61 61),(R Z5658 u100 100),(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2463,Z3645⟩⟩,⟨⟨⟨Z194,(R Z4002 u100 100),Z194,Z194⟩,⟨Z940,(R Z5037 u112 112),Z940,Z940⟩,⟨(R u44 Z1829 44),Z6804,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u56 Z2685 56)⟩,⟨⟨(R u71 Z366 71),(R (R Z4322 u27 27) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1056,(R Z5211 u27 27),Z1056,Z1056⟩,⟨(R u71 Z2010 71),Z7070,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R Z4744 u112 112),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨Z1235,(R (R Z5401 u112 112) u124 124),Z1235,Z1235⟩,⟨(R u44 Z2255 44),Z7716,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3458⟩,⟨⟨(R u7 Z723 7),(R Z4876 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1568 63),(R Z5693 u100 100),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u121 Z2547 121),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z795,(R Z4922 u27 27),Z795,Z795⟩,⟨(R u65 Z1692 65),(R Z5748 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613⟩,⟨⟨(R Z295 u66 66),Z4084,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u28 Z972 28),(R Z5086 u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1899,Z6872,Z1899,Z1899⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z446,(R Z4472 u100 100),Z446,Z446⟩,⟨Z1103,Z5269,Z1103,Z1103⟩,⟨Z2052,Z7295,Z2052,Z2052⟩,(R u62 Z3192 62)⟩,⟨⟨Z602,Z4778,Z602,Z602⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5466 u27 27) u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2336,Z3534⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R Z4954 u27 27) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z5826 u124 124),Z1746,Z1746⟩,Z2651⟩,⟨⟨(R u71 Z320 71),(R Z4182 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z988 28),(R Z5141 u112 112),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1928,Z6898,Z1928,Z1928⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨Z485,Z4532,Z485,Z485⟩,⟨(R u7 Z1145 7),(R Z5319 u27 27),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7500,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3351⟩,⟨⟨Z651,(R Z4803 u27 27),Z651,Z651⟩,⟨Z1393,(R Z5522 u100 100),Z1393,Z1393⟩,(R u62 Z2368 62),Z3589⟩⟩,⟨⟨⟨Z160,Z3976,Z160,Z160⟩,⟨Z901,Z5002,Z901,Z901⟩,⟨(R u107 Z1808 107),Z6723,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2669⟩,⟨⟨(R u7 Z338 7),(R Z4256 u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1020 u92 92),Z5178,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1977,Z6990,Z1977,Z1977⟩,(R (R u56 Z2899 56) u64 64)⟩,⟨⟨(R u107 Z529 107),(R (R Z4668 u112 112) u124 124),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u56 Z1186 56),(R Z5366 u112 112),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u107 Z2232 107),Z7625,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3425⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4847 u100 100) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5665 u100 100) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R Z2478 u64 64),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4020,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z944,(R Z5052 u124 124),Z944,Z944⟩,⟨(R u44 Z1833 44),Z6811,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R (R Z2715 u100 100) u120 120)⟩,⟨⟨(R u71 Z370 71),(R Z4331 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1070,(R Z5218 u27 27),Z1070,Z1070⟩,⟨(R u71 Z2018 71),Z7094,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R Z4753 u27 27),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨(R u121 Z1270 121),(R Z5413 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2259 44),Z7789,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3473⟩,⟨⟨(R u71 Z739 71),(R Z4885 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1581 96),(R (R Z5700 u100 100) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2556,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z806 u112 112),(R Z4930 u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u65 Z1700 65),(R Z5766 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632⟩,⟨⟨(R u7 Z304 7),Z4104,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z976,(R Z5098 u27 27),Z976,Z976⟩,⟨Z1905,Z6884,Z1905,Z1905⟩,(R u62 Z2777 62)⟩,⟨⟨Z456,(R Z4484 u100 100),Z456,Z456⟩,⟨(R Z1123 u94 94),(R Z5290 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7383,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z620,Z4785,Z620,Z620⟩,⟨Z1378,(R (R Z5471 u27 27) u124 124),Z1378,Z1378⟩,(R (R Z2345 u110 110) u125 125),Z3548⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z875,(R (R Z4959 u27 27) u112 112),Z875,Z875⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5841 u112 112) u124 124),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,Z2657⟩,⟨⟨(R u71 Z325 71),(R Z4195 u27 27),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z997,Z5149,Z997,Z997⟩,⟨Z1945,Z6911,Z1945,Z1945⟩,Z2863⟩,⟨⟨(R Z491 u66 66),Z4568,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u71 Z1158 71),(R Z5328 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2149 44),Z7520,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3357⟩,⟨⟨Z657,(R Z4809 u27 27),Z657,Z657⟩,⟨(R u28 Z1414 28),(R Z5549 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u63 Z2411 63),Z3606⟩⟩,⟨⟨⟨Z164,Z3980,Z164,Z164⟩,⟨(R Z911 u66 66),Z5013,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1821,Z6731,Z1821,Z1821⟩,(R u56 Z2673 56)⟩,⟨⟨(R u7 Z342 7),Z4284,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1032,Z5194,Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z7029,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z540,(R Z4703 u124 124),Z540,Z540⟩,⟨Z1209,(R Z5375 u112 112),Z1209,Z1209⟩,⟨(R (R u107 Z2236 107) u108 108),Z7642,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3441⟩,⟨⟨(R u7 Z707 7),Z4853,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),(R (R Z5670 u100 100) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u57 Z2515 57),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4024 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z950,Z5063,Z950,Z950⟩,⟨Z1837,Z6817,Z1837,Z1837⟩,Z2719⟩,⟨⟨(R u1 Z398 1),(R (R Z4344 u27 27) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1075,(R Z5248 u100 100),Z1075,Z1075⟩,⟨(R u71 Z2023 71),Z7165,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u44 (R u28 Z566 28) 44),(R Z4761 u112 112),(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R u121 Z1277 121),(R (R Z5444 u27 27) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R Z2267 u43 43) 44),Z7810,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,Z3500⟩,⟨⟨(R u71 Z746 71),(R Z4896 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1591,Z5713,Z1591,Z1591⟩,Z2581,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4938,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R (R Z5772 u112 112) u124 124),Z1706,Z1706⟩,Z2642⟩,⟨⟨(R u7 Z309 7),(R Z4131 u27 27),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z980,(R Z5128 u100 100),Z980,Z980⟩,⟨Z1914,Z6888,Z1914,Z1914⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨Z469,(R Z4494 u100 100),Z469,Z469⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5296 u112 112) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z7396,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318⟩,⟨⟨Z631,Z4791,Z631,Z631⟩,⟨Z1385,(R (R Z5488 u27 27) u112 112),Z1385,Z1385⟩,(R u62 Z2354 62),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z4973,Z884,Z884⟩,⟨(R Z1787 u43 43),(R Z5858 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2661⟩,⟨⟨(R u71 Z329 71),(R Z4228 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1003,Z5153,Z1003,Z1003⟩,⟨Z1951,Z6934,Z1951,Z1951⟩,(R Z2874 u120 120)⟩,⟨⟨(R Z515 u43 43),(R Z4624 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u71 Z1167 71),(R Z5338 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7560,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3382⟩,⟨⟨Z677,(R Z4824 u124 124),Z677,Z677⟩,⟨Z1447,(R Z5653 u100 100),Z1447,Z1447⟩,(R (R Z2451 u112 112) u127 127),Z3613⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3990 u27 27),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z916 u66 66),(R Z5029 u112 112),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1825,Z6749,Z1825,Z1825⟩,Z2680⟩,⟨⟨(R u71 Z362 71),Z4300,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1047,(R Z5201 u112 112),Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z7041,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u28 Z552 28),Z4734,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1220,(R Z5395 u124 124),Z1220,Z1220⟩,⟨(R (R u107 Z2240 107) u108 108),Z7679,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3447⟩,⟨⟨(R u7 Z716 7),Z4862,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1518 62),(R (R Z5687 u100 100) u112 112),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u121 Z2538 121),Z3689⟩⟩,⟨⟨⟨Z268,Z4036,Z268,Z268⟩,⟨Z961,(R Z5073 u27 27),Z961,Z961⟩,⟨Z1873,Z6838,Z1873,Z1873⟩,(R Z2743 u61 61)⟩,⟨⟨(R u65 Z422 65),(R (R Z4362 u27 27) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1079,(R Z5253 u100 100),Z1079,Z1079⟩,⟨(R u56 Z2036 56),Z7237,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u57 Z3020 57)⟩,⟨⟨Z583,(R Z4766 u124 124),Z583,Z583⟩,⟨Z1288,(R (R Z5449 u27 27) u100 100),Z1288,Z1288⟩,⟨Z2304,Z7826,Z2304,Z2304⟩,Z3506⟩,⟨⟨Z754,Z4907,Z754,Z754⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5730 u124 124),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,Z2589,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u32 32),Z4917,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u1 Z1666 1),(R Z5741 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2610 u122 122)⟩,⟨⟨Z289,Z4060,Z289,Z289⟩,⟨Z969,(R Z5081 u112 112),Z969,Z969⟩,⟨Z1895,Z6864,Z1895,Z1895⟩,Z2764⟩,⟨⟨(R u65 Z431 65),Z4408,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1098,Z5262,Z1098,Z1098⟩,⟨(R u56 Z2047 56),Z7278,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u44 (R u28 Z3081 28) 44)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4773,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1305,(R Z5460 u27 27),Z1305,Z1305⟩,⟨(R Z2320 u61 61),Z7841,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4946,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z5817 u112 112),Z1729,Z1729⟩,Z2647⟩,⟨⟨(R u7 Z317 7),Z4168,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z985 28),(R Z5134 u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1923,Z6894,Z1923,Z1923⟩,Z2825⟩,⟨⟨Z478,(R (R Z4508 u100 100) u124 124),Z478,Z478⟩,⟨(R u7 Z1139 7),(R Z5313 u27 27),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z7481,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3327⟩,⟨⟨Z646,(R Z4797 u124 124),Z646,Z646⟩,⟨(R Z1390 u92 92),(R (R Z5497 u27 27) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u62 Z2364 62),Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,(R Z4996 u100 100),Z895,Z895⟩,⟨(R u107 Z1802 107),Z6473,(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2666⟩,⟨⟨Z334,(R Z4246 u124 124),Z334,Z334⟩,⟨Z1015,(R Z5172 u112 112),Z1015,Z1015⟩,⟨(R (R Z1974 u110 110) u118 118),Z6957,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u56 Z2885 56)⟩,⟨⟨(R u107 Z523 107),(R (R Z4665 u112 112) u124 124),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u71 Z1175 71),(R Z5358 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2226 107),Z7610,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3390⟩,⟨⟨Z689,(R Z4843 u100 100),Z689,Z689⟩,⟨Z1485,(R Z5659 u100 100),Z1485,Z1485⟩,(R u44 Z2465 44),Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4004 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u27 27),(R Z5038 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1830,Z6805,Z1830,Z1830⟩,Z2696⟩,⟨⟨(R u71 Z367 71),(R (R Z4323 u27 27) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1058,(R Z5212 u27 27),Z1058,Z1058⟩,⟨(R u71 Z2012 71),Z7076,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z558 28),(R Z4749 u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u57 Z1242 57),Z5404,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u44 Z2256 44),Z7725,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3469⟩,⟨⟨(R u7 Z725 7),(R Z4881 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1569 63),(R Z5694 u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u121 Z2548 121),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z796 96),Z4923,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1694 65),(R Z5761 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2619⟩,⟨⟨(R Z296 u66 66),(R Z4093 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z973,(R (R Z5090 u27 27) u100 100),Z973,Z973⟩,⟨Z1900,Z6876,Z1900,Z1900⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z450,(R Z4474 u100 100),Z450,Z450⟩,⟨Z1105,(R Z5270 u112 112),Z1105,Z1105⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7304,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u62 Z3193 62)⟩,⟨⟨Z603,Z4780,Z603,Z603⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5467 u27 27),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2339,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z4955 u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z5830 u124 124),Z1755,Z1755⟩,Z2652⟩,⟨⟨(R u71 Z321 71),(R Z4183 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z989,Z5142,Z989,Z989⟩,⟨Z1931,Z6899,Z1931,Z1931⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨(R Z487 u66 66),Z4540,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u7 Z1146 7),(R (R Z5320 u27 27) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z7509,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨Z652,(R Z4805 u27 27),Z652,Z652⟩,⟨(R u28 Z1408 28),(R (R Z5525 u100 100) u112 112),(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2401,Z3591⟩⟩,⟨⟨⟨Z161,Z3977,Z161,Z161⟩,⟨Z903,(R Z5005 u112 112),Z903,Z903⟩,⟨(R Z1814 u100 100),Z6725,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2670⟩,⟨⟨(R u7 Z339 7),Z4260,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1021 u92 92),(R Z5181 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1981 7),Z7016,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨Z531,Z4680,Z531,Z531⟩,⟨(R u56 Z1195 56),Z5367,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2233 107),Z7632,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3427⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4849,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5666 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2507,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4021 u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z945,Z5057,Z945,Z945⟩,⟨Z1834,Z6812,Z1834,Z1834⟩,(R (R Z2716 u100 100) u124 124)⟩,⟨⟨Z386,(R Z4339 u27 27),Z386,Z386⟩,⟨Z1072,(R (R Z5220 u27 27) u124 124),Z1072,Z1072⟩,⟨(R u71 Z2019 71),Z7127,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u28 Z563 28),Z4754,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1271 121),(R (R Z5419 u27 27) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2260 44),Z7798,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3489⟩,⟨⟨(R u71 Z740 71),(R (R Z4887 u112 112) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1582 96),(R (R Z5703 u100 100) u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2560,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3806,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,Z4933,Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5768 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2634⟩,⟨⟨(R u7 Z305 7),(R Z4116 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z977,(R (R Z5100 u27 27) u124 124),Z977,Z977⟩,⟨Z1908,Z6885,Z1908,Z1908⟩,(R u62 Z2780 62)⟩,⟨⟨Z457,(R (R Z4487 u100 100) u112 112),Z457,Z457⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5292 u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7387,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z625,(R Z4787 u100 100),Z625,Z625⟩,⟨Z1379,(R (R Z5481 u27 27) u112 112),Z1379,Z1379⟩,(R (R Z2346 u110 110) u125 125),Z3550⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z877,(R Z4962 u27 27),Z877,Z877⟩,⟨(R (R Z1764 u66 66) u100 100),(R (R Z5845 u112 112) u124 124),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2658⟩,⟨⟨(R u71 Z326 71),(R Z4196 u27 27),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z999,(R Z5150 u112 112),Z999,Z999⟩,⟨Z1948,Z6912,Z1948,Z1948⟩,Z2864⟩,⟨⟨(R Z492 u66 66),(R Z4581 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u71 Z1161 71),Z5329,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2151 44),Z7521,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3359⟩,⟨⟨Z663,(R (R Z4811 u27 27) u124 124),Z663,Z663⟩,⟨(R (R u28 (R Z1415 u27 27) 28) u32 32),(R Z5564 u124 124),(R (R u28 (R Z1415 u27 27) 28) u32 32),(R (R u28 (R Z1415 u27 27) 28) u32 32)⟩,(R Z2423 u43 43),Z3609⟩⟩,⟨⟨⟨Z165,Z3984,Z165,Z165⟩,⟨(R Z913 u66 66),(R Z5014 u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1822,Z6733,Z1822,Z1822⟩,(R u56 Z2677 56)⟩,⟨⟨(R u7 Z343 7),(R Z4288 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1038,(R Z5196 u100 100),Z1038,Z1038⟩,⟨(R u7 Z1990 7),Z7030,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z546,(R Z4704 u124 124),Z546,Z546⟩,⟨(R u96 Z1210 96),Z5378,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R u107 Z2237 107) u108 108),Z7665,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3443⟩,⟨⟨(R u7 Z710 7),Z4854,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1507 62),(R (R Z5680 u100 100) u112 112),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u57 Z2516 57),Z3671⟩⟩,⟨⟨⟨Z247,Z4028,Z247,Z247⟩,⟨Z952,(R Z5066 u112 112),Z952,Z952⟩,⟨(R u44 Z1838 44),Z6827,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2735⟩,⟨⟨(R u65 Z415 65),(R Z4347 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1076,(R Z5250 u100 100),Z1076,Z1076⟩,⟨Z2024,Z7171,Z2024,Z2024⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z573,Z4762,Z573,Z573⟩,⟨(R u121 Z1279 121),(R (R Z5446 u27 27) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z7817,Z2295,Z2295⟩,Z3501⟩,⟨⟨(R u71 Z748 71),(R Z4899 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),(R Z5715 u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2582,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4940 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5775,Z1712,Z1712⟩,Z2643⟩,⟨⟨(R u7 Z312 7),(R Z4141 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u28 Z981 28),(R Z5130 u100 100),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1919,Z6889,Z1919,Z1919⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨Z470,(R Z4495 u100 100),Z470,Z470⟩,⟨Z1129,Z5299,Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z7397,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3319⟩,⟨⟨Z632,(R Z4792 u112 112),Z632,Z632⟩,⟨Z1386,(R (R Z5489 u27 27) u112 112),Z1386,Z1386⟩,(R u62 Z2356 62),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z887,(R Z4977 u124 124),Z887,Z887⟩,⟨Z1788,(R Z5864 u124 124),Z1788,Z1788⟩,Z2662⟩,⟨⟨(R u71 Z330 71),Z4232,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1006,(R Z5155 u124 124),Z1006,Z1006⟩,⟨Z1957,Z6940,Z1957,Z1957⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4634,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u71 Z1169 71),(R Z5352 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7566,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3384⟩,⟨⟨Z678,(R Z4838 u100 100),Z678,Z678⟩,⟨Z1461,(R Z5655 u100 100),Z1461,Z1461⟩,(R u44 Z2455 44),Z3620⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z3991 u27 27),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z917,Z5032,Z917,Z917⟩,⟨(R u44 Z1826 44),Z6762,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2682⟩,⟨⟨(R u71 Z363 71),(R Z4306 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1049,(R Z5206 u124 124),Z1049,Z1049⟩,⟨(R u7 Z1996 7),Z7056,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u44 Z553 44),Z4735,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u96 Z1222 96),(R Z5397 u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u107 Z2241 107),Z7680,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3449⟩,⟨⟨(R u7 Z719 7),Z4863,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1519 62),(R (R Z5688 u100 100) u112 112),(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u121 Z2541 121),Z3691⟩⟩,⟨⟨⟨Z269,(R Z4042 u124 124),Z269,Z269⟩,⟨Z964,Z5074,Z964,Z964⟩,⟨Z1874,Z6856,Z1874,Z1874⟩,(R Z2744 u61 61)⟩,⟨⟨(R u65 Z424 65),(R (R Z4363 u27 27) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1081,(R Z5254 u100 100),Z1081,Z1081⟩,⟨(R u56 Z2038 56),Z7266,(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z593 u92 92),Z4768,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1290 28),(R (R Z5450 u27 27) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2310,Z7832,Z2310,Z2310⟩,Z3509⟩,⟨⟨Z758,(R Z4909 u100 100),Z758,Z758⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z5732 u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,Z2596,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35704 ok35704)
