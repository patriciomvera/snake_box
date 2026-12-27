import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s19764 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94564442865708) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 5460866824533992112136) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989319) (lf 1044943977952362558) (lf 6375989319) (lf 6375989319)) (lf 3227973)) (node (node (lf 1155085) (lf 6443139124) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 855785093397463048) (lf 4228243495) (lf 4228243495)) (lf 14967070927) (lf 105557411561483)) (node (node (lf 12013723795) (lf 1035933474257272896) (lf 12013723795) (lf 12013723795)) (node (lf 12684992669) (lf 7305649324896429572116) (lf 12684992669) (lf 12684992669)) (lf 15906480301) (lf 15705260043)) (node (node (lf 8117414155484147122316) (lf 1103478675124649996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026932878448541828) (lf 1044949473497317408) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3227913) (lf 1026906483659112476))) (node (node (node (lf 1335435) (lf 918828887621337132) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 7305577260705321746440) (lf 26940786663433) (lf 26940786663433)) (lf 53331750395977) (lf 3440993)) (node (node (lf 7527046286980976582794) (lf 128655344189494) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477613) (lf 8781587002582412951560) (lf 4362477613) (lf 4362477613)) (lf 15772475619) (lf 128654403534859)) (node (node (lf 1237139) (lf 14630715464) (lf 1237139) (lf 1237139)) (node (lf 7084410014100092207262) (lf 1044949472692011028) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 202317522141232) (lf 128653329760284)) (node (node (lf 14966841503) (lf 1103490770692259866) (lf 14966841503) (lf 14966841503)) (node (lf 1477224663142154308) (lf 7305676356389798494246) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3277079) (lf 1026915279751708712))) (node (node (node (lf 9463472261) (lf 864791188308672564) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 6125012661583527231496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 22817710148) (lf 3506545)) (node (node (lf 1695903) (lf 14631256136) (lf 1695903) (lf 1695903)) (node (lf 837769598262853778) (lf 7305631306099873546252) (lf 837769598262853778) (lf 837769598262853778)) (lf 9003074083391570215076) (lf 105565599039499)) (node (node (lf 828750302433935496) (lf 15704260692) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115288670369) (lf 7674701301061115166742) (lf 106115288670369) (lf 106115288670369)) (lf 2105565) (lf 128653329858588)) (node (node (lf 864779649745649808) (lf 134705745018918) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535388872717) (lf 1044931881982099498) (lf 44535388872717) (lf 44535388872717)) (lf 3211559) (lf 125356808634408))) (node (node (node (lf 1237127) (lf 105559559241780) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 6272640657369000624136) (lf 97318390243469) (lf 97318390243469)) (lf 121510733439131) (lf 112159246352395)) (node (node (lf 11879456909) (lf 15705260218) (lf 11879456909) (lf 11879456909)) (node (lf 12886417590) (lf 7674737324360576057356) (lf 12886417590) (lf 12886417590)) (lf 15638249700) (lf 128655745875975)) (node (node (lf 18143888236565) (lf 1035953266674679908) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 936849887898239002) (lf 14161600707) (lf 14161600707)) (lf 140753462083774) (lf 1053947876390469660)) (node (node (lf 55528357437477) (lf 13960151120) (lf 55528357437477) (lf 55528357437477)) (node (lf 130306155323533) (lf 936853188446388286) (lf 130306155323533) (lf 130306155323533)) (lf 3309873) (lf 125351037141032)))) (node (node (node (node (lf 286739) (lf 1053942379905990700) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 6124949611188743929864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027448519) (lf 1044949475913236548) (lf 14027448519) (lf 14027448519)) (lf 3342663)) (node (node (lf 81000834017446539126980612) (lf 14630518836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 936849886690279432) (lf 12819243183) (lf 12819243183)) (lf 14967070879) (lf 15703801867)) (node (node (lf 1220629) (lf 128655746138176) (lf 1220629) (lf 1220629)) (node (lf 106115691405495) (lf 7305703368091958116372) (lf 106115691405495) (lf 106115691405495)) (lf 7449927727) (lf 15704260619)) (node (node (lf 2214846487) (lf 91269397528596) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1044926384021225508) (lf 1630279) (lf 1630279)) (lf 3195149) (lf 1053967667600064540))) (node (node (node (lf 1597603) (lf 94564443127852) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 5903633718300100444168) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 5436416017) (lf 3424613)) (node (node (lf 1187979) (lf 1053954475205165110) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 7305577262904345001996) (lf 106114751766673) (lf 106114751766673)) (lf 15772442787) (lf 105557411659787)) (node (node (lf 1237141) (lf 112158239785036) (lf 1237141) (lf 1237141)) (node (lf 175926223028256) (lf 7674566193072293806102) (lf 175926223028256) (lf 175926223028256)) (lf 2007219) (lf 7527046286976412385308)) (node (node (lf 53330676293649) (lf 134705744969760) (lf 53330676293649) (lf 53330676293649)) (node (lf 129206509478091) (lf 1044931881713664038) (lf 129206509478091) (lf 129206509478091)) (lf 3244315) (lf 105557411659816))) (node (node (node (lf 10000375941) (lf 112162668904500) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 6493974564656153624584) (lf 24741897609229) (lf 24741897609229)) (lf 1827027) (lf 3408249)) (node (node (lf 1140957193) (lf 112162668970060) (lf 1140957193) (lf 1140957193)) (node (lf 169328347742228) (lf 7305658327697637818380) (lf 169328347742228) (lf 169328347742228)) (lf 196819964190758) (lf 12483387476)) (node (node (lf 102815008792731) (lf 126451891093588) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445602264933595545776) (lf 7674737329858134196246) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2007229) (lf 819740902141902876)) (node (node (lf 11476967587) (lf 134702523875376) (lf 11476967587) (lf 11476967587)) (node (lf 1495237412451287052) (lf 855785096081817648) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3522857) (lf 119859652853800))) (node (node (node (lf 79791760605864921497911300) (lf 105561169854516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 7231871349203642138632) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 120410684874907) (lf 102265051504668)) (node (node (lf 14026940553) (lf 128658162794596) (lf 14026940553) (lf 14026940553)) (node (lf 105015911211163) (lf 5903633724897170210836) (lf 105015911211163) (lf 105015911211163)) (lf 131407411962027) (lf 14630838344)) (node (node (lf 1279039888305635348) (lf 2007272) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8338874188302428700867) (lf 7453376403172240179226) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 3187075) (lf 128653330022428)) (node (node (lf 88255274378863047984037892) (lf 1103490773510832196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8117504253868195217548) (lf 127556503666756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3506485) (lf 15705260072)))) (node (node (node (node (lf 1106053) (lf 102266124894252) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 7305541231908302716936) (lf 127005875364007) (lf 127005875364007)) (lf 14966972619) (lf 3457357)) (node (node (lf 112711552868493) (lf 14630715444) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 7674701293364533772296) (lf 16040452267) (lf 16040452267)) (lf 193520556818512) (lf 102266124468235)) (node (node (lf 10182981046450943836164) (lf 128655746334784) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953575599) (lf 127555698065428) (lf 12953575599) (lf 12953575599)) (lf 16040943823) (lf 126453166309478)) (node (node (lf 4228112411) (lf 15570468884) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 7674638258362913259556) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3211535) (lf 128653330415644))) (node (node (node (lf 1409359877) (lf 119858310938668) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 6493929528659879837704) (lf 102815948431523) (lf 102815948431523)) (lf 114912791199888) (lf 3359079)) (node (node (lf 1695889) (lf 100063611977782) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 7305586270103599759372) (lf 864788446912544912) (lf 864788446912544912)) (lf 195719848296484) (lf 6442876935)) (node (node (lf 1515671) (lf 1053967670821290060) (lf 1515671) (lf 1515671)) (node (lf 106115691421873) (lf 7305658333195195957270) (lf 106115691421873) (lf 106115691421873)) (lf 134155586912434) (lf 774704905868115996)) (node (node (lf 10625756967207516209168) (lf 107763145932836) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 129206509461699) (lf 7305766428382346068006) (lf 129206509461699) (lf 129206509461699)) (lf 3473693) (lf 6442876968))) (node (node (node (lf 13221666949) (lf 125356808634420) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458380) (lf 7305631303900850290696) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1826967) (lf 3506553)) (node (node (lf 2214731785) (lf 112162669264972) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 828759097855049740) (lf 105015777091751) (lf 105015777091751)) (lf 128108608413863) (lf 15704997899)) (node (node (lf 120409073885339) (lf 128658163056740) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602263833815416992) (lf 1044949472826228758) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1153055660864929980) (lf 102265051054108)) (node (node (lf 12013854883) (lf 1103490772168654896) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 7305766433879904206896) (lf 114912724082829) (lf 114912724082829)) (lf 3260715) (lf 5637734440))) (node (node (node (lf 106507) (lf 125351037042740) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 1044926382142177288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 990912328639266970) (lf 85770967449628)) (node (node (lf 7674638256168252833928) (lf 105558754000960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 855787295844155546) (lf 828747003763834900) (lf 855787295844155546) (lf 855787295844155546)) (lf 1071986469458493610) (lf 1026932871938015243)) (node (node (lf 103914386186381) (lf 1103473177297993736) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530505183301) (lf 828759099197227040) (lf 55530505183301) (lf 55530505183301)) (lf 3318163) (lf 1053954473460334620)) (node (node (lf 125355869642914) (lf 1103496271203270726) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854109071898083468) (lf 127556906319946) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3309887) (lf 125352379449384)))) (node (node (node (node (lf 1597573) (lf 864785692092792876) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 6124985639985762959368) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 16040845519) (lf 3539285)) (node (node (lf 112711552966797) (lf 8053850164) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1044943974328483848) (lf 1450033) (lf 1450033)) (lf 15504023779) (lf 94563637493771)) (node (node (lf 10256632915856606773254) (lf 8053751880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819325103) (lf 7453376399873705295892) (lf 12819325103) (lf 12819325103)) (lf 1076488969238724782) (lf 102265050693660)) (node (node (lf 14966595743) (lf 1103490770423824406) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 127555698196516) (lf 44535120453701) (lf 44535120453701)) (lf 3178773) (lf 918828887084204072))) (node (node (node (lf 2483134469) (lf 94566053838892) (lf 2483134469) (lf 2483134469)) (node (lf 129205167022243) (lf 7453160220494521352200) (lf 129205167022243) (lf 129205167022243)) (lf 1728707) (lf 3408241)) (node (node (lf 1302663) (lf 1026926280639807552) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 7010456379322219577356) (lf 12282388643) (lf 12282388643)) (lf 128108474179749) (lf 8053489675)) (node (node (lf 1515669) (lf 125358956118100) (lf 1515669) (lf 1515669)) (node (lf 106115691323553) (lf 7674638250666331865110) (lf 106115691323553) (lf 106115691323553)) (lf 3080313) (lf 918820090991247388)) (node (node (lf 10805813393) (lf 1103512761596231716) (lf 10805813393) (lf 10805813393)) (node (lf 8634004080183119200394) (lf 7674737338654227218470) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3244321) (lf 105565599039528))) (node (node (node (lf 188423) (lf 105557948629044) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1044923083607244808) (lf 97318390292621) (lf 97318390292621)) (lf 122059885166742) (lf 3416479)) (node (node (lf 5436088337) (lf 15704997972) (lf 5436088337) (lf 5436088337)) (node (lf 828762948696850582) (lf 936849886958714892) (lf 828762948696850582) (lf 828762948696850582)) (lf 1044962122311188646) (lf 105558753935371)) (node (node (lf 8043492070650799079562) (lf 128658162090080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 7305631313796454940698) (lf 13624713411) (lf 13624713411)) (lf 16040845503) (lf 128655343976476)) (node (node (lf 8338730055520019054755) (lf 134705745100848) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121509793849485) (lf 7674737344151785357360) (lf 121509793849485) (lf 121509793849485)) (lf 3457325) (lf 119860458258472))) (node (node (node (lf 1155211) (lf 112156629106740) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 7231916385199915925512) (lf 3288719399) (lf 3288719399)) (lf 14832738461) (lf 85769960259595)) (node (node (lf 10403094675) (lf 918839885153534016) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 828750302298767380) (lf 12685107373) (lf 12685107373)) (lf 15906726093) (lf 14630420491)) (node (node (lf 6936696433977169445004) (lf 1103496267042521096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907840311491) (lf 127555698163744) (lf 125907840311491) (lf 125907840311491)) (lf 3482023) (lf 85769960718364)) (node (node (lf 125355869642884) (lf 15570960464) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449747535) (lf 7305793463174249873470) (lf 7449747535) (lf 7449747535)) (lf 3473729) (lf 864785690750517292))))) (node (node (node (node (node (lf 286725) (lf 1026915279751774252) (lf 286725) (lf 286725)) (node (lf 30239724199971) (lf 5534653800828964536328) (lf 30239724199971) (lf 30239724199971)) (node (lf 7449731143) (lf 8191246189211708604484) (lf 7449731143) (lf 7449731143)) (lf 3162439)) (node (node (lf 42334217805837) (lf 125351037141044) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 882806691161735176) (lf 7449600047) (lf 7449600047)) (lf 1827035) (lf 5637472267)) (node (node (lf 12013756563) (lf 128655746039872) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 7674584206371291693076) (lf 1564735) (lf 1564735)) (lf 1067481769849749676) (lf 14630715403)) (node (node (lf 8117414157133615890572) (lf 96766418878476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125357547602052) (lf 828753601907441700) (lf 125357547602052) (lf 125357547602052)) (lf 3260681) (lf 128653330219036))) (node (node (node (lf 1597579) (lf 981896880496148524) (lf 1597579) (lf 1597579)) (node (lf 26940786647049) (lf 7453151213295266594824) (lf 26940786647049) (lf 26940786647049)) (lf 5436448841) (lf 3490145)) (node (node (lf 7527046286980775231620) (lf 102266796179510) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477609) (lf 5534689831825006821388) (lf 4362477609) (lf 4362477609)) (lf 15504007363) (lf 94566053412875)) (node (node (lf 1499287) (lf 15704457288) (lf 1499287) (lf 1499287)) (node (lf 1581121) (lf 5903651740395191353366) (lf 1581121) (lf 1581121)) (lf 24696717360) (lf 85769960357916)) (node (node (lf 1318945) (lf 1103472079396962336) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 828759099599880230) (lf 1663051) (lf 1663051)) (lf 3293463) (lf 1035922479140667432))) (node (node (node (lf 10000343173) (lf 100062001020980) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 7674539163777948139528) (lf 1417261) (lf 1417261)) (lf 22817710100) (lf 3539313)) (node (node (lf 1695919) (lf 125356808634440) (lf 1695919) (lf 1695919)) (node (lf 20669964324) (lf 7674566187574735667212) (lf 20669964324) (lf 20669964324)) (lf 9003074085041038983332) (lf 112162668904455)) (node (node (lf 1269787) (lf 8053850196) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 7305793441184017317910) (lf 141300197695665) (lf 141300197695665)) (lf 2105533) (lf 85769960456220)) (node (node (lf 2617548835) (lf 15570616358) (lf 2617548835) (lf 2617548835)) (node (lf 1495239061920104516) (lf 127555698245674) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3227943) (lf 15704997928))) (node (node (node (lf 1368199) (lf 1026926274868150324) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 6494001586253917896712) (lf 130304007577741) (lf 130304007577741)) (lf 122610245066955) (lf 9060483083)) (node (node (lf 14026940557) (lf 14631256184) (lf 14026940557) (lf 14026940557)) (node (lf 103916399583387) (lf 1044943974596919308) (lf 103916399583387) (lf 103916399583387)) (lf 1908966) (lf 128655745875979)) (node (node (lf 18143888236557) (lf 128658162253924) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 127555698114586) (lf 15235342531) (lf 15235342531)) (lf 15973728446) (lf 864776898415689756)) (node (node (lf 55528894308389) (lf 16443572408) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793800333) (lf 127556101013566) (lf 121509793800333) (lf 121509793800333)) (lf 3391797) (lf 15704162344)))) (node (node (node (node (lf 548883) (lf 102266124697644) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 6493884492663606050824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966989007) (lf 1044949476047454278) (lf 14966989007) (lf 14966989007)) (lf 3490121)) (node (node (lf 112709673787525) (lf 125358956118068) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040468655) (lf 999900281473581064) (lf 16040468655) (lf 16040468655)) (lf 1827023) (lf 9060679720)) (node (node (lf 46732801122323) (lf 105561170116672) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953575611) (lf 7674638249566820237332) (lf 12953575611) (lf 12953575611)) (lf 16040943847) (lf 9060679776)) (node (node (lf 4228128799) (lf 96766955749396) (lf 4228128799) (lf 4228128799)) (node (lf 56629748359235) (lf 1044928583044513828) (lf 56629748359235) (lf 56629748359235)) (lf 3244301) (lf 1026906485001322524))) (node (node (node (lf 7158066364012550996100) (lf 1026915279752036396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342097980609806346) (lf 6051207670890045292552) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 6510223377) (lf 3457381)) (node (node (lf 1187975) (lf 128655074951222) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 7674512144379207122956) (lf 864788446912544912) (lf 864788446912544912)) (lf 1876069) (lf 112155286732811)) (node (node (lf 12416458903) (lf 128657491853388) (lf 12416458903) (lf 12416458903)) (node (lf 1441187619047604256) (lf 1044923084546768918) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 1859795) (lf 981879287236100124)) (node (node (lf 10625612834976808796176) (lf 1103473179177041956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 120410282221763) (lf 891813892429758502) (lf 120410282221763) (lf 120410282221763)) (lf 3277083) (lf 4832264232))) (node (node (node (lf 11074117765) (lf 12482936884) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 828750301493461000) (lf 26941055082509) (lf 26941055082509)) (lf 1728711) (lf 3424633)) (node (node (lf 2214731789) (lf 119860459159628) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 7674593209172499939340) (lf 1499191) (lf 1499191)) (lf 128108608643271) (lf 14631256075)) (node (node (lf 120407194837147) (lf 15704457300) (lf 120407194837147) (lf 120407194837147)) (node (lf 9445602264933595545760) (lf 1044943975268007958) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1941725) (lf 864793393506025500)) (node (node (lf 12013838499) (lf 12349472816) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 891813893100847152) (lf 114912724082885) (lf 114912724082885)) (lf 3162411) (lf 1026926274868150312))) (node (node (node (lf 9731907717) (lf 112155286896692) (lf 9731907717) (lf 9731907717)) (node (lf 8707709976289488486564) (lf 7305658325498614562824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 999920078253867210) (lf 864776894657298443)) (node (node (lf 11879587985) (lf 125356808798308) (lf 11879587985) (lf 11879587985)) (node (lf 102816351084699) (lf 7305586274501646270484) (lf 102816351084699) (lf 102816351084699)) (lf 131407411765419) (lf 14630322187)) (node (node (lf 1279039888305635340) (lf 81372987424776) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1613893) (lf 7674737332057157451802) (lf 1613893) (lf 1613893)) (lf 3195139) (lf 85769960620060)) (node (node (lf 125905692565667) (lf 1103496271069052996) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707800064226900869260) (lf 936857586492899398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3522869) (lf 14630715432)))) (node (node (node (node (lf 1138821) (lf 1026922981165400108) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 7674476113383164837896) (lf 819750800901554310) (lf 819750800901554310)) (lf 16040714443) (lf 3490125)) (node (node (lf 95118293049477) (lf 125351037239348) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 7674728314962298044424) (lf 12819226791) (lf 12819226791)) (lf 193520556818464) (lf 102266125246508)) (node (node (lf 10537312403) (lf 119860458258504) (lf 10537312403) (lf 10537312403)) (node (lf 12953575583) (lf 7305766418486741418004) (lf 12953575583) (lf 12953575583)) (lf 16040943791) (lf 15704457227)) (node (node (lf 4228112407) (lf 1103478675795738646) (lf 4228112407) (lf 4228112407)) (node (lf 15503777987) (lf 1044931881579446308) (lf 15503777987) (lf 15503777987)) (lf 3244303) (lf 94561490010152))) (node (node (node (lf 2483101701) (lf 128657491591212) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 828744803935240200) (lf 129204227498147) (lf 129204227498147)) (lf 14027440272) (lf 3457383)) (node (node (lf 1302667) (lf 1053967669344895030) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 7674521151578461880332) (lf 105564995960976) (lf 105564995960976)) (lf 195719848296484) (lf 6442876939)) (node (node (lf 1319061) (lf 1026932873280389196) (lf 1319061) (lf 1319061)) (node (lf 106115691389105) (lf 7674593214670058078230) (lf 106115691389105) (lf 106115691389105)) (lf 2007269) (lf 102265050791964)) (node (node (lf 10805829789) (lf 1103490771363348516) (lf 10805829789) (lf 10805829789)) (node (lf 129207314800843) (lf 7305793449980110340134) (lf 129207314800843) (lf 129207314800843)) (lf 3490077) (lf 125351036878888))) (node (node (node (lf 13221798021) (lf 126456320278580) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 7453205256490795139080) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1630359) (lf 3539321)) (node (node (lf 3288473609) (lf 14631256148) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 7305703363693911605260) (lf 101717107859607) (lf 101717107859607)) (lf 131407143526599) (lf 15704998027)) (node (node (lf 120409073901723) (lf 125358956281956) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 6125039693076896153626) (lf 4765294659) (lf 4765294659)) (lf 17248936159) (lf 119859250954268)) (node (node (lf 15235080355) (lf 1103492971191943216) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849541) (lf 7305793455477668479024) (lf 121509793849541) (lf 121509793849541)) (lf 3309867) (lf 14630322216))) (node (node (node (lf 221195) (lf 15704064052) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 7305676339897124077576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 999919527894007962) (lf 128653329661963)) (node (node (lf 1543675923) (lf 119859652919360) (lf 1543675923) (lf 1543675923)) (node (lf 846779546229620890) (lf 7010456383720266088468) (lf 846779546229620890) (lf 846779546229620890)) (lf 1062978719843958954) (lf 128656551280651)) (node (node (lf 121506572230797) (lf 1103478674856214536) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042054213) (lf 7674638256163890004000) (lf 55531042054213) (lf 55531042054213)) (lf 3326211) (lf 918820093944234012)) (node (node (lf 1026915284114751620) (lf 134705745281094) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465227) (lf 999913478834339920) (lf 5436465227) (lf 5436465227)) (lf 3350935) (lf 15704457256)))) (node (node (node (node (lf 1204359) (lf 8412580083304722071596) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 6493920521460625080328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1712209) (lf 3277151)) (node (node (lf 6346382602072256233604) (lf 125352379449396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 7674755336560062316552) (lf 4362477615) (lf 4362477615)) (lf 15772459235) (lf 119858310512651)) (node (node (lf 1252017190627065862) (lf 14630518856) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819325087) (lf 7674737328758622568468) (lf 12819325087) (lf 12819325087)) (lf 7449747505) (lf 918820090991149084)) (node (node (lf 10671579287) (lf 134705744887830) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 7305766427282834440228) (lf 40136939708425) (lf 40136939708425)) (lf 3162391) (lf 94563637493800))) (node (node (node (lf 4630618117) (lf 1026915281094344748) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 7674521149379438624776) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1728659) (lf 3441009)) (node (node (lf 1433735) (lf 105565599498304) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 7305604284502109274124) (lf 12282388627) (lf 12282388627)) (lf 9003074085041039229124) (lf 9329115188)) (node (node (lf 1319049) (lf 15705260116) (lf 1319049) (lf 1319049)) (node (lf 141300197744801) (lf 891813891356016662) (lf 141300197744801) (lf 141300197744801)) (lf 3080313) (lf 119857236836380)) (node (node (lf 12953329821) (lf 1103478676869480486) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 1044943976341749798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3277089) (lf 112162668904488))) (node (node (node (lf 319495) (lf 918839882200645684) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 8781370829800298774536) (lf 103915460059301) (lf 103915460059301)) (lf 122610379350219) (lf 3383707)) (node (node (lf 5436219409) (lf 12483231828) (lf 5436219409) (lf 5436219409)) (node (lf 855785096552431766) (lf 127555697999884) (lf 855785096552431766) (lf 855785096552431766)) (lf 1071983720075411622) (lf 119859652853771)) (node (node (lf 8043618172539944263818) (lf 125352379449440) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161584323) (lf 7305658335394219212826) (lf 14161584323) (lf 14161584323)) (lf 17181819102) (lf 102265051349020)) (node (node (lf 1351717) (lf 15570698288) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 1044943977012838448) (lf 121510062301381) (lf 121510062301381)) (lf 3506477) (lf 1026932871938015272))) (node (node (node (lf 1269899) (lf 1026932871938015284) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 7305703361494888349704) (lf 4228259887) (lf 4228259887)) (lf 121510666272924) (lf 3489988619)) (node (node (lf 12013707411) (lf 119859653017664) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 7010483405318030360596) (lf 12685107357) (lf 12685107357)) (lf 15906726061) (lf 9060483156)) (node (node (lf 8117288054694580748428) (lf 134705744773128) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125907840311429) (lf 7305793446681575456800) (lf 125907840311429) (lf 125907840311429)) (lf 3514795) (lf 1026940572277702684)) (node (node (lf 1368103) (lf 134705745477726) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 7674728344649111994430) (lf 5302214727) (lf 5302214727)) (lf 3506497) (lf 94562832252972))))) (node (node (node (node (node (lf 548869) (lf 1035922479140732972) (lf 548869) (lf 548869)) (node (lf 56628003266595) (lf 5682227753418909384712) (lf 56628003266595) (lf 56628003266595)) (node (lf 7449862223) (lf 1044943978355015748) (lf 7449862223) (lf 7449862223)) (lf 3227975)) (node (node (lf 80999653353768227677749252) (lf 126450682986548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 891813890416492552) (lf 11879702699) (lf 11879702699)) (lf 14967070879) (lf 9060483112)) (node (node (lf 14161240211) (lf 105561170018368) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893667069982) (lf 7305658332095684329492) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1957999) (lf 125353386082400)) (node (node (lf 1302559) (lf 1103490769752735756) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 7305658340891777351716) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3293449) (lf 85769960816668))) (node (node (node (lf 1335443) (lf 918828890037256236) (lf 1335443) (lf 1335443)) (node (lf 1333091880732508196) (lf 7674512142180183867400) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 6510223437) (lf 3514795)) (node (node (lf 385055) (lf 1053947878135300150) (lf 385055) (lf 385055)) (node (lf 91880723694654925561987088) (lf 828743704692031500) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15504007331) (lf 12482674699)) (node (node (lf 12282159251) (lf 1026932871938080844) (lf 12282159251) (lf 12282159251)) (node (lf 35738356162593) (lf 7305604289999667413014) (lf 35738356162593) (lf 35738356162593)) (lf 2007267) (lf 774704901304713244)) (node (node (lf 35736342749213) (lf 96767761055776) (lf 35736342749213) (lf 35736342749213)) (node (lf 12175202411205714526218) (lf 7305703377987562766374) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3326231) (lf 94566053412904))) (node (node (node (lf 11074084997) (lf 105565599039540) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 6051252706886319079432) (lf 26941055131685) (lf 26941055131685)) (lf 186922681532436) (lf 3252619)) (node (node (lf 7600842271574581133446) (lf 15704997960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669964308) (lf 7674584201973245181964) (lf 20669964308) (lf 20669964308)) (lf 1892455) (lf 112162668904459)) (node (node (lf 10404098780955983101962) (lf 128658162090068) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197630113) (lf 7674728322658879438870) (lf 141300197630113) (lf 141300197630113)) (lf 2007277) (lf 8412535038512355262492)) (node (node (lf 2886000675) (lf 12349423658) (lf 2886000675) (lf 2886000675)) (node (lf 12248998395249496195084) (lf 7453376411968333201450) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3309863) (lf 12483231784))) (node (node (node (lf 1630343) (lf 1035933474257109044) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 828753600028393480) (lf 103915460010125) (lf 103915460010125)) (lf 122610245066907) (lf 774704900767711243)) (node (node (lf 10805715081) (lf 125356808634464) (lf 10805715081) (lf 10805715081)) (node (lf 105015911276715) (lf 1044949472155140108) (lf 105015911276715) (lf 105015911276715)) (lf 1908964) (lf 105561169854475)) (node (node (lf 15944730714125) (lf 128658296471654) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 7305793443383040573466) (lf 14161633475) (lf 14161633475)) (lf 2105537) (lf 918820090991411228)) (node (node (lf 55528894341157) (lf 1900728) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886822541) (lf 891820490707484740) (lf 130305886822541) (lf 130305886822541)) (lf 3424565) (lf 8053751848)))) (node (node (node (node (lf 548899) (lf 918836590108311596) (lf 548899) (lf 548899)) (node (lf 88859811120685952419553286) (lf 828739306377019400) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 16040730831) (lf 3162443)) (node (node (lf 95118293082253) (lf 126458467762228) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 127555697967112) (lf 11745452199) (lf 11745452199)) (lf 1826975) (lf 8053391371)) (node (node (lf 46732801187861) (lf 1026926276210622528) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691372703) (lf 891813891221798932) (lf 106115691372703) (lf 106115691372703)) (lf 131407411994831) (lf 8053850123)) (node (node (lf 6375612447) (lf 12349243412) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 828759099465662500) (lf 56630151028807) (lf 56630151028807)) (lf 3293453) (lf 1053968767111708700))) (node (node (node (lf 1089541) (lf 128654403862572) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 6124994647185017716744) (lf 102816082665643) (lf 102816082665643)) (lf 14027440332) (lf 3506533)) (node (node (lf 1302673) (lf 119858982223926) (lf 1302673) (lf 1302673)) (node (lf 105564995961004) (lf 5682272791614206427148) (lf 105564995961004) (lf 105564995961004)) (lf 23891583044) (lf 5637570571)) (node (node (lf 1319063) (lf 119860458618956) (lf 1319063) (lf 1319063)) (node (lf 175926222913568) (lf 7305649325995941199894) (lf 175926222913568) (lf 175926222913568)) (lf 1859763) (lf 8412490002516081475612)) (node (node (lf 10625756950164884652048) (lf 1103478676735262756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129206375243971) (lf 936849888703545382) (lf 129206375243971) (lf 129206375243971)) (lf 3391773) (lf 112155286732840))) (node (node (node (lf 13221601413) (lf 14631256116) (lf 13221601413) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 7010483398720960593928) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1728663) (lf 3449251)) (node (node (lf 3288473613) (lf 1026932877709574220) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 828755799320117260) (lf 34638307581975) (lf 34638307581975)) (lf 131407277777095) (lf 14631256203)) (node (node (lf 102814874558611) (lf 15705260128) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595480224) (lf 7674755344256643710998) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1941693) (lf 102265050955804)) (node (node (lf 15235063971) (lf 1103486374122078256) (lf 15235063971) (lf 15235063971)) (node (lf 121510062301387) (lf 936849889374634032) (lf 121510062301387) (lf 121510062301387)) (lf 3195179) (lf 105561169854504))) (node (node (node (lf 79174032212100) (lf 5637734452) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707655931444491223180) (lf 7453232278088559411208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 999920078253867162) (lf 918820090991050763)) (node (node (lf 14027071633) (lf 126456320426086) (lf 14027071633) (lf 14027071633)) (node (lf 855787295844221098) (lf 7674521155976508391444) (lf 855787295844221098) (lf 855787295844221098)) (lf 1071986469458690250) (lf 112155823800331)) (node (node (lf 1279038238836817932) (lf 82472499068936) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042021443) (lf 7674584212968361459744) (lf 55531042021443) (lf 55531042021443)) (lf 3227907) (lf 918820092333621276)) (node (node (lf 125905692565637) (lf 134705745264708) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707854109071898132620) (lf 127556637884486) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3359031) (lf 125351037239336)))) (node (node (node (node (lf 1204357) (lf 128655344107564) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 5534689829625983565832) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14966972615) (lf 3391829)) (node (node (lf 112710479093893) (lf 126450683084852) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 1044942874816839688) (lf 16040452263) (lf 16040452263)) (lf 1585320401457250336) (lf 864785690750451723)) (node (node (lf 10537312389) (lf 6443139144) (lf 10537312389) (lf 10537312389)) (node (lf 105015911309487) (lf 7305793440084505690132) (lf 105015911309487) (lf 105015911309487)) (lf 16040911055) (lf 774704900767809564)) (node (node (lf 6375596055) (lf 12349259798) (lf 6375596055) (lf 6375596055)) (node (lf 15503843527) (lf 891813892295540772) (lf 15503843527) (lf 15503843527)) (lf 3260687) (lf 864785690750451752))) (node (node (node (lf 4630585349) (lf 119858311135276) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 7231799291609604079624) (lf 129205167038635) (lf 129205167038635)) (lf 14027423888) (lf 3285391)) (node (node (lf 1433739) (lf 918839889582719040) (lf 1433739) (lf 1433739)) (node (lf 105564995944592) (lf 6125012663782550487052) (lf 105564995944592) (lf 105564995944592)) (lf 128108474425541) (lf 9328918580)) (node (node (lf 12416360585) (lf 1035940072535146572) (lf 12416360585) (lf 12416360585)) (node (lf 106115691389089) (lf 828759098526138390) (lf 106115691389089) (lf 106115691389089)) (lf 3080313) (lf 864776894657495068)) (node (node (lf 106113677910173) (lf 1103496268921569316) (lf 106113677910173) (lf 106113677910173)) (node (lf 129207314768067) (lf 7674728331454972461094) (lf 129207314768067) (lf 129207314768067)) (lf 3178785) (lf 8053489704))) (node (node (node (lf 1105927) (lf 15704997940) (lf 1105927) (lf 1105927)) (node (lf 1351106279510409228) (lf 7674566185375712411656) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14967005383) (lf 3187075)) (node (node (lf 5435957257) (lf 12483035220) (lf 5435957257) (lf 5435957257)) (node (lf 855785096552530086) (lf 1044931879968833548) (lf 855785096552530086) (lf 855785096552530086)) (lf 131407143297191) (lf 12483231755)) (node (node (lf 120409073868947) (lf 126458467909734) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 828750302701420570) (lf 5033746499) (lf 5033746499)) (lf 17248936127) (lf 102265051152412)) (node (node (lf 12013887651) (lf 1103496269726875696) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 7674728336952530599984) (lf 130305886871749) (lf 130305886871749)) (lf 3391789) (lf 125351037042728))) (node (node (node (lf 352267) (lf 8053653556) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 7674611221371986198536) (lf 1433647) (lf 1433647)) (lf 14832853197) (lf 128653330571292)) (node (node (lf 1812111379) (lf 105561169920064) (lf 1812111379) (lf 1812111379)) (node (lf 855786745484361882) (lf 7305604288900155785236) (lf 855786745484361882) (lf 855786745484361882)) (lf 1071985919098699946) (lf 112158239719435)) (node (node (lf 103914654638221) (lf 134702523547656) (lf 103914654638221) (lf 103914654638221)) (node (lf 55531042086981) (lf 891813892027105312) (lf 55531042086981) (lf 55531042086981)) (lf 3350935) (lf 1026906483659014172)) (node (node (lf 125355399856260) (lf 134705745313866) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465223) (lf 127557308973136) (lf 5436465223) (lf 5436465223)) (lf 3408193) (lf 819749693805723692)))) (node (node (node (node (lf 1335431) (lf 864785694508711980) (lf 1335431) (lf 1335431)) (node (lf 26940786663461) (lf 7010429355525432049672) (lf 26940786663461) (lf 26940786663461)) (lf 5436465225) (lf 3318163)) (node (node (lf 7526974222789667537028) (lf 126451891093556) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605737) (lf 8191291192222633558024) (lf 35737416605737) (lf 35737416605737)) (lf 15369789635) (lf 94567060471852)) (node (node (lf 1252030385236402182) (lf 126458467762248) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12819292335) (lf 1044943975133790228) (lf 12819292335) (lf 12819292335)) (lf 24696963152) (lf 119857236738076)) (node (node (lf 12819095707) (lf 1103472078994309146) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 7674737337554715590692) (lf 44535120453641) (lf 44535120453641)) (lf 3211543) (lf 119858310512680))) (node (node (node (lf 2483200005) (lf 1035922480349102124) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 1044917586049024008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14698569923) (lf 3457393)) (node (node (lf 1695879) (lf 112162668904520) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 828750301761896460) (lf 12550824099) (lf 12550824099)) (lf 9003074085041039229092) (lf 102266796335158)) (node (node (lf 1515681) (lf 14630715476) (lf 1515681) (lf 1515681)) (node (lf 106115557171377) (lf 936849887629803542) (lf 106115557171377) (lf 106115557171377)) (lf 2105589) (lf 85768349843484)) (node (node (lf 106113677893777) (lf 12349390886) (lf 106113677893777) (lf 106113677893777)) (node (lf 1679437) (lf 1044949473899970598) (lf 1679437) (lf 1679437)) (lf 3195173) (lf 12482936872))) (node (node (node (lf 581639) (lf 105558753935412) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 828752500516749320) (lf 95119232770189) (lf 95119232770189)) (lf 122610379350171) (lf 9060024331)) (node (node (lf 9731940489) (lf 14631256160) (lf 9731940489) (lf 9731940489)) (node (lf 855784546461073558) (lf 7305793435686459179020) (lf 855784546461073558) (lf 855784546461073558)) (lf 15638249700) (lf 105562176749632)) (node (node (lf 8043618172539877081226) (lf 126451891093600) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235326147) (lf 7305703371390492999706) (lf 15235326147) (lf 15235326147)) (lf 17181819070) (lf 864776895194464284)) (node (node (lf 55528894275619) (lf 1103512762401538096) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724033677) (lf 1044949474571059248) (lf 114912724033677) (lf 114912724033677)) (lf 3178801) (lf 128656551280680))) (node (node (node (lf 1400971) (lf 112158239719476) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 7674638242969750470664) (lf 7449485359) (lf 7449485359)) (lf 1826911) (lf 12482576395)) (node (node (lf 14161191059) (lf 105559559405632) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 7305631310497920057364) (lf 12953559213) (lf 12953559213)) (lf 15906676941) (lf 15704162315)) (node (node (lf 8117414157133615939732) (lf 81373255860236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125358017388738) (lf 7674728328156437577760) (lf 125358017388738) (lf 125358017388738)) (lf 3178761) (lf 128657491460124)) (node (node (lf 30239321546787) (lf 15571075166) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989323) (lf 7453376422963449479230) (lf 6375989323) (lf 6375989323)) (lf 3522881) (lf 918828887084269612))))) (node (node (node (node (node (lf 155659) (lf 94566053478444) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 5903588682303826657288) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027448523) (lf 7674755369545411149892) (lf 14027448523) (lf 14027448523)) (lf 3293511)) (node (node (lf 81000833945388945089052676) (lf 15704162356) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 909828288926007304) (lf 11879702695) (lf 11879702695)) (lf 14967070927) (lf 125351036780555)) (node (node (lf 7748434236364146507923) (lf 119859653312576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1432179319744348190) (lf 7674593213570546450452) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 7449927759) (lf 126452897726560)) (node (node (lf 2214846491) (lf 134705744805900) (lf 2214846491) (lf 2214846491)) (node (lf 125358017388676) (lf 7674593222366639472676) (lf 125358017388676) (lf 125358017388676)) (lf 3178765) (lf 8486529180390187106332))) (node (node (node (lf 1597587) (lf 119858310840364) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 5682272789415183171592) (lf 1400875) (lf 1400875)) (lf 6510223433) (lf 3391845)) (node (node (lf 81605370723245044590002182) (lf 864791192066850870) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 7010429357724455305228) (lf 106114751783085) (lf 106114751783085)) (lf 15772442819) (lf 12483387444)) (node (node (lf 12416376981) (lf 128656551346252) (lf 12416376981) (lf 12416376981)) (node (lf 175926223028272) (lf 7674539171474529533974) (lf 175926223028272) (lf 175926223028272)) (lf 2007251) (lf 774704902646890524)) (node (node (lf 53330676293661) (lf 108862389141536) (lf 53330676293661) (lf 53330676293661)) (node (lf 120410416455883) (lf 7674638259462424887334) (lf 120410416455883) (lf 120410416455883)) (lf 3162395) (lf 12482674728))) (node (node (node (lf 13221568645) (lf 12482838580) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 6125039683181291503624) (lf 26941055131661) (lf 26941055131661)) (lf 186922681532436) (lf 3375481)) (node (node (lf 1187857) (lf 12483231816) (lf 1187857) (lf 1187857)) (node (lf 169328347742228) (lf 1044925282898968588) (lf 169328347742228) (lf 169328347742228)) (lf 61029808136231) (lf 12482936843)) (node (node (lf 1270031589404983306) (lf 125352379449428) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 7121298999747529801888) (lf 7453376400973216923670) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2007261) (lf 1053942378832248860)) (node (node (lf 11208532131) (lf 134705745051690) (lf 11208532131) (lf 11208532131)) (node (lf 1495239061920104460) (lf 7674737340853250474026) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3457321) (lf 105558753935400))) (node (node (node (lf 9740061023700435124228) (lf 128655745876020) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 7010510420318724866056) (lf 130303739076749) (lf 130303739076749)) (lf 122610245001371) (lf 102265050595339)) (node (node (lf 11879456905) (lf 12483231840) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276699) (lf 5682272796012252938260) (lf 105015911276699) (lf 105015911276699)) (lf 131407411962059) (lf 14630322183)) (node (node (lf 18143888187405) (lf 2007224) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 7674728324857902694426) (lf 15235375299) (lf 15235375299)) (lf 3162371) (lf 85768350007324)) (node (node (lf 55528894275589) (lf 134705745215550) (lf 55528894275589) (lf 55528894275589)) (node (lf 8707854109071898132676) (lf 936856486981271620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3473717) (lf 14630518824)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102266124795948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 7231754255613330292744) (lf 127005875298467) (lf 127005875298467)) (lf 13893198023) (lf 3391821)) (node (node (lf 112710479126669) (lf 15705260084) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 1071957875511640072) (lf 12819226795) (lf 12819226795)) (lf 53332689952801) (lf 94561490010123)) (node (node (lf 10182836931262867980292) (lf 1035933475465379904) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953575607) (lf 936849887495585812) (lf 12953575607) (lf 12953575607)) (lf 131407411994799) (lf 128658162089995)) (node (node (lf 2080595991) (lf 134705744871444) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 7305703376888051138596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3162383) (lf 1035913684256079900))) (node (node (node (lf 872488965) (lf 94566053740588) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 6272568599774962565128) (lf 129204361732267) (lf 129204361732267)) (lf 114912791199888) (lf 3539301)) (node (node (lf 1433745) (lf 128655075049526) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 5903633720499123699724) (lf 97318457409680) (lf 97318457409680)) (lf 23891583012) (lf 14630158347)) (node (node (lf 1237129) (lf 112158239883340) (lf 1237129) (lf 1237129)) (node (lf 106115691421881) (lf 7674584207470803320854) (lf 106115691421881) (lf 106115691421881)) (lf 1728691) (lf 1053936881274028060)) (node (node (lf 10625756967207516225552) (lf 134702523777060) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 129207314784459) (lf 127555698212902) (lf 129207314784459) (lf 129207314784459)) (lf 3440925) (lf 14630158376))) (node (node (node (lf 11074183301) (lf 12483035188) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458404) (lf 7231844327605877866504) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1827015) (lf 3473785)) (node (node (lf 5435957261) (lf 128656552181836) (lf 5435957261) (lf 5435957261)) (node (lf 170428463505446) (lf 1044928581433901068) (lf 170428463505446) (lf 170428463505446)) (lf 131407277777063) (lf 125356808634379)) (node (node (lf 120407060603027) (lf 14630715488) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933327044768) (lf 8191291199919214952470) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1810621) (lf 918836589034569756)) (node (node (lf 11476983971) (lf 1103489672657010736) (lf 11476983971) (lf 11476983971)) (node (lf 130306155323595) (lf 127555698294832) (lf 130306155323595) (lf 130306155323595)) (lf 3244331) (lf 112155286896680))) (node (node (node (lf 1138699) (lf 6443040820) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 7674593206973476683784) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 999920078253801626) (lf 119857236639755)) (node (node (lf 14027202705) (lf 15704998008) (lf 14027202705) (lf 14027202705)) (node (lf 855787295844221082) (lf 6125012668180596998164) (lf 855787295844221082) (lf 855787295844221082)) (lf 1071986469458690218) (lf 119860458258443)) (node (node (lf 88521223397517) (lf 1103472077786349576) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 7674593220167616217120) (lf 46734412161093) (lf 46734412161093)) (lf 3252619) (lf 8412634117704157593628)) (node (node (lf 94569074278532) (lf 15570862148) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707854107422429315212) (lf 936859785516154954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3277119) (lf 8053850152)))) (node (node (node (node (lf 1335429) (lf 102266125090860) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 5903624711100845686792) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16040714439) (lf 3490133)) (node (node (lf 112711552835717) (lf 15704260660) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 7674737322161552801800) (lf 16040583343) (lf 16040583343)) (lf 193520556703776) (lf 918828887084204043)) (node (node (lf 85771907383428) (lf 15704162376) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819325111) (lf 7674728321559367811092) (lf 12819325111) (lf 12819325111)) (lf 16040911023) (lf 85765396955164)) (node (node (lf 12819112095) (lf 1103489670912180246) (lf 12819112095) (lf 12819112095)) (node (lf 1035941177349128326) (lf 936849888569327652) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3326223) (lf 94562832187432))) (node (node (node (lf 1409392645) (lf 1026915279752134700) (lf 1409392645) (lf 1409392645)) (node (lf 129205167055019) (lf 7305586267904576503816) (lf 129205167055019) (lf 129205167055019)) (lf 1794259) (lf 3375473)) (node (node (lf 1695883) (lf 105565599203392) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 828747003226963980) (lf 12550856883) (lf 12550856883)) (lf 125909316706469) (lf 125351036878859)) (node (node (lf 1220745) (lf 14630518868) (lf 1220745) (lf 1220745)) (node (lf 141300197744825) (lf 7305703369191469744150) (lf 141300197744825) (lf 141300197744825)) (lf 3080313) (lf 85766739230748)) (node (node (lf 12953329823) (lf 134705745002532) (lf 12953329823) (lf 12953329823)) (node (lf 8043708269824413548682) (lf 7453376409769309945894) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3211553) (lf 128655074705448))) (node (node (node (lf 73735) (lf 12483231796) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 8191075019440519381000) (lf 97318390292645) (lf 97318390292645)) (lf 14967005335) (lf 3219847)) (node (node (lf 3288604689) (lf 125356808634452) (lf 3288604689) (lf 3288604689)) (node (lf 855785096552530070) (lf 891813890684928012) (lf 855785096552530070) (lf 855785096552530070)) (lf 1071984270166999206) (lf 12483387512)) (node (node (lf 6862900449933387776138) (lf 15705260152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 7010483408616565243930) (lf 13356277955) (lf 13356277955)) (lf 17248805055) (lf 1026922980091658268)) (node (node (lf 15235113123) (lf 114361021104176) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 7453376415266868084784) (lf 112713566560397) (lf 112713566560397)) (lf 3440941) (lf 112155823800360))) (node (node (node (lf 614411) (lf 112155823800372) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 828759097586614280) (lf 3288719403) (lf 3288719403)) (lf 14832853149) (lf 85770967646236)) (node (node (lf 1812127763) (lf 1053954475876253760) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 7674539170375017906196) (lf 12953559227) (lf 12953559227)) (lf 15906726117) (lf 112159515148364)) (node (node (lf 121506840682637) (lf 12349145096) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 936849888300892192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3449251) (lf 128653330120732)) (node (node (lf 1026915284114751620) (lf 134705745363024) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6376005711) (lf 127558248497246) (lf 6376005711) (lf 6376005711)) (lf 3440961) (lf 102266124533804)))) (node (node (node (node (lf 1597575) (lf 119858310742060) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 7231790284410349322248) (lf 22542605918217) (lf 22542605918217)) (lf 6510223439) (lf 3408225)) (node (node (lf 7527046280383705464964) (lf 15704457268) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288703017) (lf 1044949471886704648) (lf 3288703017) (lf 3288703017)) (lf 15369789603) (lf 1026915279751708683)) (node (node (lf 10256632915856606773254) (lf 15705260104) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292319) (lf 7674755343157132083220) (lf 12819292319) (lf 12819292319)) (lf 24696963120) (lf 1026906483658653724)) (node (node (lf 14966579355) (lf 12349292570) (lf 14966579355) (lf 14966579355)) (node (lf 44535120437257) (lf 1044949473765752868) (lf 44535120437257) (lf 44535120437257)) (lf 3227927) (lf 94564442800168))) (node (node (node (lf 4630683653) (lf 102266795638836) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 5903651732698609958920) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14698569875) (lf 3482023)) (node (node (lf 1433759) (lf 12482936904) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 7010483400919983849484) (lf 12550824083) (lf 12550824083)) (lf 9003056068993060733092) (lf 100064618610742)) (node (node (lf 1515657) (lf 125351037239380) (lf 1515657) (lf 1515657)) (node (lf 106115557105825) (lf 127555698081814) (lf 106115557105825) (lf 106115557105825)) (lf 2105581) (lf 1026906483658752028)) (node (node (lf 12953329809) (lf 1103490771497566246) (lf 12953329809) (lf 12953329809)) (node (lf 42336231399437) (lf 7305703380186586021930) (lf 42336231399437) (lf 42336231399437)) (lf 3162407) (lf 12483035176))) (node (node (node (lf 1122439) (lf 119859652853812) (lf 1122439) (lf 1122439)) (node (lf 103915460059277) (lf 1044925282630533128) (lf 103915460059277) (lf 103915460059277)) (lf 121510733439179) (lf 105562176487435)) (node (node (lf 10805715085) (lf 125358956822628) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 7674728317161321299980) (lf 12953526455) (lf 12953526455)) (lf 15638249700) (lf 1026926274868150283)) (node (node (lf 1286173) (lf 15704457312) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 891813891624452122) (lf 13624729795) (lf 13624729795)) (lf 17181687998) (lf 8412580074508629049372)) (node (node (lf 29140078370853) (lf 134704134553680) (lf 29140078370853) (lf 29140078370853)) (node (lf 121510062301325) (lf 891817192172601406) (lf 121510062301325) (lf 121510062301325)) (lf 3244337) (lf 6443139112))) (node (node (node (lf 1663115) (lf 14630420532) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 1044931879700398088) (lf 3154468903) (lf 3154468903)) (lf 1576312652513787934) (lf 12483387432)) (node (node (lf 10403111059) (lf 1026926274868314176) (lf 10403111059) (lf 10403111059)) (node (lf 12953559197) (lf 7674566191972782178324) (lf 12953559197) (lf 12953559197)) (lf 15906676909) (lf 125358956118027)) (node (node (lf 8117414157133615939724) (lf 1103472078054785036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 112163408068740) (lf 7674755349754201849888) (lf 112163408068740) (lf 112163408068740)) (lf 3211529) (lf 119857237393436)) (node (node (lf 30239724216359) (lf 134706148212846) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 7674737351848366751806) (lf 7449731147) (lf 7449731147)) (lf 3547567) (lf 119858310578220))))))
set_option maxRecDepth 524288 in
private def p19764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32fe204842e84cf037c219426584ce09942a84cbd991206aa65dc3370aa130a6614857c997312dc2984c899912181a65bc5c518dd32d661f81ee9967057c08b4c998c0e32640a24cb1882e3082656c321052e156a64fc353071d09b627d826a84d309b42a6826898f313e42a84c3781fa14c2614c59b0235196e1ab83828cb313ec137458d810a163411446578b16167c303435d86ba0d6c29846558096099c1f2809e860f036c183457180e215c2106c05b041919360328c368ad30fec2b4400580ba0012322c18918f118fe0758c288c6b0624656411b8312046a319c071193d18a602781ee80d3015c034406780ae019a044c071011105160398144871f01741c7408580e202121c8c05d0721082e02d820a823b016408e411980b204621d2c0770749021e03880868c4b10941e1460f8c9a18a2306c6590c1d175632c85d48b5b19642d6456d8c8a15b22e2c6550b89159e32a85668bff195430645fd8bfe17f22f5c5ff0bd517262ff85c88c47189431146178c4a185a309c6250c25182e312860a8b6718942d946318c7e18ca308c63f0c2118ae31f862a8b7b196c31845bb8c6a16ea2b5c6570ad515ce32b85bc801f15cc007456d8ada003a2b5c56b001d159e2b3800e98b3034402b8c58989b01f46264c4780fa311a624c07d1891096e03e825a985703b461543b780fe0eda051c0790145027e03c809e897b14cc25e421380c6084a1dcc07f0771086e031821a842f018c10b421580c6085210cc0630431090603e8240847701f411d423d80fa08f260bc07d182d08fe03e823e872f01941cb409d80f2027204dc0790135028603c80a0897714cc25d44c38a66130a25fc533097d130629984c0982301ec608415980f605620abc07b02ad01b6022806c981b018c6064caf89fa154262ccc5900cd32ae12181ee8bb3129c01545d187ba10c22dfc63f0bb105ee06985be82f305ec2a781788b571404135458f8a020f9a2b7c04101ba309a183ccab091e163c32a85b5054206ba0a3c073028d08ae2b78306828f051c11585d10b55187607684308be318742f8434f8a82153c1a44347869e150c1a345a78caa169a656c0f30231186e07082b28b2b078c60a447f838e07d2053c0a70b2a18d430d847e9957036c1fb80a6995316540534ca781de102c06245718ae20222652c28b056517be301857c8ad3015c03b85690bdd083610680a6994701f414280c4877701fc1dd4ca18162030c1574009859a002264fc02f011131fe05882b28b9f16042e745ef87e6015c1aa839d071d046e02b811a8bbf02b405f82ae8b8b163c053456f8bde029a104c057043e00cc03341f98b02177a004c0570ade18742e282090012000c0fc456f80ae16142d18c7e841b15bc10645ef8b2a18d42f74c9d815a02fc1594c9b84860aaa64cc59f0b5131c600780a718e215aa639c07d18e5180632286008c13072413745f38be6182264bc333056515c62b880a6992b012c12e8c93839207ba2c8c591014d316662c81aa99230ccc16e4c8f8b02162a114c0750451323614e832c9917015c068818903560464644c59f0b71174631a85d08ba703ac159458d8ba618742c6459780f203841308596990f192c2fb4c858bce171e31f85c68af715ec30b4c8385460c9a325c64d0c95185632c86149903103406245cb8caa172a2e1c6450b8531662dc85818c8a16022dfc05b044216fa303c05902351736161853798b214da2dfc03100cd162632b85888b2f012c04d45758cae17322b7c56f0b8515c62c786550b0d15a630480a70aea165a002c5bf0b8a15a42b8857d0c0e00140344593814e0e3c2c986058c8a181263fc0670002046263ec045184d31ee63d80a68b3f19142cf4c7b8b3e15be3228592823f029c2c9856f0b3e047a2f0c5710bc10016002838e8b3719542cd4c7980b200cc0688c7780ce18f6053863d0af931d632a85be98e7072412046038caa180a638c6570b2131be2da81ac98db035c0d580a70c7a16d20adc07b02b531ae05682aa98d3029c2c9856f0b3e046a0fcc11900ce166c32a857c83e307c400b81f882bb01ec07f815c8bbb0a9405385dd0c7b19542c745798af218f2633c019005207ba632c0e7055d318e03d815c98c30b7c09182b905ad317e213862083a707440e9853098970bfc23c8c4a8af715ec3284c5d82460b6262dc08f07e1316632485e38cb2178a2bbc64b0aee17dc1934c5785320c9a2f6c65b0bd9187e30a86590c3d31560d383288bcb179419485770bed314e081853098a30bbc17882bd0479313e32685e4989b075c148823c989706f4047817e9837149460d4c49851e08ea623c28d0479311627c8c4388ea0ebc1f346218a6a124421ac64b0c9a1882216c42d016210d2620c015004e0dfa61fc1cb03920bca12dc1c904b608ea61ec30b05dd308e1af8c2298770be41794c398aca0bf42a845a18c6a168261bc397186b132c2984c33816e02f40154c31839607342984c2f88320312616c0ab01720702615c40b086530a615980bf038101b602f80e700d9309e02f806c984b03ac1a082b2984701fc20783b6984301941ab8396983f140429384790602154260ec52718370bfc60cc4790aa1305e0e7823a982b14dc25786490c4f19643134c138a5e066c0ce82d6982304140ac4c0f8542148a606c1cf051a086a127c2a1049d) (ReplayFast.packedGroup 6 0x46c08e80f705960b345b082c105ce2f826c3c0bd015601942198bea96b312e46c34ac1897209840f941ff80e200bc043858b0b0e16042cf85c500ce07fc08c4abb95762d640b28ac09577059c0b08aba9b530ebc2764da7859a0a0463d4da58a0202641f84da386aa0e926d0c0b90036056460c8c62940b178c16146618cc2281c0b28a3e8cc3059c0b08a048c3f017c03880770cc228341eb8a86871f017c546400d8c3e111a001c00d00060e3a51ec06100be28f252cc05f14b1365e17d8d96943f019450f839d073e2c5250fc06500be28841cc8a1e9b3f0e741cf8be4840f08242be82070b893676151832c974f0194031805f14d62e141118ba4970f018c02f8a6f170e088c5d34d9b895e19a633482c29b330c8c6c84a7f843a29fa69ac3011a69365e23b815102f936560798c689b2711e41bf4d91817602ac1594d8f86160bdc1a64d8d88ee15426c5c06300be2a7c5de821f173d2e36110821f17193626032805f150a087c5ca4d87802200740fa4d85817a02ac2194d798a9235e2182c18b06090016002820a9b070be41774d8188ee060a6bfc417072d35f625084f49a6f0f5c698c359076d306617d8c189a2f10e41b38530999302ac054835900a200aa1d3c475074e120264cc18f01ee058464c4bc99a2e14ea5a9c0f918c52cd620984e706ce0ee257cc2f71a6d2bc6697864895d30bdc2a84ab58246267a4e2c30f15dd267e21b846b132b0e1c22c46d786e212b235ec3731a5d19fe1d783ee8c8f12f425d80531a6118ee24d822f09dd183e1808501013209ba2f6c1e1053a09522e3c04d0145113603f807d19910b3e307863a828f1b5c2e386bd089a19fc181853500fa01ec32385ed138a26544cf82cf04fe07140c780f7028d19fe2e386bd0d26113405a80a9004219fc14f8213055e2cd45d182cd1791125623e8494955f2f0c56d8247179d2ab6181855c954f01fc03d847708dd2a9623c83ec95472be4578816315491b4e64481ae8a6f14dc16246a780f201f4137826909fe2ae2334c62b0bcd171e57486930d4e113436b86bd156a19a417e80b500f201f4010807b042619fc29a864f0b8e2d4c0ed86d304de0a641998341044a2a9c55682cd154605840b28aae96a70bf403c807d04e21b4e27d86d28d4f1b5c08485390c92178c16286a6956b2ad40ed8b5302121a9c29b82c696a70bf403c807d00f605e40c083410a9609ba574c6d70cfe1a9c573c1df0b992ab603c807b155a2a9a551cae71546058c5744b238886186616285eb0c312ad617f807900fa01ec13482710682152c0bf4aad956a0b345738b2302ce2ab2577c5650abd2ad603c807b16a62bbc0b38ab49af70bf403c801300fa008461c8d7999ee09c25abc4510abd2bee13780b501520aca55fc4990a612ae6009802103e92a9e03c807b15722a9c57d8165157d2ae655c8b569aef0d546a24d7588660fb2366c57b0885113603f807b089a114423986cc9ae702d405482ae9ae3153c1a84d6f8c4e12ba579c6530a692ae6579816715712a9e0b08163154d35b621b848308e535ae14681cf042935a614385668fa31f843eb83710fa1075e0ea81d70a61159e0e3821480b7016c0e1856687ff0ffc1aa84c70721359e1dc83bb08ea34626b2c07707fa17126b1c19d05d2055a6b0c0eb033306640624d5f839208ea6aec19705120ce41904d5b9a96031403d82f29ab3147c6abc5790c9d355627a84f9076d354e20b855a86c7113c1b1855b09a60e5a2c6c1c50b1935460c780f70289353e14483209a9b03541f98c689a9701f414780c49a930a4c1094d478206318a6a2c56b0afd31a602c8c688b9f173c1144d43838a08a26a0c053005534fe25185309a7b0aa417e8501012209ba69dc4c109fa13fc0514387881e0e1a63dc18918f6047269cc19d05d20a3c19042b585d23122156c2b5015e0ab22fbcc4f0bed34de18482b705d934d623c809903050e1e1af839686fb0df400c83869a6701341eb8d3186b20dfa697c62709590f261ba83c89a5b048c22c4d2b846a30ea694c49b09d9349e23a83af08d5349624f802a9a47192429a4d21893e12740154d1f88861104084836b03060fc40d18d1d8836125a68dc1511a3310dc2364d17990e0ca268ac2a104a105b6086816c9a2708d42774d118906157a687c23505d9343603b8071078f10941e34d0b80e601c40b5c1a702d5192e32585349a1301dc1ff85c49a0f01e406f80c49a0b0b04681c01503dd340623c8c4b05fe031403c817e99ff15342a783e699fb11d423845b7835616dc04245ef809a02721c7c38f0bde01a267dc59b0b0d33e60b38084860b09ec192830499ef14cc0fa4cf5894213b2240c48119e710dc2354cf1833603fc0ab4cef8a020fba232c465182133b614482ae99d7039c674c047184d339e0c982cd023100ee067803b07820222663c4f7198d33960ab815b020a11aa2ecc4a90bb10d861b183610a61338e1ae837e99c30d1419f855099bf03bc1594cdd8516157266dc04f0c52009408b4cd9867a154266bc4f909e531be2cd8c6e99ab126c25d4cd385160aaa668c0ef0861333e061842e999b15942ae4ccb83420c82617c1a1185d332625084f28b6f16242db4c2f852e30ba663c49b09e5331601780c90b19330e61480668b6b00bc033410f8b3216d408781ab19830b0c2f185f5064d)) (q (ReplayFast.packedGroup 6 0x6c0ac8d8512ee017c003810901560184008809d0136140408f814108ea08a45be8342845301944f48342823f08a40fe80ab0022027405c801b02b20e7c03283d708ce300c24783f70cc6047a114c1fd0172006c0c4815701a20194114841d023d08a603a8077178a2f5c174822100122ff20fec065003609e4140827f17a2358c5df411f8156004404d8243031203cc068803100ca01542e28591023e15f42ba806702f628040fe896b04522efa31ec16102be034403280ab00c6018402a801113422aec5ad8b5f164a2d9404e818907c60f5c1f28b69068601dc1f98b5d02f609e431e4a15884e19c22e1c0070212018402f814082e302e4055801b002205c42e1809a9423323c0bd4a0f81e6046a500cc9700ca2e9c10f8b8e93e302ec05581f3055525de02f806500c228dc0038a85027a29440c480f30c0e167c2dc8d85152e036421381ad02be059c50880d900be01940308a37031203cc30385a100c629ac05580550022026c121897714e60964213841d14f6198c13c8ca892ef017c0328061146e062407986070b3a15d40318a6b04fe350a017c167005d25ae055801104ba026a345c075038a15aa0b7c037005f032c0434007817a02ac219802f000e019402f816f150a2a0c1cc8a8882df001c017813902dd182e032805f149e29541cc8a508c07019402f8a99152a0e6454f44b5873229ba214ca130732283a1c6ca79073229f2183c06100be28d41cc8a3a82df017c50f8a24805f36140b7839f005e01945f581391635081e125808882df00bc003806517ca04e458a402f873a001c05e80ab00ca00bc2198daa805f001c1cd839d0272361458b40078022007c1bf8007027200ba08ec06300be29bc06c8a46814f2c841a1402f814e12d40b78401000e2df40318061040e0c1c6c28aed160e06540178aab07c60f5c1f28b1f06862c2c03b8055000100be5be8d85077a00bc5858b21023a0d0e6c881f38686336208ec063160e018457683bd0172015400d847908ea04f40ac8aff023a2bda017c0c9005e018c5838055002200741108279071a15c45818243097207ca183c0bd01561a2a103c05f1b6d029e25a816f0802001c02f839d014e123c09e8a16814f017c1038429014d081e038807714020f5c51140a780be28640308a15032a0154053416f800e12d40328d85040e2c6c213806500be288458e860307ee01845758063160a007c008816f15fa0c1c1c084b90cc62c0410f8644860f01940308aeb00be2884301819501aa018c5828055077a0c1c55483d7163235942be8b5904122c02183c06500c22bac02f8a210c0606541fb80d500aa01c40178ca90ae216ec18381af1b322c220b7c06500be2884301806115d606541fb80d500aa029c0558065002201c403b807315522c6457a816f07ae0272301c06300ca2c1413c828116122c4c1d0c3331b21081e09c800683ff02e400d8c6305f6056208ec0d103fd002e30583a0800f361402f84b500c6018402a896b080225dc5878a89167a2eb40ca8bf516b204cc5cb8b770066087c06880670afa180c2cd811d0236001c0058207072125de4b5839d00be25da4b5c4b500ca2c345f5813316ea123c02f8065150a25ac5ba457b8af611020ffc0f703fd0006069822104f21714634857d0002019a4f4c9f1073e27a264bc29904422e9a2e1c2f902ad0e3613c81c3049615c4044838d0b16170c1054a6180c6017c13c827714c12e56285855c96fb007c008853307052dee05d80ab055d292e0a882b705dd25ae00880d100ca018c030801b073a2cec5f68bab03122d645ca82090b0616ec65981ac8df7007c008838309fa0dfa342cb77073a2dd2310cb7b073a2df225ac6210e16325c29a86490c2a12d41cd84450df512d64b58d8709c6325c310866312d602f4055806500c6018402f8055003e00443428d891b3e04e46d88a8b146604cc1c18a4b096a10cc26d8a8908520fd46d385591501367e310896b192e1a1405e80ab00be367c54183991b69367e09c896a9b131a146c3c05f02722a32342c0bd01560e74342813908662fd2342c39d017a02ac0318d8702722d642198685175a087c5cb4d87873a02f40558065086604e46d54c9792d6325c032805f02722a146cf8d868d3b0c0434e4c978c4225ac032806302722eac5f68b591b121a1250ec2cd17fd25ae310896b00ca361458d806500be288458e8a1f00c62c145ac8a1d160125ae05e80ab12d60e74345896b0c42361464b4daf84421a1264bc39b073a2c5c64b8b591605325e0318b07143b087c34241ff82c607fa50dcc29041125ae02f896a9433017c0318a19017602ac1408279143a325c50d470586d612d425687048c43017c21386211b5e36de6c28a249b6b10cc5444daf8c4202f405584331b5d36ce24c84bc9b63018c02f813914c929fe53f8a708c17182c3284daf80be109c09c8a8897e71394271849909812c8605d80ab09ca13fc157462197e604e421380bd01561884345c4331641188621380bd01560194310843316351886213839b1b0a2c5c2728063160e12e4581821f0c421a2a5f9c427017a02ac5f98433161d2fce0998bf29b5b2fa41cd8bec9b572fac1cd8be697e7109c0318061003e006c008801d1b0e0e6c6c289df17e62eb459e8b7717ce2fd422480d103120e0c5ac84b5172e14c4104857d0b36) (q (ReplayFast.packedGroup 6 0xe740318acb14362b12133c0d107360e740d8803101e6099c66180a7170d099e1cd839d036200c407980a5023e05ec102c0a71721046e1cd839d036200c4079806500c618845b78b8102362b0c5ac80a516d9046e08d8b5916d9046e0318b6f006201540e1826707ca0f5c1a18b7f16e601dc1aa8d4502f502960e1821f00e20324104857d0b3631d402d8607071602941054001800e0024044839d073600c409e80f300ca018c02a801f002200043108b6f170209dc5ac837f15862db41e98071019208240e18d7716fd0006004839d000e03cc00082770236007c008837f077a034401880630b3a16842c48583005e019c5658ae5043e2d64562400180120e741cd80070172006c000847908ea056464c8b66800300241cd839d00c62ed40c480d1000e00c407980bd00aa007c0008477076e301c03b83fb06aa046c634859d0b4a15ac2f9820507210006044800907360e740318bb50312034400380ab00aa004404e8adf00e2059c33886770a76194431184910802369c0008bfb07422f520d8cb7d13d5033e13c80d718d10226004800700c2017c008801d036228cc0798d8515120e641fa838f15060cec0ca834514ee022401b803d141a2b0452e40898ada0ef4263805f0362001c0308a3301e63614544800907ea0e64541833b032a0d1453b832b0b3a16242e1838f00c629944ba80bb0156015437d8b5914ba070c2b58355150e0f4c1eb8ce1141a033c64d80888adb017c0d88d85151200241cc82671505131e0d8805f0012361454483991506187c1de8266868b017c0308a3300c6299400f801104f2036c634861f067f0ef41bf433b8362017c0048d8515120e64541838f00c6299403280611516109c19d86bf05b6156454782d9098e14b426d870686771c2c02f8a8b00c228cc0318a6500ca0b3419d8a80865706c402f80091b0a2a241cc8a83071e001c0308a3301e6018c532806519ce2a041958a8b084e1c2c19dc559151e131c38384db0e0a18ac101c64f0a69046601b807101e6062401780cb0b16161c2cf856d0b8a080c08c42638312195c0174259817a02ac2e841b18362034406980c900120e741318bcd15a209645b84263817a02ac219806500120e746d581b101922b64068868513be098a13bc01f00220f8c1bf4263817602ac00882b3055e06ec1a2833f04c602741f18550836300241ce806500c606c46c28dab175a2fd41048574836300241ce80bd015601942be85ff036236b45fa842f077a0f2c5f883fb1b4506c62be859b0afe00241ce800700c6018413b85731b0a2cf45d680f319ce2f842c0800700120e745be85890062007c008837f0172006c1de83d507a60f5c56c808702be05946168b61067606c22c0c00700120e740308b3d01e6018c5d6857d00622fbc03b835500b615d65ac8b968ae7361400380610afa166c004839d16ee2cf420ec18907e703cc303432b832a181a13bc00907360e746c28be683632ba40ab4009836201940048061167636145f580631756109c385827706560c0c16682db0d7d0cae0328bcb03462f7c19c86dd06560a06643853a84ef25dc03281b11b0a2fac21380631b5e2eaa133c01f00220dfa12cc0bd04cd07a61258084836304f400441a585420cb2087cc05073e302a004c00900ca269a004c00712ee00c4032806300c203446c28009021e06940c48b3116922cdc1cf842702f608845a18b4b0afe160c2b985bb0362018403280631662007c0088b5907062cb425581c3054207a20d2c977000e01940318061034a2ee45a48bd903fb03cc1fb41a592ee001c068803100ca018c1cf8427035a16e42c08067140206940bd8bb316b22eea0d2c06517a62d645ed410f8b8606942138977073e043c004800701a2015413b818903fa0ccc0d685b90b3e18d416582e083fb001c4bb8009034a0e7c087825904ee03cc6cc81fc84b30194031801f002226fc5d98259177509de0328061003e00444cc8b43169609666c980a683fb00c4032818919163164166821f17f230045ac8b9a834b00246c28977000e0194031806117d62ee45a480f31b220c8c1998a1d1915043e14c80091b0a25dc003806500c601840d28a1517722d245b58d51031203cc06880310b52169c2c0859f0412339c08741a592ee001c50a801b00ca018c5dc81a5050209fc5ff8d63178d069603080651692018c5dc80d10062004400e811f04122e740f7824304c2095c570858d178d047e0798c28801336144bb800701a202ac032806300c200440af816702c2047c5dc8b4915c22dac0c4809b048600242cb8259173a2f1c10481c304fe173a004c01b00c201945a4806317722f640fe817b044200242be8bff0b96358c6a18bc6823f001c0b3815f12ee034403280ab00c6018402a8011073e18f408f899916762cc45588b431696027404d83e307ae090c0538b47166e07f403b83f302f608842be85850b8a17840d282a4823f006c0af80b9000e25dc1cf863d02ae05640b380650156018c00880f30312047c4df8bab15922ecc5dd8229013a029c1eb8ba5176e01dc1f9827712d60ba45008b85176209ec322427780ca018c5db8077045226fc0538ba5174209dc6a6411f800e03cc05c815f003625dc1cf863d02b2059c032811f15ae2b7457189850452029c56983f7985205ea114c01f002211d41bf411f8172) (ReplayFast.packedGroup 6 0x11e46d2427789f618ea133c4771a35099602c863484c70324319426185ee30f20c4c5650311097e27b8d2884b3067c232422989d23132104c28d182d08160a8846e83ff11b429782f283fb109424841e98a7e156a0e9c1e504a506c60d8869f09ee1a820d8c4ff09f61c3a0d7c07500e2079412985d7189e0b0a0d6c2b705a9063e0f184ae83130c3c2ae4187850e08620bdc025002a07d20bac1c7042d05c61db8cc682df126c27b84bc823f3554277411d8a46355c29d400381a6000a002c0e30141000e00180048233120c68c410f809e045a068c39d021d033e07382b2814f0dd41b987ce811325241ba893480c712940154055899a35fa01fc4eb1acd00f60e78c46806313e425383ad09d9006e00d80310e4a078c396403183be078439f401b8e2a1c7c0f28716802308d4135400f83760bfc2b2834a8013074c1438214800f2bc429a400180c2017c00080890012001c007813d1451003e05e80ab08660e74030813d1651001e00d806100020224004800700c600f4018839b073a00fc00883bd00aa003c6c28b3316a22acc053802f14222ce2007c03f0a96150423a8da11b0a0ef40318061001e2ccc5a88ab3164e0f4c5ac8071005e03d45a680cf165d0156008805504ee0f7c0074055817a02ac219839b007e03441ce806100c601540078b3307ca0f5c1a18551169a2ce403b83fb04f205ec2be85c5031606345a08557169d004605e80ab003e0044217837f001d029623c8182807b017c000806112d9006e0008009017a02ac00d836b073610cc183401b811204f4030805f0002002400380bd015602945148a35003628ec2178259077a0f2c5018a39006e0fec1aa802f0b0e17fc1d2401b80be00040308063145a0224004800707ea28f421380d916b228ac01e81c3023228c413c811d140605c400d8a2706020584338411d884e001c0b3824b0d3a285208cc54f0a9215341a140a5827a153c2a4854d00c2018c018839d1b0a003c5a88b3316b22cbc10f8b2901a208242be857f0b1202941a18b38814b31d403080631666070c13c820b071602145598171164e01cc07a805a810b059c0f4403f80c22df44cb401b803602ac030805f00aa00440b8809f0136289c1eb817501ea28e45148355030e31c200dc0bb00c2017c00e807500e201cc5178a03144e097c171823a801f0184183839b073a2d12000c0070112002402f801f002204f4000803f16fa0214052800f0102006c2a5854104520dfc6d084790cc22852067c58706aa016a00dc007001202240008085007e029400780810836007c008837f0df60fb2007c009000e0224000803f010a02941fa841b16fa04f4031805f001e04745368a0914e2109c03b82770036029c531401b80be018c09e8a47031203cc00d860718d2167c13d8a610b72299c0d6815f02c2358c520400f8012001c0448001007e021405283f5027a03cc02a800f0312036421386070cc61c2c2cf8da718d216e413c81af017315dc29d400f8df60fd45be80f300be01545298a0714b201dc1aa827716b20d0c5228a49007a070c06d8279001e31a42f9819503260ffc52b8a4d0ab2296a052c13d00be007c00880a51b0a295419f803701e6098a052cd8516fa04f402f8a55142609dc0528a7d014e2a7a052c05f15360fec03b8063019e29ba042c03f003e00441bf803f16fa02241e983d5068600fc1eb80850002017c05280711426109c33140a5807e0f5c1e983bd010a0004044813d0012001c08480b900be006c0528a551492281c1fa8a5901b604640ca818f14ae28fc23381ff0306056208cc03700be018c523827900aa15c41258b591489029601f83d7077a0214000800701e60024031805f0232284c5048a0b07ea029208dc46702b104660c4800701e60462042c3cb010904660b3865702dd04462938458819f03cc052c189019d00fe6c280090002017c08d838d011204f430580d70312001c07981110852046401f84270da500fe0528279027a182c06b80f3007e339c16685a30be20c1201fc05f152600fc1a98603027a182c0c480a501e62a4408f833709ca138c24c8cbd00be25e405c80ab003600440af81610136027469d8a4304ca11d40ac411f831203cc02f80550cbe32240d581b1023e29d434585908233017c000811b00120e34044813d0c160c9408c83f5023e2a4208cc05f0002046c004838d0112001c09e860b014a09e406b8189023236520d8c05f0036057c0b08d6314850466151865c8223002400080a500be046c1c68279011204f430580d70312001c079805500e200dc0b38c89035a06ac213832515262a441a9811f0b8a04642cc836f0221047e02f840308022a842ac8a9c82370004044813d0012001c02f8d850c16180c0c48b2116f636445f9824306460984214803702ce032c2db40a580c6017c25a8a68810b02f4055842e80033614004839d0736001c0188089027a018c0d880010236034404280a5177a2ed408f8067014e2d645c340a581a20e6c1ce81b103fa0294133811f04120812133c0d1073a00c40798d8b198502960fe839b073a06c405580a5181219545ee826113e102961cd839d036203cc5ac80a707ee2f52042c39b073a02940428adf16b22b92042c16701a200c4008801d141e16742c48cab010902961ce803101e6018c1958267177a02945cf432b81a2)))) (q (q (ReplayFast.packedGroup 6 0x29b6028837e94d703b46404a698aba0a4425182f102060562533c28b1ac12996189831101891c2e17b870a868702341a14a6389de082426d4a61949a0aba52ec07900fe0fba06ec42f0719027e06e809e94b70bbc238448188ee120252cc4c3097a12741bf4481943a11c4240819f0189295e24f81eb097929560a781130301294e0cb817894a300ac0a68794949f01ec03e82f2947b150c0c142ef80fe28f20d0c1a105dd20fe0a7883e949b0a1414584ee94930a1411d4a47815e08ea517c49b097a28bc522c0530975290e05f8c6a941314b40e58a08948306746314a3f804a340a51ec359005528ee147824086cb0d941db45e58bca0b0a51cc12318ba0b5c10ac293042928de0a5846c946b10bc2984a23944629745c68b829467077c1124a31889230c2517c49b09e6324c25e442f857210ba090c121028128ae21b8a1c944728ac511442f857600aa205c40b085d28b614a82148843108424b4a2b844608745324a2988760aec2984a2781322a92512c12305b5288e5d18b8d14ed2886160835c81f703ec61b456b837215aa50fc47919dd287623b846a86d310e41b449138fde08044ae483f887e11b20ffc8530f4e080441f401f8602126c27d823509de007c0a8847703fe1564178401f893613ec11a84ef09e6104c00f83b706b212ec28584e28157109c2128912803f007c24d84fb046a13cc03f84ef0602026423c833b0c1e0eb4138828b03d60acc05580eb005605340bf4a1b9ab214ea00fc4fb0a66287450f8235093613ec27984ef08262864180807f076e007c50d4a1f8a6613ec23c8c38943b11dc61c4a1b8a260c2c062814905e12866180808d055209ba1e7c3cf0aa1285e0a88470942b20f40f2889c8df70bec18d814905dd128e18c86fb05d9018e29884a300c520ce0a882ee816f02dc41980bd12a120ce05e883314261a2c05e888e942702f44ab45ff8bfe161a508c48b0ab5283e23e85050ac51b4e36980c4941b02540524a0b940e0c9a264c201099104ae20c855e824f049c095817c941312ec02981ee940f15e42fc42b199a203bc06182b094070a446664a01854604724f8c2a1053e1f1a3e4c2a1053e1f224f5c29f0a3d27a621c853093bf0a7c08e49bf92f2269e02681808c6f0a8428f45bd899216f431b470586161c124d0c4370a6102de05e80b69333193c31884c8932f106c23e8490930b0a5410940b7816e255a4bcc17d0302037c04f497782460b72366c3090359099e00b802906fd02de05b893b1a46185413384408af714cc55f426792560dbc48f40bd8906099a05bc479017a04644ab857b08f202f408c897505f613f41ca80b68c8b0a8405c40b7816e32d4260457b88f202f408c893a896b0de426040bd82a2255c0a880bd12760e561b5857a817b054427e8479017a05444ba84fd072a12ec261849f03dd0e560a8897502920bec23c86cd09fa138c5f981ef0c8a00a415e81c7063215541dd84b5011e0e546ad433788f213f404a833692eb11e427e8019012a0dec1dd4645992607bc15e82ec8af715ec29d40b78a5a127c32240a980f201fc05480b71ae9187e38a82ec8ad303b430f40bd815602f42b4843307cd25b6212842710d525ae212851c8f9f0a7c3d8479585de0bc403e87148efb01ec03e82f08e2b0af415f802a8e0b0bc403e87048e170c2c1a54707884e303a1ddc3bb07dd08f6142823c8e0b15941858c5105e21bee148855c8dbb14fc2ae422985da08a429846d3837a0d32366c53309fa306235fc2b7062e0bba34ec2b7062e0bb2345c1e518291a160ef82c28cff0a8433bc427023919c6212811c8cc70a840f28cc08cc315042ad465f8baa192232ec5af189e0b1232bc1e503c61e7a32ac1e503c61e92322c2f305de0a3c11e463d834e0d1231dc52d05d918d6041816a8c67077c3f64315856e0c54176462f856e0bd22e1c2990b8518860f281e30f29187e23c8c5a8c330dcc220460b80a60e0a303c3751a5d180e012823c8be7037c04d45f183be1f822f0c619088d174618d855e8b9f130c25e837b1a49172e1818c568b8b11a429845c383460cb22ddc1e5058516de29385508b530bdc15b830905dd169608683fe8b47012c04e42c78c5e17ac163459b862e157a2ccc2b71a7d165e1af840f0771163661d82ed033a05621f8c40708650eee1dd840707e10cfe19f84928b0b009c1dd4583834e160621384968aef2fcc2614575850a0902214c025004e090406183ba818302fc06084288ae713a429d4571884e14722b4c01f0ad115b621c802a8ad706cc0624569817a0eea2abc3170ac513a623c86490ca218543118d1e898f15942ad44b58932136a222c445094b185c316446588260a44214436786ce0d6425d44358a0a2ab2214c24100520eea07fc19b01fe05621ffc6cd0a690fde0ed836b09810f7e076843287431794162439186162bba1aac10d06a90e3e01582bf071b10ec298438b821a1df2092c1250876041a1aac1a7058a17dc196434585020cb205dc01903e9007600e80bb04810d0e1548272867f10d429d433b86f607b4260433786f60fc202cc05918f50cae14282b281af073c1468240807f104c01f408581ae0212183c5451af10c1606a856881a3106c068401189f60042103c039040d0b8e23a867e85ab00dc67c420588ee081208dc19f023500be01b802e859b) (ReplayFast.packedGroup 6 0x365c3a04b8d8532106c2914b89971202da5c5c579181d2e262808c18970f06f41a843498aca0d225c2c50512d521ce21388729707223c5b888548437086c60682ec888f04342234a5b8a5e0adc15c815714b505a60868168970311d427e83ab06f20fba330c4890cc211bc0ce856289eb1984237846b19ca14ac1c885570ac634e427a4b7f946e03142448ab6946f121c28884c6890312041d980c5090b121451b4b7d82020b025bdcb1306c1076611c81d896ef078c163818e84370a4c10d43498692157a5bac4f918312dce185834907212d2e27b8b4a96e3120c1c84ae38aca0bdc5714b6f890610dc6934b6d8a0a33325b5c1e5140921c62678a9c90db14542ad43498aca0d2c1a48a670ab9029e05387d10fb521ae1498cca8fab21c4435837510d91f463e880a706de1f52053c0a70fa105f6656855e809305fc024817c96d3013c02581808adb015c110827918ed03f607e856c8b1b0be411a8b0f003e163256ac4f304e2104c69b4acf89f236a2018c029047608fc1488030958f13ec11a82f904e1282e1ba84ac84d3282c28f42078a0209a4139854f05f2081c1f6403d807a0b720ccc07f08220662123c24715aa2b1c1228ace96cf14fc2a6834896cb0bdc1a54b618942126c26e4b5f894e27a25aec4ff09812d6e2828a8496b313ec11a84f296ab0ebc66b4b5189f2140405b4b4f81c6026a513c501144d092617f834c848f091c5e082491725091e1258247171528f62a08a3c94a70674529406985d2358c15a8c6308ee2a8a01ac035073e01a2270c4ab09c1095e1428256969b0fd41cc8c9e9697126c260405586ae01525a4c40d168f03bc2194b4589f609ca5a1c4c71a712d0614580c5056610644e24a8184422a020ebc1d704812cf625084eb09ad019e069806684af095c157405f80be039c0624b3b86ba3502034c0d500d12a8e180808d030505860b08aa29673112c2984b2f85f22cba0f9c3d303e52cde4828763021a21a251bc477146d0f9e23c83e688ff14cc23f4b05809a14cc582411780a2045a582c35916092cce17089e28cb7013432d4b3197322ebc10f8a8c965f30ec0ce82ec88bb067c22e815a965b28240f84b298a620b9427945a78206055a0a2c7a90c421f2a07bc0f70b0e169c0a24a95873a0e6454a4b2787a6116c555470585ee1c12592c425092d0bd603f807d00f60bc417a854f0a5e11c2590c07900fa196258fc4fb08992c7603f807d1af902a627e80a8816b01f403d82b7187502ce05a80b3028e0c8258dc07d00f60c5c3174b1980fa01ec58bc2f705e12c5621b84728b9f13f42e74b138052009c16044bb89fa12ea572c49915c900761388273003a328a510c027087a33f4510846a880f0c042034b0f8936009c11a82bf010a331c61d841302aa0eda586c07d00fe331a585c23505f2004404ec27101c20272584c2eb0a612c1e241855a922b25ec48a89f684c7323c131420b873a0e7c1054a4f875213b2105c20b13e524561ce89f2860f14a42a4802100fa004c03c8a4f060e051a41bc5330da713944f146578f62224c0f088008c67195c31988368cd314cc27244b38a6601140fa81c903e215242a2856f00da09ba218c6690965101e53786d287a30f4407184070861082e4f680530cb5070e0e1827904151d9e48a810d0ecd2c161eb8384960703ac1394aff80462bfa3b5c10d0ed52c063c2810d1285196e299865a95ff151c2998545002601fc1f683848ad7151c2a4856b018a03840c14afd89f62bde25084ee95eb27145338188946732145194aef85d609641144aed89422bae28584ee95cb073c26d4ae386160d2221ac435064d2b861188c3a95bf142c0c44add89fe12f206ec0dd0055299e20c8a66840b0ebc1024ad9891a157a56bc419082233d20d0c19f03412b4e28584d694ff10dc1b24a5f95a629fc52f4ad395a6088410f8b9295a72e241118ba895a30a8c3cd4ac98a9615340bf41f980ce088c0fc409f8a96153c13740418082027a2e2c5c505e5059627d823505e20bb42968103023613ca0b0cac902ca0582565c4fd09852b260b38160825704ac28c4ac585220902560c22702860bc446d4abd97322f3c10e8bae956f1594532855e82c32af40b08ab682cb05945aa4abf8fe21ed40f287a49577077c0f0889a80cf00cc0334ab385fe05fa558c1d704752ab60ce82e919c92aae2088d30854b075c62441f983f20a92033c22300cd28860cf8156851b00a40138a20807300e4043421389fe12ea0e7c1cf051a084a554c40507f21242542c4f715092a861d78cfc953b0a5410c4a9b8ab6120c54bc411076d0b3e21183710a3a0b3c2564a93836e2a4618683468017002c29a4a8f876a11aa545c05305dd2a262418a2a800709e40014a87846e08b405b440b832a0fca132c02f19f60992074c0e908152a1624d84ee950704246cb4a8181a601a253ec1e31b3529ee250808481b7036c1964a7989d60ee253bc10d058901961cd8c0880c301940308a75886e120c22c4a7385f2343a538c30b1999295e22d84ec943f021411a863a810b13ec6894037806e0212385c5650e15285e04c8a1e88cb11dc50b433b8a020cea103c4eb08c9004617c8010819b033410342e389f20b8a16ac0cb05a920fe23b883e87d713fc52b43e987d6152c1f44a6f85520a9c06245178a2e1572500ca010f6d)) (q (ReplayFast.packedGroup 6 0x120c56949958a8615724c8c50b0ac526360a487d4922f122c06243398aca0ce448b492381e21f4a436c30f01661f4a3d5c48b10d91e5e3cb87aa8bef17dc0d24921971a0b3248fc2c3058a076c2e1c1090b851e5e0f287968c2f0ebc30b45c39a6a170c37446078602181a48ec17d14a6157a32bc48308f508a612c8159057e08a2050c0e101410006000865681a30004068491b80022eca48cc0011531037600080dc922f000453348f58002296a240c001090123ce0008b7e869300041a441998002066207ec00101f9018e000806291e3000459d48c780022a2a462c0011681101e0008406917b000451a4875800234821c7c001071d15ae000856a90e7000457a481f80022ada30fc0010c3d1f560008a6e8fa700045324795800221ca177c00105dd10be000842e8e2b000438a476b80021e522e7c0010b9d1da60008d4a8ecf00046ad475d8002341a3a6c0011a011c9e0008ca6818b0004062402b800200aa375c5d901091b9e2808c388233050c08c46478906271222ac45515610a3e1208ac5051e157231dc4a114c5185e27c8b9c8c0f140404c82708bd731cc13745c780020d2418980d114de2e1a2c8c6071a45124e17c8a9e888708d431d8b588147028c2e3804b169510ae0008a6b14a2269220fc41f05d22a8220fc4f9075e156427842059a4e08142958475075e2d54556846e807300e420f89170e9a02f43b48509021a124a20fc039083e120c221441f883e126c27b8039086e120c5b7842b0abe15042c8442b8072120c21b841f093613dc299874d08562ca409889948b2311ac2718646883f00e4241841f0bd6150409c842b0abd107e01c84830c2e1504423803908ea0df423b842d09ba27f44c889ef13f2157c181841f0faa1d9c2c8848f1791185e01c84830bd700e42f584438a16110c2b145eb89ba267c09889e48bd300045d98a8f0055176600085d88927142429b89228887124c3a6831705c210ae20f874d060600e405e842b10ea1cdc5e481a710dd10ae2158109058a17a42f5861702122bcc2218918885700e43a680bd131a10ac2c8c76b123110ae01c898d0e9a02f420f830315e617343b385fd03b60c9c62a829905421da40088726883f124c42c88f5092600e43a680bd0eba14dc08688f08457142c53d40ab88ea31e201cc8c51236124c479891f0dd61b9c3a68921117a14d4324864f0ca617542bc85fd04562d84042881f0542303c0d28327084a02ac20f842b0316069c14184f90b2213bc2c48227049e00e4128422b8a6a194c2fe849311e61bac37388c7123a1f4c1518327065a276c11582cb0402061c4e148c7918a124c479891f0e9a29ec40f82a1055a276a462c9210a0a22f624988f314360a8c3e94493918a248448d88bd08fa1d3418582f70aca15742828a1b0a6a0a64328834d0c46068c24948c5890622f2461c47509f22ba2460c22716b522f61c8874c908f142c2ad415788ea0ebc27c8d2708de307421f8156801f0c3c007474d908e1d34463480b89f615423a6c8bf118a23042d285cd0a6a1d340ed86490c2a11041b58b4b11860dd434588bd1016026417141e98942142c0f484ee8457062c50d811d05060fe406c822a86570b440e7406181d60caa000c00100c12ee60fe896b176f11f428284c692e308744b844a5894a12b2525c2fb14951ba618080990a0209ca030c0610dd12ed628584da96e72b3c2958d26934f01444d34a9f89f608d469582f10a5214b42a8855501092a6617b830b0efa2dca068ca65069101960688a9f00ca302a54ac4ed09e60a4455840d181a22a5454c49e9893e071c25e4657985e066427646338c66195a2c9cadb02ce2de2201c08312f90d96231841106c901761a9805c81bb27a406e405d80ba100c2c94bb3887e10f401547a58f4a0a843e6411799be030c5a3410f821e045c2604bb187c617ba5d7cb59082602125d6c04b03e92eae27d84a9046613ba32cc2f9046a196253cc41314f10b9e0ce82e70b4d000e1ce8002932f31144cb8d2697530c2c17b82ec965706340ca8b2a94cf1574533855e974f15941858248974b08d454243bb813214041dd45e583b617925d1c36b08811d2e0cf815a89a71d2c26982f911c52e862128522973f0a8c31e474b973e1d2c29b4b9f89a60be44264b9d8a1633d25cdc0e518f92e5e0d38d9c9723138c0b7474b89a60be442682f90602134c3a5810d0ea51d2e17c830105fa1d2c17c83010ea223540d387bd17070a046ce474b8e96211408688b68b6b310408b40c9819216d239fc19715b105a6086865d02d1134e18082f909a62e0a273c8930e7e069c43144d3886e153c2a4854309062c1c08c855f15fe0c74235841319e2139c269845897070be417e854f0a86120c5c18118971f2e3c28443a1834e04341d04b8f8eb2043446c4b8991ae29dc3ab44d389a614625c1c55f033a05f257fc437090604642af8531033a169a569c99f08a233c468c4a9381562782534c48b1aa528865ba8b8887570eac510416585f205921a1c2ff068529460778cd294071284569489f85be2a4a44bc4f719a9066e03c8afe82bb066c0ae4887863229a2439c2fb14a1219e1888a028ba312242e8474181be17ba10cc2930431142644b889f110e14d41ff88550ca2188c44781090e8221cc24b429b8536142428f47419706219c44b81a3034e) (q (ReplayFast.packedGroup 6 0xdec1bc8bdb02de0ab445082e106d6126c586853317a62ed42238a2319d202bc265844b1561111e29d86490ca618542fe871d088e1f7c55b81a70f8d2f7e5ed816b02de22845eec49b17ba2ed2558c7151561111e22387ae8f93272c3e4879c97b72e440b54aa989ee2d2c24d826718822f642898aa9047620b2312c62512d60e8c5ed4bdd899a308c12f4bdb8a0a097a25fc4e3097d08f611e833305d92f66542825f0476030c6984bd799be11a45134afd846623d23d2cafd0f492f5627d838c97a7142c5424b57961a2f1a533ca6719bd2b4e5ab82dc89431284569899097a32e742714bcd889204f451e817905d2157a5e5c13108b11f9e1c38d7f09e11f663f3896b0fb12bf61518afc940712842858a03186a136a3cfc79912d61e7a11bc23701892d0e1bc8aca83d307a44c8850b16850a960f482a5132125e65b48978978f144c28880c4978b1ef43e085910f752f06419881e977f250421289269767128427d82098a1608245ce8c2309b5145e2b283110a2d2bf614f881c8413142c0e78afd04112a8627d850b173a2ecc61c4553875e11d4550846f0a56154c5674bbd89ee085c45089e8977714d432488df0c4e234c50588ca9767116c26349238aca248c1a6486790ce357a1ddc47907752e361048a02970f345c1f74b8586f61302457c8af00712dfe209855a968313cc27685131abd2ce65478359198d2a2e54584f295f720bc49480830ef12a5e54b855a9553006400b85130a2208ec1db84f29403056c0ce819f0abd27f607d802a87630ec427ac51109d903f633084f480a3014424d8b0d04ce310407e8a0080631764018802a90d71e3403e85d913fa00aa36ec36b08363112104c4a10a1608240f484ef10d61b72222c375088a282a54ac2ed033a0bca1f8c3f107dd11c60a88477087a0ed42384a61894e00c60188908813b02741354a1189f2335c3db84ec94032d2c27b82ef1529247e2888a1092130eb466b44118822131a459c48b08b111361d68cc6871b11341c648af89ba1d1a094c12908b1132e2658b38871b1284031c38d00c600aa455c3871afe097a454c0270705229620b84c69143073c4388a848703014c1c0482d96960bbc663480981d629823dbc29104751e3627784f100fe17623b5c06500711d665fa8a8d073e2fa23a3ca8d17ea0e745f6472f8516146231ec14f005505ae0b584e90e8e14242d288aa89d305ac27480b7114113a60b584e9115218f427e88af16b622aa31ec16b115e22ac27488a9116618f44048c1503c21eda31ec50116b513a60b588af114a1094500421b8e5e0434416416b843605ac28485350c92178c5a0421b82d6142429a86490bc602dc10d868509d205ac28485350c92178c10d86850e4113a653b87e284371cbc2d2882c831b01f403c8afa82d713a429a86530bfa19242d685090b9a076c29b8909123e14040c6810d1282315431e83030532236417c82730102025c0b581431b061dac296837916b906360c6875905f206344848509123e1ddc29a86490c2a17340ed850108820dac260852d093e12643c6821b05c21c844a2c2011379247e284818d0a6a14dc32485e3123e04344a2491f8f1214d432485e30a122cec3904909831a142427485350ca617f432785790c92178c484891f14ee250449d8c5509060c0c5c28562923f23dc3bb49098ee229dc49344e9831a1d8428485a5120506360c685350c92194c2f185fd09d2247c28444e989d224ac05e88ce89d313a447bc5350c92185422086e186de00e2274c93b017a23620c6c903121214d4327857902be1b8437186510c46063447b83010a020264274418d884a25ac59281fd0a462aa413e818d18d92d9603e807904e1245e1b5891696c315bc6758272959713f45f98aca922f076c48b4b5b860202642b94b418f861a1440a4945928a1f8c59dc1e305852b5637480610c0d2b06138857504e52a66100886492430b341778a268c4318840a281e10ff1245e49086e89067123448b436394d20d8a17ac2f5106521b6185886c8b9f2a642e7444385f2110a1d5c47507552a6624e8a9891eb2b54277456d857623d20c8c0d30ad901a60ce806881ef064407b488786062b0205fc0bf110d120621b84808fa30ef43e84b0b89f62c2a0fcc0d303f128be27b8a2e8c3f1df430f4b2997d22fb41cc8bf4962b0ffc49d4af586ba29b221ac6530bfa193c2bc82a1086a18da3b3c31b06321d9a579cccd09161f4a577c30b13492b4e12c8530956f1e6c0d287c6955b10ec22c483385f61c544194a9f860213fc54f45a38b4609aa54fc6e904e6024c52c40df81be09ba114c19f04512a661bc84ba951f2a146638a8b8a220eda53dc04b009e060a22bcc3108ae0b72537c1db0b9929ae25b8b35160d12de2418cf281bb12dc06e4a67815e333a197c32f19752996299849b145110860d384208b47168c13742d78a5a0b5a504c52d141212f216bc2d905ae27a410a4a2b945633c458a40ff85fe360201ec2b7061202dc2d48af901fe00f2531c26b175a09ba52dc9c508320622007c2df001d294e1848b6494970c5c5254a518832101a1a2c2a106890d261878348946b10bc06e4a1f85f2287a031c43900c527f61da84ec93df026423c817e8c9b143428780c486c30d8432649c386160bdc4e2818915de2be21a4c2df06912696095855c933f) (ReplayFast.packedGroup 6 0x110c58b8a1f08262632108c371007104d6415880314ee1cb206bc219166101060dd80d7157a297c020813501fd06b60dd824881af073c10b8a9d0432005c01282490a7e1e32057c9b71382087c4bd409d852e0d32034cb131a2d0196032813f1651018603d807f08dd015617f8d8c809b015424c81a116ba011c27f80af0a6606b402684ff09322d741338c410a162bac5ce827706b234cc53684d300c209cc63f8d3080c3142c58384d3086e120c2a08273132211b4159806100d1013626982671582013406b837f013a09ac1ab808d0566329410884da835b015424c81a116ba13fc05780470a660adc17c8ce315ea2d84026827104e608b403082b3015a1afc4d082b70af630445e681ac84770bec34e41a1847602bc0d080b711c210dc54484830b2e34b211dcb4b00aa13dc0d0849904ce142c5758b9d06b234cc5368a9b0a82150c0c082b50ac6120c55541a180aa12640d084c10a7e08ec12080ae83430dac02a823b015e1264299853b0c9218540d0844113420adc46c423b969601540b780af04ce13dc24c85330a162bac5ce83591536150c11f823b1892120c2b1423f856e0c5c25086be80ab08fc27f857705b608fc27f8b91008e02bc2998267048e0c0427f84e300aa2a7c2ba8270848f0c0415b83170d3a0d746718a8714da024c4d2827300c228f211fc23f17220b6c05b8577097e14fc2a58a6b11c108fe02382ad09c62e4416d80b704ce08fc47082e5048e34cc54442e5816e205216dcb91015e09040d0854109062ad2120c1a1090614242cd8b8f0a6d068658a888f071624ea028c4ed06ca158a023c0af001e014402380af05b6126417284ff05fa0aa41538b5d0bde09c403e8267048206244e288c5056e0682172c05105b602bc28b84991ae60abc43980e70a660b7c1a481ad0a9a043e07d810e85b7014402380af0aca0c3c0c4828b0255035e133837f06b60d5c2cc80d7158a136a028c0af00a213a41878189138a2d9c6d984cf08a20b6a031c063005614bc1c9845885af138c56e405589c615dc0268a5880a302bc27484e300aa048c0284055815e0c3c5b3405185ae12f2023c0af001e02bc0b7804709ee2d2c17e8b6109d2126c58685330b6a014415485ef04e2015423d8ce1035b048c0a04055855216d42718055024610dc512814109a2133c6708a571a59015618687690c9a0ecc2764051969613dc2b28494808f13a45a58c4104ce126c0b784f7015e14cc02384e300a229344048ca1055e015411d8d31061206b4267825e80ab038417280ff14923324279405182de13a45a58051123208ea028c0af02de011c27184e916963104133849b09ee14cc23b82e500a206ec17f8b4b03060d1c0268c491059011e2748b4b04ce126c0b784f7015e14cc0518b91085a015428682e508be011a286cc41093614cc11d82b70b5214c46098158808f126c5a58b0d02de13dc29982e5134210dc44f85a70ada11b4023844f0a1a18ec0df864c8a1b2c34548834701e231243268a8485cb0adc18485a9035a14c4267846909d901565c88b4b09d2099c24d84f7015e1504172847b00aa117e5248aea80ab13dc24d854102de0b945a58267069e31242798a85164e117c02a8d2c89d30b7c057449585fa09cc3a0835085cb0c245298809069d08ee24d84f709c6099c5ec850d0a1e34c411d84f2854b270c2d4420991421582057c49504121fa415280af04121d942744209815e0a9400f82e5041205bc5d984e285cb0a9417280ae8ecb11dc312c4ff0a6630e2152c0af054a02dc24a87c2854b125410482a505c20ab43e442a582de228415284e284132d2c24a80af06d614d410484f70aca14cc17f8d8d0a6a193c2bc830b199a14143ec42098f7e08243dd456197ba138a24ac0af092a13a42b085350c9e19442bc8623129a2ee449545718f562f0224ac5350ac202bc24a8b4b06d6007c46e82091195158624a84ff015e14cc23b8561187213a22b0c0af092a0b9600f82e4892b125457385710ac220522b8c561016e02ba2b0c16f169622842b0857105c20ab45118c4104ce011c6748a47105915c60578b4b06d612542b882ff09ee14cc2b28d8c8ac302bc5a5836b092a15842b8c53515ce20c410488228ac30bec23b847102a229b44df44958a122d2c1b584950a6a192430a8ba31695125643b88810a6a082632785790c92183431240af8a6a1944311864f0af208240578571177e23644a085650616047428e82f7053214141a68561034612522b8c91b0a6a19242f18a770c9e15e40578a030eda1d9462f8bb70ae1280e48d82090a6a19242f18a770ca2188c3278579015e2ee43c1491b8a1208260b784e3015e08242998aa109ee14cc23d8c38841305bc45084e3015e0a9423d820891eb15e45d0471d89fe09ca104c4f70a6615945748aa8836f06dc0df8b5682432d5c12f40af82d602bc10482e1169605bc27b84d316c20de424d833b161a14cc13188f515fa08bc01580fb09c62e741eb8273056603ac09044cb85f208d447a4263875e2d54119802b1236314c67e40c984c60322104c16b169602bc1048447961601345634209841205ac172cb4b093614cc1338c4105822682104c0af02d62d2c59c823502d605bc27184f709360822057c16b17b605bc45080af054b14cc5e984370906280c4c882e5054902be0b58b4b17be))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c04c80a505520ce469a8ab301f2049c3e9835a814b183c17186e880cb025c0dd8565012e007423c82ff00ca1544052835106fe0c2c0598313062203bc093886d0253023c1b2412789160e9c534815d022103be17f856506a211e4625874d024e20cc534811080cb025c17f8565014a0d4400e8365003a025c2b2837f0956023c1f283e100ca21b2052c4ab06fe159404b801d08f20bfc19980a50da61542052c37f0616025c00e82ff19da312c189808f014a03e463180ef01ce328427c83330aca120c5448437160e0f54094872f099a1d6401c40658f5629a401c84dd00c90dfe2b28097003a0bfc1a6837f011e0abc1458ccc86ff025c17f801d0aca0d2c1b2c13901490d6e2af855d033e0a2c3938c6308ce0fb2116c22d0cb1045608a8a0c86b30ebc232401d8a761924313801d03b612ba05dc02901750d165e38a1e85bb0b743ca42e383920a3a133c68b101d08de0f8801c815713e45e38a4e812f099c055816b05c60d141ad85350b9a076c04b82370a6e04343458826846f193c2bc8359046d0d6e29a868b0b9a192432781db0c4e15e404b872b046e0dac2564345868a0b8c055816b04ce2dbc1ad4345815605ac1338b6f0ea50b8e055826702d60d141b28b6f0a6a194c2fe8c1503b6025c42f87ff034a069c4444237875e11d427c8c4505c6297420d80e30a3a14145b9866109e2121c11b4365868a02ac29a864f0af2099c0b587350e7601043928c0f0dba001a1a2c0ab02d6099c399884d0a6a1944311800706d6213c4228c45034e347204bc4f905f208d456380970122081403c87150c3e2a543b38bc7075213c2186c53b0c921af441342dd8472187a055c2dd061a02ac2ca87e30b4a1c82055c565068a099c29a80ab0ea60d6e2d288d2815702ac1acc36b15e10c3616e85090aca0c341a2c30b02c90c36133800706d62134055c56505fa140423a83af01560b8c6bd8525012213cc11788f285bb0b7434584ab0b2a305400d85a50f350b761338509068a001c16e836b061a1ffa1a2c50905ba099c60a800703c20dac3d7830d85ee0c2c3be85650ba20e4462282e31186121c07185290946031216ec267000e0dac29a8651109a188c42783af188a0b8c4cb8b4f0a56005c5084041875e2d64221852b00810a5e013815884cf09040ed8c1484830904026826710f6090402682670ede169449241d9857a0762120c04d003a099c14b828105ba090429b810d127e069c6ce87e085bb099c02688f70ee9090644984e704810b6e15b82dc852f013400e82670ebe23fc2d2886284cf084413385090ee21694493426784220a5c00e82db056e0c5c5398267061a216c43c87fd034e0d1216dc2110e9e0b6c2ca8537021a1f5a186c68b0a6e0434410426784ce1ce216eca730b96004214bc35904220c3400e816b0a6a192432985e30bfa2cec4248297158e00440708299194a0b741934297852e1ff21acc211061a00742ca885a861b084438d85350c92178c3d68a770fad0846108800685bb0c0c50f42b588fa0c0c4c840fd890e0ecc07e42678d161ca20ecc4a903b1000e1108002847f129c1d84205894e242209ac2fd0b8d035e03085e88083107c102400387ea000a004c00905b9007609a800f026a010406b830b047e099c1548d5d056a142c28a801c856b013406b835b04cf035c11f85590616010409a82ff0aca1a9c15a850b0a2a1f4c2e3826706190ad609a82ff00821a9c06b823f06160c4c15a830d178e238215ac311056a14642098a88847f04d402080d7061608fc1ac8d5d0aca0d9418683130ab60dfc1ab801d86160c4c17f87d300f601e4564801c86ff13ec58f8ad70fa90d9602680d706b20d6e19982e486b3035c09a8041047e0bfc353830b061a1f4c1abc48b098d0d0e2b2891e861b0bfc0de8343011a152c564818301f2290215ac47709f60d0c6bd88f284ef0a6466680ff8a0a286a020c135008203fc05b88e081ff010415a804d0a16137c54e80d706160c34199813f14be09da06bc2b50a0a04d42b281ad0532286a020c2b5009a04d42b284770082140c02a85270a4a035c188855908d6165c20983b90a3200a46a484e509b1035e2b28d108083013409a82b50a0a142c28980ff061601043d385350c92193c2bc879f16d61f02020c4df00820ccc06b40ff8a260bfc2b281ad055e03840de80ff02720d2a186c04d05cb137c4f242778f4e09dc3e042b5809a08fc666830b1775035e10c84df01ae319455e40d789be035a133c477096e10dc2cb8bca847f159458340b585fa02d41a44135826a013413382b5178a15941858165047d0ad602687b30e3e16943f04267826a099c2ca82b5026a099c16dc84b0b22212215ac13504ce16542b28135061605942844267809a0ad413385350c92178c5c4426785fa1594185816506161594498826712b10ad6449887b0a72193c2bc885112d60c2c5b6416582ca157a09ac135056a165434587990b221e6a15ac2b5182a1e9c0f087f6856b159417b830b056a1ec413387ac856b0a5c18588010ffa14e4327857916da25aa14bc1e1182909de345879c826b013413b81350f8109de18582f70aca04d43f687db04cf109408e829915c6091e09e834c826b091c29a8ae70c92178c09a424790061ecc43d8893053e19c2120c53b0ca2188c592423f8fba16443f1422d846a) (ReplayFast.packedGroup 6 0xeb2175c5330936111c19d81eb046a11341c742cd948a12f20b8cc67192605c20d4c5510a520bb206dc1a901b6125a142c5650a66142c28b8285108d0abe24d8b5903d607b458783b50055030e01380c2850b13dc5e984550c7506d665081b48463008403e801300fe07dc27d84f283cb024c13741e189f613d2023c8811286011c414894111aa078449f8a6f088d011e02381e511fa25041f288d4808f250c0f288fd0aca235449b8881128200742e6893f03b614cc461804683cb1f7c14e832303ca090c17082ad139507964a188d5056e250418b88810d160a8449f8533093613dc29889370762286a0f0ca7d0fbd075e150829f0f5106e60a281d7182a06e20a2c14503ca0a840eb81b90a7619240f086bd15a107960dc81d7023a18cc21381e083af0f0415684e513b506e63d281f1094e0e0a0dac565055e1f4c66e41b389a61c720c0caf3098d059e1748a3a829f0ef465f41478496032208bc3bd06f9044e2258360820b059c637841c820727a44c240fb931e154207cc5950f7d030e06b80b6818313ec180827304da024c0da40a9812609ca052c327140e148204ac09506f60fba044c31315b1009e0138d35060227bc07c8089014a181c30781ed03d6045c49040a5804e34d418089ef01f202a403d80990a6602941bb83791702285c68b82eb0182351a052c0271a6a0c044f780f9015201ec04486e9018625d443a8b5d06f200ac11880a481871ba41428301004e27bc69a80f901520224299815117ae075a052cc9d18c5009e0528027015214cc24d80fa815302a424d833b161a0ddc0a3802a81530de41a54027804e0c0423c8099030202945868533093607940828c52814b022404c8479060213fc0d980a9066e0b34552844306f2040c0c08ad503d60ddc0a6814f014a10a406185d30c1d040e27f80a9059a0de423c844302260792054c1b905ea11e40548099060213fc29983eb07c2044c0c0814f029a040c08283bb19722b0217ac08908f202a40dc8ad5013211e418084b906ee29541dd41b98372026423c84ff06f20d62013c09908f213fc014802700320de4490856906b10796044837715a902960528b810c79022623c85330dcd015602a8949113a0dfc5914055913a23b425f80b712aa11c40a88477099620f402a896105f60794203830305ea02245b489a7136112fe476896512aa124e23b8151092501564b288ed00aa12fc49a4055913a23b400f883d00aa243c4ae84251716179c2fc81a50346255454182c4880f0154487883d142a0a8466042c78a8214fc180808d16062a8a02ac407058e23b402a8965096315940b244078376015420382a7174e23b2203c2c711da01543888565080e15940a48b17046a2692203c40701620d144d242c7861623b202ac89d12ca0b1c4b0853300aa0dfc3c7883d09ee126c25889350146020c087897c858f015450a82c7126a2594258cb6f12a90b1e1de837f01120b1c258405592ca13644b0853309ee01544aa44d9907a22742658a15011216ec2f3862b0961132e4b288ed097f035c4aa44b78bfe021a083c52b0a5a041a25ac86105422002256c9990a6912a605b83e595be0bdc57c8239056e0f9416f86cc894f2afc2538abb0caa201a253c7f1157620ea252cb4300990e4e17f85330aca0e4a250c2fb062e1afc34e8a4b029a127c24a8239046202da24fc37b169625d224ac4fd10ea12d43ca444789fe126c00f82351696132c5aa8446890f1a1414e8a3288cb007c0b2445f853e0804519868487e31a7418b899487830fc43e5829f10350dde0f681eb0055002629680088397072c5be42e387820e642c586010c0a0d4c5a68377098a13820a2c2e3028a218c0ef881a88b320ac2f8888283c307843cb444380f201fc1f6422d8aca0c2c116816480ab159402a43cf8a66010424d82350676081438a8d2b165e304429843cd879a0f3a217c22f04e1107e00a88a8876f345c1db43f58a8235c21f8c2a305421e821f3c3d509fe2d2c56043e59ad6085417643e187d600ac0f685ce87ab13fc24f81eb0981037e06f85a2824b0aec09243b18a0a0e9c02843ad8b7a14721d3c49b159d0e4e23c8cae87170de41bd842e87070ab42728b9286ff2524086878e86cb04343f2435b905e043439841e183c607843fd40f1812203c21acc3f108590ce61b9833886970eb450b43398072129430c430d856e0c5c53942e5890e0312171c4ab0c4106d611980d0833301f403c826e8047004c011838314b9051e119860681df025c00e847902d603bc1d784b681df025c0778099003a05ac27c814681df00740b584f901de0ebc5ce801d0956057617082e481df03bc01c4147982a076c56380990602234c2b988dc81df14ec32486bd061a1a2c43f40d789f211e417d80d70b6e0d6206bc1510aa5034623b883f01ad02ae07781b5037a13e417f8565183602ac06840ef8e16051c077412789f20ea420683e681df13e423c82ff0aca1c2c63c834b06a2306c60e82890626049c0778025022628441d4856a824f13e42b28c1b189602ac3a640a58b0a318a032c19916fd007604b801d08f2019428086e71af614a405980a5037611e42808d7b05fe159437385290166306c60f80991a6a2acc07c80ef06b60d32077ca41159e156469340b38aca0bfc18586fb09460e44528855c814b11e42b285011af6)) (q (ReplayFast.packedGroup 6 0x6bc12741d38baa02cc03880750d32093414e86828353175405980710352074c34c85ed0d05074e0d485d5016601c403a824f03a617b433d424f8d2e1a3c039869b0b5a05cc038816d0d22035c33241b18b5a0b940398071009a10bc0d7c071085202ca0d4c5d5016601c403a81b080ef175417280b300e201d41de8077035206bc02681b19a2a1a7a0d7c5e30baa076c12883ce83530ef40d781db035106be0b982e5009a090437f84930d9d06a61de85e3058605cc03786b70d5e0abc352407785ca0844306807702e60b94356868b0d8e0c3434c417382e606a437983ad0c92183403b86fc83530b940b985090d161a840d486730b4a1bf20d4c2e502e602cc60a81db0502170c29b41738e1e0eb4324860d0baa16b4059807100ea345435087091a16343433980270de502ce17280b30a7501de03b80710791030e2d6807300e2094a059c6490c1a06bc17280b3003a030c0b986250352093c18484210d4906a6306807700e21c0423a83c682e7159412181b105fa01bc38786cf061608b411a8165162e05cc0d443c78e120f1c37944218b5a01cc038866702da1b1a129c16d0ccd0946038807504a5030e172801d0c921754038807504a21c3c350825303b6013437e80730e0216b403885090da205b4061867284a301cc172801d0c9216b403882510d3e1084026842f8d1e1a640b686910cca030c34d44218c92178c0ed83cf85861a3a128c2e5003a19242ea807100ea0944129829f03b61a1c1a1c285172102ce0d780b306861a9417285950cf90d0e17283e50a12165434440b381660f3a184c0270d8a343407c40b38c9e15e403780b30312141433e89eb06861a42059c53300de0bdc15b8af90b520c241f2856503122714251850502561a244f584990d4202cc12c43cf8d9e0f9438741af8d5206bc34a807100ea0eb432485d50842094a0d7c6e30d820c340d743ad8a760b920d7c6a905ca01cc0388075075a1a540d786df0c9616bc2eb82530d82076c02686d902da19ac06186da875b0b940b5806f075a1b7c21786c1079e0b3c36d442f803e1b021d6c2e502d6025c36084930db50dce36282cf0de10b9617286e506e619e40388075075a1a8c68a842f0bb50eb6389870300ee01c41d685b10c221b5402086f5078e1c321d6c2e50dca0dcc1d68678885f16cc1d6cd0b0e190dce35c83730d461c4c36a84930e050dce17286e500e201d41b983ad0bcd10a603a85d51a2910860ef8680857f34ac11a82bf05e20c6c1bc43ad8b7e3452172c2e50e050dce342868c85cb2dc436a4211807208441b98006842303bc10885390c9221dc1d687d681830304117808d09120b9220fc30108ee030453d80d0883714745078490864f12ac193824303710c9e29d801d0312141420f868b0c9e15e428483270a3a106c4b5800706d621346228848883f1a2c06c44158ee623e40d3892e83eb004c0fa434b89a615941c8830b09061234245877d017e1f5441981bf06950a5e30f829705e10aee304827283eb0084586838a839b13ec0fa81cd04660aea203c02b0e2a2b821c5c54b03ea2d9215dca8b09dd04e63e68723034e1fba012c41f027210ec15d80250af628e206ec533071603721f0c483145629d21b4c49d06d10f1603c807d155e1a4a1e0c5410a862da21d8c2c30a110d0e17e834883030d0c40f81810a2620ca171c93d16e2236a0bbc17707e900ee171803a8757071c5d6436f851e09ba0c3c1cf030e09aa08fca9d181a047a054c4ff087210ec1bb80a900550d9e2e48642840b05341028b750bb213e430f855509dd0cf61518ba0801b10841b7800c849f159412742cf961a0ec20f2c30103c9025623c8094820721c4081429b89f610ba114c2290e9508f619e823c84ab13ec57e41358aca04d2113c367071d080e48988b0823b169402340d99132080c07c889904aa2254113811d003a224c42186310a1203645d2850509921ec212ac50901b208ac07c424f86161192113c0f910de03641138893049e21e428480d900822222127c42306e21b5c167862d0c4e141430986390a12148c27d8235053213c432c83a301020f12113c89910c203643d882a3143614242828ba4823b0364284830d01f1036644c850901b2089c4498801075614d40038c1510c212d41b581db086a047444482410a7e106c62142278a12036439e88010a6a19242ea888916de21e4026808303b61f3c12a421d85c225120d0c5350c92193c2ea8579049e230431b40d982be068444a88010d621acc29a864f0ca615e42fe822711260874430829b0c6e191460781a50a0e062c06c8cb6844f142424d8533111203e406b804d0d6a222407c847708e2054417d8979187e2da44fe421d8342087400e41a18342142444983ab03710686284828509ee2bb411388010782076c0d0861711110a162858a7105090f06430824f0cbe14d210ec895031214143d88a1b095a087460a43ab91320c9c07c42638756098a1ddcb1316bd00f6185855d0722142c241803c84b3096458443b1855e111a07cc0f911ce173442740f9909e0ec43df81db01f2077c4088027009a239a1d8c75511ce011c2d2884e81f3239c42780f911c90eb62f18b3a873725ec1c1c9f3073627b21bfc1e30fd50de65e386ea86c30bf44054359882a22921a5c5651b1d0c9e1f2801c85eb293430d42ed8402) (q (ReplayFast.packedGroup 6 0xf40188417070e35fc610858f0a8e2dea018c01909ca00e409e801680331594034800905fa00c401e80190a32296c00d401980be002428880190482010c55c87d48087002417e80690aca0d34187801a8033144400484fb00be00642b282fd006201a403587d5018a0d340788d3d01220c3c275804307d2182c259828c80d70bf401080130716110a02fc565011100662b2800905fa0064018c28b01390066206803d0032146200dc01d11bd006600484fb05fa01a45a384331642038c1a48273003a076c2e6888a801301a4004801d1116002400e85cd0036169422c4009801200641878a5b05be01aa012c35d170d00661878a5b007a13942b2823700620064012835f184201d41f44025804a00e2018c03909ca00f452d8397004b0b7c00bc0170e8d002611b830f18c20624004803d09ca00c43db802500be14a42968a5b00320e5c0c4828b16920c3c2b289a509f2335c03e80e7036901f645781f30ed5017e0c4830f0aca28b4569403192320f9415b823c804b06241458b4900120c3c52d803d09ca01a42b28a010f6e269427c8a6100621f9c2ef805f024a00943b54009831227141878a5b007a1394010807d002601e403f8b1b03ee09042288449016a2d241f4819b0012335c39740b585be0f12056c01d00d2237a01ec069007a0074056830b11bd02b62b2803d003a01a42ae850b12a100f6034803d15be238201ec565016a00f2034c48316e215940e581d3040602b40ab80690396074c51b8203046e06f40568aa705fe13ec3ea808d0576107a101ca37154e207a0e9c56516e2072c2af831302ae09040ed8069138a007407741cb938a01a400e8b7111d101a629985650c8e2dc45838d110626072c03484750726267c24c8afe80d301a402641cb951235b41f085a706c62682034c53300d2104c1dc8b3514f213dc28589a10fce072c53a419183221ea209cc1d30271075e27f8b610ade0f9a0e9c0550406080445381a70e9106c64028509111a214c29a86490c2a2214220836b1696076c0d08b7110c906ae60a8917000d06a648281a910ba14140d888ff120629bc02683a711f5053e24d814e8353241450d81ab0352067a0d8c85d033e241434588190353240c18688b6833f21740d4819f120106be17d82dc835727c440c41a9920a14d432485e302d6217445b822b10321a143e341a59696097c532804d06f60bba0cfc7c714fa23fc262890509c614d432485e30586076c0b7890283232a64420418780da33ac2614179859a324a0bacb850099056618b8b94829f0be42998235175e2d6417585c5076d014628584f709320adc18b80510af504ee0f6833b009904de46b8267109504be01c84270cee14ec4ef82a10c9e19442bc86230a3a14140c487b9062e106a08dc1d701b214ec32785790a46043e2138038820b041446d80bd127904161718047120a1de40d3894b020a0b8c48283290bf215e402382a1127a2dbc5d08928820b0b8c48280470ef2069c1218303034a17d449e85ad0baa2dbc688892915f6150c31a88871a2902ce2b282f707221c141858b71016e02fc24681590c0602ca07bc533021d01be2948c390aca2e74550891f07a634c202ec06f00b903d6037819081e701bc638405980de0162074c06f19510396037820c819701bc2ee409b82ea061a043c3d5169628ea035c3df068d016e49c85a50ef5010e1038240806f0c2c04d84b0805f12a41524017826e005c03580e516f2039c2b78adb162200bc16a858b0b3e04bc20e8b3e805f2f3c56d824304962abc6498b98802f01bc2b78adb184e31f40218b991622005c5fb802f17da10040d7858b0b7204bc09d8b3f16562de42c980f3019600dc16a81ab18d22f3c121832304ea0aaa017c01717ee309c0218b110ade2b6c097813b167e2cac5bc80cb083a04142ce848f0b122fd40a7802e802f016c2b78ce9184e00540218087002e278c0d48bf5027603a451e817908f22834510819f0a9a318c23383ee810f2c4409d8592802f005c02dc44f17d9005e6138ce917d200b400a856f15b60d4c09d8b790196005c5b1811b17e20fec1df84b70749005e037856f15b6309c00b8ce917d2010c58881a917ea04ec5bc80cb06a631f45cc802d01ea04bc0748b3f077a099404382cb0b0e03dc02d8be31a9226f20d7c59f025e102c59f41a999d22fa41cc803882e70cc4189856506c213ec15481f50fa62f1c20884f082b71d24391845f0e61049e45687eb08be20d2077c5cd10a1030e1b287b48167056c0ac8015052d026e18582ff0aca08b411a855f143e0234178819f178d026631c833c80ef21f43a18083100d01d62f98b4f013633fc070834c80df01bc32483ac80df01bc1d6407389f20ea409384ec80e30b3c2c6406f82e601dc0d4806f0dda1b1c02086f900df01dc0d486530bfa178c2d6817305ca01cc038807500de02cc0ed80c3035e1bfc35786cb02da0b2411a82f901de19bc08483150132183c69a8c25159906be0ed81730082281435240c380e616b40b980710dde1aac0b686c5092619b2059c17305ca02cc12086ef09261b12059c0c30dfe05cc17280b30d960b6c07740c382e602cc19183af00821a9406180990dd20c04513829b19bd01be0d4817300de14cc24d81b1004e0cec0d741b1895605cc1b986ee835f0bac13186ca835306a40d881db03a6) (ReplayFast.packedGroup 6 0xde200cc0210602001c00b84fb003200c423b80610422000400d85350c92178c012803d0092144c02581db04e20234240404b842203ba024c4fb107e158c277878d0a5607942428d4e807b13ec41f847709d608bc119856310d60c840ce81970091009600b84fb08ee0184000846f143a052c295817d09da2f1c42885cd004a0b12018c483003100960ed8109058d0086010801b8032001c00b849b09ee006c01283af0c2e2d045c840258032001c00b849b09ee006c0268b4107660004299802514fe30c2012ca3f0c5207bc160804b0a62118c23483c11239006e00b849b004e04ec02681eb0906034200cc01b0032009c00e804c8037001c10888de803300040dc80f90a76193c2bc8001000e00640cf80390e0e209a00cc007002e13dc24d8019072a130200cc001002e076c2e68018800f00c40008007061a06e4018823b150e0adc18b801b009a01442b38976803713dc24d8533047608e417d86bf029a0adc37d8b1b062e11e425088f100e603140478569004a04540d74007806214ec3248615000e13e401e80270936019400d80699746130200dc007006200f4013849b09f2076c5a083af0035019600081a9008e14ec3278579101e1c1c45f403d800e14ec3278579007a04dc0d588d680871af401c403d8062001c00084f901f22d6c0dc4007800e076c01e85cd109100f6021800703b603e4018859101de14ec32886230c9e15e421281fd164a25ac5d0841b08fa068c2828299063a0c7c542855b1abe096c0e4825d0a82107c0094007808600c4026800101f2019418084fb16ca01a401e82990ce2001c60a88cc80d3232c2c888de800f14ec32985fd0ca2188c32785790ce222d442486c3119a147c06d80b9065a14dc0ee81e7000e0db429183f90506062c08580f280cb03e429d864f0af201a44668065174101a629d86490c4e0c9c505880c80cb204c15088b8808700c429d864f0af219242f1804711a61b2442588c905862e840ed8299009a04dc01ec30104da03045a24031808600c401e4043807a010c18b853b0ca2188c32785790c9200e4032805f8d7a017c0234065807a010c525895080bf109c20d404391d2010c29d864f0af206aa021c8e9000e23641ba88ce807b02dc40a812f01f100c629d86490bc6009c02681db0761008600081b8803b076c00dc5cd1099006642f81a10ffd005e000816a801f178c30a844107ee0b0a004c4cf0311000600080170012159400782fd09fe15bc00c801b09c60fac0c3836e80370064004800f000215bc00b82fd09fe145c24c813b184e0aa42f582728033002400780010c4a00640368b9b027e0fd200cc00f0012126c09d82fd09fe14cc0348b9116960954037838c8003002400780170a66006400082a90036095c0b9806911c1006e00c8001001e0c4c00484ff05fa2d943ea829901fe0d5a000c019002e0024007862505fa13fc000804d0b5609cc1f180868003003c17e800909fe06642b286250a6601a4000801b003a11ec0c080f107b60f345e88896803b006c00782fd001207ac27f81990032005c3128069147609bc00e87d3012211ea00ec00f05fa002427f8019002e07ac51d826f0036159400083510332189405883590b462ec41ec848b06d20ddc0988aac803700242b2800f05fa00041a881eb003213fc0cc83130622005c00d8a3b143203141ac8131116613fc0cc80a8803700242b2800f07260bf4000801909fe0664034849b00361f4c046842d1245006e288823f152e0782000c009001e07ac17e84ff033200641898311002e18942b28335000205dc0de8135013e0194090828e80031594034801714020064007800903d60bf427f8313062218940008a3b04de037c1f1875d07b20d640f681eb0f560da461984e3025a04cc083821280030064007800905fa13fc0cc800909360c4400784ff0aca06fc0db80010ab50066004800f0c4a159417e8277048e0d3a00bc30b163215940078ad900361f540d6834a801f01a400b88e1002e002400783930a6601a42b282f706160e4438282290ab9005e00b81890a260024142800f1722159c4e2830f161a126c27e853309c612ec1668b2d08ae037200bc009050a003c1c9853300d2159400b82f706160e442ae822904c213f42718a08802f00241a185650032157c007800909360a1427e8b4114c200e424d84fd0a6622ac27184bb07960f4c19780168033002400c853314610066004849b001e13f400c8285168210ec46384e309750066004849b0a663414298400f80d2003c004804d10ce319c54788e0801f1594004804d001e02dc142849b09ee0c2c00d806902e2138c166400f80121594185855d072214cc17b806904521c1427b847b15d100262b2808900d20024007801d12a1004e0bf8b5303050026009800f00120bfc2b2801908f231e418380ab030206f40944019846e004e00481bb003200242b2801304921f5400dc55f0832157200cc30b001e02b2009c2ff00f600840098079071605fa007c00f001301a42b2803d00120bf400c830b02ca159405f8aee803301a400c81890035006601e84e5003200c41208043173602ec6bf83810ed5010e206861c8063006400484e500721594280803106822d2403580170e7e29a43ea40318012140400c82fd033200c4615840d01da207a018c00905fa14040cc83490012)))) (q (q (ReplayFast.packedGroup 6 0x88c0698033007a0e0c4f680a70fa200a40118067098a102400489d90afa15fc63a8589038603344e089870526135407183d113fe03144fa827d030a3422014c409001227642278397070e114c4fd802913ea2cac10a83fd01ea270201ec00913b2088c299837d07ba0ef40a38986806313944bd4021825a008200cc019004b19a44bd4019803219a44f1800913b2279c13d85330a9214f409e834d13520514192824303f100860768c2b086610240884019802614cc27289b680270064009401b94c607c2009c0390cd20e6c41b8669001214cc2a4853d0a8a10244bd89d900ae034c0f880bb04860e5c262844f08a627ec4cd8195002613544e0822100360ff44fa83d104de0aec59e803f02ce157a00dc27901ca032c165832305c1004e0ca800913b2034c02b85470a4a152429e854513fe135c13e8405002603a407d85a107e5006602980090a6615242a281f1017633dc1c283dd0575004e027847e8013004c09180090026006c2948c9105b10026009801b00320024009801b05be278a009c01b060e006400982a7055214f42b84013803614cc0f88007094e26bc19983410a6607c425389a30bbe006c18380190a8e152429e8ccd1a2206d428580e1016625fc0098a010eb6058c4ce401b80360b844b3401d800e129a00dc52900360a2414389768037174c165801919be0acc30d80cf018e006c01c8669135227dc48a89e309aa0b4416989ff13ce266c1fc828300b1006e29981b9048600e427289f7130e25ec1cf820b13da02bc08b80c8803314cc26f8968802f03ac0e0400b93ee25ec01c891519620e7c4f640078036005c0058007062e0adc4bb8d6b0d3a0fc42a182950255001e003801b0a7619242f180188037001c000801d0042006c02381a90fc22e7c3ba401b803a0004010801b000e002c01282e10b4a1d143c3875f0e3e080424389450eae1cb410c821703a229ca012c021003600740184021804200740038097004a14ec32485e300362cec3de402580020c340dc40218036169400380970a761924313801b000200740dc830d031e1c6200dc001000e007400d87b309ce2e0c431401b803a00040dc8007012e0c3400d8b6f1099006e12081db0035007600e800b14de2e4200ec01d0a76194c2fe80070002036408d8021061a21140038001003a14ec32985fd01b2046c010830d0f4e001c000801d0a76194c2fe80d902360084186849b0276193c2bc8b0d0a660cf46ce81a70e72098c39d40218f261fe45cb8724803b0004005801d05c22e445de89bd03b617340ff401d803a08e4542851100022c3415e814f0052126c299800b1342126c08f82e1172226f40ed85cd0041007624d84f7161a14cc00e8cc7004a0b3411340258016138a010c1b1032206843fa82010f250076005823509ee126c5c884e302f1002e0128533093200f42858b1d09ee2f4c12f800b00422b941af801d04720e3c5378174803b009401e850b04be2f4c0108ae5081e00742998001171a010c624844f1321010e0ea811280430074012803d000e142c0058bd309ee1264299853b0c92185401080650086072403440438a7619242f181a503b60b0a010c50b02b2155c2a182590d7d0076012803d0a16126412f8b1d0a662e9409d8bab004228d40d283b50039008601e850b1756009424c813b174a0004003800b09ee03dc12f8b1d0a660eec17084d317aa00ac08085cd03b6090426081d707ae06cc31f81408017009401e80d90002001c24c84f701ee142c5e9804315ca0e24022853b0ca2188c0108859084e317c005849708fa0dac0d181e916960b8464a81608043069c0104045807a036400380010e6a1cdc29c84270c9e1ccc2bc822b181e1c92021c0d90002142c29d86510ca6188c2fe8039084e125c248847d1322155c1818845034e320c38b403d8a1200e40008017004a14ec3288623000e010c29d86510c461e0c213849108fa1d84091877707fe19d429d86530bfa193c2bc84990a6628a4383821b02761c840318c830572083c1818976804b001c01c80250a761944311803d0a121e240008043823a16942c181a8807b009400b8039008a14ec0218648804b00e4012853b0c92185401e8619008b00040d480470a761944311864f0af21924003842700be125c18b81a70ea100f629d86510c4600e40038001008a00f406c84e70b0101160008007008e06a42c18774807b0094018c00700720ffc08680310e5a0c343ab4031800e00043af867f0f0100960128007012e17340ed82410c2e016a012c001000e025c06c84e710c600865e482b5067d006e60a80ee803321545c782c4800f001c00c801b05f6005c00081b90a662c3401280d7144200840a68031040a08e41748c93092900c623c84f7012a127c19b8a7b07520f7a010c01701ae00040dc802105f600c41e0849e806300040dc801711422c3424d8533196a0764252838e804b001c00b80010032006c0dc8b0d05f601346338a3f004a11dc0a88c3f16d200aa012c001000e006400d81b9002e0824010c4f7161a126c29982fb112e05bc1668a09145e28fc649878d05e6171428882051a61006e17d801702be000412184fb003e124c11a822b003619641388d6909be0b84599818d017605ec5e18adb137a09fc0e28cc5151a01140e68205080d006e17d8079011a024c15f814d0292) (ReplayFast.packedGroup 6 0xb40078011011a000401881e901020152008c087021a197401a808d0002009c0188143012605b4041801a801f0014016800f00260044018400f8a82003c02e807d009e0b140d385e30bea0ca4181808d0abd003e2a0808d002600c42af800f0606198c0064005805a016c04680048023019c007800d008201e422281a8801f0064020801d01b200ac00780a3007601dc00882a113050076020801d0066150401f855b0abe141418182690542013c1d08050807f010432b40338a82017c030805d084a0a84046855b0abe141418180a4803b126c586801d00532c3c2238b5900ea0dda00ec0410936153c2a0803f01f200740d38035011a156c2af8095060613ac2f280288033152c24d804101ee010c03c806700e2006405184030099006624d8019010a08ac081805700aa08740194039807e0434022401d8a821174037855f05ce0072014c49b005100ae4b680d8802f0ddc16b400b8016018a002c0d90072001400781a700b2005c191803b00e6004c2848097012613e4035807f004e0a84295806519ae13b41488239178e10ac015808b07d9005e01c80d9034e003c01d80690c6a16cc2fd8016800b0364191800f0076050c28482a1012e01a403b84250022275c0028982812f004c0498096801f003c02c4001806a02342368000812f11bc000409588e60002049c3af000101fe0a9800080eb0ed4000406f88c20002036c45b000101ae0aa800080cb10f40004053887e0002020c477000100d621b8000805f0bf40fa400980122ef2007c509000201040074017991a00d2008ca43007201dc02d81a70142005c1588ac2801f0be427d8235001e00445638b6501c2124c0178345178e0c6407e80c4805f0c6c017400f83b6003c00684af0c4e18e40358231010a00dc249850500ca25ac28f806f0546014a035c22b061a003c11a852d17520572032c03100c201a4049806d00ca150403a807f00d6059401b83030742019a03fc06100da01a40868b71003701a4033807f0035024e0348b7100c201fc036811902d1024602e81a70099023e0008b6f006102362418000800f001c580400d800e0032044c0070271021e003810480ef001c03b4081800e056a03fc00708290156003805480fb001c1ad407b800e1e9203cc007166d01d600386f680e7001c35d4071800e22ea037c007121501b6003892880d7001c4124069800e21f2033c00711f10196003892e80c7001c3914061800e1dca02fc0070f090176003873080b7001c4344059800e215a02bc007114d014e00387ee80a3001c417404f800e20e2026c0071039012e00388d08093001c40b4047800e228a022c00711b5010e0038762807f001c3ad403d800e1f1201dc007100d00e60038742806b001c3da4033800e1f32018c0070066244447780b3000e00cc48888ef00620d2a019c00712be001c28480310f22252c53b85e30bea2e5c3f94031800e23bc0038a12805f054c178402989f609ac17a8270804f11ac000400d804e24cc4ad802f113624344a380290f1604340068038805f23ac016cb71000100a601288ea804f00045b78962804b02f40004023828605a2001c003005d008600188bc803f000c61c401d800614c200dc5f70589006615b8070802711d4000400f80820b3a004c4f702060022000c007112200044a9837f001e24b4000895300720dc421888908003004c00088e3003e255a009c8e3000222440098019016e0a1409380548033004c007894f085a0b845494013801e24b401c84230026014421684e313f1004e05b8000801f24f401c8001001e009c009400f807224f400780138672254a007c8e3000202dc24d8039129e004c2b28907106a0a845a88427127a2244291800f0c71004e0018a210003001c00c80010026241c448894f05460d5449e4019800e1faa009c0070efd000600080130006006401788e28033000400c89530efe224449e810d16ee1faa00cc001112200640938055050a255a00cc00100270d2c4714009839e2bda001c003027e20da001c0090a66006400985330006009400d84e513ed006e01c853309ca082a00cc4e513b1002e00380c2800714cc018801b0a66000c27289c08007002c00d801d000600cc26280130a66070c2e08c750b1215f4540802109ca27dc00c80350cb627b2001c4c50036004c4b789ab136a000c28d89b3136e13344dc401d803a008c4b782211355008e1118970803b00244b989ad043e26ea005c013001214cc26f89d913ee146c00589fe8037004c00485330a9215140fd801d09be35ac4bd89d913ee008c00d89b704d6088c25387a30a3612b200dc0090a6615242a281c70035008e299824303e200244ec89b7048a271a010c0130a66139448a401d8a66007400984e50041007600e801309a213544fb851b13fd008648a8038803b131400980090a9215144ec89d512e6134426780d513a227741ce80210052260400e826b039e272419582d3139a264c141819300ba0c1401189ce803b002400989d909a227444ea8021135a14cc00e4029801227644ea8021135a14cc2a48545010209cc00e4021801214cc010847f075607c44e7802d1302090c01d4023960a274a010c05308fd00664db800913b214cc2a4854504e6261c0dc84a7046e0ef406640138072006400980090a8e14cc2a28021004a015c27289d9136e)) (q (ReplayFast.packedGroup 3 0x14c01082ed008d001600180f90096109401e8b0d0936001400a805300420024023800700e20b8415189e114ce272a003c059093613ec2b2801f008201b401c884701ee01541008988800b0e8c0258425007a2c341bb8b4b06d60f0c3098641067a25ac03885050aca2a6a001cb0d093600a2000c025000a000415b800f00060c5c043807b12ee07ec00880790016001c0ef810f044a0d9c6074011855a01ec0dc85e106d61b8400d8acb19b6262a007c00f0007000c000400f80a20174002804f0122008c0008317056e1afc31785430aba00c44bb850b1ad50006002802d00020174028804f009a01ec1aa4001800a) (q (ReplayFast.packedGroup 2 0x26c26f800705c226f40448b790c7e037a003c4fb006e00bc00f4005801a012c02c80f9007a001400f804100722dda002c05903c601c46b78098800713ec24d80030096016407c800500ea2e7412f82d70a0a076c4b58a050c71001600180f90096109401e8b0d093613ec0028b9d04be01542828017002a) (ReplayFast.packedGroup 1 0x23c00180010006012c02c8049007a0a7c0ef82c301f223d42f34003806213ec0018005004a0c3417c822b046a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19764 : (runProg 6 (evenMask 217) (s19764,get4 s19764 0) p19764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h76 h84 h90 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s19764 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5201 u90 90) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z6713,Z926,Z926⟩,⟨(R u7 Z1995 7),(R Z7780 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3635⟩,⟨⟨Z247,(R (R (R Z5375 u90 90) u106 106) u112 112),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z6839 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u107 Z2438 107),(R Z4139 u84 84)⟩,⟨⟨(R u65 Z427 65),(R Z5612 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),Z7088,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2818 126),(R (R Z4635 u45 45) u53 53)⟩,⟨⟨Z703,Z6058,Z703,Z703⟩,⟨(R Z1761 u100 100),(R Z7481 u52 52),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3353,(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5258 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z976,Z6741,Z976,Z976⟩,Z2041,Z3760⟩,⟨⟨Z297,(R (R Z5427 u29 29) u53 53),Z297,Z297⟩,⟨(R u56 Z1197 56),Z6877,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u121 Z2544 121),(R Z4239 u53 53)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R (R Z5685 u45 45) u100 100) u124 124),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1600,(R Z7165 u52 52),Z1600,Z1600⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z4917 u53 53) u84 84)⟩,⟨⟨(R u71 Z751 71),Z6266,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7571,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3427,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5314 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,Z6766,Z1075,Z1075⟩,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z3831⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5524 u29 29) u45 45) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1282 u90 90),Z6939,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2611,(R Z4371 u29 29)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z5770 u53 53) u106 106) u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1649,Z7260,Z1649,Z1649⟩,(R u126 Z3202 126),(R (R Z4948 u53 53) u90 90)⟩,⟨⟨(R Z808 u112 112),(R Z6442 u52 52),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1937,(R Z7641 u52 52),Z1937,Z1937⟩,Z3500,(R (R Z5109 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5345 u90 90) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z6806,Z1114,Z1114⟩,Z2328,Z3931⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z7017,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4453 u53 53)⟩,⟨⟨Z653,(R Z5855 u124 124),Z653,Z653⟩,⟨(R u65 Z1700 65),(R Z7357 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u127 (R Z3261 u125 125) 127),(R Z4987 u53 53)⟩,⟨⟨Z877,(R u61 (R Z6551 u28 28) 61),Z877,Z877⟩,⟨Z1966,(R Z7736 u28 28),Z1966,Z1966⟩,Z3550,(R (R Z5151 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5218 u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z6718,Z938,Z938⟩,⟨(R u71 Z2010 71),(R Z7810 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3651⟩,⟨⟨Z270,(R (R (R Z5390 u45 45) u90 90) u112 112),Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z6843 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u127 Z2443 127),(R (R Z4175 u53 53) u84 84)⟩,⟨⟨Z440,(R (R Z5634 u53 53) u112 112),Z440,Z440⟩,⟨Z1580,Z7121,Z1580,Z1580⟩,(R u56 Z2832 56),(R (R Z4659 u53 53) u112 112)⟩,⟨⟨(R u7 Z710 7),(R u61 Z6119 61),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R Z7499 u52 52),Z1765,Z1765⟩,Z3373,(R Z5043 u53 53)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5270 u106 106) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u29 29),Z6749,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u56 Z2049 56),Z3778⟩,⟨⟨(R u71 Z318 71),(R Z5460 u53 53),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z6894,Z1222,Z1222⟩,(R u121 Z2551 121),(R Z4263 u90 90)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5715 u106 106) u124 124),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7197,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2953 121),Z4926⟩,⟨⟨Z778,(R Z6342 u52 52),Z778,Z778⟩,⟨Z1900,(R Z7586 u52 52),Z1900,Z1900⟩,Z3445,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5329 u29 29) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z6782,Z1082,Z1082⟩,(R u108 (R u107 Z2216 107) 108),Z3859⟩,⟨⟨(R u7 Z335 7),(R (R Z5532 u29 29) u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6964,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R Z4384 u29 29) u106 106)⟩,⟨⟨Z628,(R (R Z5781 u106 106) u124 124),Z628,Z628⟩,⟨Z1654,Z7273,Z1654,Z1654⟩,(R u126 Z3206 126),(R Z4964 u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z6494 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7688 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3515,(R (R Z5119 u45 45) u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5350 u90 90) u124 124),Z164,Z164⟩,⟨Z1123,Z6810,Z1123,Z1123⟩,Z2339,(R Z4068 u29 29)⟩,⟨⟨(R u71 Z367 71),(R (R Z5573 u29 29) u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1487,Z7038,Z1487,Z1487⟩,Z2758,(R (R Z4482 u45 45) u100 100)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R u61 (R Z5947 u52 52) 61),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1706,Z7377,Z1706,Z1706⟩,Z3318,(R (R Z4998 u53 53) u100 100)⟩,⟨⟨Z887,Z6602,Z887,Z887⟩,⟨Z1972,(R (R Z7746 u28 28) u52 52),Z1972,Z1972⟩,Z3569,(R (R (R Z5168 u45 45) u53 53) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5228 u29 29) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,Z6724,Z961,Z961⟩,(R u71 Z2018 71),Z3675⟩,⟨⟨Z289,(R (R (R Z5395 u45 45) u90 90) u124 124),Z289,Z289⟩,⟨(R u71 Z1171 71),Z6851,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4199 u29 29)⟩,⟨⟨(R Z462 u12 12),(R (R Z5648 u53 53) u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u127 Z1588 127),(R (R Z7135 u28 28) u52 52),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u127 Z2865 127),(R Z4704 u124 124)⟩,⟨⟨(R u7 Z719 7),(R u61 (R Z6163 u52 52) 61),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),Z7517,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3384,(R (R Z5052 u53 53) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5285 u45 45) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,Z6753,Z1054,Z1054⟩,(R (R Z2079 u100 100) u120 120),Z3784⟩,⟨⟨(R u71 Z322 71),(R (R Z5492 u112 112) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1232 u120 120),Z6910,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z4285 u90 90) u112 112)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5739 u53 53),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1634,Z7220,Z1634,Z1634⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z4935 u124 124)⟩,⟨⟨(R Z784 u12 12),(R u61 Z6371 61),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1909,Z7598,Z1909,Z1909⟩,Z3455,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5334 u29 29) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z6786,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u108 (R u107 Z2222 107) 108),Z3863⟩,⟨⟨(R u7 Z339 7),(R (R Z5540 u29 29) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,(R Z6982 u28 28),Z1372,Z1372⟩,Z2649,(R (R Z4407 u29 29) u53 53)⟩,⟨⟨Z635,(R (R Z5824 u45 45) u53 53),Z635,Z635⟩,⟨Z1658,(R Z7285 u52 52),Z1658,Z1658⟩,(R u126 (R Z3210 u125 125) 126),(R (R Z4969 u29 29) u106 106)⟩,⟨⟨(R u65 Z851 65),Z6506,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,Z7698,Z1954,Z1954⟩,Z3522,(R (R (R Z5128 u84 84) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5357 u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R Z6816 u52 52),Z1127,Z1127⟩,(R Z2346 u125 125),(R Z4094 u112 112)⟩,⟨⟨Z386,(R (R Z5588 u100 100) u106 106),Z386,Z386⟩,⟨(R Z1497 u125 125),(R Z7058 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2769 u125 125),Z4531⟩,⟨⟨Z686,Z5978,Z686,Z686⟩,⟨Z1724,(R Z7434 u28 28),Z1724,Z1724⟩,Z3326,(R Z5008 u53 53)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6634,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1976,(R (R Z7757 u28 28) u52 52),Z1976,Z1976⟩,Z3611,(R (R Z5181 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5237 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z6735,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u71 Z2023 71),Z3715⟩,⟨⟨Z293,(R (R (R Z5401 u90 90) u112 112) u124 124),Z293,Z293⟩,⟨Z1182,(R Z6867 u52 52),Z1182,Z1182⟩,(R u121 Z2535 121),(R Z4215 u106 106)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5670 u100 100) u106 106) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u127 Z1594 127),Z7152,(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R Z2874 u120 120),(R (R Z4907 u29 29) u84 84)⟩,⟨⟨(R u71 Z740 71),Z6206,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,(R (R Z7529 u28 28) u52 52),Z1819,Z1819⟩,Z3412,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5296 u112 112) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,Z6758,Z1067,Z1067⟩,(R u121 (R u107 Z2123 107) 121),Z3827⟩,⟨⟨(R u71 Z327 71),(R Z5515 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z6923,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2602,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5762 u45 45) u106 106),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1640,Z7243,Z1640,Z1640⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4941 u90 90)⟩,⟨⟨(R u76 Z795 76),Z6398,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1920,Z7613,Z1920,Z1920⟩,Z3471,(R (R Z5102 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5340 u90 90) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z6791 u52 52),Z1105,Z1105⟩,(R (R u107 Z2241 107) u123 123),Z3875⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5547 u29 29) u53 53) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1391 u123 123),(R Z6996 u28 28),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R Z2663 u123 123),(R Z4431 u106 106)⟩,⟨⟨Z647,(R (R Z5839 u53 53) u112 112),Z647,Z647⟩,⟨(R u65 Z1692 65),Z7300,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u127 Z3257 127),(R (R Z4975 u29 29) u53 53)⟩,⟨⟨Z859,(R Z6526 u52 52),Z859,Z859⟩,⟨Z1959,Z7713,Z1959,Z1959⟩,Z3531,(R (R Z5140 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5366 u90 90) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z6831,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 Z2394 126),(R Z4115 u124 124)⟩,⟨⟨(R u65 Z418 65),(R Z5606 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R Z7072 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2806 126),(R (R Z4559 u45 45) u106 106)⟩,⟨⟨Z699,Z6010,Z699,Z699⟩,⟨Z1744,(R (R Z7451 u28 28) u52 52),Z1744,Z1744⟩,Z3335,(R (R Z5019 u106 106) u124 124)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R u61 (R Z6683 u52 52) 61),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z7769,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3617,(R Z5195 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5202 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z928,Z6714,Z928,Z928⟩,⟨(R u7 Z1996 7),Z7800,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3642⟩,⟨⟨Z267,(R (R Z5376 u90 90) u106 106),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z6840 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u127 (R u107 Z2439 107) 127),(R (R Z4151 u84 84) u106 106)⟩,⟨⟨(R u65 Z430 65),(R (R Z5613 u53 53) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,Z7090,Z1553,Z1553⟩,(R Z2821 u120 120),(R (R Z4643 u45 45) u124 124)⟩,⟨⟨Z704,(R u61 Z6059 61),Z704,Z704⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z7491 u28 28),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3355,(R (R Z5038 u53 53) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5260 u45 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,Z6742,Z982,Z982⟩,(R u56 Z2042 56),Z3762⟩,⟨⟨Z298,(R (R Z5429 u29 29) u124 124),Z298,Z298⟩,⟨(R u56 Z1200 56),Z6884,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u121 Z2547 121),(R Z4247 u124 124)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R (R Z5703 u53 53) u100 100) u124 124),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1606,Z7173,Z1606,Z1606⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z758,Z6294,Z758,Z758⟩,⟨Z1871,(R Z7578 u28 28),Z1871,Z1871⟩,Z3428,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5320 u90 90) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z6774,Z1076,Z1076⟩,(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),Z3832⟩,⟨⟨(R u71 Z332 71),(R (R Z5526 u29 29) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6941,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,Z2612,(R Z4377 u29 29)⟩,⟨⟨Z599,(R (R (R Z5772 u106 106) u112 112) u124 124),Z599,Z599⟩,⟨Z1650,Z7265,Z1650,Z1650⟩,(R u126 Z3203 126),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨(R u1 Z814 1),(R u61 (R Z6443 u52 52) 61),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7650 u28 28) u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3501,(R (R (R Z5111 u29 29) u53 53) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5346 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,Z6807,Z1118,Z1118⟩,Z2332,(R Z3947 u112 112)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5564 u29 29) u45 45) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1481,(R Z7020 u52 52),Z1481,Z1481⟩,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z4455 u53 53)⟩,⟨⟨Z654,(R (R Z5858 u53 53) u124 124),Z654,Z654⟩,⟨(R u65 Z1701 65),(R (R Z7360 u28 28) u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z4989 u124 124)⟩,⟨⟨Z879,(R (R Z6562 u28 28) u52 52),Z879,Z879⟩,⟨Z1968,(R (R Z7739 u28 28) u52 52),Z1968,Z1968⟩,Z3564,(R (R (R Z5153 u53 53) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5223 u29 29) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,Z6720,Z940,Z940⟩,⟨(R u71 Z2012 71),(R Z7825 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3658⟩,⟨⟨Z286,(R (R Z5391 u45 45) u90 90),Z286,Z286⟩,⟨(R u71 Z1165 71),(R Z6845 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u127 (R u107 Z2444 107) 127),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z450,(R (R Z5636 u112 112) u124 124),Z450,Z450⟩,⟨(R u127 Z1583 127),Z7123,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u127 Z2862 127),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R u7 Z713 7),(R u61 Z6127 61),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1768,(R Z7510 u52 52),Z1768,Z1768⟩,Z3375,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5271 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1049 u29 29) u53 53),Z6750,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,(R u56 Z2050 56),Z3780⟩,⟨⟨(R u71 Z319 71),(R (R Z5469 u53 53) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),Z6896,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2560,(R Z4271 u90 90)⟩,⟨⟨(R u76 Z578 76),(R (R Z5728 u45 45) u53 53),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z7200 u52 52),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2961 121),(R Z4929 u45 45)⟩,⟨⟨(R Z779 u12 12),Z6350,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1902,(R Z7590 u28 28),Z1902,Z1902⟩,Z3446,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5330 u29 29) u90 90) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z6783 u28 28),Z1088,Z1088⟩,(R u108 (R u107 Z2217 107) 108),Z3860⟩,⟨⟨(R u7 Z336 7),(R (R Z5534 u29 29) u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z6966,Z1341,Z1341⟩,Z2642,(R (R Z4391 u29 29) u45 45)⟩,⟨⟨Z629,(R (R (R Z5784 u53 53) u106 106) u124 124),Z629,Z629⟩,⟨Z1655,(R Z7276 u52 52),Z1655,Z1655⟩,(R u126 Z3207 126),(R Z4966 u29 29)⟩,⟨⟨(R u65 Z845 65),(R u61 (R Z6495 u28 28) 61),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,(R Z7690 u28 28),Z1951,Z1951⟩,Z3517,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5352 u90 90) u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1124,Z6811,Z1124,Z1124⟩,(R Z2342 u125 125),Z4071⟩,⟨⟨(R u71 Z368 71),(R (R Z5575 u29 29) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1490,Z7046,Z1490,Z1490⟩,Z2761,(R (R Z4483 u45 45) u100 100)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R u61 Z5959 61),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1712,Z7378,Z1712,Z1712⟩,Z3319,(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z897,Z6610,Z897,Z897⟩,⟨Z1973,(R Z7749 u28 28),Z1973,Z1973⟩,Z3570,(R (R (R Z5170 u45 45) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5229 u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z6726,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u71 Z2019 71),Z3677⟩,⟨⟨Z290,(R (R Z5397 u90 90) u112 112),Z290,Z290⟩,⟨(R u71 Z1172 71),Z6858,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4200 u29 29)⟩,⟨⟨(R u76 Z467 76),(R (R Z5655 u45 45) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u127 Z1589 127),Z7138,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u127 Z2866 127),(R (R Z4715 u53 53) u124 124)⟩,⟨⟨(R u7 Z722 7),Z6190,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1805 107),(R Z7520 u52 52),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3385,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5288 u45 45) u53 53),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,(R Z6754 u28 28),Z1056,Z1056⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3789⟩,⟨⟨(R u71 Z324 71),(R Z5495 u53 53),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6912,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z4287 u90 90) u112 112)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5741 u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1637,Z7222,Z1637,Z1637⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4938 u29 29) u90 90)⟩,⟨⟨(R u76 Z785 76),Z6374,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1911,Z7605,Z1911,Z1911⟩,Z3456,(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5335 u29 29) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6787,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u108 (R u107 Z2224 107) 108),Z3864⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5543 u29 29) u45 45) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z6985,Z1375,Z1375⟩,Z2651,(R (R Z4408 u29 29) u53 53)⟩,⟨⟨Z641,(R (R Z5826 u45 45) u124 124),Z641,Z641⟩,⟨(R u1 Z1663 1),Z7294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u127 Z3245 127),(R (R Z4971 u29 29) u45 45)⟩,⟨⟨(R u65 Z853 65),Z6510,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1955,Z7705,Z1955,Z1955⟩,Z3524,(R (R (R Z5130 u45 45) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5359 u53 53) u90 90) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,Z6822,Z1128,Z1128⟩,(R Z2347 u125 125),(R Z4107 u53 53)⟩,⟨⟨(R u1 Z389 1),(R (R Z5590 u45 45) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u125 125),Z7059,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R Z2770 u125 125),(R Z4539 u53 53)⟩,⟨⟨Z687,Z5986,Z687,Z687⟩,⟨Z1726,Z7439,Z1726,Z1726⟩,Z3327,(R Z5010 u124 124)⟩,⟨⟨(R Z913 u84 84),(R Z6646 u52 52),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1981 7),(R Z7760 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3613,(R (R (R Z5188 u53 53) u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5241,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z6737,Z969,Z969⟩,Z2030,Z3754⟩,⟨⟨Z294,(R (R Z5406 u90 90) u124 124),Z294,Z294⟩,⟨(R u56 Z1191 56),Z6869,(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u121 Z2538 121),(R Z4223 u45 45)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R (R Z5680 u45 45) u100 100) u112 112),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u127 Z1595 127),Z7153,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u56 Z2888 56),(R Z4910 u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z6226 u52 52),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z7532,Z1822,Z1822⟩,Z3422,(R (R Z5063 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5301 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,Z6759,Z1070,Z1070⟩,(R u121 (R u107 Z2125 107) 121),Z3828⟩,⟨⟨(R u71 Z328 71),(R (R Z5519 u29 29) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z6925,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2607,(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R (R Z5764 u45 45) u53 53) u106 106),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1642,(R Z7250 u28 28),Z1642,Z1642⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4944 u45 45) u90 90)⟩,⟨⟨(R u76 Z796 76),Z6406,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1923,(R Z7616 u52 52),Z1923,Z1923⟩,Z3472,(R (R Z5104 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5341 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,Z6792,Z1107,Z1107⟩,Z2323,Z3881⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5549 u29 29) u106 106) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1392 u123 123),(R (R Z6999 u28 28) u52 52),(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R Z2665 u123 123),(R Z4439 u45 45)⟩,⟨⟨Z649,(R (R Z5841 u112 112) u124 124),Z649,Z649⟩,⟨(R u65 Z1694 65),Z7325,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z4977 u29 29) u124 124)⟩,⟨⟨Z864,(R u61 (R Z6527 u52 52) 61),Z864,Z864⟩,⟨Z1961,(R Z7716 u52 52),Z1961,Z1961⟩,Z3533,(R Z5142 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5367 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z6832,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2396 u106 106) u112 112),(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u65 Z421 65),(R (R Z5609 u45 45) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),Z7073,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2807 126),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z700,(R Z6022 u52 52),Z700,Z700⟩,⟨Z1757,Z7461,Z1757,Z1757⟩,Z3337,(R Z5030 u45 45)⟩,⟨⟨Z917,(R Z6702 u52 52),Z917,Z917⟩,⟨(R u7 Z1990 7),Z7771,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3618,(R (R Z5196 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5203 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z930,Z6715,Z930,Z930⟩,⟨(R u7 Z1997 7),(R Z7801 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3645⟩,⟨⟨Z268,(R (R Z5377 u90 90) u106 106),Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z6841 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2440 107),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u65 Z431 65),(R (R Z5615 u106 106) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1574 u29 29),Z7100,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2825,(R Z4650 u112 112)⟩,⟨⟨Z705,Z6074,Z705,Z705⟩,⟨(R Z1763 u106 106),Z7494,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z3357,(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5266 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z6743,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u56 Z2044 56),Z3763⟩,⟨⟨(R u7 Z314 7),(R Z5439 u53 53),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1203,(R Z6891 u28 28),Z1203,Z1203⟩,(R u121 Z2548 121),(R (R Z4259 u29 29) u90 90)⟩,⟨⟨(R u107 Z535 107),(R Z5711 u106 106),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1614,Z7181,Z1614,Z1614⟩,(R u121 Z2951 121),(R Z4921 u90 90)⟩,⟨⟨Z761,(R u61 Z6307 61),Z761,Z761⟩,⟨(R Z1893 u45 45),Z7581,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3430,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5327 u29 29) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z6779,Z1077,Z1077⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3854⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5528 u29 29) u53 53) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z6954,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z2613,(R Z4379 u29 29)⟩,⟨⟨(R Z621 u45 45),(R (R Z5775 u53 53) u106 106),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1652,Z7267,Z1652,Z1652⟩,(R u126 Z3204 126),Z4960⟩,⟨⟨(R u1 Z823 1),(R u61 (R Z6455 u28 28) 61),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1947 u54 54),Z7667,(R Z1947 u54 54),(R Z1947 u54 54)⟩,Z3505,(R (R (R Z5113 u29 29) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5347 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R Z6808 u28 28),Z1119,Z1119⟩,Z2334,Z4055⟩,⟨⟨(R u71 Z365 71),(R (R Z5566 u29 29) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1484,(R Z7029 u52 52),Z1484,Z1484⟩,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z4463 u124 124)⟩,⟨⟨Z657,(R (R Z5864 u53 53) u124 124),Z657,Z657⟩,⟨(R u65 Z1703 65),Z7370,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u127 (R u126 Z3294 126) 127),(R Z4991 u100 100)⟩,⟨⟨Z882,(R u61 (R (R Z6563 u28 28) u52 52) 61),Z882,Z882⟩,⟨Z1969,(R Z7741 u28 28),Z1969,Z1969⟩,Z3566,(R (R (R Z5155 u84 84) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5224 u29 29),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z942,(R Z6721 u28 28),Z942,Z942⟩,(R u71 Z2013 71),Z3661⟩,⟨⟨Z287,(R (R Z5392 u45 45) u90 90),Z287,Z287⟩,⟨(R u71 Z1167 71),(R (R Z6846 u28 28) u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u127 (R u107 Z2446 107) 127),(R (R Z4183 u84 84) u124 124)⟩,⟨⟨Z459,(R Z5641 u124 124),Z459,Z459⟩,⟨Z1585,(R Z7130 u28 28),Z1585,Z1585⟩,Z2863,(R (R Z4667 u112 112) u124 124)⟩,⟨⟨(R u7 Z714 7),(R u61 (R Z6131 u28 28) 61),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,(R Z7512 u28 28),Z1771,Z1771⟩,Z3378,(R Z5047 u53 53)⟩⟩,⟨⟨⟨Z35,(R (R Z5273 u53 53) u106 106),Z35,Z35⟩,⟨Z1051,Z6751,Z1051,Z1051⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3782⟩,⟨⟨(R u71 Z320 71),(R (R Z5486 u45 45) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6901,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z5730 u45 45) u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7208,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2962 121),Z4931⟩,⟨⟨(R Z780 u12 12),Z6358,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1903,(R Z7592 u28 28),Z1903,Z1903⟩,Z3452,(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5332 u29 29) u45 45) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1097 u30 30),Z6784,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u108 (R u107 Z2219 107) 108),Z3861⟩,⟨⟨(R u7 Z337 7),(R Z5536 u29 29),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R Z6972 u28 28),Z1358,Z1358⟩,Z2645,(R (R Z4392 u29 29) u45 45)⟩,⟨⟨Z631,(R (R (R Z5819 u45 45) u53 53) u112 112),Z631,Z631⟩,⟨Z1656,Z7278,Z1656,Z1656⟩,(R u126 Z3208 126),(R (R Z4967 u29 29) u100 100)⟩,⟨⟨(R u65 Z847 65),Z6498,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1952,(R Z7692 u28 28),Z1952,Z1952⟩,Z3519,(R (R Z5125 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5353 u90 90) u100 100) u106 106),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1125,Z6812,Z1125,Z1125⟩,(R Z2344 u125 125),Z4079⟩,⟨⟨(R u71 Z369 71),(R (R Z5579 u29 29) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1495 u125 125),Z7048,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2766 u125 125),(R Z4515 u106 106)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R u61 Z5963 61),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1720,Z7406,Z1720,Z1720⟩,Z3321,(R Z5005 u112 112)⟩,⟨⟨Z909,(R Z6622 u52 52),Z909,Z909⟩,⟨Z1974,(R (R Z7752 u28 28) u52 52),Z1974,Z1974⟩,Z3572,(R (R Z5172 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5231 u29 29) u53 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z6731,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u71 Z2021 71),Z3708⟩,⟨⟨Z291,(R (R Z5398 u90 90) u112 112),Z291,Z291⟩,⟨(R u71 Z1174 71),(R Z6861 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2478 u46 46) u64 64),Z4203⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1590,Z7145,Z1590,Z1590⟩,(R u127 Z2868 127),(R Z4904 u84 84)⟩,⟨⟨(R u7 Z723 7),(R u61 (R Z6195 u28 28) 61),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1808 107),(R Z7524 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z3386,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5290 u45 45) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,Z6756,Z1058,Z1058⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3823⟩,⟨⟨(R u71 Z325 71),(R Z5510 u29 29),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6919,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2589,(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u76 Z586 76),(R Z5745 u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1638,(R Z7238 u28 28),Z1638,Z1638⟩,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4939 u90 90)⟩,⟨⟨Z787,Z6382,Z787,Z787⟩,⟨Z1914,Z7607,Z1914,Z1914⟩,Z3469,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5336 u29 29) u53 53) u90 90),Z88,Z88⟩,⟨(R (R Z1102 u30 30) u54 54),Z6788,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u107 Z2226 107),Z3866⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5544 u29 29) u106 106) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1389 u123 123),(R Z6990 u52 52),(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2658,(R (R Z4415 u29 29) u124 124)⟩,⟨⟨Z644,(R (R Z5830 u45 45) u124 124),Z644,Z644⟩,⟨(R u1 Z1672 1),(R Z7297 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u127 Z3246 127),(R (R Z4972 u29 29) u112 112)⟩,⟨⟨(R u65 Z854 65),Z6514,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,Z7707,Z1956,Z1956⟩,Z3528,(R (R Z5132 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z6824,Z1129,Z1129⟩,(R u126 Z2382 126),(R Z4108 u53 53)⟩,⟨⟨(R u1 Z392 1),(R (R Z5596 u100 100) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u125 125),Z7061,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2771 u125 125),(R Z4547 u124 124)⟩,⟨⟨Z692,(R Z5990 u28 28),Z692,Z692⟩,⟨Z1729,(R Z7446 u28 28),Z1729,Z1729⟩,Z3328,(R Z5015 u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6666 u52 52),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),(R (R Z7761 u28 28) u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3615,(R Z5193 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5245 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,Z6739,Z971,Z971⟩,(R u56 Z2036 56),Z3756⟩,⟨⟨Z295,(R (R Z5410 u90 90) u124 124),Z295,Z295⟩,⟨Z1193,Z6875,Z1193,Z1193⟩,(R u121 Z2541 121),(R Z4226 u112 112)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5682 u45 45) u100 100),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u127 Z1597 127),(R Z7156 u52 52),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z4913 u45 45) u84 84)⟩,⟨⟨(R u71 Z745 71),Z6238,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,Z7547,Z1825,Z1825⟩,Z3424,(R (R Z5065 u45 45) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5305 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1072,(R Z6762 u52 52),Z1072,Z1072⟩,(R u121 Z2126 121),Z3829⟩,⟨⟨(R u71 Z329 71),(R (R Z5521 u29 29) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z6936 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2608,(R Z4316 u29 29)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R (R Z5766 u45 45) u106 106) u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1643,(R Z7252 u28 28),Z1643,Z1643⟩,(R u126 Z3200 126),(R (R Z4945 u90 90) u112 112)⟩,⟨⟨Z798,(R u61 (R Z6411 u28 28) 61),Z798,Z798⟩,⟨Z1924,(R Z7625 u52 52),Z1924,Z1924⟩,Z3489,(R (R (R Z5105 u29 29) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5342 u90 90) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z6796 u28 28),Z1108,Z1108⟩,Z2325,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5559 u29 29) u45 45) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1393 u123 123),Z7009,(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z4442 u112 112)⟩,⟨⟨Z651,(R (R Z5845 u112 112) u124 124),Z651,Z651⟩,⟨(R u65 Z1695 65),Z7346,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z4979 u100 100)⟩,⟨⟨Z873,Z6530,Z873,Z873⟩,⟨Z1963,(R Z7725 u52 52),Z1963,Z1963⟩,Z3545,(R (R Z5144 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5371 u90 90) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z6834,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2401,(R (R Z4135 u29 29) u84 84)⟩,⟨⟨(R u65 Z422 65),(R (R Z5610 u106 106) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),Z7075,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2815 126),(R (R Z4575 u53 53) u106 106)⟩,⟨⟨Z701,(R u61 Z6031 61),Z701,Z701⟩,⟨(R (R Z1759 u100 100) u106 106),Z7463,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,Z3351,(R (R Z5032 u45 45) u53 53)⟩,⟨⟨Z919,(R u61 (R Z6703 u52 52) 61),Z919,Z919⟩,⟨(R u7 Z1992 7),Z7776,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3619,(R Z5197 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5206 u90 90) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z6716,Z935,Z935⟩,⟨(R u71 Z2007 71),Z7803,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3649⟩,⟨⟨Z269,(R (R (R Z5378 u53 53) u90 90) u106 106),Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z6842 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u127 Z2441 127),(R Z4167 u84 84)⟩,⟨⟨Z436,(R (R Z5630 u45 45) u124 124),Z436,Z436⟩,⟨(R (R Z1579 u29 29) u63 63),Z7102,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R u56 Z2831 56),(R Z4654 u112 112)⟩,⟨⟨(R u7 Z707 7),(R Z6094 u52 52),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1764 u100 100) u106 106),Z7496,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,Z3372,Z5042⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5269 u45 45) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z6748,Z1023,Z1023⟩,(R u56 Z2047 56),Z3776⟩,⟨⟨(R u7 Z317 7),(R Z5441 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z6892,Z1210,Z1210⟩,(R u121 Z2550 121),(R (R Z4260 u29 29) u90 90)⟩,⟨⟨(R u76 Z575 76),(R (R Z5713 u53 53) u106 106),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7183,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2952 121),(R Z4925 u100 100)⟩,⟨⟨Z774,(R u61 Z6323 61),Z774,Z774⟩,⟨Z1899,Z7583,Z1899,Z1899⟩,Z3441,(R (R (R Z5074 u29 29) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5328 u29 29) u90 90) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z6780,Z1079,Z1079⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3858⟩,⟨⟨Z334,(R (R (R Z5530 u29 29) u100 100) u124 124),Z334,Z334⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z6957 u52 52),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,Z2632,(R (R Z4383 u29 29) u106 106)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5777 u106 106) u124 124),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1653,Z7272,Z1653,Z1653⟩,(R u126 Z3205 126),(R Z4962 u53 53)⟩,⟨⟨(R u65 Z840 65),(R Z6486 u52 52),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7668,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3512,(R (R Z5117 u84 84) u106 106)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5348 u53 53) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1121,Z6809,Z1121,Z1121⟩,Z2336,(R Z4067 u29 29)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5570 u29 29) u112 112) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1485,Z7037,Z1485,Z1485⟩,Z2757,(R (R Z4481 u45 45) u100 100)⟩,⟨⟨Z663,(R u61 (R Z5915 u28 28) 61),Z663,Z663⟩,⟨(R u65 Z1704 65),Z7372,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3317,(R (R Z4995 u100 100) u112 112)⟩,⟨⟨Z884,(R Z6594 u52 52),Z884,Z884⟩,⟨Z1971,(R Z7743 u28 28),Z1971,Z1971⟩,Z3568,(R (R (R Z5165 u45 45) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5225 u29 29) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z6723,Z958,Z958⟩,(R u71 Z2016 71),Z3672⟩,⟨⟨Z288,(R (R (R Z5393 u45 45) u53 53) u90 90),Z288,Z288⟩,⟨(R u71 Z1169 71),(R Z6847 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2463,(R Z4191 u90 90)⟩,⟨⟨(R Z461 u12 12),(R Z5645 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u127 Z1586 127),(R Z7132 u28 28),(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2864,(R Z4679 u53 53)⟩,⟨⟨(R u7 Z716 7),(R Z6162 u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,Z7515,Z1788,Z1788⟩,Z3382,(R Z5049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5275 u106 106) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z6752,Z1053,Z1053⟩,(R (R Z2078 u100 100) u112 112),Z3783⟩,⟨⟨(R u71 Z321 71),(R (R Z5490 u53 53) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6902,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R Z4283 u45 45) u90 90)⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z5736 u112 112) u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1633,Z7210,Z1633,Z1633⟩,(R u121 Z2963 121),(R Z4933 u53 53)⟩,⟨⟨(R Z783 u12 12),(R Z6362 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1905,(R (R Z7595 u28 28) u52 52),Z1905,Z1905⟩,Z3454,(R (R (R Z5080 u45 45) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5333 u29 29) u90 90) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6785,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u108 (R u107 Z2220 107) 108),Z3862⟩,⟨⟨(R u7 Z338 7),(R (R Z5538 u29 29) u53 53),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z6980 u52 52),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,Z2646,(R Z4399 u29 29)⟩,⟨⟨Z632,(R (R (R Z5821 u45 45) u112 112) u124 124),Z632,Z632⟩,⟨Z1657,Z7284,Z1657,Z1657⟩,(R u126 Z3209 126),(R Z4968 u29 29)⟩,⟨⟨(R u65 Z849 65),Z6502,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1953,(R (R Z7695 u28 28) u52 52),Z1953,Z1953⟩,Z3521,(R (R Z5127 u84 84) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5356 u90 90) u100 100) u112 112),Z194,Z194⟩,⟨Z1126,Z6813,Z1126,Z1126⟩,(R Z2345 u125 125),(R Z4091 u45 45)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5582 u29 29) u53 53) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1496 u125 125),Z7055,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2767 u125 125),(R Z4523 u45 45)⟩,⟨⟨Z680,Z5974,Z680,Z680⟩,⟨Z1723,Z7418,Z1723,Z1723⟩,Z3322,Z5006⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R u61 (R Z6623 u52 52) 61),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1975,(R Z7754 u28 28),Z1975,Z1975⟩,Z3610,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5233 u29 29) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z6733,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u71 Z2022 71),Z3713⟩,⟨⟨Z292,(R (R (R Z5399 u53 53) u90 90) u112 112),Z292,Z292⟩,⟨(R u71 Z1175 71),Z6864,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z4211⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5668 u53 53) u100 100) u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u127 Z1592 127),Z7147,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u127 Z2869 127),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u71 Z739 71),Z6202,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1814 u100 100),(R Z7526 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z3390,(R (R Z5061 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5292 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,Z6757,Z1064,Z1064⟩,(R u121 (R u107 Z2121 107) 121),Z3826⟩,⟨⟨(R u71 Z326 71),(R (R Z5511 u29 29) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R Z6922 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2596,(R Z4291 u90 90)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R (R Z5761 u45 45) u106 106) u112 112),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1639,Z7241,Z1639,Z1639⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z4940 u90 90) u100 100)⟩,⟨⟨(R u76 Z790 76),(R Z6394 u52 52),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1919,Z7612,Z1919,Z1919⟩,Z3470,(R (R Z5098 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5338 u29 29) u90 90) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z6790,Z1103,Z1103⟩,(R u107 Z2228 107),Z3868⟩,⟨⟨(R u7 Z342 7),(R (R Z5545 u29 29) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1390 u123 123),(R Z6994 u28 28),(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R Z2661 u123 123),(R (R Z4416 u29 29) u124 124)⟩,⟨⟨Z646,(R (R (R Z5833 u45 45) u53 53) u124 124),Z646,Z646⟩,⟨(R u65 Z1689 65),Z7298,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u127 Z3247 127),(R Z4973 u29 29)⟩,⟨⟨(R u65 Z856 65),(R u61 Z6515 61),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z7712,Z1957,Z1957⟩,Z3530,(R (R Z5138 u84 84) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5363 u90 90) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6829 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u126 Z2384 126),(R Z4114 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z5604 u53 53),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),Z7063,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2803 126),(R Z4548 u124 124)⟩,⟨⟨Z693,(R u61 (R Z5991 u28 28) 61),Z693,Z693⟩,⟨Z1735,(R Z7448 u28 28),Z1735,Z1735⟩,Z3333,(R (R Z5017 u53 53) u106 106)⟩,⟨⟨(R Z915 u90 90),(R Z6682 u52 52),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1986 7),(R (R Z7766 u28 28) u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3616,(R (R Z5194 u29 29) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5250 u45 45) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,Z6740,Z973,Z973⟩,(R u56 Z2038 56),Z3759⟩,⟨⟨Z296,(R (R (R Z5413 u53 53) u90 90) u124 124),Z296,Z296⟩,⟨(R u56 Z1195 56),(R Z6876 u52 52),(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u121 Z2542 121),Z4231⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5683 u45 45) u53 53) u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u127 Z1598 127),Z7158,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z4915 u84 84)⟩,⟨⟨(R u71 Z746 71),(R u61 (R Z6255 u28 28) 61),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1831,(R Z7559 u52 52),Z1831,Z1831⟩,Z3425,(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5313 u29 29) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1074,Z6764,Z1074,Z1074⟩,(R u121 Z2128 121),Z3830⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5522 u29 29) u100 100) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),Z6937,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2610,(R Z4342 u112 112)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5768 u106 106) u112 112),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1646,(R (R Z7255 u28 28) u52 52),Z1646,Z1646⟩,(R u126 Z3201 126),(R Z4946 u90 90)⟩,⟨⟨(R u76 Z801 76),Z6422,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1931,Z7636,Z1931,Z1931⟩,Z3498,(R (R (R Z5108 u29 29) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5344 u45 45) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,(R Z6804 u52 52),Z1110,Z1110⟩,Z2326,Z3923⟩,⟨⟨(R u71 Z362 71),(R (R Z5560 u29 29) u45 45),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u76 Z1426 76),Z7011,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),Z4447⟩,⟨⟨Z652,(R (R (R Z5848 u53 53) u112 112) u124 124),Z652,Z652⟩,⟨(R u65 Z1698 65),(R Z7355 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127),Z4985⟩,⟨⟨Z875,(R Z6550 u28 28),Z875,Z875⟩,⟨Z1965,(R Z7734 u28 28),Z1965,Z1965⟩,Z3547,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5374 u45 45) u90 90) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z6837 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2423 u43 43) u45 45),(R (R Z4136 u29 29) u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z5611 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),Z7077,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2816 126),(R Z4627 u45 45)⟩,⟨⟨Z702,Z6046,Z702,Z702⟩,⟨(R (R Z1760 u100 100) u106 106),Z7474,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,Z3352,(R (R Z5034 u45 45) u124 124)⟩,⟨⟨Z922,(R Z6710 u52 52),Z922,Z922⟩,⟨(R u7 Z1993 7),Z7777,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3620,(R (R Z5200 u45 45) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19764 ok19764)
