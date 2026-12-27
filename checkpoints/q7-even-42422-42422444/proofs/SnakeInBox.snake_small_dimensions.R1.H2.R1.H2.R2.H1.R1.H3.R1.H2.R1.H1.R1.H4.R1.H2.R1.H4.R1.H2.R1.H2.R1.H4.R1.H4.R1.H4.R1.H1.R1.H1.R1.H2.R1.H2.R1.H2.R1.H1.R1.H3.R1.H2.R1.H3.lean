import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s30736 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 1008916274136809496) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 8633977051981774651456) (lf 14027399367) (lf 14027399367)) (node (lf 62129856929871) (lf 7674611223571009454092) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 900799099506311300) (lf 102263909990440) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 1080969471201902632) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 1080983764853276756) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986667575) (lf 8191075027137100775446) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071633) (lf 1035930178205564986) (lf 14027071633) (lf 14027071633)) (node (lf 12416491669) (lf 981879282807242796) (lf 12416491669) (lf 12416491669)) (node (lf 53332690001999) (lf 101165137092630) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375389) (lf 8191291205416773091360) (lf 3375389) (lf 3375389))) (node (node (lf 1279055281669750796) (lf 1117015862219309152) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 1441187619047702560) (lf 8486529194683838267446) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16040911015) (lf 7674638242969750470664) (lf 16040911015) (lf 16040911015)) (node (lf 3490121) (lf 8191291228506517274698) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 1053962166686400536) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107521091) (lf 8412724209487914467392) (lf 6107521091) (lf 6107521091)) (node (lf 16040943823) (lf 7674521155976508391444) (lf 16040943823) (lf 16040943823))) (node (node (lf 3020005381) (lf 131950455947304) (lf 3020005381) (lf 3020005381)) (node (lf 7449600047) (lf 136347495596072) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 1035947767908483158) (lf 5704933395) (lf 5704933395)) (node (lf 1007675) (lf 936849887629803542) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 109956800512011) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 8634112148975479734316) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520556703776) (lf 6493884492663606050824) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457321) (lf 1071957877390688292) (lf 3457321) (lf 3457321))) (node (node (lf 14966595743) (lf 109955994943512) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 9150449853951027707962) (lf 13624729795) (lf 13624729795)) (node (lf 16711983305) (lf 6051198665889813790732) (lf 16711983305) (lf 16711983305)) (lf 3473749))) (node (node (node (lf 4630814725) (lf 9060401163) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 1117021358502264856) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495254454881517580) (lf 1035937872303784008) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16175177937) (lf 8191075026037589147668) (lf 16175177937) (lf 16175177937))) (node (node (lf 1302673) (lf 1035922481624170540) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 1080989262411497512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12618104422856248672278) (lf 8634103167064992415834) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227907) (lf 6493992588950267789338) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488019) (lf 119856096297044) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 8412580088802280210486) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 7674512142180183867400) (lf 15504023779) (lf 15504023779)) (node (lf 3260721) (lf 7305793449980110340134) (lf 3260721) (lf 3260721))) (node (node (lf 123158188531870) (lf 1116987273641295896) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907571875973) (lf 1080966172667183162) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245323) (lf 6493929530858903093260) (lf 131407546245323) (lf 131407546245323)) (lf 3408225))) (node (node (node (lf 581639) (lf 123154362794008) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1053942375476805672) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 8855446071655795523656) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 7674728321559367811092) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 1026920779659116598) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564863632) (lf 8043618180232095678508) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610379350219) (lf 9150666049822886068324) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244303) (lf 7305649331493499338784) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 126450683002891) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124077) (lf 1053942375477051446) (lf 4094124077) (lf 4094124077)) (node (lf 15369789605) (lf 7231844327605877866504) (lf 15369789605) (lf 15369789605)) (node (lf 3326271) (lf 111063023042622) (lf 3326271) (lf 3326271))) (node (node (lf 15235080355) (lf 1026922976333217816) (lf 15235080355) (lf 15235080355)) (node (lf 127007486189767) (lf 8855446063959214129210) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742765) (lf 828750301761896460) (lf 7315742765) (lf 7315742765)) (lf 3359083)))) (node (node (node (node (lf 155659) (lf 3391859) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 1080973869248479256) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490512009) (lf 1008911876090396736) (lf 13490512009) (lf 13490512009)) (node (lf 13503521126143398363182) (lf 909828289194442764) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 106507) (lf 109960491499560) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 981894675969933352) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178546321) (lf 1053965465221333076) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023655) (lf 7674584207470803320854) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 1116994971498381370) (lf 1543675923) (lf 1543675923)) (node (lf 11946721428) (lf 1080958476085788716) (lf 11946721428) (lf 11946721428)) (node (lf 12913153249393756454942) (lf 909811795379175450) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178785) (lf 6494019616045590200356) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 1117018060974129252) (lf 2214846491) (lf 2214846491)) (node (lf 106115221553312) (lf 8634112154473037873206) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407143526599) (lf 936849886690279432) (lf 131407143526599) (lf 131407143526599)) (lf 3375437))) (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 1333091880732508196) (lf 1035951066443415576) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129207314768067) (lf 9150593972437638709312) (lf 129207314768067) (lf 129207314768067)) (node (lf 8855513644349823500462) (lf 6125012668180596998164) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79174300680324) (lf 819749699241558060) (lf 79174300680324) (lf 79174300680324)) (node (lf 11745452199) (lf 126450683002920) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1035951066443415638) (lf 14698569875) (lf 14698569875)) (node (lf 892989) (lf 7453367393773962166294) (lf 892989) (lf 892989))) (node (node (lf 46730922074131) (lf 981894679258415176) (lf 46730922074131) (lf 46730922074131)) (node (lf 135801968320663) (lf 9150638997438796218412) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101321425) (lf 7674476113383164837896) (lf 15101321425) (lf 15101321425)) (node (lf 3244331) (lf 7453250308979743342630) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 123151745089560) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 8265042167208377647162) (lf 15235375299) (lf 15235375299)) (node (lf 131956832239816) (lf 828743704692031500) (lf 131956832239816) (lf 131956832239816)) (lf 3424599))) (node (node (node (lf 13221568645) (lf 94567328481304) (lf 13221568645) (lf 13221568645)) (node (lf 129205167055019) (lf 900814488306286632) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 981894675970048072) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919390896) (lf 7674584206371291693076) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1433739) (lf 837769595309211702) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1117019159478976552) (lf 106114751783085) (lf 106114751783085)) (node (lf 2031840) (lf 9150621008329054142554) (lf 2031840) (lf 2031840)) (node (lf 3482023) (lf 828753601236353050) (lf 3482023) (lf 3482023))) (node (node (lf 100066162565254) (lf 126450682986507) (lf 100066162565254) (lf 100066162565254)) (node (lf 34638576050203) (lf 900819986669961270) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772475619) (lf 828744803935240200) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 936849888971980842) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 100061329932312) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 1026922976333447226) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962027) (lf 7674521151578461880332) (lf 131407411962027) (lf 131407411962027)) (lf 3514795))) (node (node (node (lf 1630343) (lf 126452897726488) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 102260219002920) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714439) (lf 9150611991234194735176) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7674755343157132083220) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 1053942377423388726) (lf 5435957257) (lf 5435957257)) (node (lf 3959840787) (lf 8855274919476792344620) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 666607519493423112) (lf 122610245066907) (lf 122610245066907)) (node (lf 3358995) (lf 828759099197227040) (lf 3358995) (lf 3358995))) (node (node (lf 981871590588432522) (lf 131950724382806) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 499757) (lf 1008906378532274230) (lf 499757) (lf 499757)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 999906881764573252) (lf 3440961) (lf 3440961))) (node (node (lf 55528088969251) (lf 1116994970222805016) (lf 55528088969251) (lf 55528088969251)) (node (lf 1035941177416278150) (lf 8855464078357723643962) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 893029) (lf 6272631652368769122316) (lf 893029) (lf 893029)) (lf 3506539)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 126450682986520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 981890277923536960) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090799) (lf 7674728317161321299980) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155211) (lf 9328836648) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 1080973869248479272) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360086160) (lf 1117018059967332436) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 206716307161204) (lf 6494019608349008805910) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 82814444134824463330082835) (lf 105562176667712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638307581975) (lf 1116987273641639980) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321423) (lf 936836691275677728) (lf 15101321423) (lf 15101321423)) (node (lf 3162407) (lf 828759099465662500) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 1080990361923141643) (lf 2080595991) (lf 2080595991)) (node (lf 106115221553312) (lf 9150639002936354357302) (lf 106115221553312) (lf 106115221553312)) (node (lf 16175128805) (lf 7453367386077380771848) (lf 16175128805) (lf 16175128805)) (lf 3539277))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 32438747504683) (lf 1035953265466703896) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053962173196812426) (lf 9150611986836148224064) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792662171696) (lf 7305604288900155785236) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 385041) (lf 94567060373548) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 1026940568519524392) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308434414017740820) (lf 1053968763756265558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577847519) (lf 6051252716781923729434) (lf 16577847519) (lf 16577847519))) (node (node (lf 30238247673875) (lf 1035937874518523976) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076626847213796245654) (lf 837769591886659638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304993) (lf 6051198663690790535176) (lf 15101304993) (lf 15101304993)) (node (lf 3375405) (lf 7453277330577507614758) (lf 3375405) (lf 3375405))) (node (node (lf 6509830161) (lf 131948911853592) (lf 6509830161) (lf 6509830161)) (node (lf 55531042021443) (lf 8855337977568157040698) (lf 55531042021443) (lf 55531042021443)) (node (lf 1925227) (lf 7453151215494289850380) (lf 1925227) (lf 1925227)) (lf 3473755))) (node (node (node (lf 11074183301) (lf 102263909990424) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695816810634) (lf 1053936877918584872) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 1080973869248593992) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7674593213570546450452) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 100064618512438) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 7084369473998944649260) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 9150612004428334268512) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 7674611231267590848538) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 136348502523988) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178115550791936065562) (lf 8412616117599299239990) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8634112179769926238370) (lf 8191029983444245594120) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440955) (lf 101166881423408) (lf 3440955) (lf 3440955))) (node (node (lf 3422871587) (lf 1080963973643681816) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 8265123232001670463546) (lf 47833655337027) (lf 47833655337027)) (node (lf 1071986469458690218) (lf 6493947545257412608012) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3457381))) (node (node (node (lf 22541666230281) (lf 128652189450264) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292621) (lf 1026922976333217832) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 9150639012831959007304) (lf 62128917192783) (lf 62128917192783)) (node (lf 958565) (lf 6125012669280108625942) (lf 958565) (lf 958565))) (node (node (lf 9731940489) (lf 1116992772206690358) (lf 9731940489) (lf 9731940489)) (node (lf 1466515) (lf 8855301941074556616748) (lf 1466515) (lf 1466515)) (node (lf 999920078253867162) (lf 666609718919331852) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 891813892027105312) (lf 3293463) (lf 3293463))) (node (node (lf 2214813717) (lf 1035947767908483083) (lf 2214813717) (lf 2214813717)) (node (lf 96111964126363120197550110) (lf 1116992771199778870) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65427854647335) (lf 828753600028393480) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162439) (lf 1071965575314260038) (lf 3162439) (lf 3162439))) (node (node (lf 55528357404677) (lf 1008911876090232856) (lf 55528357404677) (lf 55528357404677)) (node (lf 40136939708425) (lf 8855491099955487916090) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726117) (lf 7453223273088327909388) (lf 15906726117) (lf 15906726117)) (lf 3260783)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 123151745466392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399305) (lf 1080969471202082880) (lf 14027399305) (lf 14027399305)) (node (lf 16175194287) (lf 6124994653782087483412) (lf 16175194287) (lf 16175194287))) (node (node (lf 1155085) (lf 125353654517800) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 125351037141032) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1117021358502264916) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 101165136592918) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 1080969472745799744) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 9150593961442522431532) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332689952801) (lf 107764488560708) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 101166076117028) (lf 3309863) (lf 3309863))) (node (node (lf 6375596055) (lf 1117021359777448042) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 8043645209526441345082) (lf 13356277955) (lf 13356277955)) (node (lf 16175128777) (lf 7674755336560062316552) (lf 16175128777) (lf 16175128777)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 9328459783) (lf 1409359877) (lf 1409359877)) (node (lf 58827831861283) (lf 1053968763756265496) (lf 58827831861283) (lf 58827831861283)) (node (lf 7315480645) (lf 109956934828104) (lf 7315480645) (lf 7315480645)) (node (lf 16175194349) (lf 720657308400746516) (lf 16175194349) (lf 16175194349))) (node (node (lf 647215) (lf 981879286095626284) (lf 647215) (lf 647215)) (node (lf 62125695672337) (lf 1035951066443415592) (lf 62125695672337) (lf 62125695672337)) (node (lf 65427317907527) (lf 1117021358502264918) (lf 65427317907527) (lf 65427317907527)) (node (lf 1949918) (lf 720660606935629850) (lf 1949918) (lf 1949918))) (node (node (lf 84022336846697872777953286) (lf 1117002668079775816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622839) (lf 8486340043499488362550) (lf 16711622839) (lf 16711622839)) (node (lf 6913040483) (lf 666607515802435592) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 909828290939273254) (lf 3522861) (lf 3522861))) (node (node (lf 123708011454623) (lf 900814488306286616) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778691653) (lf 1008908577555513402) (lf 6778691653) (lf 6778691653)) (node (lf 109412288176133265261609034) (lf 5682272791614206427148) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3277151))) (node (node (node (lf 1105927) (lf 9328820248) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 100061195714600) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 8634058121173113978952) (lf 14027448523) (lf 14027448523)) (node (lf 1007667) (lf 936849887495585812) (lf 1007667) (lf 1007667))) (node (node (lf 7600842271574581133446) (lf 981884783385329718) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 8855256905078282829868) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12765696389844703002650) (lf 9150666047623862812768) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293449) (lf 999900282681540634) (lf 3293449) (lf 3293449))) (node (node (lf 1261025489527668744) (lf 123154362794070) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12550750362) (lf 9150485880549023481910) (lf 12550750362) (lf 12550750362)) (node (lf 13134604253569890156580) (lf 828747002958528520) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162431) (lf 999900284157935664) (lf 3162431) (lf 3162431))) (node (node (lf 12013838499) (lf 102260219002904) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 9150566947541339553850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941613) (lf 7453178237092054122508) (lf 1941613) (lf 1941613)) (lf 3408231))) (node (node (node (lf 79791760533807327459983364) (lf 94567328481320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 1116994970222805032) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965201) (lf 131948912230484) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 693636810148102166) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 102263910203450) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 8043681230626878980140) (lf 12550824099) (lf 12550824099)) (node (lf 15101305051) (lf 675621316220600340) (lf 15101305051) (lf 15101305051)) (node (lf 3195163) (lf 7453367399271520305184) (lf 3195163) (lf 3195163))) (node (node (lf 4093861909) (lf 1026943869671735392) (lf 4093861909) (lf 4093861909)) (node (lf 1581121) (lf 8486511180285328752694) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 6494019600652427411464) (lf 15504007367) (lf 15504007367)) (node (lf 3293511) (lf 7674737355146901635140) (lf 3293511) (lf 3293511))) (node (node (lf 11611185285) (lf 1116998268757737496) (lf 11611185285) (lf 11611185285)) (node (lf 1477224663142137864) (lf 900825484362317888) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15906676909) (lf 7453232280287582666764) (lf 15906676909) (lf 15906676909)) (lf 3375473))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 30239321546787) (lf 1026930672914726936) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027399367) (lf 8855337980866691924032) (lf 14027399367) (lf 14027399367)) (node (lf 62129856897071) (lf 828759097855049740) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 109960357789828) (lf 105562176487464) (lf 109960357789828) (lf 109960357789828)) (node (lf 792728653582860428) (lf 1116998268757737512) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595529) (lf 1117012562409111636) (lf 132505178595529) (lf 132505178595529)) (node (lf 2040055) (lf 6272631657866327261206) (lf 2040055) (lf 2040055))) (node (node (lf 14027202705) (lf 1053944576446644282) (lf 14027202705) (lf 14027202705)) (node (lf 12349489316) (lf 1008900880974118956) (lf 12349489316) (lf 12349489316)) (node (lf 53332690001951) (lf 882787998591647766) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440925) (lf 6272640672762163413028) (lf 3440925) (lf 3440925))) (node (node (lf 1279055281267048460) (lf 1035953265466703883) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 1441187619047604256) (lf 8634103147273783115830) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16577781959) (lf 101164197068808) (lf 16577781959) (lf 16577781959)) (lf 3195211))) (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1080983764853276696) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181393995) (lf 8486511185782886891584) (lf 7181393995) (lf 7181393995)) (node (lf 16040943791) (lf 8191029990041315360788) (lf 16040943791) (lf 16040943791))) (node (node (lf 368653) (lf 131950724382760) (lf 368653) (lf 368653)) (node (lf 11879702699) (lf 119852807929896) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1053962166686400598) (lf 6107619411) (lf 6107619411)) (node (lf 1007725) (lf 999900282413105174) (lf 1007725) (lf 1007725))) (node (node (lf 14161240211) (lf 109960491597896) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669479) (lf 8855473077860397006892) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321437) (lf 7231754255613330292744) (lf 15101321437) (lf 15101321437)) (node (lf 3522857) (lf 7674737337554715590692) (lf 3522857) (lf 3522857))) (node (node (lf 10671579287) (lf 5637472280) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 900822185693216826) (lf 14161600707) (lf 14161600707)) (node (lf 16712081609) (lf 6124985642184786214924) (lf 16712081609) (lf 16712081609)) (lf 3490133))) (node (node (node (lf 9463472261) (lf 9060024344) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 1117024657037197336) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 1053952271081701448) (lf 1695823) (lf 1695823)) (node (lf 16175177905) (lf 6125057704176870785044) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433745) (lf 1053936880133685292) (lf 1433745) (lf 1433745)) (node (lf 91882494582086001678942224) (lf 1117018059967332392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711950537) (lf 8855464095949909688410) (lf 16711950537) (lf 16711950537)) (node (lf 3252619) (lf 828752501724708890) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 123154631229524) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33539064487963) (lf 8486367065097252634678) (lf 33539064487963) (lf 33539064487963)) (node (lf 15772459235) (lf 8191020976244990836744) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 7674728331454972461094) (lf 3309873) (lf 3309873))) (node (node (lf 1008911880453079184) (lf 837769590141796376) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125357748953282) (lf 1116994970223018042) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407546245291) (lf 828744804203675660) (lf 131407546245291) (lf 131407546245291)) (lf 3440993))) (node (node (node (lf 1122439) (lf 123154631229464) (lf 1122439) (lf 1122439)) (node (lf 33538393350157) (lf 1080963973643681832) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972619) (lf 8486529204579442917448) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 8191237155624174780436) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 1026920779927552054) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8412553061706957799468) (lf 1466419) (lf 1466419)) (node (lf 122610379350171) (lf 9150639029324633423974) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260687) (lf 828753601639006240) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 126453166162006) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 499771) (lf 1080963973643927606) (lf 499771) (lf 499771)) (node (lf 15906676901) (lf 7305631303900850290696) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 1035930175722176536) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 9150593969139103825978) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584194661) (lf 720652910354235404) (lf 7584194661) (lf 7584194661)) (lf 3391851)))) (node (node (node (node (lf 286731) (lf 3424627) (lf 286731) (lf 286731)) (node (lf 88858040197222780681601030) (lf 1117002666804314136) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027399365) (lf 1026926274868314176) (lf 14027399365) (lf 14027399365)) (node (lf 13503516619794991923246) (lf 936849886958714892) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 221195) (lf 9060384808) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 1008916274136809512) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353681) (lf 1080987063388209236) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023607) (lf 6494001593950499291158) (lf 2023607) (lf 2023607))) (node (node (lf 1812127763) (lf 900825487650652224) (lf 1812127763) (lf 1812127763)) (node (lf 12349374612) (lf 1116987273641623596) (lf 12349374612) (lf 12349374612)) (node (lf 12913153249393488019486) (lf 792721503602212896) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244321) (lf 765702100767555620) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 1117018061242564708) (lf 2214846487) (lf 2214846487)) (node (lf 12953518256) (lf 8855473083357955145782) (lf 12953518256) (lf 12953518256)) (node (lf 135805726941383) (lf 999900281473581064) (lf 135805726941383) (lf 135805726941383)) (lf 3391821))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 1333091880732508168) (lf 1053965465221333016) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 981897982089117834) (lf 8486529200181396406336) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 6272586620770541846548) (lf 1974385) (lf 1974385))) (node (node (lf 94567664820362) (lf 819749699509993516) (lf 94567664820362) (lf 94567664820362)) (node (lf 16040452267) (lf 128649974693928) (lf 16040452267) (lf 16040452267)) (node (lf 119860928987282) (lf 1035953265466703958) (lf 119860928987282) (lf 119860928987282)) (node (lf 1711434936395595836) (lf 7674728322658879438870) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 5704458261) (lf 1008916276754251848) (lf 5704458261) (lf 5704458261)) (node (lf 828762948696850582) (lf 9150666019036560490540) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15101321377) (lf 5534689829625983565832) (lf 15101321377) (lf 15101321377)) (node (lf 3260715) (lf 7674611237864660615206) (lf 3260715) (lf 3260715))) (node (node (lf 53328528793625) (lf 125351036780568) (lf 53328528793625) (lf 53328528793625)) (node (lf 1613893) (lf 8412616119798322495546) (lf 1613893) (lf 1613893)) (node (lf 136354878750920) (lf 666609714825691148) (lf 136354878750920) (lf 136354878750920)) (lf 3359067))) (node (node (node (lf 10000375941) (lf 100064618266648) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022243) (lf 94563637493800) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 1026930672914841672) (lf 7449747535) (lf 7449747535)) (node (lf 958515) (lf 6494001592850987663380) (lf 958515) (lf 958515))) (node (node (lf 1695883) (lf 837769595577647158) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 1080992560946429992) (lf 132503030849709) (lf 132503030849709)) (node (lf 2031816) (lf 9150639022727563657306) (lf 2031816) (lf 2031816)) (node (lf 3514795) (lf 6494019610548032061466) (lf 3514795) (lf 3514795))) (node (node (lf 819742003734659206) (lf 128652189450324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 32439015923739) (lf 900819986804178998) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 7231799291609604079624) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 999900283755282474) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 1008906378532012056) (lf 2617548835) (lf 2617548835)) (node (lf 125357547602052) (lf 1053944574500323386) (lf 125357547602052) (lf 125357547602052)) (node (lf 131407411765419) (lf 6051225687487578062860) (lf 131407411765419) (lf 131407411765419)) (lf 3375461))) (node (node (node (lf 1122313) (lf 126450682494987) (lf 1122313) (lf 1122313)) (node (lf 90673421238057828838834188) (lf 102260353220648) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040845519) (lf 8634112164368642523208) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 8191291198819703324692) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 1053942377691824182) (lf 3288604689) (lf 3288604689)) (node (lf 1499315) (lf 9150422824656682041388) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 666607519896076296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7305703374689027883040) (lf 3162391) (lf 3162391))) (node (node (lf 981886983952621706) (lf 136348502523990) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 35738356244535) (lf 1035927976699150390) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365639) (lf 6493992579054663139336) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473729) (lf 1071964475802632260) (lf 3473729) (lf 3473729))) (node (node (lf 55528357404707) (lf 900825483422728216) (lf 55528357404707) (lf 55528357404707)) (node (lf 1035941177349128326) (lf 9150611983537613340730) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693613) (lf 828752500785184780) (lf 7315693613) (lf 7315693613)) (lf 3539307)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 128649974677528) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490495625) (lf 1008911876090413120) (lf 13490495625) (lf 13490495625)) (node (lf 16175194343) (lf 7674737324360576057356) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269899) (lf 119856096297000) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 5772050472) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670224) (lf 1053968763756265556) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 206716307161204) (lf 828755799991205910) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10134659219) (lf 1026926277217255488) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 8855419034664868462636) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101321375) (lf 792724801734443046) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 792723698531827748) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 1080990363735162982) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 9150666024534118629430) (lf 4765294659) (lf 4765294659)) (node (lf 16711999717) (lf 7674728314962298044424) (lf 16711999717) (lf 16711999717)) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438613270563) (lf 1053967664244621336) (lf 32438613270563) (lf 32438613270563)) (node (lf 8634058124478159274122) (lf 9150620994035402981440) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577312605488510795824) (lf 6051252713483388846100) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 647185) (lf 94567328809004) (lf 647185) (lf 647185)) (node (lf 26941055115281) (lf 1080983764853276712) (lf 26941055115281) (lf 26941055115281)) (node (lf 1531287650685190164) (lf 1080990361923141718) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16510730462) (lf 6125039693076896153626) (lf 16510730462) (lf 16510730462))) (node (node (lf 30238650343447) (lf 1035937872303685643) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107986675685179542) (lf 837769592020877366) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15101206689) (lf 6124985639985762959368) (lf 15101206689) (lf 15101206689)) (node (lf 3391789) (lf 101166210334758) (lf 3391789) (lf 3391789))) (node (node (lf 6510092321) (lf 136347495235608) (lf 6510092321) (lf 6510092321)) (node (lf 5704851525) (lf 9150485882748046737466) (lf 5704851525) (lf 5704851525)) (node (lf 61030076801099) (lf 7674512144379207122956) (lf 61030076801099) (lf 61030076801099)) (lf 3490139))) (node (node (node (lf 13221666949) (lf 105562176487448) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 1080958476085461032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 8265123239698251857992) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 6494019607249497178132) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 100064886947894) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 819749695819005996) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 8855473106447699329120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 8781415875692177211418) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 136348770959444) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 8486403093894271664182) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 5903651732698609958920) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 882806693846089776) (lf 3473723) (lf 3473723))) (node (node (lf 6644097059) (lf 1116992771199516696) (lf 6644097059) (lf 6644097059)) (node (lf 47834058006599) (lf 8412697184591615311930) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071986469458493610) (lf 828747003226963980) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3506533))) (node (node (node (lf 40134926016521) (lf 131950455947288) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577771) (lf 1035930175722176552) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223433) (lf 125351037157460) (lf 6510223433) (lf 6510223433)) (node (lf 958549) (lf 6272586621870053474326) (lf 958549) (lf 958549))) (node (node (lf 10805715085) (lf 1116992772475125814) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 9150449846254446313516) (lf 12550856883) (lf 12550856883)) (node (lf 999920078253801626) (lf 747674512212148236) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 936849888300892192) (lf 3326231) (lf 3326231))) (node (node (lf 2214813709) (lf 1053962168901124186) (lf 2214813709) (lf 2214813709)) (node (lf 11732417495893935505438) (lf 8634058111277509328950) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13208400242012121219142) (lf 7231871349203642138632) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211591) (lf 936859785516154954) (lf 3211591) (lf 3211591))) (node (node (lf 88255274378863047984037892) (lf 1026926274868150296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 9150639005135377612858) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 6272640659568023879692) (lf 15906726061) (lf 15906726061)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 128649974693912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646729) (lf 1116998268757917760) (lf 1646729) (lf 1646729)) (node (lf 16040943847) (lf 6493929535256949604372) (lf 16040943847) (lf 16040943847))) (node (node (lf 3020038157) (lf 126450682626059) (lf 3020038157) (lf 3020038157)) (node (lf 7449468971) (lf 126450682986536) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1117024657037197396) (lf 5839167571) (lf 5839167571)) (node (lf 2039993) (lf 882806692101259286) (lf 2039993) (lf 2039993))) (node (node (lf 10403111059) (lf 1116998269764829248) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 8634103141776224976940) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520556818512) (lf 5460866824533992112136) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326247) (lf 882806693040783396) (lf 3326247) (lf 3326247))) (node (node (lf 6375858207) (lf 1117024658312331376) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 8265006138411358617658) (lf 13624713411) (lf 13624713411)) (node (lf 16711999689) (lf 5534689831825006821388) (lf 16711999689) (lf 16711999689)) (lf 3375445))) (node (node (node (lf 2483101701) (lf 9060024331) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1080990361923141656) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5033730061) (lf 981894675970031688) (lf 5033730061) (lf 5033730061)) (node (lf 16175194321) (lf 7305631310497920057364) (lf 16175194321) (lf 16175194321))) (node (node (lf 81605370723245044590002182) (lf 1008900883859898412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446953) (lf 1080987063388209192) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641372183) (lf 1117024657037197398) (lf 52232641372183) (lf 52232641372183)) (node (lf 16510730462) (lf 7305631313796454940698) (lf 16510730462) (lf 16510730462))) (node (node (lf 84023517438318590189256710) (lf 9060401236) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136902151184567) (lf 8633913996089433210934) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181475939) (lf 7231790284410349322248) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 936849888703545382) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454609) (lf 1026915279751708696) (lf 123708011454609) (lf 123708011454609)) (node (lf 6778560517) (lf 1026922976333430842) (lf 6778560517) (lf 6778560517)) (node (lf 109412288176133265261609002) (lf 5903633720499123699724) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3318163))) (node (node (node (lf 73735) (lf 9060401176) (lf 73735) (lf 73735)) (node (lf 33538393350187) (lf 1008906378532012072) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448519) (lf 8855419050058031251528) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 999900282278887444) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 981884783653765174) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 9150404810258172526636) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12765696389844702937114) (lf 9150621013826612281444) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326217) (lf 7674728324857902694426) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 123154631229526) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 1008906378532257846) (lf 102816283967642) (lf 102816283967642)) (node (lf 107598678076771388835266596) (lf 693629113566707720) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244351) (lf 891809487940730928) (lf 3244351) (lf 3244351))) (node (node (lf 15235063971) (lf 102260353220632) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 8412724206189379584058) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194667) (lf 6051252709085342334988) (lf 7584194667) (lf 7584194667)) (lf 3424615))) (node (node (node (lf 79791760605864921497911300) (lf 100064618266664) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 900825483422728232) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 136347495612500) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 7453178242589612261398) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 102263910219834) (lf 11879456905) (lf 11879456905)) (node (lf 12416606373) (lf 8633977040986658373676) (lf 12416606373) (lf 12416606373)) (node (lf 15034196186) (lf 936830094205911060) (lf 15034196186) (lf 15034196186)) (node (lf 3244315) (lf 7674728328156437577760) (lf 3244315) (lf 3244315))) (node (node (lf 2214764557) (lf 1035951068658057312) (lf 2214764557) (lf 2214764557)) (node (lf 35738356260913) (lf 8634085132875273601078) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504007335) (lf 7231889363602151653384) (lf 15504007335) (lf 15504007335)) (node (lf 3342663) (lf 7674755370644922777670) (lf 3342663) (lf 3342663))) (node (node (lf 15369347237) (lf 109956800512024) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 8043681241621995257920) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080994218402152620) (lf 6494019602851450667020) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3539313) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 1035937872303685656) (lf 56627600613411) (lf 56627600613411)) (node (lf 1646791) (lf 105558888316992) (lf 1646791) (lf 1646791)) (node (lf 110620845065368920025317422) (lf 792710504392294412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 109960827576454) (lf 109960223064104) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062946280693907620) (lf 109956800512040) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353737) (lf 1026943867054456916) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 6493992586751244533782) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252833928) (lf 1053944576715079738) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12349489300) (lf 1026915279752036396) (lf 12349489300) (lf 12349489300)) (node (lf 52232909938719) (lf 909809595953266710) (lf 52232909938719) (lf 52232909938719)) (node (lf 3490077) (lf 828753601907441700) (lf 3490077) (lf 3490077))) (node (node (lf 1279055281669701644) (lf 1053967666459263076) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 1441187618913386528) (lf 8855464076158700388406) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 16577781927) (lf 882806691161735176) (lf 16577781927) (lf 16577781927)) (lf 3260747))) (node (node (node (lf 1597575) (lf 3219847) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 1117012562409111576) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 8634085138372831739968) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040911055) (lf 5903651739295679725588) (lf 16040911055) (lf 16040911055))) (node (node (lf 95117487743109) (lf 136348502523944) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 123151745466408) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 1080983764853276758) (lf 5839151123) (lf 5839151123)) (node (lf 1007677) (lf 1071957876451164182) (lf 1007677) (lf 1007677))) (node (node (lf 7748434236364146507923) (lf 109960223178824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 9150620983040286703660) (lf 135802102669463) (lf 135802102669463)) (node (lf 123710025212113) (lf 7305541231908302716936) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162411) (lf 6494019617145101828134) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 5771690008) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 900822185827434554) (lf 15235342531) (lf 15235342531)) (node (lf 1117024664420122824) (lf 6272559594774731063308) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 9328459800) (lf 10000343173) (lf 10000343173)) (node (lf 129204227498147) (lf 819749693805658152) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 1080973869248577608) (lf 5436465227) (lf 5436465227)) (node (lf 132507057660081) (lf 6493992585651732906004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695889) (lf 1080958477897957420) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 1053968763756265512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16644833480) (lf 9150612001129799385178) (lf 16644833480) (lf 16644833480)) (node (lf 3318163) (lf 738675005445144602) (lf 3318163) (lf 3318163))) (node (node (lf 86871553228934) (lf 125353386082388) (lf 86871553228934) (lf 86871553228934)) (node (lf 33539064422427) (lf 8633941017687197483062) (lf 33539064422427) (lf 33539064422427)) (node (lf 15369789635) (lf 5682272789415183171592) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7674737338654227218470) (lf 3359031) (lf 3359031))) (node (node (lf 1008911880453079184) (lf 900819985864507416) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 109964384813188) (lf 981886979388653626) (lf 109964384813188) (lf 109964384813188)) (node (lf 130307900137643) (lf 7231799293808627335180) (lf 130307900137643) (lf 130307900137643)) (lf 3473761))) (node (node (node (lf 1237127) (lf 125353386082328) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 1116992771199516712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714443) (lf 8634103157169387765832) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 7674737328758622568468) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 1035927978913873974) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 8486340038001930223660) (lf 3959873587) (lf 3959873587)) (node (lf 121510733373595) (lf 9150666050922397696102) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 7305658338692754096160) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 128652189450326) (lf 120409073868947) (lf 120409073868947)) (node (lf 4362575917) (lf 1116992771199762486) (lf 4362575917) (lf 4362575917)) (node (lf 15369543845) (lf 7674566185375712411656) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 909834889216999492) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 1053944574500093976) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 8486529196882861523002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 925805) (lf 7305631306099873546252) (lf 925805) (lf 925805)) (lf 3441003)))) (node (node (node (node (lf 548875) (lf 3473779) (lf 548875) (lf 548875)) (node (lf 88859811084653856798556166) (lf 123151745450008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 1053947873035190336) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090855) (lf 999900281742016524) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 352267) (lf 9328820264) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 1026930672914726952) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 1117015860944044116) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577781943) (lf 828753600967917590) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422740499) (lf 900825483422728203) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 981879282807259180) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 101165808132128) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 7453250307880231714852) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 1053968763756265483) (lf 4228128799) (lf 4228128799)) (node (lf 12953518240) (lf 9150620988537844842550) (lf 12953518240) (lf 12953518240)) (node (lf 131407143297191) (lf 1071957875511640072) (lf 131407143297191) (lf 131407143297191)) (lf 3457357))) (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 1333091880732491784) (lf 1080987063388209176) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1053955576127045770) (lf 8634103152771341254720) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856716849) (lf 828747003763834900) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 94567463469188) (lf 837764098019508268) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040452263) (lf 131948912230440) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650685304900) (lf 1053967664244621398) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1941725) (lf 7674737329858134196246) (lf 1941725) (lf 1941725))) (node (node (lf 10000416900) (lf 1008916277022687304) (lf 10000416900) (lf 10000416900)) (node (lf 1107986675685277862) (lf 7084387493895012302902) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025113761) (lf 5682263782215928414216) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 828759099599880230) (lf 3309867) (lf 3309867))) (node (node (lf 4362346521) (lf 126450682626072) (lf 4362346521) (lf 4362346521)) (node (lf 4899512387) (lf 8486403096093294919738) (lf 4899512387) (lf 4899512387)) (node (lf 136355549855944) (lf 7231790286609372577804) (lf 136355549855944) (lf 136355549855944)) (lf 3391835))) (node (node (node (lf 11074117765) (lf 100064886702104) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 94563771711528) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 1035937872303800392) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 828753600833699860) (lf 1007735) (lf 1007735))) (node (node (lf 1302663) (lf 864791193073483830) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 1117021358502264872) (lf 132504104607919) (lf 132504104607919)) (node (lf 16644833480) (lf 9150666044325327929434) (lf 16644833480) (lf 16644833480)) (node (lf 3547567) (lf 765696603209416730) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 131950724382804) (lf 18143619768341) (lf 18143619768341)) (node (lf 94905178124558541550665770) (lf 8043681236124437119030) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15504007331) (lf 7305586267904576503816) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 7674728333653995716650) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 1026920777309929496) (lf 2885984291) (lf 2885984291)) (node (lf 125357748953220) (lf 1080966172667199546) (lf 125357748953220) (lf 125357748953220)) (node (lf 129207851638955) (lf 6125012663782550487052) (lf 129207851638955) (lf 129207851638955)) (lf 3391845))) (node (node (node (lf 22541666164741) (lf 126453166161944) (lf 22541666164741) (lf 22541666164741)) (node (lf 90673421238059478307602444) (lf 981886979388424232) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781650092566125297862) (lf 8855473093253559795784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 135255098540210) (lf 5903651740395191353366) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 1080963975187660854) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 7379562415175108132908) (lf 1532083) (lf 1532083)) (node (lf 120410684874907) (lf 101164197568520) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 101165807681568) (lf 3227927) (lf 3227927))) (node (node (lf 981886983751221386) (lf 136348770959446) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356244511) (lf 1053942375477067830) (lf 35738356244511) (lf 35738356244511)) (node (lf 56631493189671) (lf 828752500516749320) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522881) (lf 936857586492899398) (lf 3522881) (lf 3522881))) (node (node (lf 55528357437477) (lf 105558753935384) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 8634112156672061128762) (lf 1646665) (lf 1646665)) (node (lf 892973) (lf 738667308863750156) (lf 892973) (lf 892973)) (lf 3162479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 131948912214040) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712329) (lf 1026926274868330560) (lf 1712329) (lf 1712329)) (node (lf 132507192058031) (lf 5682272796012252938260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1400971) (lf 123154362794024) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 119852807913512) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906933904) (lf 1117019159478976596) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 206716307161204) (lf 828759098526138390) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 1035933476472012864) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 9150566939844758159404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008928926708908190) (lf 101166881873968) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 7453277329477995986980) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 1117019159478976523) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 7379562422871689527354) (lf 5033746499) (lf 5033746499)) (node (lf 15504023753) (lf 8781532959386884407304) (lf 15504023753) (lf 15504023753)) (lf 3244369))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 1080989262411497496) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436432453) (lf 9150639008433912496192) (lf 5436432453) (lf 5436432453)) (node (lf 1657386792661942320) (lf 6272613642368306118676) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385055) (lf 94567060389932) (lf 385055) (lf 385055)) (node (lf 62125695672361) (lf 1117012562409111592) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641470535) (lf 1117019159478976598) (lf 52232641470535) (lf 52232641470535)) (node (lf 2015470) (lf 6272613645666841002010) (lf 2015470) (lf 2015470))) (node (node (lf 47832447000599) (lf 1080973871060746312) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986125593821334) (lf 8264979114614571089974) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1013431976714698912) (lf 6493920521460625080328) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440941) (lf 882806693175001126) (lf 3440941) (lf 3440941))) (node (node (lf 53330676293657) (lf 819749693805658136) (lf 53330676293657) (lf 53330676293657)) (node (lf 6778593349) (lf 102260353433658) (lf 6778593349) (lf 6778593349)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459)) (lf 3162463))) (node (node (node (lf 13221798021) (lf 109960223064088) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695749628042) (lf 1116987273641295912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 8412697192288196706376) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 7305703368091958116372) (lf 1007715) (lf 1007715))) (node (node (lf 1695903) (lf 100064618528822) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 8043600165833586163756) (lf 132504104607889) (lf 132504104607889)) (node (lf 50033349713947) (lf 9150621011627589025888) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227913) (lf 828759098794573850) (lf 3227913) (lf 3227913))) (node (node (lf 1261025489527685140) (lf 119855827861590) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12550815914) (lf 8633977046484216512566) (lf 12550815914) (lf 12550815914)) (node (lf 13134604257418382426180) (lf 6125012661583527231496) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3506491) (lf 891813893100847152) (lf 3506491) (lf 3506491))) (node (node (lf 11208532131) (lf 864793387331960856) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 8634058113476532584506) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062978719843958954) (lf 693631312589963276) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3539301))) (node (node (node (lf 40134926082057) (lf 136348502523928) (lf 40134926082057) (lf 40134926082057)) (node (lf 95119232770189) (lf 1053944574500093992) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965257) (lf 126450683002964) (lf 7583965257) (lf 7583965257)) (node (lf 2023543) (lf 6493947550754970746902) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 900822189115768890) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 900814489111822380) (lf 12282388643) (lf 12282388643)) (node (lf 990912328639266970) (lf 765688910319009804) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490073) (lf 891800691847708704) (lf 3490073) (lf 3490073))) (node (node (lf 4093911067) (lf 1080983766665396314) (lf 4093911067) (lf 4093911067)) (node (lf 11732417495893667069982) (lf 9150566945342316298294) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13208400242012121219110) (lf 7305658325498614562824) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 999913478834339920) (lf 3227975) (lf 3227975))) (node (node (lf 11611185315) (lf 1053947873035026456) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 9150666026733141884986) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177957) (lf 828753600296828940) (lf 16175177957) (lf 16175177957)) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 136347495612440) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 8412697187890150195264) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 828744804740546580) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3020038157) (lf 126453166161960) (lf 3020038157) (lf 3020038157)) (node (lf 4228243495) (lf 128649974677544) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1008926169741606998) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 891813891356016662) (lf 1007723) (lf 1007723))) (node (node (lf 12013723795) (lf 109956800512007) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 8855464070661142249516) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 193520556818464) (lf 6051162634893771505672) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408169) (lf 909828290805055524) (lf 3408169) (lf 3408169))) (node (node (lf 10805829787) (lf 102258474024984) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 8412580091001303466042) (lf 14161584323) (lf 14161584323)) (node (lf 16712081637) (lf 5682263784414951669772) (lf 16712081637) (lf 16712081637)) (lf 3391829))) (node (node (node (lf 4630585349) (lf 100064618266635) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1117019159478976536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436383245) (lf 1008916274136907848) (lf 5436383245) (lf 5436383245)) (node (lf 16175194289) (lf 7453205263087864905748) (lf 16175194289) (lf 16175194289))) (node (node (lf 1187979) (lf 1026915282369413164) (lf 1187979) (lf 1187979)) (node (lf 62125695639569) (lf 1117015860944044072) (lf 62125695639569) (lf 62125695639569)) (node (lf 65426780905495) (lf 8855446081551400173658) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 6125057707475405668378) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 9328836692) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16711688377) (lf 9150422830154240180278) (lf 16711688377) (lf 16711688377)) (node (lf 6778806307) (lf 7305577260705321746440) (lf 6778806307) (lf 6778806307)) (node (lf 3211569) (lf 999900283486847014) (lf 3211569) (lf 3211569))) (node (node (lf 105563922088080) (lf 1053936877918584856) (lf 105563922088080) (lf 105563922088080)) (node (lf 55531042021381) (lf 1035930175722389562) (lf 55531042021381) (lf 55531042021381)) (node (lf 109412288176133265261412394) (lf 6051207673089068548108) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342687))) (node (node (node (lf 188423) (lf 9328836632) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1026920777309929512) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 9150566955237920948296) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 936830091722735636) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 7084387488397454164012) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12765696388194831515674) (lf 8855491123045232099428) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162383) (lf 7674737332057157451802) (lf 3162383) (lf 3162383))) (node (node (lf 6107389979) (lf 125353654517846) (lf 6107389979) (lf 6107389979)) (node (lf 102816283967642) (lf 1026920777310175286) (lf 102816283967642) (lf 102816283967642)) (node (lf 13134604257418382180388) (lf 6272613635771236352008) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277119) (lf 7674737344151785357360) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 981886979388424216) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768226848774) (lf 8486511182484352008250) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315742821) (lf 6125039685380314759180) (lf 7315742821) (lf 7315742821)) (lf 3457383))) (node (node (node (lf 79791760605869320014209030) (lf 100059182333963) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130304007577765) (lf 1008911876090232872) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 1026940568519524436) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 828750302432985110) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940553) (lf 1026922978950807610) (lf 14026940553) (lf 14026940553)) (node (lf 12416606357) (lf 8855337969871575646252) (lf 12416606357) (lf 12416606357)) (node (lf 1826911) (lf 936830094608564244) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7674737335355692335136) (lf 3277083) (lf 3277083))) (node (node (lf 4093911061) (lf 1035951066443415563) (lf 4093911061) (lf 4093911061)) (node (lf 35738356162593) (lf 8855446061760190873654) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577847527) (lf 828759097586614280) (lf 16577847527) (lf 16577847527)) (node (lf 3408201) (lf 8191264204709729747014) (lf 3408201) (lf 3408201))) (node (node (lf 15369281669) (lf 109956934729752) (lf 15369281669) (lf 15369281669)) (node (lf 13490512069) (lf 8412616123096857378880) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999)) (lf 3441009))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 30239724216359) (lf 1053952271081603096) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 981890277923520576) (lf 13490512009) (lf 13490512009)) (node (lf 13503521126143666798638) (lf 882806691430170636) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1138699) (lf 109955994943499) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 109956934729768) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085524113) (lf 1035951066443415636) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 828752501456273430) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1080966174479351866) (lf 1204243) (lf 1204243)) (node (lf 101167016476820) (lf 1053936877918912556) (lf 101167016476820) (lf 101167016476820)) (node (lf 105784551419033653416149022) (lf 909811794976522266) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522845) (lf 7305658340891777351716) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 1080989264223535204) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 9150611981338590085174) (lf 106115288670369) (lf 106115288670369)) (node (lf 15503777959) (lf 891813890416492552) (lf 15503777959) (lf 15503777959)) (lf 3342667))) (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 1026943867054456856) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 8855446067257749012544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 6051225691885624573972) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 136348770959400) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 125351037157416) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1117012562409111638) (lf 14698569923) (lf 14698569923)) (node (lf 958525) (lf 891795194289569814) (lf 958525) (lf 958525))) (node (node (lf 1220629) (lf 109960491614280) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8855491092258906521644) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025212065) (lf 7453115184498247565320) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195179) (lf 828755801064947750) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 119852807553048) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 8043681238323460374586) (lf 14161633475) (lf 14161633475)) (node (lf 136355549855972) (lf 6493920523659648335884) (lf 136355549855972) (lf 136355549855972)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 94567060045848) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 837764092583575592) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 1117002666804412488) (lf 5436465223) (lf 5436465223)) (node (lf 16174948529) (lf 7305649324896429572116) (lf 16174948529) (lf 16174948529))) (node (node (lf 1302667) (lf 1116987274916986924) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 1080990361923141672) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1835208) (lf 8634112174264247173210) (lf 1835208) (lf 1835208)) (node (lf 3350935) (lf 6272640667264605274138) (lf 3350935) (lf 3350935))) (node (node (lf 100065692762246) (lf 125353654517844) (lf 100065692762246) (lf 100065692762246)) (node (lf 34638576115755) (lf 9150449851752004452406) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 6124994647185017716744) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 882806693443436586) (lf 3408183) (lf 3408183))) (node (node (lf 123158188531856) (lf 100061195714584) (lf 123158188531856) (lf 123158188531856)) (node (lf 1026930679425286276) (lf 1008908577555529786) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962059) (lf 7453160222693544607756) (lf 131407411962059) (lf 131407411962059)) (lf 3490145))) (node (node (node (lf 1368199) (lf 125353654517784) (lf 1368199) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 900822184887795752) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14966972615) (lf 8855464086054305038408) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 8191246162823429537812) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 1035927979182309430) (lf 3288473609) (lf 3288473609)) (node (lf 3691405331) (lf 8633913990591875072044) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066955) (lf 9150666053121420951658) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 7305676353091263610912) (lf 3326223) (lf 3326223))) (node (node (lf 837756402512576650) (lf 131950455947350) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 532541) (lf 981884780365398070) (lf 532541) (lf 532541)) (node (lf 1062975421309026468) (lf 8191075019440519381000) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408193) (lf 936856486981271620) (lf 3408193) (lf 3408193))) (node (node (lf 1351717) (lf 1080966172666970136) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 8634103149472806371386) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584194605) (lf 7453205258689818394636) (lf 7584194605) (lf 7584194605)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (node (lf 88859811120685952419553286) (lf 125351037141016) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646789) (lf 1116998268757901376) (lf 1646789) (lf 1646789)) (node (lf 16175194347) (lf 7305793435686459179020) (lf 16175194347) (lf 16175194347))) (node (node (lf 614411) (lf 9060401192) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 1053952271081603112) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322158224) (lf 1053967664244621396) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 7674593214670058078230) (lf 2039929) (lf 2039929))) (node (node (lf 5570224147) (lf 105562176651328) (lf 5570224147) (lf 5570224147)) (node (lf 34638307680295) (lf 1080958476085805100) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025195679) (lf 101165808181280) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309861) (lf 8781415881189735350308) (lf 3309861) (lf 3309861))) (node (node (lf 6375612447) (lf 1080990363466727526) (lf 6375612447) (lf 6375612447)) (node (lf 12953452704) (lf 8855491097756464660534) (lf 12953452704) (lf 12953452704)) (node (lf 9076870067985174806694) (lf 7305793433487435923464) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490125))) (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1117015860944044056) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212746) (lf 8855464081656258527296) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657386792662171728) (lf 693635710636474388) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 253969) (lf 900814492802809900) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 136347495612456) (lf 1450033) (lf 1450033)) (node (lf 1531287650685304852) (lf 1117018059967332438) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1933532) (lf 7674755344256643710998) (lf 1933532) (lf 1933532))) (node (node (lf 1237015) (lf 1026930675532202056) (lf 1237015) (lf 1237015)) (node (lf 1107986675685277846) (lf 7379535399074901999670) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101305041) (lf 5903624711100845686792) (lf 15101305041) (lf 15101305041)) (node (lf 3326251) (lf 7305703377987562766374) (lf 3326251) (lf 3326251))) (node (node (lf 6509830169) (lf 128649974317080) (lf 6509830169) (lf 6509830169)) (node (lf 6778560579) (lf 8633977048683239768122) (lf 6778560579) (lf 6778560579)) (node (lf 136355549839560) (lf 7305577262904345001996) (lf 136355549839560) (lf 136355549839560)) (lf 3440987))) (node (node (node (lf 13221601413) (lf 102263641554968) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 1035922479140667432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 1053952271081717832) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7305658332095684329492) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 900819990092513334) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1117024657037197352) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644833480) (lf 8486529217773582450784) (lf 16644833480) (lf 16644833480)) (node (lf 3383707) (lf 7453250302382673575962) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 136347495596039) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 8265042165009354391606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772442819) (lf 7674521149379438624776) (lf 15772442819) (lf 15772442819)) (node (lf 3391803) (lf 7674737340853250474026) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 1053942375476805656) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1116994970223034426) (lf 1630279) (lf 1630279)) (node (lf 1071986469458690250) (lf 6272586616372495335436) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3424613))) (node (node (node (lf 40133852209157) (lf 128651921014808) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 1008908577555300392) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 8855491107652069310536) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 6051225692985136201750) (lf 991349) (lf 991349))) (node (node (lf 5436219409) (lf 1080963975456096310) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 8412580083304722071596) (lf 1466531) (lf 1466531)) (node (lf 999920078253867210) (lf 666609718516678668) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 882806692772347936) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539877081226) (lf 1026940571136852058) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576148527) (lf 1080963973643943990) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029808136231) (lf 6272640657369000624136) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 999907981276201030) (lf 3547567) (lf 3547567))) (node (node (lf 55528088969221) (lf 105558888153112) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120453701) (lf 9150620990736868098106) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177963) (lf 7231862344203410636812) (lf 16175177963) (lf 16175177963)) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 136347495596056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027399305) (lf 1053947873035206720) (lf 14027399305) (lf 14027399305)) (node (lf 16175194319) (lf 5903633724897170210836) (lf 16175194319) (lf 16175194319))) (node (node (lf 1663115) (lf 123154631229480) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 123151745450024) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898621072) (lf 1080992560946430036) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 25233924212) (lf 7231916392896497319958) (lf 25233924212) (lf 25233924212))) (node (node (lf 12013707411) (lf 1053947874981527616) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 8855446056262632734764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 101166881923120) (lf 1843297) (lf 1843297)) (node (lf 3260711) (lf 8191147092427720228900) (lf 3260711) (lf 3260711))) (node (node (lf 4228112407) (lf 1080992562758418538) (lf 4228112407) (lf 4228112407)) (node (lf 6644359235) (lf 864793388674187322) (lf 6644359235) (lf 6644359235)) (node (lf 16712081639) (lf 7674737322161552801800) (lf 16712081639) (lf 16712081639)) (lf 3293521))) (node (node (node (lf 872488965) (lf 9059893259) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 1117018059967332376) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436432397) (lf 9150666030031676768320) (lf 5436432397) (lf 5436432397)) (node (lf 1657386792527724592) (lf 828750302298767380) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 647199) (lf 94567328825388) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 1026943867054456872) (lf 62126769446957) (lf 62126769446957)) (node (lf 47834326425623) (lf 1080992560946430038) (lf 47834326425623) (lf 47834326425623)) (node (lf 2015454) (lf 828750302701420570) (lf 2015454) (lf 2015454))) (node (node (lf 47832447049751) (lf 1117002667811340360) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526455) (lf 8412553067204515938358) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 828743704423596040) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 891813892429758502) (lf 3457325) (lf 3457325))) (node (node (lf 87046201075363972919787536) (lf 864785690750451736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 981886979388637242) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830516477995) (lf 8781316788803793485836) (lf 58830516477995) (lf 58830516477995)) (lf 3244383))) (node (node (node (lf 7231862348606289805445) (lf 9060384792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 837769590141796392) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8486484168583169130568) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 882806691967041556) (lf 1007699) (lf 1007699))) (node (node (lf 1695919) (lf 100064886964278) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 8633895976193365557292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765696389844703002698) (lf 9150639026026098540640) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260681) (lf 882806692369694746) (lf 3260681) (lf 3260681))) (node (node (lf 1261021641035644936) (lf 119856096297046) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12550815898) (lf 8855337975369133785142) (lf 12550815898) (lf 12550815898)) (node (lf 13134604257418382426148) (lf 6272586614173472079880) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522875) (lf 936849889374634032) (lf 3522875) (lf 3522875))) (node (node (lf 11476967587) (lf 900822184887795736) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 8855419042361449857082) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071985919098699946) (lf 7305604284502109274124) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3359079))) (node (node (node (lf 79790579942186610048679940) (lf 136348770959384) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739125925) (lf 1080966172666970152) (lf 130303739125925) (lf 130303739125925)) (node (lf 7584096337) (lf 128649974693972) (lf 7584096337) (lf 7584096337)) (node (lf 8121147495) (lf 828747003898052630) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 102260219002887) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 900814489246040108) (lf 12282388627) (lf 12282388627)) (node (lf 999919527894007962) (lf 792710508485935116) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522841) (lf 7305793446681575456800) (lf 3522841) (lf 3522841))) (node (node (lf 1812111373) (lf 1117012563684425818) (lf 1812111373) (lf 1812111373)) (node (lf 11732412989545260630046) (lf 8412724203990356328502) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16040911075) (lf 7674593206973476683784) (lf 16040911075) (lf 16040911075)) (node (lf 3260743) (lf 936857579513495614) (lf 3260743) (lf 3260743))) (node (node (lf 15369281699) (lf 1080969471201902616) (lf 15369281699) (lf 15369281699)) (node (lf 1477224663142154308) (lf 900825484228100160) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16175177901) (lf 7231871351402665394188) (lf 16175177901) (lf 16175177901)) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1026940568519524376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107553867) (lf 9150566950839874437184) (lf 6107553867) (lf 6107553867)) (node (lf 131407411994799) (lf 7305586274501646270484) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 106501) (lf 128652189450280) (lf 106501) (lf 106501)) (node (lf 7449468967) (lf 131948912214056) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 1026940568519524438) (lf 5704933443) (lf 5704933443)) (node (lf 1007707) (lf 909828289865531414) (lf 1007707) (lf 1007707))) (node (node (lf 14161207443) (lf 109960223162440) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 9150611975841031946284) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457250336) (lf 6272523563778688778248) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424553) (lf 936849888569327652) (lf 3424553) (lf 3424553))) (node (node (lf 10805829783) (lf 105557411561496) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 8855301948771138011194) (lf 15235326147) (lf 15235326147)) (node (lf 16175112393) (lf 5903624713299868942348) (lf 16175112393) (lf 16175112393)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 102263909990407) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1080992560946429976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495254455284219916) (lf 1026930672914825288) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 132507191877809) (lf 7674566191972782178324) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187975) (lf 1035922479140667403) (lf 1187975) (lf 1187975)) (node (lf 62126769446929) (lf 1053967664244621352) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856248672326) (lf 8486529214475047567450) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195139) (lf 6272631660065350516762) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 119855827861588) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136352328261814) (lf 8265006136212335362102) (lf 136352328261814) (lf 136352328261814)) (node (lf 7181492323) (lf 7453151213295266594824) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 1071957877524906022) (lf 3244337) (lf 3244337))) (node (node (lf 123156108132496) (lf 1080958476085461016) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907571876035) (lf 1053944574500307002) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288167125515646877738) (lf 6272568601973985820684) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375457))) (node (node (node (lf 319495) (lf 119855827861528) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1035927976698888232) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 8634085142770878251080) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 7305793440084505690132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 1008906381418037302) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880016) (lf 837764094328520748) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 104576584825607806998102042) (lf 9150639028225121796196) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211535) (lf 6272631663363885400096) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 126452897726550) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575931) (lf 1035927976699134006) (lf 4362575931) (lf 4362575931)) (node (lf 15369789637) (lf 828750301493461000) (lf 15369789637) (lf 15369789637)) (node (lf 3309887) (lf 108863999754302) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 1008908577555300376) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 8634085135074296856634) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893035) (lf 6272613637970259607564) (lf 893035) (lf 893035)) (lf 3539303))) (node (node (node (lf 79174032212100) (lf 100064886702120) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577741) (lf 1053947873035026472) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 1053962166686400596) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798647) (lf 7305631311597431685142) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 1035930175722176523) (lf 11879587985) (lf 11879587985)) (node (lf 12013838485) (lf 94563772039212) (lf 12013838485) (lf 12013838485)) (node (lf 53332690034775) (lf 101165137043478) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293467) (lf 8191264183819008819232) (lf 3293467) (lf 3293467))) (node (node (lf 1279055281669750804) (lf 1053965467436007520) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 1441187619047702576) (lf 9150593966940080570422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040911047) (lf 7231916385199915925512) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 8781587036667273412678) (lf 3457353) (lf 3457353))) (node (node (lf 1026915284114751620) (lf 981894675969933336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512069) (lf 8486403099391829803072) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929895) (lf 7231889365801174908940) (lf 62129856929895) (lf 62129856929895)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p30736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfae03483eaa17f0fb47e650bd8a56070285dc60f0d711d7e3dd875ea173198c35b4e9f9e720c4474f47878ec61e1a7f2c0471fc942de04981a5028542d60ea81fea0bb417411f4fa1812a3e8226ac4d51f451b8e2cc808081771b8c05d50b388120202849c10308b60362376c49b1f45050e081845d01b101fe0a1801b00fd1b8602d80bb00b61b8440986ed212604e2858c08d20a942be3b886d08d8b016c04786c5213542b603384030b0e0fa284ac395212940be81780baa0330a5c80c50ab820642a23c1c8250f0542a604a82a301b110be04b842e8dbb016c05d86dd10461b4403d8005211d429e16980d8a06b02ec81a813a8867025c21950a580ce0a9406c50a38326022c851471986221c62851c10b06224152850c0c505bd427e36a8728a137111402d83952135427602d909b87e60f6a84cc0bb0dc21b5403d46e78dce02ea84bc05b02a204ea84ac5b5084d424e18682169f6314647d846c380b61b0a848c6dd0175423e80d820c901320ac404865ea11b191c16f508b87320f12844c05b044600ec03b50878daa1cfa842c15101ca08941488718a1070df416350818a3211fa812c1870182034c30483750c560de416f471980b640fc3dd87190416003c0029024a07f016c36c86f1207d40be817820e8ebb1fcc3ae507f8c8e0b6a813c0bb204e06da814c015017640a435f472d8f761cb283ec065034e051283dc63d1f651dee3b1877a8dbf1b7c05d4fb1817611fc7d886dca0f341ac1c25077821604e211dc349047541d625184ff09b1403e033900ea0e7023411d507186ca0ac41c2474f90561d3a837c301051141b619b832ea097024407a827b209541ae40c8768a0d3079c1845067854a085a349c6930d56205c41588288e43200439046958cde127434a46cb8d961e8a807c2a5201d419624b851c8f5b20ac3d650638806124240cc81b10311b9637280ba9fbf0cdc1c6479d824e0c123a6c82b0f391c963928fdf05811b3e1bf86cf0e9940461c880f32021418622f80d8a0bf08f482ec0bb20521c9a82dc8230e4941660238fe2a0af073c2b782108e2b204c38a46d590261b52827c05f044a413a82ac05d017640d409f5053906a1d32828c1010a660712827c03900ed405680a82c29f47197c3558fa3100d41362ab901f8cbe407c3e5504b809a029a821c08d00be073c821823d0e2640ce4128726a05f40cc38a471180be410a363c0e104c20b0a362c77b01761b1c37346bd8e221c6435e86c50da21de481747758dc202ea361c0bb0dba1b8435e86c30da21dd4817d02f00f5412605d83db0dc2411e4098774a08b1c643dd8778a087073c1065041872a12ec1ef503f80ee000c09c503d808e3efa162c2c5017540ee04b845901b140e681a80baa06340c405d503790261bb281ac6ed2067204c37050318dc63f6409c42c58dca0b143a1c6c50e8540be00383daa023024480846eb90461baa809c0770176404c36846fd8fe61bf2810d0210e2140b60c88138a057208c38846f9904a1be23b8c8230ee140a641286dea04f404c384416b812605aa377c6ef0fe61c5a812c13900ee408e375902190461b4280fc835100d3f3e04b8fcea03b1b1438c47e390561f8a80dc71901761b143725019839e082a80bc2c1202b02ec39d901390461b72808c04b014d403e0ea82168107018c04147ff8c621b2636487fe80ff03e403f416f812605ba3a5c6130d691b36366874a83c3077c0f0866c8d2b12bc3d186950d971b2c40f500d835e1472805c6770d2140260ae817ea0070bac18247658d56147c80188288d9f1b3c3b250078a3a19cc24d87c30f3e12ba802c7650e8b20d43a2500390561f02800c1350631202e405865e8e071c0c3cfc81b0f3d3ffe34186b48deb1b2c37a47558f661f243aa4ffd8f361eae41a87aa9ff713647fcc65f0f5e206c4054ff7897e3fd63cd87a7906a1e9a7f9c2d5059a03627f8c1e50556093a7f7c681026a13027f6c2a9049d3fae348851b092f206440d87c2891b123406284969fd319cc24d84ac9fcf006c01783c49fcb018c07d807e9fc7018c20d80829f5b0e847d64fe1812e11841d084329fbf208c39d475990461d627eec0c501aa06fa1f1c06907c53f6e3bb8fd98fe61bba7ebc5790b0619b27eac2ed06053f4e06580d10065076e35587cf103620b20ecc1d903b619b27e8c06908c20f8a7e7c46308653f3634d84ce9f7b018c0808fbc9f9704642554fc988ba3f1e0d085149f8b03e47e1c06300fd3f0607c8fb48f6b208c3da41c7822604b20e0c1c7018207027dfc0631f7b10640404fbb8a5a3ee622e849483870b7c06981c29f6f018c07d80809f6b018c20980809f6703fc1c382de9f63208c3c94faf8d061a242d24fad812e118421545258a4a1aba293c1a1037e149c3574fab812e0e6c22c842a9f531aac1bf882910561d9a7d3c1fd03ee00ca7d2c69f0846177c26b86ab0f563e8e41a88269f430aac1284f9f83ba09327cec69f0bbe108c2de4f9b8cde1a4c2ab8f99902e1f3641587cc9f2f1aac39b8801105d121e34f842309b91206240848701b13e5633786790d293e4e09181688d2f19bc34b4f918cde19ec34a4b9f86ce0d8c5cf4f8f86ce0da45784f8d8bce0adc31b4f8b8d420b941b5835f06993e260ee82a9043d3e1e2398f829f0b082411446918cde1a427c1c3d507ed) (ReplayFast.packedGroup 6 0x1764047808d0f22260c2f8898d22d316f48b3c5fd0d691e463c887390bb202240469163131a17cc45f915f22cb17cc45f836111fe0bb435a85c306a9458e047808d22a545862ec808f01121fa43c7915aa2bf09ac0f6889aa2bb1a4440c87e4a2b711dc21f486b8d06265433a89611292126c34888170e9a12bc095886aa2b31d448abc8190d214556047808d0bea17bc4c1898d22a714ec2df5151893a13728a7c05f0ef2411c80e8775001608328a6c08f08a21f228a5c09101e6036286fc39921bd45262ba87dd0dd1451e02780a886ef0d241bb50af87b642bc03d4fdb80ba12ec4118fdb027d4516149837d06e1450e2a485cea2830a4c1be86e50ebe0dc289fc03d07e20f6c89ed0af00f144ee0d1811b02cd44e62748f92a26f04841768166a26b03ec7dac0491f6944ce0cb8311027144c608a912f833a059a875c5f121d544b60b3816b024613ba895c3ed21a544a602780a6a24f10548174f81820641fa7bec4d10a29162e2c5844908a63dea2c5cf81088e3df22c4c5890b1619b2892c5510cd94176089907c874b0e941d1866ca043023414c834920b93d86810820c9d3f3a7c7b0512388b60f92890c4190109447e3f987af09ad447630b86b2a237072c8449119a042082a88bc2eb0605445607d911388360212846c1032119444622487c8a21f0c340a4510d80aa15941e5510ba00a0dfa884c0170151441e00c8fc2a20b17bc881c60f0ba54406153863d05b543fe32384908c8b191435750fd84fa1aba87dc29b0ee943e616b82df0bee0a2287bc12d022e0c0a87ac39307b143ce2f98288a1e30e741e450ef88ce0faa876c46707d143ae2a185d4a1d3044c0a250e788ce0f8a7dfc0fd1f7d43962098082a117014c84550e388060f8a870c45b07c5437e1ff83e2a1bb116c24750db8c821aba140c2810d5d43661f68490a1af414c40840ad809602b2863c7c90dce1b443bd90c6809b013405650d583b207fa869c69b0995431e03d800707b13ef60218fbca16712ec09f50a387320faa393c0e7051e023412e8726808f011c7e1509d87260f6a84bc11d060942563d584d68e4b023412c81cd0e490e7e355876d07010e761cf839d0cd9424e0ca87c8a1231a6c19f508f808a3f0a842c8290f8e146a841c101091d42063c78828a0af0ecc2565045880a0fa2821c151205941061f684cca05f1a6c2d643338096431a195c32b0cca0cca812d04507b51b8603386e0906b115c8124725851e1c92419c05f211d20c602f902e8d8b113436246bd80c21af211dc08d047520be2249080905b0a4c841482b811e4252413c29d2145209603090569047113c82041c381fe070a371c0630dc5206e03490b2902701a4849480b8316425a400c18b21091fde223909c8feb0a5c821407b80b601ea03bc05b00ed01e602d807880fb016c03e45bd8d3a16f22dfc69d0b7d16ee34e85ba8b731a742dc44df8d3e137a26dc69f09b5135e34f84d68ab319c42ac455b8ce2156a105c05f041508f6046823c82c7022c0b143db80c20f6a1ecc06107b10f7e03083de87bb01841ee421180be0842106c05f0419083e02f820e827f017409f413b80ba04ea09ec05d027904e602e8138896719cc25944b18ce612c2257c673095d08fe046823e884f023c213434d8d420d3226ec69f09b9136634f84d886a31a841a8434f8d420d3a256c67309591576338855c8aab19c42aa45578ce2155a3f9c81b10151f6e40d87da8f53206c3d4474990361d2238fc81b0e3d1f3e40d87ce8fdb20ac413478b90561e2a399c82b0e65005640980148f93208c848476f90461fb23b6c76f0ed91d5e3b787568e731dbc39c47238ede1c8a383c76f0e0d1bde3b786f68f8f1f243e347b38f921eca3d1c7c90f451e3e3e4878e8f031f243c047058f921c123f3c8010fcd1f7640087dc8f1b20043c6477f90021dfa3e8c8010fa11b0641a86c0822320d408847e1906a1f823ebc8350fad1d8e3b187f68f7b1d8c3de47998ec61e623ddc7bb0fe91c3e3dd870e8f731fcc3dc470d8fe61c3235fc8250d7d1aae41986aa905320c4355482790521aaa408c8270d55203e41786aa901b20b4355465f9022197a403c80f0cbd1ba6406865e8d83201c32f41118dd2044200ac6c100291afe35f8014a1a30d240c9829906e1406602f9018a05b042c02e902ca15b116c856506780ce419a83ac69f20e93fc604a8ff09fdb02547f64fbb82023eea215c097085502b604880ac842f019c10b442d812e10b2218c0970861087e033821e8437019c10d421980ce086210ec0670439095604a8254849b0254126424f812a093a128c09504a13e7e04a8f9e84a7025412943e580d20f920a5c065029502160318084814f024405340ab812202aa0a2c0650289020603180809f27024c7c94169812605a20b3c09302cd05b6049816c87cf01a41f343e980d20fa27e8c3a11fa13ede0238fb6a07b03f481e4fc180923f027c4c0671f111c96392823ca19f044c0a3c065028d1cde4008736a19b012c054504f81ce413a0a4c0650291431e07980a9812202a26f3cde702e605c46d84de79bce05dc71e473d852603ac1be82c08e4f08f439388250e7a431c160407f80ca067c03f50778326017c18890769f9314b47e450cb808603c47e150c98aca0f1a863c3790379431631d90c38a661252860c5310d5d)) (q (ReplayFast.packedGroup 6 0xa410b88a7017a00640498fc31d8a025c04a809303da262c8758999046a356e6ab82231d8d35563a888f3019202f404b8019012a00a40498d5b042e229c73781ed131643ac7e189991a8a08d4763475186c623cc17288c71aaa1d42737cebd062239ba6aac8c711e6032405e809100320254014809310ee356c14183871f86085c4538d451d6635540a88e709a8b0c446a282231cdd356e0648029042e23cc04880930602356c1c38e299c520c4470a8e6d02f636e26adc8a7017a00647e18877012625b409a8e711a8a089473a4751817a024400c809501260d3c3a887cf10ee356c14382830bb217e42f981e7131638e44cc4d5b870e39e47e18eb902a2356a8f1c5770cd938a604880931d6638a40bd8dcca3c3203c8efc6c90c5d47762f986aea3b717dc14347538bc208d41a885bb0fce1d4a3ffc7ff101d47664078eb58fa21552715c091012a024c6e78eb502f638aa8dfc1fb051146d63508361236925ce0ae8972a207025c04a91029c7314ec2ab4e2f8d4246d26f1c0910126378c71743198cf60c626f1d1bf1c7205dc6f151d78e9e1d1a717ce2f1d71475604880931d6e374c0bd8e2c86330c6434886cd1041474e25791d18f46207c7c851cf812e02542f085eb11d643ac47151cd8d9612ba8e5c027018e052a8e4c6c9101d192e325880ca38f263425651c58c1e19228e1c66f0d22205c8e0c7cd0fda19542ab4e2f9c5e05ec6ea51bf82e205cc6d551bd8552077410c51bba04604e28dcc2a5236146de54c83b5150946d62f082351022414c1a641e583c6079433651b3811a0a3c37251b183aa08628d7c0ff070e0b5a8d6c08f089e1f228d5c29d03361dd28d4c0f504e2029a8d3c5b1049d469607f91a3834203628d0c46907d1467e323845b09214676151826f2337075c1265199805e04b28cbc5e322d1465629d8f9a9f333e6434851938a76156a8c8c05521e1463e21b84351b5946361b282b71f51462e31891898d92207289ed13d07b1461e21585d6863b04040798db2862b0c54329831ca30b1d8c3974dd9884637628c1c7c7105146062da8606a2ff18ac304517d8212042c6ce46d38d7e1b4a81ac05d2069427e84f9072a2f7015401951798d1a19b28bac28f039a096411e506b8346046c0a5503988c241aa170c18b207204f216cc2e101860b628b9c2f306a92e5e1b38b96a2d314e42ab5165893612ba826c7d70f951a9e35486a70d4a14e48265163844620ca8afc11502cd060e3818182a2b70ce41975155867a0e42853c5ef0d5d41ae1d083e4879b1f3c3f243c38786007c1e64d07901e1b2431b499587360f124c8c6690acd26363d18828930717748b1497d8e9a1f342aa865b095925c60fd830892c30bb4184494986ce1fb247fc80f0fce16fa45fc2eb060d226e123835a90d7150c2e747918e0a20a224bc4970d211e2e3d1881f0d21192e3cf84ae8b7b205c34844df8c9e1a420c0c86b0f2206043d88737011202342ec84df131a17c42f9898322be22fa26fc1810f621f9c4b085d90c9625f426f897109f21434047808d0b7a17f43c586b30cc613ba3c8c64b12fa137c4b884f90a1a06043d887e710d625844c8878b09de198c35991650bfa1e444c6486b8c9625f426f89710fd713e435744df91fe1abc26f86a903021ec43f387af10321fac4c19163131a45a48b247eb89be1aa444d81810f621f9c3d78819011e02342f8898d0b7e193c8ad86b489bf23fc26f899103021ec43f3886b131a176c8b189830d5e17e43f588be91ff226c26f89910d3e06043d8878d0f66023c04486ad12921794339844107560ee44c1882906d222fc35a81fb0cc2159a44dc4df13221a7c0c087b10fce1eac2fe8791131a17944a4867310220d8c8b988fe90d7137c4c885e50d5e1fac2f988be8fd706043d887370112023413482b511351e46047808d0bb616f226fc1810f621f9c26f87908fd30b2c853479183021ebc40c91690d69137e04685fd0c1e3e744c6443f8c3203620c0c64b12fa21ac26f8791087e0604325897d10d61aba3c7d06b070110fe3c8864b12fa21ac35785f706d222fa0c0c08b011e02242ec89610fd61fa4383878f087e060423781a90a6925862ec915489bf022c04784fd0a1a25c44b084a309bd1e46325897d10d61e444b8850d0f1642e4277478b93222524325897d0a1a45d43c58d070d651e2e2f2808f011219d434189950d22205c3c584410772260c8bbc5f10d5d45d64c885e5011e02344c686b90bfa16f43f288190d6e45a633a915b8d061a444ca4d078b821aba3c8c08b011e1e42435c08b011e13e4683464b8c9621ac2f285df13222634840c60f0d693426168838e8e03414c3804933848e1742325c64b0fd21e3c4994d0792e21e468a889488c97192c4c6886b011e02348b4464b8f22192c3574933811e02244a4915b087e11044c88473077224cc2cf89828c9721ac045808f0c9623fc35b86b509fa183c4c8917322ea25c427184e11a12341c840915aa2eb022c04784db22b61e343d8517386d222fc8b8c24722df0bb41aa464b86c6192a8b6c2d10c91192e350886b011602348b683510c961ad4407860f0f1a456c4c8516d8eae1aac33989488f23023c04485d90f2226448aa85f50fd2260c3c78441077225228b5c2ab22c3075c12747918bb221ac8b0879122b7023c044915a8f23) (ReplayFast.packedGroup 6 0x205c348864f0cea459c2dd4645812e025487583610cde1a847c888170fda178432244259c6e38b40b98da88137472c19e875101361094438869391560d8c33d86a10cde1a4c449c097012a17a42ef88bd21d6230a438c091012a21c41578893112e25b435088e30bc60d8c3378eb90fda19d43fd91670c61225e43880c90052085c1c3867b0d4219bc44b85d906c61a4a44bc091012a0a24180889692df024404a896d8bf246fa449c0c90052085c1c38839012202544778897112617e4837489390720e1c44b8091012a261c18088930511225e7158de30692354a449c8390d4217642f989970a760d8c44987d10aaa0ee44a648938cde203a438c091012a0a1c14185d90bf2079c350866f108a193c33d88e30aae0d8c0ed48458d4216ce1b18eb8884b0cf43a888cb0cf616f404d88ad1cf2472c19e8751119619ec0648091012a00a404987cd042e2204348881d0e421b2421281e70b660a1c15783870452378c6a98311121205c40bb8dba9073024404a82d123b516ce2ec85f30bf2241471c88fc884b025c048809505060a24157838705a217642f98e2b1aa6241c4828de70b6a18c204dc33d0ea2026c4658425110219ec3378097012a0da47c888170fda1a7448290eb11fa07b48e14425812e02542f085eb120a43ac47e442189f238d220fc451069b182418cc7bb0dc907c671981731b4107ae20f84212051026e8e5831912e6026c0f5887100320e1c7e28dfb02ba374444941eb812a03240148217012207ac18081f11c560e1c6fd80a31bbe347c1128df283d707ac0648029042e095c00c809501263afc781834d112e3c221a6c093012a3afc06491af1bd107ae0648029042e095c05e8097012202540f581f1069a35bc7948df3044e3c9416d8647086e3caa1a6c0c9012202541118e171a3e46bc0b98d5c83e302f488341eb84ae032405e8091003202540498dcf1d8e09841118ecb1aae0b6c2cf8080813725cc18c91cb067a1d440648029042e095c05e8019012a024c0ff834d01362264471896d1f8637444b7815d1ab5026e04a80970d5a174c12b8029003207fc06482170122021c04985b310fe20e444f896d03e207ac4228dd1112605746e78e731d8e3b3c04d81330262109400a8ed3053e11443ba496d812a25b22d9c5eb012a025c35685d3019200a410b83610032024c0f68ebf1e1a3c0c78786450b66155c3ea873904ca225e1128d691f8a37a21a6c9730632472c19e8751112e351412b8029003207fc1b08095069a07b4785434d91c619ec172834c9a8b095c014801903fe032410b80bd012a024c6e681ed11c63f0c6e8896f02ba35147634dd1818e02f427c8e79037e38aa6e6c0bd003202540498ebf220237a47e28e14912f095c014801903fe032410b83610d42031c05e809510fe226417285eb1b9a0d440ae896d112613e40df88969b9b19bc86b4d559b7237341888dd49aa702440498e291bc525ce18c833d0ea208d43568097012a19142e9861b12e619ec33b88e68c8b0d84350866f11d619ec2f686928633472c19e875106c21a8412b8097003202540148319070e3f146a98dfb046a37443228d549bf703240148217012a024c7398ec71d963b346ab83111c09354e00c8fc5070e03240148217012a354c6fd8e151c4a385c6b782271e49389604b809310fe21140ae889309ea13cc448849909fa3acc4464e17844608846bc4e15819200a410b80951e063c244b68d691c0b089443f4dfb8d5e006401482571bdb158c0ff4ddf812202546fd81771ca5354e1c383610d42095c04b80910032025401482350692354c6f6864583fe43ac475867b0c89354e12f82591c09191635785d91d710c668e5833d0ea2385c322831910e1225e048809503da225c42281af0146377a438ce791c550c6612b80c9017a0c6485382db071d0c6612b823506920d2c18c887092e717b475e4871812e024c4b984f50cd639e41844319812e006404a802903fe43ac43888eb0632259609a89648c8b095c05e80970032025401480930c8a08d470a8dd11aaa07fc18090eb1f8621c44bf81af1cda38940a78d529c2b095c06480bd01220064014809305b61abc2f785f5113e07fc70a89848c8b032412b80bd012e024404a80931b9e3b3c7608ebf04c23b2c16d8645086e3b42760c3011c553746048809304be09646e84ded9bda09747894e17867a1d441b086a10d5e176473c8ec11c5608d470b88eb1d8b19ec75c4e1784ae032405e80970032025401490eb0bde07fc16d8e169d830cf43a886af0bb238d446d867b1d7938d604b80930a1a13ca715c0951c563b040b981771c693b067158091012a36940b88dde9bd3024404a8de902e63b7a75ec3610d423ae633786929c2f024404a809302ba028c6aa8dd104b2373a70ac0a303da372a1a6d159069925b67858e8306223c0a484ce151b3605cc70b48778d0240023a8d1cb018e02f404b809112121d440ae897712da13e44c089531cf221dc0df812b035e379c6cf8437099e105471f496d9212472c3a8815d12ee23cc04b809309e613d44b684fd0932254c43b8eb38d0204d409584c11fea12ba73cc027003204b273ac49d095d39be29d8235084616fa6aac091012a024c6e58ebf04ba3b023a8c0970032025401480930ea2095c6aa8e6f03fe43ac4cc82351d9939be6aa87510192))) (q (q (ReplayFast.packedGroup 6 0x2f341798cb706aa0d5c117815b090e3e743d8c7e70f6122e665b835f1f4922de5b78cb3109a144c35a86270a2225a44b380d903763f7a459c12b128922b6033821900520362451c8170f9a155244cc69f05ca05747fd48918c26223634486b28dc717a43714045808a020a43fc3b710a314ec2aa484d8d161ada371c3b50aa90efe2ff853f0b710a1e1df83c10065027604e8087115a228c14386e3012202542ec85e3051207ec44c46e381360a1c43f889d0cfe027417280870dc6227435086710a72224444686a789363e8c40386a70f46079c8b28839824e0c2a143c087013a22b445188390196032414388e71166238c2f188b7109a214431448b78a72178c2aa83b911a5213604388ad050e22cc41c87d30f8e1a0c35984fd0b522134261900d11bd22ce4b7808690db3dac6c683f11ee10a1e043896f012e472c04d828710da032401482171d3e021c41c809112c604d46e185a9086e10547504287810e25bc14348639ae23cd41f88f36850f026c043809d115a228c0648029042e472c41c80cb01920a1c3148209012e02542d4840f082a130c45988631d3e3c9c7468f3f0b6a2592431c86310b211dc1dc8f42915f22bc3ea48b3812e0244433895d11663a7a143c2090cfe025c04880950be6175414382890ba614dc15781e70bfa15d43ef88af8e4608a2451c6a11072025c04a88ef1146264c17282090cfe25bc4c38671115e14e42f985d30bfa45244b4849b129922be41c80cb019218a47ff48ad810e20e44b785a690a3214404b8091012a43ac2f988e3050e0a2415781e70c62465c3e787fc90a3025c04a85fd0bfe23ac2f985d28dc725bc44c409d810e25bc47e91cb0136232c4288019005623e41e583b91d3604d447d4087813a021c483809b119622b48e580c9017a00a43718880907f3d8403d46e3856a085c16d841f9d2a3cb41888f50810f026c04e88ad1196472c06480bd012200640148217110222bc103820912021b8c2c888fd03fe07b46b68deb01ba3a1c0498ec3012e3c74480862b107e021c0c88613083e3c82457c8ad012e024400c809500523c9c6fa8f3904ba097c7968f050c8e07fc2b28f3b084310d479a409d813a108404d88ae916704d411848af8d060e34453c52b0d6d1916095916488430274322809b118e024404980a3084225dc0ae8dd28e971a243a5409d8c8a027404d80cb017a22bc45988a7092522ce04d8645013a231c45789811166266c453c59f114e254c463802b003200a44c583cb03fe0ee40f68f1a9167254c04b802b0032025423b88b3133243ac4c583cb07723d9a459c2351e9122be4a98981019602f401580191aae24e2449c0751b0902860f6855c813b027404d80cb017a02440158019116e256c49e80a1078a123c49380a3076611cc70846938bbe39ba1e8c4750c5d08ce31c86b2846308c46e484351b8908c621b843b1d550276341809b0196031c1188515012602744a183d1128102768e5809b04621a4c05080cb018e145424d8893046619cc1b080cb018e145435084ff12521acc2fe809d12ea179c23d91e0813b18ac04e48ab8c761252449c0911c1a02f404a8f4b04ba3d6488086b290f300a410b46938196031c28a8093117622e41e8c15d09fe3b62118c6930d42026c04b8093046213cc27a84fd0cd60f4445d88b310f20d8c3398893109311dc84243d1819602f404b80910056006404a80a1091e0f141e889431246028c2398e011c2208d41da88c287a317b41b086a111ad08ce496867306c21a842f683b3238d08c604d86930d020b9435080910056006404a86ad01420f14424892d1176250c1d980a30ce6126c4bc8dff046a25fa050c0c9018e02f42d181bf05b60e4204ec0cb017a0244043802b00320254014809307c6123c1e2809d126a028c2ce892f03fe22241dc81ed1bdd02761d984731db63aac7a68f791c220644085805d046208cc1e883d3014202748144879819603240158019005222cc462859d0b2e168c45e83cb042e21e446083eb115e0ee410483d51e81212635088ab11660d8c339889310521e8c8b2812b109122ae356809b0d42025c048809506c217b445586670cd6175446b894b014608d46fe48d78ce626343ce48ab8126025c27b84fd0bda0d843508091012a22ac05188d70ce233d44a3823521d6252a46bcd5d035e2162455c5ed013619cc24d88290f46459425681270bda20a43e3880f0e6e025c0498305061619ac0f384f709fa357428d81a9087a0e44157826c8f3b1e748b246938c8a1a8404d8097012623cc4558361239e1a4c46f8d5b11b6234c33988290f46235c6b7916509fa049c27b866b060935be35091cf06c219cc41487a3093635740d484af024e05c48ea4d5da30614726adc8df11ae13fc26880cb018e145445580c9017a006401484c70b42168c43f82db03fe238c47781ed056a3c5a6abc48f078a11cc1d98f668d27026c6ab815d0d2622aa6abc42111b51a4e04880930d25354e2fe86b892f3025c04a90eb0baa25e429b83b91a8b201c4cbc7a3095926163d1880692e717d435748c3929643ac4a348978a7215ca349c0a31ba5191634983610cde1a8432288970cf61a4440b87ed0bb2179c2f085eb130e440c4c248978cde473c438c7ed0ea3205c34b4645812e025487583610cde1a8432291cf11d620443f682350fc2) (ReplayFast.packedGroup 6 0x3da20e8c5f70d5d04360e8810d00d2018c69e8def07a50746086806900c634f40e88e651cce019470f852b1c76054403480631a7a34ec0338e4f07da009400b83c70aca256472341d180d20434733852903a1074e86d849083a337bc086806300d234f40338e4f07da034405f84950c8e12dc72a410d821a37bc1f681d11302074a25bc2251129074e1f683f107e6074c73043d390c201d444a41d3804a005c0e990c91c91074e0338e51044622520e8c3ed021a0fc41f98def00ca074c2948e590d3614ac71f80e5131633ec67e80671ca239640328e2100b2216c41b887507aa12dc25e83d30d22205408781d1053a39720e9c0651cd6388c7318533179a034405f8025002e12441e3859112ed04360318d431bde0fb44a5806300ce34cc0328d2b1a6e034402c852b1a5e062c2948d411a76111c1f780ed0d3604341ea84b7097a074c2ac81d1011e022c69f8d2d0adb13ac46d455980c6019c699829d1a7107460c580bb0dca1c3480e81d083a7018c69b869b19d6019c6998ce90396074c0878d310f9620542b285590d2226220e8c18b04220c3409a833f06f206da087c1d303a21b02086c06319d6019c69980651a5633a402c884112d6380414e83110eea41548238011021a043c1ef85710ada37fa700c0631a7137fe34886c1102937ee3bb90471fb21dd4004813a9be70fb44c04def8a2e21cc28b90409bd71eec3044de98a7617742ab4de78b5e16b42a085669bc7033c05f86430b5e17e416d4ddf8f061c4a6ebc5390aa9373e14e87189b1b3a6c0a88eee93273db44c3c3f11ecd25e601280172191258e4ae896292eb25d475d81771bc925d60bd81711bad259603480651cfe053c71d49598446210a4a5c873099d24ae0688025114123562b78608914317bc2164885853e0a446c6863d1af921ce4ba88a10d3621cc46a83ed019e02fc034806700c6009400b892b1b0e3cdc6ea83c90b3a221416f894a92570fb406780bf00ce018c012801707e60fbc6b88d8507921674442856505be259246ac69b00c60fb406680bf004a005c0e2886112f20fcc1f783c51b0923366ea8d8690e723344a988a110e62152369c6d300f121ce34d80cf017e019c2d1859b10a6210c43982df12be0aec79648cd92a6033445080bf038a1a6c067892b0b46166c16f88d5132621ec4668ee891ab019c03288d51222220c48a813504123a3246ac0cd017e0714033806511aa25640da8135130e3a3246ac06700ca3b8c73e813511a924ae06688a1017e071434d806700ca24ac4678ee31cfa0c44776497b8026001485748a1867a2282050c5eb014124c61688390914324c4450897510c225ec2d1847710e525ee0348025002e21541f983f512f616741e48f6292632284498859b00ce018c6b8894712bd24c6450885512ea019c0318025002e373c6b88d850792251c4984dcf92ea01a40318dce9143254c4504dcf87de361a6e1c0631b0934ee0348d3b07e60fd472f4d3b80d2018c69e83ef1a75355e03280631aad263e11a8e92877b0ef435f48a192ea373c26385a30b36228423b89869143263c450427b85b609ec21e8dc29bab0fcc1fa8f62926324c444288949b9f1a6c03380631b9e35c26e8c5e31ab9373e033869b00ca3a3406680bf00ce05440df8ee29b9b10f46fa4dc98bf21aba4bdc86108f621ca442c5a10b3a221423d88a092a71a1c19c89529263164c2ce893112f611ec4c7c8ed0412263a6ddc393227d35be034806700c635d478382271e5d24c62c985a11261233646682bb11d9359e84382c292f72374104897a930f23744bd82091129257e4218987109523564af88d50412223a6abcd511aae34dc03280631ab705346a44d5780ca35440318d5e9aa335440a881531c39354671b814f1cf933d610886ef027d30660a78ea0979b053c0a88e40933701940318d511ace05346a1499391ba06d4466492b925621540da890a931705440a98e2092b325640da891092eb1a6c4ba4987841221a24c0c0bf01a2123a4bfc26f05ad25d606880cf019a02fc033806500c6131c2d1840f082a3d9c7ba8ea11e7636244a3851512ea08941118f571e3e0b6c13d827d1c161abc270843b1ee525e6034806500c63a746c381511de125de434885507aa216a4bac843111e04d443d49659ada08846be496380ce018c6b88f2d044e3c124aec22504463c42498c8cf041224c24adc5f903f62644181495380ce01941758330929701a40318d87044a3d52455c0d1017e22aa4a3c06700ca0caa4a2c6d70eee0fcc1ec800700f125060c6914492730a44419492f8d7a0832496d0050701249e12a890785e60d5a480c1a3028923f60e582b9853e0832021c043057123ee02490e491f33f4c1f248f388d20f92477c5490bad239e2c391b091c7035406281c491bf0aa40ee82731fda17bc16d48db873610aa46bc68b0d69234e14a80e10ee9232e2698162918f0644085813e918b01740cc86e4918713ac7d64319852e084215ec05307950ae60788080856701842b7808f0b6a073c1598833041a1fd438d82b90ec61812159c2b3047a1cbc81987630dbe0af430242b3856a0acc18c860491831e3c34b48bd88ca171c1d4842c916f19e433a88b7194a22ee28686b69173203c3f385b8916f19e432886750cf619dc45b8c1919662dbc33786b70d6a13f42fe861b1172)) (q (ReplayFast.packedGroup 6 0x258e2b2894b83ae07fa2a6c54d006524e61cc90e091bb15fc47948d58b9610b2455c1dd1fd9228e07c9112912b025c0328329064e078433683a900652216123828490db198433381e110830a9410c483d8bd2155241cc6770a72228c34842b98ade0ae202cd12b00b120de24e84ac8e331a6c2d74559a30614821d6c5291ef9074e27581688277062c075903481c341cc39691b280b3038409380591aae018c0e983ed00ca04ec6a483f31302306209dc0e100b2053c09d806301c2049c02c8d5703a60fb46e183ef1302362209dc0e11072005c1f680252191016603183ad07da01646c481d307de15646c2405980c601941d68d491a5a04ec37886f31fb21eec38c8d5f106e062c02c85170a5235046c5405980c601946a4818b03a6019c6b883ed01a202fc0348059092a22ac442864710da35f422a80eb01751c660e9806300ce35c41f680d1017e01a42998495115618ac442886d08aa235209dc3ed01a202fc1388063075a074c07080651a9204241f68d5f031604ec25d894b00c601941d68d4903a6216c25d85291b15162e32186ae875b0eb40398842875b074c1f983ed00d2019c1d6858b13263cec84489791e3d162e07083ad03a60fc41f680d1019e02fc033858b1e6a42248278f1b1ea641fc323827d0e23256424a458b81c200e41d6807707da009400b858b2192258a2c5c0d1017e43fa1d6cd2d07590f4e0cc84bb02750eb636886eb03a60fcc1f880e100ca3d9c74d8109075a14cc1e98eef0976202a1d6c1d307e2019c79a83f31ece1b643a186d10ede40ac1f680d1019e02fc034806300461254455862b0c8e21b47a984550ade0a5411282c30e22181412b91a71e8d074e895897701c201940348e9d029e04241f681d313023db407483ad0a563dbc0cc844900ca01a474e80671e6e01641958f5f053a0c4441e9030875b44ac03483ed03a6019474e89811eda019c79b8473075a0c4419588dc875b01a47af42b3856e0d941c242718a66123a0e9c97701c201a413882b31dd6074c1d64571817e005c053450b8d5e190c16d43ad80d2379406e80651cfe04240338ee5024e259401c80cf019a02fc010897502ce0d0477a8197053a0c4489987190de2088c3af8ee106e20de416b825704de3b9c03380691dca073c14b80dd01120fb402c8025002e41cc39486d5002a422477083ad21923bda159c0e100d201941388e7f0212019c772812712ee259482786d10dd644cc77a4271856625dc070815301ca033405f806900ce0194010801702f605c42b88f451d5a384c76e818b014e059c12b83410a16412c1388f231e9e42240e58297213d142e03280691d5a019c7a28f5d0a16089438c8f768ae303844bb83f502f601a41f681d30ab2383a285c06905220a747ad42b387da034405f848f019a008403480e103a625d40b484f907da1abc294884083a702fc884410d811a073c35f40e181c237cc2c58d2d00d2018c0868d871b0a0fbc6c4410da17e03862c58d2d021a01a403185711a7e350c0708d8f1ac634f42998d97066610f469240e19a760fb4032806301c2352c6b081990a661abc1598d9281c303842998d3b07da074a070c3ef08a634ec28b80cf00c6016444a89391aca066425d86af066634a46a78d810a1603826a7c6431f650386044829101c21b9a6a1cd3f0b1634b403480631b0e36146af83ef0a6636226a0c06300d2361c0328d490976114c28541d389fa074c29a4d3f821a13f40d48d2d0b1634ec35783ed108134ee01080170a5e04b444a493980ca018c6a583ef1a9d22560318d3b1a81210635688950a691c9e8c4862e8ae3162c69683ed00d2019c0318d751ae60fbc2b88d768b1701a403388410b1612dc727458b8b161c9c49c89598a5e1aba49cc0d10e4e02fc1f6848e8e4f162c69f83f5108201a47b68e6506023c8c111872690c30c44400472780ca01a4756884302a23bf4357853119f9162e69f83f510820fb4034872710c2162c0e5889512b1218603488951cc91c9e69f83f51a5a0fb406880bf00d221844c9458b9a7e0fd4420810d09fa0fb4068806900ca009434d8de3112a3ab47ae8d7b0332039c11287271a8620ec2d78569127217c4227842d0b1535ee35684fd0a6a133a4c0c53313011c9e06780cd017e01a400b80230c8217bc2fb863912561c9a6a1c0d1019e033405f8069004a005c01185a50be217e4248842d0c521c9e12780a71ef63dfc7a787271c2534fe4208d2d07da34fa393c5b50e4d34fe03490d31ec534e640e869690830fb486983f307e234b41f680d1017e01a403289931d36210424781510a663bba420c3f307e234b408683ed01a202fc034806700ca264c74d8f35092221043238f529a5f08d47c547bd8d961a5a285c7bd0a1534b61f6855899fb033405f81be9083114c02c819909762104073822505221f2481a86d1000601da67dc2970e2133a6111911a979b033c05f82de85671a6c2238063179a35ec14b8ce919f616bc31c892b0c8636546c882b31afd33ee06880bf00c6009400b85f9014e10b46918ceb886e36425e6c0cf00462f341278ce98bde17c42d74bcd8bf217dc2d7498b9b3210ec694497780c601a48958d8692b30c04791489581a202fc430c6410921043625b810c8ae314bc0e9c0d1017e074a2acc025002e0f1225bc021002e04b21e9cf670a52) (ReplayFast.packedGroup 6 0xa8c12851eb81ae47aa8f6c2a3049947ae06282d6a3d30bb418251e7994e108c65c51e5873600ca2a2c4310a8a0e6c2b34e9f803a00c474f51e1952e0824643476186e6181c3b18760a3b70b44145519f8b6a08f27a6c3a708553bae1b28f4c9adb3c947758c8285eb1a3417a866c8b771f842dd495da33e35b44ae8f0486630cc48eac11f0cd918462ea8611049946ae17782f100650bd617a91d49c9f19bc727519fa356467a8eac2f70065473e22e848ea3970ab410c51c78ca212b28dfc1b508e614828d7c30b06120bac19f51ab844e08846b851a786d60d7c3c7519f9e5a25746be519589362f1208bc117023219b28c9c69b1ecd460e0e78deea2f311d42f28d06a2db179475c515d854e0b7a8acc4a70859454e24e8f98a28b2d144fa8135182d44fe1cc83e6a27314ec2dc512b89362a8a88dc33f0605442624e849b182115ce2ff85729f333e64408506fa0de09b2883c33d0719440e80f9196a1ff1a6c74d46198c321ad257fc49d15fd1bb634086ec9e4b12742518c7a8f631ec4243454d8d3a3c922a5c54b0a99439601881fe9a7334e42ab4f7189fa3dc276cc5dd23291f2e76c87caa1b717ac2ee8b28a1af1eac7ad4d398fa234e2864c6911dba205a070c28f01c141a6077862d052a405271cc7cd0e9a38e483484aea12b42543e550bf8f9a1fec7e28630a13f38148118514a1131f3c8cb47818f021f4a3fcc7f920f541a609390688ab311dc2ac5085857618c258dcb1b0bb617842ee8b1ca0ff049c8b2507b8a7616ea83cc69d03b62142837c7390fa9413e29f867f0bfe41061048574a0473ffc2358e04a043118c28a50098f6216e2800cfff055645ba7fec53916413ace2ef8eb296bb2d74507813518e53c6e25184ff1e3641d27fdc3a507d539963388e649ff30ee441b8ff59c8e15727f8c3b91df93fb633788709fbf0ac47c24fdb8bfa13f475e4fd38cf22db27e2c5fd1ffd3b3e1b281b51d9e1aaa7cfc2b50c613e7619c90029f331eac26c48038f8e200a7bfc4fd0b723df62fe8ebc9ef70ecc7664f79856e18c27bbc46308593dd61d98fe89ee317f43594f6f9ff2121a394c1cd002a1ca48394f2b83ae3caa7b0c4fd0d653d7627e88909eb7127426c4e1f8846387a7acc01d00620f122a0c54122f13d4634f869d18fd3d3e15a82648f7b1ef42584f4d85620dfa7a5c05910a93d26217846308ca3af27a3c53f0bfe16ea7a2c093012a0d627a1c4ff19753d0606b80c505b539ae73586b69e5f1a7c34e8b729e570a8c1274f2986aa35fc3364f2590221eac2434f23873610b2593c5df164d3c8623b847318b53c7678e85e10bb62caa76fc69f1dbd3c7e3f6876707093c7667385e716512c9e2f285ed164d3c6e3d78cdd8f523fba58dccdd0bce178c58d4cdd99ba17ac5934f178946135a789cf3b044a3622787cc851606350c54b4aff89462bfa785c5f722d93c262fe82af0c913c1e179835c9e0717747cc88509dfb265c4284ef7876e21fc4cbc9970fa53bd624e8eeb8936329a773c3b91c3d39b6736842e9dcb17a41dc8ecc9dc31f3c3b44edf893a3b3276ec3b912f93b6e6d784bb1b693b6624d86c09cdf39bc3e94ed38fae2052768c5390cee3e6a767c76d20e13b3633991c69d8f056c0bf4ec38f4a1bdc0ac4ec18f4a1bdc0aa4ebf835a41c275ec6830d6522e62fe88b89d77165c2d18c629cdb035c0628e6c84d7028c1354eb38bd217b458d4e6d85ae39b274fc5670b3e0f1273fc1b3073d39e615782849ce708841bf4e6f8f4612ca736c45908ca1922735c66506ad35966b286b69ccf127424d8c9e9ccb1a7429d85dd1cc7076c2ab4e618d3a14ec2ee88b88d0b1a142c74497892e147249bc059126d242e02c890a9cbf1d541a84e5d8546095272ac7e71ca1394e83c86909ca317748a947f98fc21fe2727c69d0a7e19dc6ff4e498d1215042c74e478f461f4a71ac465055638d271fc6890b1d38de0ae91509c6b095401884329c5b19dc8ae83be9c570cbc0d1811b02d11e463c881849c5314e42f191d89c4b040c16f4e219f9619b270fc49d22a23ff4256469582561a522b9c3d50ae538763f987e50b7d385e1db8fe88f1f1e3c7c842e180ba0b8270ac5db19c1384602c891e91ff19c447f4e0f8cf2455a706c1dd05520952702c6830d6d38060d98c3691ff1a742ee853b11fd37ce67385e319bd37be0c9902091ab119446a494581d22512469c08911a51d4e1b087529bcb017c8d54de383323f6a1bbc29906ed1b1607486c49b870d8c80448858be62212086c05f0219232e0ca88ca90ff177443f4d998206467a6cbc49b1d6508ee14c823a905f03b4417482d81d620b2415c44d1055209614d8824904701844114d3f83be34fa4b2c05512c936560d281d29b230a9c83d4d8f833e05126c5c5dd2325240608d8900877f176c1df486b8be221aa436c57b10d936060d291389aff17247f84d7b85523e7a6bbc56f125d35d623390de9ae711dc28d4d658cca0d526b1c2af071d1b2e3658f949ac3075410b4d4f85e60cb26a1c1ed0bd645a26a0c2a5043934fe18f821a9a7b075410d4d3b8bc61552696d02300f134a617683569a4b03dc055473d84b21cf260cc4650556172c314492f92f624ba18cc1cf06312e5e1b18b96932717942ef85e919b926061dc8c9492f3105c021497783960a74105496584de)))) (q (q (q (ReplayFast.packedGroup 6 0x408e19e9022a3eb06840ce8e6aa047408c70291f51ffd3ca61a98d811e5147d68fa838c9cf30d7c1b58f8b06fe08bc73c4fa986d61a841af8fa88f7b0ee43de525987722142928c59b098d35460f68de8945f0e9c273843294030d846a845bda4a2289c50683b90b7a1d2c24683c3145a280423a9193099d16f62de859b145d16f69288a27141a0ee492c8a190cf225f42de525b8bfa235a92cd2510bd2289a92bc61b11ad49561778302a4a7179431bc4750c6d49463448593145e164451685950d2e20743648a010bca11d48b3862ea3e711ac8f9524f834a0d5a7e9c2091fa5353602d805d00c23532926c05b01ce0a3c05d5247a45a089c843509589f205a27fbc49d0a760ee441e842321293ade7f4849b1fed18362a4860c9ba7491c75b8dd2a49718f460c5249822a0464278524782f6374a6bbc4551aed49160c680ed0dcd490e314846b0d6d49061558254a47f19fc1048efa9c77116c1f446cf9f160dac3674e318ce61fb26f0cdaf1c7605cc7184dd39bc205c46e94eb782ee3ada43cc87901b148b601d922ca47b00ec03c523b8e1a1d020f0c21d04320c8c0f0523983ca09322b6c4630ad948de2688508a46b118c46d523383ba48c62c08218a10f421c16050278526409a917c57b0cd91c662b2871891bf237c357522d844e01da49cc10309210fee1fd8938a45700dc03c5229818203542484f2388b23c8a911c01b2445489e172834ea44b069c0a44e138896115470947259b4e36843928da4a44700bc1e35221829a36a280bc08d051e096480b4f5f9e6e0c447af512181fa448290fc1dd0552085a90ec0f90389486e23083a107d542d685a82eb066e01441825219801a004c4195217881e40ba90ac39b1eed484e22b844b0a3541ee2f8907aa423115c305520f80ba017c18d520d89f21434278520b855a0872904c2af0c6d359e0738d6700f5481e09584b2a387178c33891c30c9e19347314ec39d8612ca902c4630855480e100832ca4030cdc80151ff866e445a76fc53b0fa21f9c76f855690e319bc1b38870a3fb01548f247558eaa13626aeceab1ab947be2f48cdea133016c84c51df83c2086a7fdc587214534fe69f83eb1ff600c4191821aa39b025415480d8a38311341ca83d8a283046c6ca50b3833242ca89ec529239d44e607b84590152007c215507b8a861742740c60f0ba139063a6877c9c47039c03d499b80ca266c7408e4102a2388a740c14f02a63a02830d01d0421240e350869d1205415e0ae9074a063034406785f30bee18a27f3c0d1019e17043144fd385ca0c5a7c1c06900ce3d2679b84bb1e793c0617186c09dff47343484efb85ca0dac18b4ef98bba1f343f191691dbf37ec0f3822f050935be15781e7044235ba755c4fd1c0924ce2f989329c7b16348e5437783260dda306c5ef0c1938d62ee91389bf7177483d4dd18b9638d2428c5dd10a136662018d9883d7023c0f544d58d3e135241ac2a110690be617c8354971319c46e84b7380ba40c25b6c18d2281251602e8dfa91d70fd401e807890731c5c36b8077000a0832405c151128a0fcc7ec880b0022000c89e43438ce24702167c2cf059203620c2cb61139e06145c88839068615ac5b98fd30d291dfe36584ae8ad713e48f74185830a2d1441c9106830b0d0c2618b5516c22db424d90610efa273c41c81850a6a144c0a4856b06ca1abc56b81d10bf22e3c1e1847507663aac77d815107f115ae5b083431072061429a850d16e6130c5aa83b30d5e176476f418596da2d8424d84c316aa0d0c4e7883909f2148c82b8b731e921e9409581ad06ce0ecc383817f030a15ac2698e3d1df21c9e0298fe7025915ae78084371dfd12060d68702868711bc5b68343090a2d542b5861317122d841d98f750f421dfc7c1434386862e3c2f2846f0bfa23ac2618b9109022e24393900a89031a24313848091d717f45c785e516da11bc5aa8b611eea477c3d0448191d623a42408f2f8a261ada2b5c5290d710d0e1a184bf8a523af21a1c6b508de2e3c5c885e516da19e4348881d0d9218bc40a87a7102e1eb433786650d122e2435c84fd0a1a2dcc79784a3097e13643f6856b02b61b041ab8343167547ee15d8fa8a3f3014c1e251f785e20c12830c74d20ad20e641c88a69d8f040483048399d8e2d14298868917121a0c5c88839171e074456b81a9201620843b6907114c120e63418b911d8e2d143448b890cea14c40d4869110421db41598ad70d5e17642fc8b8310720ee45b04ec796da1a0c5c88689171219942988ec709fa14345b98f2f094619bc80586af102e17643d687ed09b20d8c0ad835716753b1e5b686831722273c0dc81bb0d122e2433a86650cc614c40d488eb11d21ae421f900b102e1abc2ec91f7183213bc7978eb91d8e0da459d8ad71cd609dc0b48115061147de3418b910cde19942ec835516761a841b187ec887f185c21f478b8f164592763c36316c204ac381916516e61e9427c84f10e0e3b1a381c49d025612bc3818dc2a3eb0e2c8f9c2a7234947c60dd838ea3df143429a4f1583661472786c5df0bca339a74fc28b05120b2412a4d5f8092020a092c6630cca04926adcf330446360a2a3c5471d3d0b2e144828b059609526a8c23504c934de6a88d5f1ab634da306c60d0ba137c66f88f1504ba3c3274fc5f51d3d479604b91e484a3) (ReplayFast.packedGroup 6 0x1054861528d861a34fe069928d042d0f1668d80e51b56061c069805b1a7e0c346b08217243e08746d0801d006236942b485870b0236bc6db8455255e36ec36a8dad247a0fb41e24d3f9a3603946d580d525c236841138da71b5243cc6db92e51b5e161c69f50f381aa0304069863d0b02440431491bd21e54b960c382a108aa4b9425d8db5034a36748be808b16e54b964a282e1011a4b8e0068da507be15a48de52e19a3603946d580d303aa358447391b11b5e1a342c08db7054211540858d9d034a1aea96fd22d1b414b7690f808d1b491b8613782da8217042c045818701a61b8296dc30d042d4b662739187145d4b5e7e18d1aa5ab11a41f552d385260a846d38db70206117c85252cd88c636d217cc86d088e0a9407483f305f24b4c01d92cc85f3018436886d50ee20f6c2b491bd043208746d2802d03be0ca43368dab255e061c0cd81931b6a367427482f902dd4b4e1f980e9088e01848c289011b3a022c96785690b020f6c6db90471b560a840c98774a5a3085c0168146a59f0a948dc821d254e3682966cda11b520c8480751b3803a086286cc00902710d362b4834d1b660aa46d282a51b4e0ab46db805d051a035c06191b3255e1eec82386090c56161c6d790d907b90d361548da5011a0a946d382ad1b6e017414680ef089618b41a652cb8692058a964c19700ba0c4467a877520aa1c54007821099eb00240058cf4918f084437788c694930a0c12c822714914b1e1be86e50ebe0c34190894121a2366c1a08d9d02a22dcc0838166a3ab04748ea52c1820636cc96280db01f6346c07f8d9f2582368c06192c91b5e4b1c10c52c981fe367c07d8d1b02a2062c02d81031b66036c1f9923d0daa4abc6d552c7806203141f552c5888a111c961cdb1243636ba960c1510316088c6e78daaa57f054494752bd89764a3a7d8c4491f614aee2018db2a57316c412a44198032025c05e8db10102106494a8db2a56f018c07d80d8a56b0fcc2948db2a5670d040b352b1831a0a4c3e452af811a0a643ba50ab85220a5c6d390ab1b494ab618e8447088a112c6d78db11b6e4aae2bf921aa553100c87052a784464a966d483211b4545ee1ce917a8067019c91680771b4200d40ea803d00660e746d652a3832e4a866d4929f8642366a94ec11b02894a6e08d907ca52b23ec8c75233851a0a3c14882951b4a368c9198db6a4ff0fbc6d6804907da020a8e0c0c508ca36c47da918e9ad31fbc0308da701de089c01d807b0da240ac8e08da30522072c41f820b1b6e0c3423584651b6a36c48d68199032a35a46cd51c18fde369c0778227007601ec36d87990db21d0c368877108864a542b492991b6e11ac2328db51b62023c8e084bb1b3624046ce8dab032649fa94ccda7044e03bc14a862d237a0b0c94bc2591b494a5622180ef213636c42328db70c5a096e12d847ea52703e418e8d1b0fde089c01d9184a523077c0ee8354a51f052c6cd528d83aa077c184528b9f6636a2944c3871b514a1e1c98daca30b03a403d47ef87e60fbc68d8fc11b59139615584650b963064216842f006213940e8824e8edf46346d181d501de1dbc3c987ef208e1eec22a806107e611fc12d8569237a36948d98dab032e366c10d8441864236a212dc3f308aa1fdc84d83dd04b636c428184411b691cbe2da91750e5e1d8c8c0423d853608f48c2860485af0a8c16b866b04de0c22942c18d1b55478e11082251b42346c8c6903d1b65463641f9025a0b2346a41fc0ef053e08943f0c3f31aed1e3630285b108591e260cd81931b6a13ac6ce45bf8002002c41f4441888e16fc3f7904707b60e4c2208dac8b7f0a5431684470c11110691a84eb072f36740c98daa84b7003414a862d01de111c03086e70ec6096c30342c5a37a369212dc39507260e5c009800d01de111c0308cef19e2177c22087890f1a1f8440785bf04b60b141af80e09c27061c0a44d69a0d6367203fd18d07da44d46d68409083236bc709856f0726409489a8dad01f6023414f805f0ade209422a8393061a01fc6cf8dab010a0fb420c83db1ad236ca2bec57d23c5379e2ca85f91bcd374e1ff88dc97ab1a745ea4dc18606400c6dec051025910966e9842484bf36f412f82591b8136f66de825d1d092f5634f86a117a94a0e6c68d849cd34a04734843b1b654a0621e84351b6149fe1499098a4fb11a471e858d00620faa4c0c98119b538ce0468e32a23b144488e527b88ae1f2293cc055079549de1868824a4eb46f48dc8288a3030a6c8c05273a06a2514938c01107b1463607d8084a013138491a454d8bbe1532717c35f05ca0dac717452188ee1482758c49d025612ba730c4230bbe402426b4e3385322dca477c6711cc11cc604b809511dd16ee50082350b761cc2713c5e7231937868298f8a9bb73bb40a88e9883e307c47134d6b9bb63ac40bb8e329a430d8c35081b31e3d347e7a2809c92eb25d46f04d1d9a3e35ac68e82591a4135ae12e825f1ad535e682383da9ad31dec9224d1f9a3e35a41308d78a4df1a742ef87ec9cfb1a6c73e526d812a025c8754885848e2214935c28901ea02a2934c69d0bb63ae2933cfd523d201441254575840215d2932c4eb1f8d1f7e36687dea4c716f4514501fa03e1552930c6d100ed476629c91d8a4bf03a4475525d8bba41e2125c247049607fa820c67f2081)) (q (ReplayFast.packedGroup 6 0xc62039c83500e6042c6d983271b5e03541fa907680e7042c6d983c5064e36bc0398da3030e112c22484451b6e36d46d881a7034a06841d08d9b1b5636746cf8311080e346c0a890431fb21b5c6e988eb1b59101e0858db3030e11146d883271b5e101c7e84187906a3f0c6cf810b1b660f140398da3030e022c00080091b3a068c6cd8dab02a234b4899418782160c9c6d780731b4603548228db70afe428c6d68187052e0a446d28da7249639a20c3c3271b5e41146db857f021636cc1e2871900e6368c0c386dd044a369c6d4863d080a40ba822c10b1b660f141938daf00e6368c02f818701aa411414f87750daa23ac83bd0df1b593f0e0858db3078a1c640398da3030e228c0cf819d1a36366c6ce917d1b56022c14e83110dba2dcc1128da9208a369c6c88db6878b03a407683c48e3315a41938daf021636cc06a871907ca40e41cc8839a31e36c238cc3270e2310146d74327821636cc0398da300be061c22387111b36068c0d3819f1b5636746da8d9f053a022c07687750176411c3ae83271a360fcc7d8862b0e3220e46db92870ad2103c6d6803d1cd2426460c820925cd3e062078dac9073042c6d983271a360fcc0398da300be1c446cd819f1b3e03b422381a31b3a022c0c38dab053a1dd436a9047208a15bc03c800707b51c660398da30e22366c6d5829d030e068c6ce808b021636cc0cf8d9f01da069c6da805f064e346c1f98fb10c56111c3ba9047107224bc1ed8223072636846d487191b5920e60858db30e22366c0cf8d9f01da068c6ce808b030e01cc6d1805f1b560a740d38db5064e346c1f98fb10c5615a470285ac8e23042c6d9844700e6368c0c387111b3e03b441c84bb1b6a06946d58d9d22fa0a74188808b16e6054441a4839821636cc3888d9f088e03b44058835864e346a388c10b1b66111c0398da3114606740d08d1b1b3a36d46d580e90976209a09ec453027a36ba085c10b2242346a085c10b1b5504f622b844f1b6e3e046d8410b80e6368c0c380d50182034c14e810b1b36068c0d3819f1b3a36d46cf808b01ca04f43888da70c8e20d47e18709036e145c41c4fc380e6368c02f8187235a1f246d8845708a636dc6d784031f030e8446e483586f24232388c13d0216366c0cf8d9f01ca068c6ce808b034e36d40398da3030e0354060822506fa1c440db8517106a20e620a8494906b01cc6d1829d00be061c315863b105a36dc93d873a8e2304f40858d9b033e367c07281a31b3a022c0d38db500e6368c14e805f030e1c2438687c91072114c2b488351b5d04f68228db70c761054914410b81aa0304085904502a236dc20a90c51b3d042e0398da306220a740c380d50182034c7e19077021604f46ce8d9f034a03944308db519d2369c25d8da11f02191c6d7827d08021c427e1c0731b460c4414e818701a61bc43af901d1f8608946d3908d205b0de41ba4fc380e6368c188818701a6373c4bb901901ce36846d28da71c7b09bc7c046cf86be1b3a69fc1e504a920d62278db1080240e239ec0eb01ce0f166cf88a31a350506073922c8217067c0ce8d9b205a3672039c073088234fa039c32700e636dc6cd8d1b208a05040854073a5a2030400e8fc300e605046cd407383aa07746d281df00e6367c0ce8d9d06ba36ac1a490f31b4a36846d3828304b2291a085cd9f1b5606846da819d1b3a034c1e28219042e4b442b4830d1b6e40b422b82a10de2042c3af87bb01ce20d21e2cd9f1b5606746ce807303be07746d2835d069226720a0cd1b00e603940a881411b6e4b440ea81dd1b42369401d80770db21d0c39e8daa8283346c0a892ef028200ec9708da082830544039928d01ca061c0a08077001246ea0a0d04500b601cc0c380e525e2404a039c0c101a638f403983c50282085a1e2c3c5254138f61e28d9b0182034c71e8d1b1f86007422082169c7b0f146cd80d3208a36dc6d492eb064235821e2c0d3078a0c341938d1b00e641140a880751b6e367c975819d034207548d8917d1b6a38f42b48daf216612ec22986f30ef60f721e2c0c101a6085c00e81d5078a3f0c68d904525d636da1e2c0d3042e00740608fc300e50c9e0609112828300747e14073830e034c68d8073236246f410e8da125d636941868227254e36dc046829b1b4e366c97a908d078a36cc6cf92c501d206748be8b7280e7346c02d81870182034c2b485810b0e16146db8daf08aa01cc6cd81a3033e36ac6ce8d9f0542022c0728dbb0dbe1b946d690330f7618243158141042e487c0e48da50476095c15a82db1b4d050606680c7042a4a9c193814122f63682039c5811b6e161c6d784551a3643e40398db503424bca87ccd1b0182034c10b921f03aa36841138da721f24bd668d8da9044e369c1c392f3878a367a039cdaf097636dc2b48187061a04f4379877b25d20f7c039800d00222dcc978c2a11b554b4606992308e7b1cf496852eb9b42089c968d0f31b4d411682292eb1b3d411606981511b3636a48228da306424b42822c0d525de05446cd8da90d364bc46d780e5030e016c6d582a1034636740458775208e411426583ed250f103c94383daa5e3101426550458ad215bc8228daea5d7067c9758d9aa5df115422584511b5e36cc6d892ed88023f4241ac8351b4d4bae0a88d9f0342354a974c4bb07b94b9e1bb8da4a5cb) (ReplayFast.packedGroup 6 0xc3e0d8811f023a15f42c486fd0362092c08d8d9d032611046d1811f023a041c017802d0d7623cc1878db10f0a46cc7e78da509a24b2a187c02f036223cc125811b1b3a022c89981930882368c02f811d023e1aec372872d0b121d7437e8107005a33bc2e491b31b4a1ac40e7834906ee08ec3368def02c60da4189830f0a6e178426a45c980be16c4358866d0b921d02479c1b10496046c6ce808b2266064c2208da300be00bc08e811f0d761b9c3c385890dfa041c0168db511e636c426988cb069236948d985b1084e0e5438b48f39b3a10b43c2c05f0b62172c3a0d1831b491aee35d8db508a61c5e96a8dae8d774b546d786bb089a36c235dc8f30c1e3dda2c4c1b10496046c6ce81930882368c02f808b023e047489980bb0d76111c2228daf1b62162490d46bb805e047408f81b1023636740c9808b226611046d1805f049602ec013802100e6110c06c87851b6a1d0438b802d1b660c740a180fd1b3e369c68d837d044a0b1c31586bb1b5e11346d888f30ad233ec6d285cb236523ce31485c78b8e1fc6358866c8f0b11242298daf0d77162495d88f284970084013807301b60f1406c845f1b6506c608d8d9d032611046d1811d22660084013802d00e636dc12580db078a03646d9845b08ba11646d78db51b6215bc26981b10fe21e14908882b064b16c48d98da483630f146d9845d1b6a11646d884d301661ee4284851703623f746cf424b9b6e1aec08d8d9d011644cc0c984411b46017c39586e50f764074017824b1b6a0c942b790d91b5d0c962208da3023a046c899802d00e648442d891b31b4a443c18c424b8e5600bc8778daf1b5248942208da30ade017c08d8d9d011644cc0c986e5203a047c08e801b005a0c341928319042220c43368da50396478c4938da11b4e150c125919c8e57115422892c28d771a246db811b1b3a064c2208da300be022c08f811d2266041c017802d0cda15248d98da5039e0d24395823f0b6a36c47f080bb0dfa058c2688fcf0d753f86017844308591cae0459133020e1cac81986fd0dbe058c22a845109a236bc7f08db0a3670d5c12a4441888246ca922c42706824ae2918c02d043146ce0168216a26744cc9788db6a33f0fcc93f8d1aa26743e4146802d246143e66d1829d853a36aa855c29f1b6e01cc22f90aaa1e700c486cc40507cd43160c78fb0918f0a7c25d856f118d41de225845508a236cc6d78db1012e204a834c2a701b211ac42650459b3e062c18680db017a369c156807300d605440828dab25a60df41ba875b0b021b548d892de8b1b041c0b3917c858b368c2c091bc8023065c02e83c502a2163481e86d10daa1dc43758139001200448178db724fa36bc22387f7255e15a4162503d878a23ac6d6839d00f20fb41f98daf0b0e0f9a2c6c19700ba0f140008007000600ec09c8da10de640dc8dc877b0ad21fdc6d7858d1b6e40be22582a10ee9405602f8da5011a1b443e48fc39b5638f60cb8d9b0326367408d8e2380e605126bcc4550ade0f6a44ac2a31c7904361128e2280af36b46d78393088e018404b83ed078a01cc231810d1b6e3f0c6cf805700c603ec85290a91b4636946d5856f031a35e49574057812e118c0868db71f86367c6d78dad07da01cc68d82f90ad215bc6d191b9054a42944368da100ae46f46a082191b4a00b401892c125b222546cd42f98726111c03083c51b760f6c0a8877b1b360be44808da31b3a0a7c6d5808b24893f0e03980ff0a564a240e2410d9b5e36b41f682a70c7a04346c8d28b1b3d043631e807308c60a9c95b8d1b088e0f1408685691b7605446cd806520fa489400d802f023e15dc17a410d807a0e4c2238061078a30646d28dab011a063414c90990eea1b7c36a88eb02a2366c967907d1b46041c0864187878a017c4518d9f0ad2106c34d88fb0b5a36b4315818707de36d44438fb09a5b088481e8da0928b2514517c19b1b5525161f983c508aa018414d808d01761f243738fd90da21dec4a28a2f0ade368c8dc8d411b420c3401d807b259e366c25d9271216528be046829b08aa251403083c50dca4074373877b07e601cc36192e91b364b3c6d192770291251603083c50dca4074373877b07e601cc2b487f725d2004c6cd8149061a08449524719854a0b6c223846303ca36c484d87790f761c646d2829b106b16d4305471988c636c484d877b0db60fcc1e2826f243e368401d807b1b564a9c1508d9b032e1b1231ccda50392106614d919e83cb15a40f28da3054a350416f82db24ea17e42d3833b1b5107960f28d1b0ad2111c1e2806100e615bc6db846b054e18a42d88dab080e42a406c8da50126073c6f78d9c880f0a740328d9b032e0c446d48d91179a367c1bc815106ea1d6c3ae903721b202ea0f2c07308324a546d88463214a4adc6d182a703c9061e94a8db108c6025c03981871b4e03ec852863d1b4607962b78db6830f15a40c390591b4208846d180850106030c8d941879146367c942818724660abc31585691146367c94a8db1088e0f14030806303ce1c642038da503ca36dc2b791bd1b45079606184630c72172c51786b103ca0a2c127471988c6025c22383c500c201cc06c87191b4615bc6db82ab1b5636941be90168e3301cc8e682ad1b4a36dc046825920d1101e046825920290c9e4a283d8830f41646d0410ba03a))) (q (q (ReplayFast.packedGroup 6 0x58c0f0873d1b4e0a9403f8569043107866d581e107c236bc083805f1b36058c85986f30ef640dc0928da3033212ec02b8d9d02420174899802d20aa4abc0068da507be0aa42b4821f0d160cba0f0c3e11b5e041c02f8d9b02c642cc379877b206e04946d181990976017489981e120aa4abc97141e180ae3674091873d1b4e0a940f0856900fd058e0928da3047e369c39e830d00be366c0cc83e11b5e12ec016821b069a085a092c05f1b36134c0b18da707c236bc0928db70ade092c02f8d9b033212ec899810700fe33d482a424b87c236bc02f8d9b020e0a8c6d28dab06220d74859412582c6369c02f8d9b03320f846d784bb2266041c153824b024a0c3e02b8d9d005e00b4046808f1b4a0c3c6d841638036058c1d6cfe31a350dc62b791e300e1058e39e805f1b3606641f08daf0976015c6ce9133005e00b411280710ade36dc0b1808d011e36946d882ab061f11942e5825502ca10ca0b1c05f1b3644cc0cc83e11b5e12ec083812589a64152038d14f24320f7a02bc071024a36dc02b8da300be366c0c8808b07c236bc89981070042009c03982a70496058c06c92b701fe040c68d8d9f1b66054422384d316e5058e0928db700be366c0c8808b07c236bc02e913308861194235845f0dce36c46da8db30ef60e5425d919f07b101c602f8d9b00ae368c2698da71b5601c439e81251b6e015c6d1805f1b36064404583e11b5e0174899802d00e6058c36f86e5104e182c1b886f90f061d7c25d8da5068236d418782550b62172c6d88395084e134428a852b06ea0df46cf416387c236bc02f8d9b0042009c0398443088e03646d980fd063a346c4308d9e80e31cf40928db700ae368c02f8d9b03220f846d79133020e00bc06b82ab1b563694188834900e2182c0b1844d09a236c43118432824b015c6d1805f1b3604946d3873d09a904962c480d707c236bc02b8da300be366c0c8810700e60a8c6d28dab039e0d2418888c7104a04946da8713078a1be46d983ad02c516261f08daf00ae368c2b7805f1b361624269807e8b13017c6cd80571b4613562698124864b426c6d8412587c236bc22a805f1b360644899808b00ba1b9c3bd86e5203a015c6d1856f020e2dcc418821123c6004c0e58da707b636841f680751f6e346a03fc3e11b5e017c6cd81070042009c03980db078a03646d9845d08b236d46f18db080af00b402b807f0e7a21046d3407f80ae0494016832505520a946d28dab1b4e01fc305432580ae48c2092c3e11b5e017c6cd8021004e00b4039844308aa114c2238db71b6a36cc1568ec70286087c06c80fd208a346a02bc05f02b604940168057078a1cf46d98da720ce0a94890908d05ee0cbc68d838701ca367a02bc5691b5615ec2c084d507c236bc6db845500be056c0928d9b0322022c02e9133020e0084013802d00e61b9437390550ebe1dec25d8db50b120c946d3814320ce44546d982f7065e346c34d909b099636c42078056864b017c6cd85691b5616046db857b09aa01741f08daf08aa0644899808b0dca1eec3058da506e20d041928e0c86e30f846d7805f1b36022c0c881072266415425d8db500ba1b943af8b6d0b920dc2305c3e11b5e017c6cd808b0322041c8999055097636d402e86e50ebe0d248688b6d0b930de485e8d9e8b130aa497344d587c236bc6db845500be366c0c8808b00ba44cc083802f005a0c3411f8da70e7a085c90f86df0dca035c6d286f90f760d240b184d1230e10cc41a8db089a70c446d543eb80be366c0138073020636ac85283111b450f8601790d907d60f848698da887d700bc20283e286ef0ddc03d4397844a04341bbc00504150d763778318847f0a9401692da8363415403fc30d043501c637f875f0e5a1bec38a81cf062208ec10582b121a1017e01780711b6e01fc38b81b100e236dc1568da300be0aac6d2801b01860a9c6d3811f20320c340398148838b07146cf411f844a4b5a02fc1b100e236dc1568da300be046c6ce8dab055636941a481cf054e369c39e837701ae022c8998107005e1c4c38a90330df21dd411f8163089a16c4269407f80e236dc08f811d0af901c61bb81b102363674045811f023a44cc1cb8da705460a946d28da309aa01c403f8d1b1b520d747eb8dae86bb368c02f807308aa1b7c1e280e51b66367c1c3905080e3135438981b1072e369c1528da300be046c6ce8dab054636941a481cf023a0d741bb808b22661cac36f83eb1b5e15bc15c807f1a3601c44f143eb8362035c01783ea89ab046c6ce81b1072e369c6d582a31b4a0d241528da3039e0ddc06b9133020e00bc81986f9047e058c2d885b509a713442198db0872f0e5c6d1802d023a047c6d48321043611062c2922e872f06c4061801b072e08948f18d1b103636ba1cbc02f072e112c22a8db3255236ba1cbc05f0e7a0ddc08d8d9d011644cc00d86e50e8636ac1cb8d1b1146367c416862d1f7e36ca1cbc3770236367404591330362035c0178073072e36bc2b7910f10610e5e1f583e30ad20fb436e437782360e5a192c5b10c1506c60d88daa8627118c6d8430f8886041c016846908d611946d78db51b62134c4658395248906c62208da300be046c6ce808b023a44cc083802d032606c412585890dfa0c3c221846908d611943738daf1b6a36c43c384d311960e541a48325084d) (ReplayFast.packedGroup 6 0x63c6cf40e19b6e11946d8846b1b6a467c1ca808f039201841e2844319de33c410081d503ba36846d2828f04b228bc372877501c21cb4823917507b20f6c2db84b9096a45241a38daa80670f1415482ad1b5636946db8197011a40ba014cda90066369c1528299011a0c3c94280e5061a019c03983210022366c6d9802905c238cc8be8093216e204c76d402982060a94039844320ee42940148db680670a64117808d061e4a14072830d00ce016c0098073055e00cc1138da91b424b1c0ea844306920d7403c813d1b5a01541a6435d8886019c0098035007a36b41a6d1e51ff636c42268dae86930df436883490eb20d044a0413d87da0fc409e8daf1b6a161c8764349802601cc368875921a20ca60b38d9c80670c3c942830d1b4e1cf400980731b560d241948da906420c8c18f8d9b006616348dd43499b5636940498d9d1e0e0d244404329861e4a14186873d00260d0417989410eb61d7c36a903f00660ca46cd430f82a24a8211fcd4101fe367c0818db3041b36a4008c30d06420c8c18f8d9b002236aa102c22505221cf402d85690b7e1f24225857f1b6d06c6081854901ae116416d914304e6175a09dc5430acd01c601d82950e7a35dc03d8da30da2019c82d8073052a45d46bb8da5239a368a02bc07101fa346c09d8da70c7636a40d882051b4608941488d9f0e7a004c039823f0ad215fc6d784150d3616bc02b892f07e236b42b28da10396083481586d1245a054412540578026015c6da802720fa366a11fc63b224e36a2102c0c30b02087419090451b3501c622f8073040a04ec6d38291047e36a40d88d9f0e7a18ec22f801300e6105434d84950b5a14a42b4857f1b6a36bc02b818f00e20bd625d824b828a366a11fc45f00e607846d182251a5a346a102cda303c30ab42c088ac8363040431d845f25c904fe1cc8dd2827718ec22f8103024b10542484123861a191c712902d1b55047e0098e228217161c059d0f3043101b60c791ac80af114c6d784030279009e6cf8d1b02a2009c02b8da70c7e36ac05980b900ce368c06780bf08860c446748da105b609f42928492804f00a40398027054e050a014c0130052006401580971b6211346d7857f080623e202bc06700ad009e6cf8d1b1b4e017c221807301b2009c6d1904500d901fe18f8da880db36ac1be8d1b00be054405980b91ac236842c092471f124a5a02fc2ad00af368c013c8611b55004e01783e11b5e015c6ce81210246004c221845508a611346db8db51b6213ac2e384328027015c6ce805f1b3644cc0838021004e01cc03f8db50026042c0368db7061e11ac06c811f1b660c7485b80fd1b3e369c68d81510275047e092811f1b3d04961f08daf0fde01b46db807f1b6a04fc4518d1b00be366c899805d0026042c092830f043e431a09fc06d1b6e06c46d1807f1b6a0084013811f1b3e228c8f98d1b044a369a08fc10b00fe36d4092801307c236bc02f8d9b0036202c1d6406d821601fc6da801300be366c0d88da3024a44cc1f0806d1b5d042e00981b11b460f846d7805f1b3644cc085811f00da36da085c0d7002606c46d183e11b5e017c6cd8107015e0f1439e8db31b4e0fac15382a3027e36dc6d286f10ade042a08fc0130362368c02f8d9b2266041c1558dab1b4a065c18890b080db15bc9648daa802706c46d1807f1b6a0f846d7807300260f1439e81251b66369c06b852907d60a9c15185151b6e36942b783191bbe092a009c05f1b36087c6d583e11b5e017c6cd81b11b46017489981070622047c0f08db7061e1dd436f8b730daa1c5400983d507ae01b44bb8377204a3682036c1b11b46017c6cd805d020e006c10286bf00da0eb2009c05f1b3644cc0838b7300ba1dd438a90470362368c1f08daf1062084400981cb07b6368403a902483c3047c0d88da300fe36d402b8d9d07c236bc02f8d9b00ba44cc010856f03c21dd441890470e2a478c1088da70026072c85b83db1b4236cc1f98fe51a3507861f08daf0362368c2b785fd00fe36d402b8d9d005e023404781811b4a36c423184eb0866173471f411f8362368c03f8db500ae36741f08daf005e035c08f808d011e36946d882ab09d610cc6db85cd0ade38fc0c0411f83c2369c06181b11b46017c6cd805d2266006c3ba8715047e36dc1558da5023e406211fc3e11b5e44cc2b791e3041d07860d88da307c236bc02f8d9b00ba44cc15382a31b6e36942b7808d20360c620d8c07f1b6a017c6cd805d226601cc0f080d705520a941568da51b56369c6db808d032e1cf43738787049606c46cf852b0a2906c60f081b100fe36d41548da5055a36dc0469133054a369c39e805f1b3601746d581970dce1e1c12587c90e121b943af80d700e60df417a834c836301fc6da81e1055236941568db7011a44cc1528da70e7a017c6cd805d1b56065c373878704961f2438486e50ebe035c083802d00e608fc6cf837d03620bd60cb85150a2e06dc09a83748497015c6ce83e11b5e1344275882b1b6108fe0f082a91b4a023489982a51b4e1cf402f8d9b00ba36ac0cb86e70f0e0ab46db80d700fe36d402b8d9d07c236bc29581631f8e36c4268882a843f065c6d541e180ae3674091802f00360084013802d042e08642bd82f482c7118c93241258042009c03980db078a036422e8db280ff04946d1802d1b56)) (q (ReplayFast.packedGroup 6 0xc4494741b180e62f348544123802201cc04b90a51b4636bc22383c500ba346c02d81231b6e0a9c06c84071b55050e223805d1a360f1402d8dab1f860c4495787150631048e223805d1a360fcc1e280b300b6004c039829f047a088c6d08da9070e367c6d5818d0196369480a92af208e1c541ed8825000e0c3495f807881970a8c3704083802201cc04b90a51b4636cc6d780b300ba346c31e8db7053e08f41118da11b52020c1688ff30046005c0328dab03fe366c1888591066e2392041c63d1b6e36cc32186af00ba346c14f823d0446368403f8da5128a36d41f980b300e640246d6852305f2071203fc2a312fd00466d780b300ba346c06b81230d5a004404181f3211a0b7c6db8db30c56032c6d1886d24ea09cc2c285990b22050c6d884631b6a25146d282d700fe19b20a1c435078636b2065c2570886017468d829f047a088c6d0826f1b4a25140e781dc8107004422180b300ba346c0d88da32512367c07280cb1b66020c6db846b08ca08546da8db1208e023c6f28daa8107017468d829f047a088c6d0826f1b4a3f0c4a286c50105032e02e8d1b2512367c072844301ae0344065805b002601cc0a18459215636d46d8818f011e1dd48238823049508f602e8d1b078a1f8210ac05d1a36015c23283251b6506c600882d10d5a02cc22180d724ea16046db823d1b6606c413982151b2109ce90f900f0511085602e8d1b01ca1ab40098073042a0c3c6dd8dad081a123484a89070786159474f423d81ae017468d87191b6a25146d2921f251608ee1068d9e802302cc06b910105b636dc02e8d1b0c8e36cc1f983c50c5647ac221805b002601cc11e8da3047636846d483871b3e36ac008818d243e4afc6d2923d0daa4aba11ec05d1a360fcc221829f1b520e1c6cf8dab031a1b146d884631b6a20bc6f58796847746e480785912169048e06b81230a16110c06b805d1a36016c009807304ae1abc321827304fa36946d0808d039a088c6d18da91f66367c6d580e5031a00a414c86e520ce1cb4948823b0651077611e8db50b6a0c4a091c0b31b5e017468d81231b660ae488084651b62426c3bd86db03ba079215cc4431b5e017468d80b3024636cc1e283f30d7a25ec6db82b91b460b146d884631b6a251446f8da4858b110c6d780b300ba346c0918db307e60f144bd86bd1b6e0ae46d1841d08da162c38c41238166110c06b80d1019601cc02b8647028611646db82db1b6a048c6d841dd807643f46d0412384ae048c6d182c51b4222546d285b50fe9048e1ca81dd07be1dcc3bb90330eba048c833921f0c71048e51792f102450776009807303b90b1612b88fd03961c4c81984190d5e09cc6d241e587e64612059c0b31b4607940f98db70ade36bc1628d991b650b2695f8d9e858b07940f98db70166368c2b78daf0ad2101481c9281227e36b20f9c63d22b907960598da30ad20794315863d0c8e0b341688db71b660a7c2b78daf080a0f14039907706f2017468d805b058a40e42338db11b6a023c6d5819b01761b9c3ae876306e6181c8c083410b6209446d241e58166368c2b481e5220236dc2b78daf080a3ffc2d641e5864e1c4419380b31b460b241708db30ad207946da81f31c0a169a0f9cdb3088e0fb41e2825700ba346c00980730aa607cc6d0856504de36b46d28393011a36ac6f2904705ea0f62193c0b31b460b241708db30ad216b41938daf03ca38120f9c223039600ec8c281f30e1e1b62193c5690b5a01cc16284671efa11a46db42c580d20b1406c42e18ad201cc02b8db70ade36bc22d881308060b1601583e4816715a415291b9237a02cc6d9864705b60a242fc84150b5102ce2b491bd1b4a01cc1628db7054a22b40598daf00ba346c4a28db503ca190c170927523d50b868dc91ff1a810b1615288ad01963504033906883bb36a425d929f257902ce15280b283934a8495e418784b20b0a09ec2950ee9020e9668db080bb04f46db805d1b5e102446e801f0105017609e8db7222a369c91991211b660f144518d9f023e366c0c5805d088e106c0e492211abe41646d68da107de0b143ba904703ba08046d18221030d0b1604688871b4a088416241c9a24236cc94a8db1023e366c00981c9097636d4170808b1b2a3672170c8a31b3e047c6cd91211b660f1488a8da72466106c223818b00ba1dd482382e11342077482c8da304423682170d12124fe36ca0e4c8a31b3e047c6cd91211b660f1488a8da72466106c223818b05c2072493942e1a22a369c919811f1b3644846d984471146367c0c583c50836003419381c987de357c6d6413da22a369c1708daf224236cc0e48da323c604f2170c40905c23f446d842e1a24236cc6af918e8403111c1f7909c8393106c94a8db1088e4454042808303ba369c06180c5003a007c3bc82950c5a08643dd85690f1904f66d7862d1146367c0e48da3231a15bc6d088fd0e2a1cfc09e41c98836072439f904703bb111c04288fb0106030c6d6801d07de0e4c10c856907b5072631688a31b3e04f64168daa808f36bc0628da3008e368409e8db7107e444c68d4047852201841e28443018a004c039918d1b6e11942358db11b6a023c1ca919f145e1b943e48775203a1b4482383d9257a0c341bb80471a3504f614882af08ca36c42358db5233e023c1e284432382346c01d8d692132) (ReplayFast.packedGroup 6 0x1c6d18d9b005636cc14882250e7a35dc22a837107da12ec6da85290e963ee2002cd9b0022001c6d1829100ba346c112873d00b6011c6db856f08aa0dc40c0883310621f24002813524c1011e01580571b6500ae1e78011000e368c148805d1a36089439e8073107e011c1f984471b6e00ac6d28095055603640328d9b043e20ec01ac05b0f921dd484c90c70da21c54002807d026a082a015c02b1b5500ce27181688057001c6d181cf011a111c02e8d1b00220a44112873d00b6004c0398e3d0eea1c540ee820a8053065c0d8400780221cf402e8d1b00560a3415682a91b6e36946d580291b66112c31680331b5e0fcc0388da10ede001c2b48608800f004401582ad00520abc0038da90d3616ac2d685f50c9100ce00380291b6600ac06b8ffb0b0e36b481c9280800f00ac1568db7002200a46d982a91b4a02346d5828d0e7a017468d83ed00e23684019871107da112c39e805d1a36001c2b48d3d01c2017468d803d1f01001e31680b3000d00ce02e8d1b00221cf4015828d055a36dc1548da51b560fb40388da103aa032403380131b5210146d780330216161401a40339b5a017468d80111b521cf4015828d055a36dc1548da51b560fb40388da1005236cc1c980331a7a0c8c35a403380ba346c02d801300e615a43fb8145208e00cc6cd4029882a00a203dc4031b5d01c6046805b0076089c12c81cd00f61b4436c905b0e8645d4839807f05820db430087c8805300a48568dae805300ac1548da5011a36ac1568db7051a004439e805d1a36016c22a802900e236c4791839b1f5616c483d83c70f1201543728da10e5a45d2038c02b055236941568db70b6a00a404184551b56035c06480110e7a0abc02e8d1b021604946d087250e5e01c41be862b0246367a092c5651a7a3e742d5410b80ce017468d8013044e36846d481d51a7a0c8c01a402980ba346c6d683f1010600ac1548da500220abc0148d3d14923682014c05d1a3600ac1548da51b56035c01482711b3d03869519098810700ac1568db708aa0aa46d2808d1b560a3406b80c900ce004439e805d1a3615a42c2857b042603846d8810b1b5a00f41c983f1010642ba085c1430c1a3c8a070cdb71b4a0234157805d1a3610742da83950bae020c54783f11b5a03846d0828304b22942070c013006a36a2041c56908aa1cf402e8d1b00b6004c03982271b4236a401a8dad07e20f6c82381450eea065c6cd403585f645ea015c06700221cf402e8d1b00b601cc01a8db3207636c4047802b1b5e020c2268395044e015c6d08da91b6e46c46b08321052a15a46d58d9b032e1dd482383db10460fb46da92b51f9900ae01a8db300ce01cc22d80d90056161c2019122810700d46d980670022017468d8073083a020c6da845d239a03646d280571b6e16d4070810b07da01c46d091b10e62227a085c45d00ba346c24a92b51111038602b86410ba6227a041c0351b66004404183ed00ae36dc5178295072a1134047873d00ba346c02d801300e61dd482380e1104607241ef40e1852a1cf402e8d1b00b6453439d86d1002601cc2b491b11b4248b40708d9f061e4afa070c2950a6641441bc82c70c561232041c44d011e00d46d980110e7a017468d80571b6e0a5451786c3213215a401d91b11b4100d6008805d1a36042c6d78447010615a42c08db7052a18b40598007044e36843b78608800f1cf402e8d1b03ca00d4003803d00761fdc6d68da10ef215940ea874303fe095c16140b38c5a111c02e8d1b07e61cf436886db0ee21e6412d4083821636bc00882af00ba346c03991b11b4200ec11381e50db21d0c94c821901c222b203fc28f030d00466d3801100fe368c152810a80ff020c6d98da7002201a4039812500fe112c2228db71b620a9c04b80d881373d1404d407f9b4e02cc03f8da5052e020c6d983c500ba346c02d8fc3011a1dd438a8319061a004c03981c5838a36aa092c07f1b4a073c14b805d1a36020c6d983c51b4e0044059805b01ae110c233846108d236d46d88db7145e16d404686e70dca1d8c3968605083218ac12b82da80ff017468d81251b52088c6d080831b660f146d3801100d2016c03990a9019601fc4b2846708c211a431583871b5a36d46d88db71b3e36ac1fa808f053e06347d84125810636cc1e28da7002201a4059807303c242a4092844308ce11842348da11b6a36c46db81cb011e0a7c517883283c3020c6d983c51b4e004403480b300ba346c02d80731b4a023414b8cfb0e2a40740f981e101b2110c23386e5145e36d20f0cda5012e22740f08db083e7369404683c500ba346c02d82a71b6e36ac7e1902e83c315e42bf85d71b6e16d444f4125810636cc6d3801100d201cc854896508c220e2041cda71b32004600880830c8e04920a1c40d0921048e1f690c2810700446d780b300e636cc0418db10246369404a90a9214a368c0328d9b00ba346c10f829d0d89048e6d780b300ba346c6d980831b62426c3bc901d0246368c14b831902861b140d8c30d1c26366a091c22f1b5e02cc02e8d1b1b66020c6d8909b0ee61e0c008807300ce21b4152887903c242942eb91731b6e024c14d85b510563674362815f1209020e6d78db3088e017468d83c50022016c0098073012e42946d18083024606c46d281f31b6e36ac7e192af0e2a20940eec30d038b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87e0ae8363035a0dac6e18701244d085e21187b10b7108560ae922682fb1ecc3d688290f8205f428e4213a00a0c5a108c1f30d6d04ee2f8813a841f1a841728808841b126c3bf420b8a7219f432f42058b02482a100c6890a22189435941f3871a0e2c8f986b483c30da41b18aea83bf059c0b681a509dd07766758d9283ab08c475441cd8132097c74182611d21072e1d283e2803b0074016812c838b46dc0e283b31519072602990f0838b0ee48db41b181e602aa0ced1c70d21066e30788d6832f1a2435b4187975206d45ca416388b210aa0a1c235004d04f67e987df208104e608a8168824b04540ce816882472644184411f9afa3d5c1fa8f52821b00b400d81fe821741bc2ab41058be6091c14440e188ee18ba064c36b035a1e3a05cc6810f1502ce1dc883c80e701cc33a86b4810706b4460407b8d2e055437a881e80e7020c309807300f602cc33c8c9c816717f43138625016619e465185db0d2e2074364863105762a8a059c6790cf62d9c4aa89571822213428980d9016606ec1c640b78bca3dea059c6790cf60cdc5b340838cf219dc650407f8256192a03dc6790cee186c6504073916e32f2038c09708c6468a037cea11cb2053c6c4405f834a408202ed1cb0ba1015e0698218808f0b441c540358a92150c2d240278bb63d1a009c5f90acd004624d83b90959003e34f867322a5002e2f385ff0a7e16ea004c0eb0279001e0769110800b013c8f24003800643e40038d9f000602e400280bd00ba346c0398dab05264b4c6d38db3041a002a003c003000a03fc9198da68007001400192ad000601740078005020a001c6d88009008d001e08f8d9b00ba11442278006801f000c0048daf000a030c039810320ee36cc6db8445255636c2004c11f1b36001402e844708aa114c6d9831d000f36dc0138db48007047c6cd800501b6031402e8d1b00b636ac0cb80091b4e040c07f8db31b3e05440038da3062233a40018da0800f00246d380071b56002e02e8d1b201e368401d8005047e047c6cd80ff1b3e05440818db3032e036c02d9067243e077c6d28585255e1b5481e4009800e017468d8009044e089402f8da103aa368a004c00501b6017468d805b023e366c6d5819700121dd438a90370f921b4400380c5001636b40078da30622373c4188397006a15a403781e50021003e003805d1a36003c01d8da103aa00140618216801f001c08f8d9b1b56065c02e8d1b00b6001406d80090f921b440058dad0186004c0399013257e367c6b0800f1b41002e02e8d1b007a015a004c0071b56047c6cd8005018602fc009808d011e00040058da51b6200246d081d723fa36b402f80570da240ac0388d611b4501c6188820a80bf0014061805d1a36089410b8da280af001406d805d1a36004c039805f00ee0c741644009800e047c6cd8dab00ba346c11380091b460c4443e4009a5ba001e6d580070012368a014c52b02c5003e00280c500510026004808b1b3a023c6d8808d1b4a001406291bd1b5215ec346831f0cda13b47a64009861a047c6cd8197000a036c061805d1a36016c3e487750da2411c81b80350012003c6d38dad00be089c6d088e7236236bc2b48200806b047c6cd800501b6017468d805b002601cc6d9831d0206367c6d3904316da4acc6ce400f823e366c0cb805d1a36016c00280db0f921b4406280bf017a004c23780091b4e04146d4831f0646003c6d08029a5263fec6d7400f83aa45ea004c00500ba346c07f823a800f0c3408f8d9b1b56065c00280db018a017468d805b000e373c67482251b42369c0818db3000700243e4877516e61b4438a8003001e23ac03c82111b5a0fcc2b48011a14636ba004c005020636cc08f8d9b01b6017468d808d0012369409c89651fb236b436b88ea800f0c3408f8d9b1b56065c00280db018a017468d81511b3e0c7407f8da7044a001c6d690df1b5e0fcc01a8001001644640864007807a017c1fa90990da2002c815820a800b3f0c02b8db3005200440038da30522017468d82250e7a004c03980051b5a00f41fa805f21321b44005902b04160c340e24005805200146d78011000e368c148805d1a36089439e805b073201c43ba808f1b6201ec2b485bf07da3f4203dc0051b5e023c6d88461214501c60028daf00e20f8c03880051b5e11846d8808f07ce15a403d407180ba346c00880071b46089402b8db30daa017c6d6800507fa36ba02fc03d07ea461202bc0051b5e017c03880571b62023c03f807b80f636aa03fc0051b5e017c2b48e3a80f700a400880071b460a4402e8d1b044a1cf4009807303ba20c2038cdab033606346da8d9f21da1d2c7dd405f800a01ea02bc415000a3f446d74047a5da36ba014c11f1b36110c0028daf00d2004402e8d1b00e64bbc6db80291b6a11242278db31b62100481d903900be18548618d9e80534bbc6db80051b5e35d46d680291b661004015c57f234100a602e8d1b007a02dc0028daf0022001c6d18225088a0fd48c28db10da2081490d4005802601cc01480b7000900a6038802b005236aa015c0071b4600ac6d9804700ba346c00882250522083c38d876300e21cf402b8db7125e0fb40098073250a367c0a28d9b033236d48bf8fba80e3004c0398005828a0012023c56f008d00160158db3000a011e02b8db6800b001402e8d1b0022) (ReplayFast.packedGroup 6 0x7fa03dc7ad10b6215c24d807b02ce217c27c86af0d6e065c35c86630789059e26c815b1cd60574427407b8f5a1d34291850d0d5e217c2ec869f1cea16dc26c406980d213f403d867b1f22205c40a874d0f4e14340b3893b1d6225520b3c1350982128c24d893e80f713f44b58d9712a101a6034827b0cf63e4440b88190e9a01ec4b3893b0cde03340108017025a04ac7588eff12aa126432b84f909e20b243578167116a45bc13b896080f73e4440b874d041a04d420a840f04fa14d435781a9070e01ec06880bf00ca009400b80230152075421685c50be217cc38781ff039a22c213ec0d1017e0194012801709f210ac05481d484f701a44b5813512a2019c0328021002e09f413d812d062304ac70c427d92a201940318021002e04b40958d2a84f725440328225044609ec37f83010256386a13dc20d019e02fc032838705b609ec237895904fa1bea13dc951019a02fc0328021002e14d40969095025602a44844069819e02fc033806500c61b94188806904f625aa188c021002e14ac37140699f220fb406780bf00ce0194031806904f704d47468d49044a088c20a840f1d2a3a1c750827b1d3501a640f86f5102e1d3428b806900ca24ec389812b0e2a127c74e83110c811c560998ea3031e055224fc5170042005c24f812d1cb51c4e034806700ca018c7468f371ae23cf4099814f093f114c24f46e5861a019c032887510b63e4440b87130e2a257c37247158e9a216c42b849b0b2a1c3c25747138a560e3410647118a72126c198470f80221c2645988648e0301a403289750976075237cc4fb0d5d0836106869b0df11bfe03380651d0a088c74546fd8bd23fb237cc33f0a0f0bac03380650df1127e73a85070f6e411c87a83d9093e12c237dc4151d111be63458334878b0f1427746f18bb63e8a377c69f10191b9e0f389608d9717a486446c38d963fa235ec5e923b1083635e820d10ad10ce1af84328d7717a475c420d8d7a1b0c10688748c731e8429c8eb4841b1af431c806700ca008400b820d0656212c1b586bb109d0836066806700ca018c010801710b63e54106881710421d3c3a6876d025a47a41b3884f02ce0dfc8b281711ab210cc76488011ced08367ca88210eda08341c0812706be47a442746e59f063a32371c12d1aad1b8618882988dbb223c8b2888a8c8301a403380650c811b5e15d81351d291b0e3258f4b0d7b033405f84b7037a355a325c6830c9613f435b46bb825a47a2320cf5f1d4d18e64858641123218e42d1891a8d1b177471c46418c82246c31cc9110cf218e2320c6411216192e26188728c8313f43208e051235190627e8641122a1a3448b864b0bfa2232346c06900ce152430d8e3e8c97190448a890b0b2a244c441853b1222178c033806500c619e47cd82f5044e08846b784bb1a8d190648886770c731a4440b874d10a6191448746278ce238a21a9c66d06a648e2312c5d905563aca30ac2ab0856119406b824d0ba10aae2e785d5055648e2239c47308ee2ec2308c69b1e21182e9128e0487a317941e843cd90a20f3471a41f183e235ac0bd81711b95182627c84aa87bf1ce41ef44e789ce118c7a646079ee63d9c21d8e0a8c0b108c77345eb85620aec59545d38ce219cc64845cd8726018422a90488b93128c603449386c6124a118cb93186e0dac5fa41d5846207546e3843d1d5d171e5678a55056e2a0a225c44b0c5a11fa245c48b0c9116fe04590928b7710142d445b782f238c22dac36915bd163635a91f30d6d01de01c80e502a601da2c5c08d051e1dd20f9c84d066e07ca085c3650bd60ac40f6810a8b130ee473780b28b0b17a42f68b1e8af7436c58f85e119bd085e251815d042d0fde7f48e4107ed15e62f288108a4b14e4371450b8d1622ea276c4fd1f4913a60e5858e8427084c1c044d582ba10ca269c36b221648fa25cc433096b475c91f44958ce24972249c49d0d42192a236c61b228511a62ef8c96854b14fc8204283843246f4152828288c3057424e8755244d111607582c1247606da219c36b244d109e2138a350bba28fa213c5e30bb628ca1a4c349184a06b45154419945a06cc4fb44099c023362203c8bd09dd100e332866b1a7d077e0ef84f487d7179c7bc43e58bd23b721f0c45325d10f7e2f08a0087b73d1481143d7811a49321b6c40106d901ce28b8072879f037491543c592563f9a1d6c5ef1d010e962fb91da872f03dc8a343958cee45b2198c6731a890bde17b833086ef17bc30842cb8bee0b2a1b9c5dd1df90dc62f48ff886db116c125435d81e6451a02fc4eb00bd00ce0d2811500650d364668f6c857314e415c4349835e06cc4fa43478f023e1a194c539064f004472380b2864b0dac18c43238ce20aec78f43218cd6198c35b84e906ad01ee09a807a863f41947ca42b985723fa2136c73704d90c766a18ee120e103862f280e086330b9443b43138ce6192a187c68b120e0bcc71542f982ba3e6217ad18b0d2101fe339807e85c304ac77f42d78d5248241c842cd8a724102164c3690bce2032163c36723f50b161b3880c8573391c2aa42a98256083214ec5e71e9d0a666ed8d8284e70da40518f9704d909c63388673187d097e26484850995096e0fd91ae84b3023482f424b8a66420a0e6c1cd04be36fa11fc5dd1fe108f67718e8d02a235c211dc339222d)) (q (ReplayFast.packedGroup 6 0x19942778c1906a90a8662383b918d10926262803509f2143406686af22de089e2e186b8841b13140eec50d0d6500d634f869d18b200d462d85ef041a0774066908121761994330835700be173a01ac20d1ffe18ac106869f03ba314c0c38bfb0d3a3164066864d18ba1a4440e86c9006a24cc57c8f211f19083634f8227041a3172113c69f0d3a092462c420d841a1a7c34e8c590c1e316c31181dd18a6061c5fd80cd044e03040d081a50542091c57c82dd056e06cc68542a186b20332113c1dd213d083634f869d18b2183c62d85fd1c0a083462e41dd8d3e1a7462c81dd0d06317411382498bfa183c1068c5a844f0774332869f0d3a3164066822704920d52113c69f0d3a316406681dd0cc224cc57c818717f61a0c62e86890c9a089c31582b70d22205c39982a10be21692150c6a30d4a1744117827d814609a2113c017044e1a7c49486b90a2603640ee86890d3a3164066866112662be462b868b169a316c2f783ad09163e2407a8a890412028c67942278a221ae20eec69f044e31740ee852b1c09034606882b283bb1a7c1138c5d0d3e27fc34f818717f606b40ee42278d3e1a7462c82272102316a113d167041b193434f818717f61a8c17a82bb1511061e00b80cd0d3a1934351869f1e8a061c106850d0a26144462c822718ba09f435a90810bfa188c62d80d905ea06ec6b1427d802e061c106850d044e1a7c34e8c590a22144c0668f450cca1a241aa824901b206ec1c78ff30b59089e00b83db0199083600b80cd07b613320e6c01707b5061e0668e050d3e061c0b38c3b18ba01a409589fe830f381426641678d6e198c0cb86b91aca39ac27c84e509dd0336350869f174e061c5d4850d0d721934350869f174e061c5d481cd0352059c5d98691103a1b242b5846f0d3a2ebc35180cc82cf1a8434f8ba7030e059c5d440cd8bfa183c06641878d421a745d78187041a089c5d990810d122eb40cd8b2f0c56073432c864d0caa1a4440e8815103e1f743a287c714ce082482083170542484c0c68760844f1a8434e8baf03e208363508bb10d3a2ebc23982271766083435c84fd04f9089e7028fff09fa17f41138d7284fb1a843268feb176508362fe861b175a402c8c480e0839b1a840e68bb3041a3812113c80301c10836350869f174e2e942868ba909fa083432b822711ae2cbc239851f0f8633744eb42278d421a7c5d38ba50a1a2ea427e8187172a1a745d781cd1766195c32686550bfa186c5d689d70a3a1f0c3d487db1fde1304597812f067615d4195420d8d421a745d781cd176607c63419080839b1a8434e8baf03e2073485d41f1841a07c47d7864d0d421a4440e87dd0d3a2ebc0e6884d165e195435985fd0c362eb48208a66841b1a3c350869f174e13e426741f18d421a748bb8bae839b1a7c3508ba70c9a13f428684971751061e3508187035a275a0c3c6a50d42061c5d9869f174e07345d4850d0d3a2ebc3268e5321762ec415d8a66839b145c26781878d42275c0e68379030e07040eec69b1a1d0736350869f174e059e2868e0481a31dac36483ea819f1f0478a40cd8c5e2ec2032c03d01ca1b4a02cc61b1119008e8ea8144804307746914017841a008c19e80590042005c49240218c96008a00bc0650042005c0668cfd0dc6008c2cd885710d216841948864819b130c01140658046008400b8953098e016442a891f119e126c09a86e3123e21540328021002e14c409686af23d204ac2ec88f519f202fe1b1807e80f714fc2b94023896e008c4458023114a210c106812b240221ec8e886dc80d3193432b8efe8047008c49b802300d2016428388cf1c223e4440b874d0c8a2492034c0231e95019e09a81d480c713fc1b182f88047008c264402585ca081c1b78316804701a401181d1041a14c4684402380d2167c012802100c601a424286090a4614c400b812d01a213e42158571019a4254356802303fe0f2c18489610cca19a43128615120607c40338847116a1c044cd406786d207b47f6898880c701a435789730c86005c01181ff019e429c12780bf014e009406888a10042019c093830912c21c2433581df00c6211c09588b080c701940318d1d039a07b40a78df110de108c42f4067802e008c0ff8021025a019c031827d00f634cc1108d3480f7088c1138e4a80d301a40b3807b11e2212c24f83c511c1127e03d806902ce212c478849f0d5e17cc474853b11a204ac2c4449f89f22364468849d02561ef21e2c5f90d5e165427c88e511b2234433b869480f701ec4a383c503ce059c0348021002e23b447881fb11c204b48f488c906c6470a1e2c021002e04b4185416782ce033c05f82db00d2083435784f9078a0cdc47688a91096236446885e706d21a7c24e807e878b0834298839084fb019c0318e431a620894722416782ce033c05f82db078a01a4106827d066e01a4425812b11a109f606780bf05b609f41e2c06700c6005c0118ded12b909f610683370352176400b80bf014e033c16d88ed11e222a433782b506d2028c67b879082cf033c05f82db071e083203dc337041901a603488751f22205c3a6885b10ae126c06880cd017e0094010801700f613f40b3827b09f2425429784ad085604b405483ab0e0109ee20a853482cf03440678021002e008c29886b7032e1ae409686af0cca18a481883090be2) (ReplayFast.packedGroup 6 0x311c1388bf70656205c01a85e912910cae805832a82b7056c2634017802e1632108c017042101c600b807089db005c2a54005802e0012167c017059d10fe00b843e89cb005c8f2435b802e46aa143c017050d0a8600b91a4843b005c3f4419d802e452a0bfc0171f4d036600b80d882b7056c4f580cd17fa06740958bf9093612bc3d087d10bd20ee46eb859717fd056e1508047019a06741e185e90b2e087462689fd0a7204ac0d68367077215543e987050f4605fc258815b093212749068c48843b1a0c30c859706b613f4286821d061f0ce4187421d843a0ee427289c513422814104869b1e6913966cb8fe90c722d4a1adc2ed1d7a17f4307835a896f1f64820435b86ce0ee425b812b035a3fa43d087a50fa21f9c383817f02b60d6c1178dfb1bae31aa25bc49b096d0a86023819d140604ac0d682a118950ae682085b905531f8c3ec42a1a2ca1e9437b8155025e04d426d8b50833b03340ce8bfd077217a45fc82b90e962ffa0cec2a904e200d40ce8a0b06ce17a44068e0f13f9067615483670bd209c401a8829101a1c143d18819033a0a8409581ad096205fc24c849d02b6483462e419d87720672154cc6914060aa462544df8f8e1482066c0cd187e2fdc13889fb188a178c1b380350fda1d9c26c8a8489b70bb4341915a819b03345fe804713d6136c57683b9240e1e843e880a114f5136e4f58bfd0772481c3d087d122e2214460044cf83660aca24fc2ed249e3812066c047019a2824628812b035a0d9c8b287a50dee1c1c0bf815b02aa241c09a8b56819b03342f18271006a0ee426d849f105220343d187cf099d136e06683b9008e178c138803506ce0b143cf917124ba3fa462740cd940603341b380351c621d9c54684d985760e161b381ad0709133e7f48af701422a1a25bc23f140d0c7e27f831e893f0d9c1b48aec892f06cc6ae44878a1a48348ac84f288f317a473f43db87720ae21e6c50d21750f2e29c867d2205011e26384cb0d0622ec02343c5a25a13ca1ddc3b90d96193c32889971a750dbe24d823e868b0ee42f1897d0f821fec6b98fdb01c10cee17581ca84270824109423983ae0eb211bc6652101060e29f898482fb490435a41799d6204ac0c1417589fe05e473a90070f3605d486b417982f205f47ad41f1877637a20afc36b1cfd011e1e2815f03e209c40238c3b174630fc621853b046e213446b84fd0bfa398432883cc846f2d2411c84230bd200d41ed8486808f005c1e2815f06de07c43418271092e11e40238929046e0cec108423788f2011c1dc85e9006a2d342cb8c57046e0f2a023c3b90bd20d14547849f16aa0cec023837103da2bea24fc49d006a0f2c2cb8c6a892f00d462a8bab18ca12742ef8423092e13f475d853f07b6398492d8b50892f00d4448884d18c62d441edc53f07b50f7e6a181ed05620eee1ef87d486df0f140af827106de30ec5d18c3f17ee07c462182390775121e2cb8c4087770d7c276842306be0eec75e43db85ca19fc3f9911f0fca3dfa1b7c3c502be09c41ed81f108f20dbc5fd835f18b20ee492e436f877217a401a849d068a0dbc6004479974e0d145d743db8e962eac5fe835f18aa127463181f118ca14fc1ed84ed1d790f6e21185df06be00d445c43c5878a057a1e6cc430a76108c2fe8e350fca08e401a83db1cc10f2e29c82e50cfe407a1e2c74b0b550d2e29d8423093a0ee4302801106621e841a58e54877717f4477432b8e9631020afc32b0796057c61d83b907890dce24d8372846f126c624415f8796057c13883cd077608da1edc7f309fa0b944268b48846f0d146228345084600d42bc88ef0f5617f411b8ebc8777057c195836307750f361e5832b1326057c1dd803518860ee424e83631d990f2e195815f077609c461f8c6506c6315424e83da87772ebc5d58ba3174e0d161dc84231fee3f6c1e641f3802e1a2c0f942bf85ca393a0afc32b132609c401a83cb18762e8c6218c3f188e108c24b8c410d12057c40888ef0f5617f4359823789fa3c5c61c415f802e00d41388993187624846218c45123a30fc6238423092e3104344815f17ee248c0f98b4905ca19ec11b8239894630e211bc53b08461ba440387e70f6639441a2848682bf108c1af857920f223fc47787ab075e0eec11c82370bfa180415f815f02c33d8426d415f82be058481442bf88f20afc68344979c5a3112239c4230772127a1e2cc59078a21421e5c27106560f2c2398993006a0d8c24b449f9fee3dc41e64497901e20343e888190772214405984df18e111ce4c9803518aa3194634849d06c620347d2881909fa21347c88b5087b705742a643cb975e2eac5d3849d047d0f163e987a3002231221b7c35f1d990d661f28750865716bc2d483178c363ffa16ec35f0c4d0926344861b0d6908361b18394830f414c2bc40cd8bca17a46334035819a00d4702850d098d033634e8249006a0b740668c6b0d12184c10640cd8d3a09246388187180200d432680cd09fa143462f91570f863c52066c69d049231c462181871802033432b884d16aa3e4440b881d0e9a1c842578127062e3194176896112e2079c57d8fdf151d0c5e09380cd0d461b9c76842dd806a0b7428684c485bb065c124869d18e2061c600803518d6402c40f87c705ba13f42868f1518bd0b762628035019a13e435b86b90cc6))) (q (q (ReplayFast.packedGroup 6 0x10c6b841239cea20dc09383ab02450b161b58e731df502e60fd80b8854735948b586b8817302e47f4429b930638d4728829b0e510a2e0219135051502e68b283ab024e02e400940c9a212172205cc66912e1020e162808314c22d144e7869710421db405c8ad720e206d40c28b7a81730b1404189cf14c22d1434b88210eda1a3c19f80b916761a841af838505762e3c16586fd170502e616280830d2e205c347833f1faa07ec5b083e51705020e162868f067e19ec34888210eda020c4fa89af017226f41588eeb06d627943b7864b22de34a4151906b083d02e6162808313ea26bc33d869110421db440b874f06ce02e44f2836b0866469c1bf815d06920aec5108403147d02e616280830d1e0cfc50991e9024e02e450d40838cf61a44410876d058a1a3c19f80c90592020c1b584270efe0b4a213c4271d7e2b9a169c68f067e3f548f4916f00a2252a164c2c50cf61a4440b874d181a191460b40c98cf61a44410876d102e0b14347833f05920b4c21384a905961d8406483e5177d12a606484d917e1109e0648a7485a71a3c19f8776859319ec34888170e9a0b14347833f181a04ac25983ab12b60f9461642c585a60b14164872b0d3a2b442f08fec85930b24169c3670d3a1892164c2c50d1e0cfc3378697102e1f341648fd50e4a49ba164c1e703f637a45a042c58d3a0b4c1628427059212a42ed88708953181c43842c98cf61a4440c869d0cde27dc16489b6858b12a4162867b0d1e0cfc213878124d112a616282d30cf61a44410876d0d1e0cfc21384a90efe06b4064878720e22ba2254c2d3084e3e3c33d869d0eb63ae2213c2c50d1e096e19f81fb04b61cf44ad42c585a619ec34888190d3a19bc38b84a9084e0b144f944a9895219ec34888170e9a302c09586fa895319ec34888170cde12a238bc67b0d1e0cfc34888170f9a37a40f385dd0d3a3ae47ea87168f0f032453b47858d96268a3c1c2891cba0a2a169c68f05a6132a3c0c5c50eff0bb47ea91e90efe0d5a169c59f05a51dfe0fe8578859707ec16546258bbe3fb2169c2d30f02189434e877e8f031a3c169869d067e1ddc380877f8bbe3b123bbcfd523d207e409681151a51020e1b3808285230894148476fa43e45ba201c4f903a10b4e169867b0d22205c3e68de90d1e0cfc0f38fd50cf61a4440b85c50cde49ba169c67b0d1e0cfc34888170f9a37a40f382cba35e0c0c7ea82ef0596012c05485f701860b4c20182848ed72b4c73a8ad48ec704ac51f4761946603245f3475f8d962f9a3adc5e10bb62bc2287c5ff01c112e627c850e86330d7c18c444b86be12e2077c0ef08951d6633288ba8ba719bc2e942f98d420be209ec67f02791d5602d901281930d7c064475385d637023a8c5911bcd082e338820a8e8303ac9584007831e001a39fc5f3110901ee33e807a8e7b014c87b45b586c616d2398d0cf23ee051a397c36906c62b9a38dc3670e351cae1b48ad08d1b14ec346472586c62cb238dc36313a91c666069165182d1a3624d8f010d191c5e3658b9684e3198c13840699fda01a47a8471597aa3fb21f5c81d0d92459c1f547138d1245bc69481971e521ad2387cc77026a284a384d24f032d17262e48c048e0f0d8c1b48a468e0b0d8c1b48ae28e030d8c1b38b9c8dff126c10788168df730548b28c0a8deb39d464f46ef86c60da457446e983ee0872373c02f08591b966c0866c8dc719e433d8b6e85230a446b346dd8a7e1d4a369c0a302ba3762351c53f0846153232cc6a10d3a29d232bceb90c4f19dc313462586ce1892328c36906c62b92327c3b90661143e0dc850e8c9b057470f464b85da3f548b083548c830c0c182810d1b790876177821c8c7313f46cb454d85ca1532313c6790cf62daa30fc0a30c3d101e27c8661080d18961b48aee8c3f04ac001461d8d421a745f8461985ca152a0efc4f903bd101e333850d080e077230ad07b21d6184e310842a85e71a2c8b991bd05e5182608b812c859f0b3c8f844698bca11a2303ca3f0bc226fa287c50f0a6901768de805c8c0b1a2c797460189363b922e2c36706c60da456e40318062007c0ff45c385d641b227ac1df022a13d2254c36724dd120e241848901b1129e25384a9085a44bc27945b9803e46622dbc9011a51169608a816c84e717b4139407f893601fa2c6c5e50ddd0bce179835712020cd22bcc115025915d62ee8ede877b0ec41de45738c3a187c06c454b846a152a26dc84d09b64a6c69445158a2a1ada2b8cd090c1e42ec7e48f0a8a9b08d470e452f82ba128c297454b8846128c0ae8e5f09b914be3d886928a3f490c35a44ed8d1213b43364513818a03540de45118c0e13a62748437086a381a274cf65087a3822010c021131610d421e8d26892f144c245c6290d710cae797816e86330dac0da892d06310c3e07a82de8573008c19a42718cce19ac27440cd81aa18a2023c047019a0734265421d803a0c220b3c169027204344b0415b8a1a059a066c15b17ee03341958c3f04e230f401a85e906ce125a066c32b02b630fc066821d008d02ae07a80aa821714e4085421d8d06447430c8bf71246127c54280d90bd21444621853b02162bd40e884f918760c3c211821d1691042e051810a843b1a0c88e89230bee08742cb848b188217f415c45118c1e429c283c5231d790cae066815b187e) (ReplayFast.packedGroup 6 0xd9c579479786ae04e4127c0d3049e0d52068c1ad01a11e3e1af87ed0d561d9c3ab8e788f131e2430046cf8f1e2e7a15bc2b70d9d1e4651b8c91198a2fac2408c308f1f2e5c1dd87008f1b2f0409589e68edf1dbc521478986ce30d23c3c7890f0d1e2e9248f7709e91e261b0836517411e1e575835f15e51bee64c86fb17851e162f285e919c11e06646847719350a1693582848eff10cc0ae8c8286ef19841bb46019932180465c44e5827617c427282aa8eef19c43398a0e8edf2e4c09a8cba8ec717942f48a348eb719c473143778bde0ddc2e7472f9bd2465c671452f9482287451289e9146e14bc4e0472b97862c2c6418349014605746dc43139dea0c4a392c72f147e0e5451c47178d3e1a845ec470b8d3e1a845e946ff8d3e1a845eb46dd99ce3994670468599062f0c10b8c7a8c7b326c5218ccd0e062fd2230cc9b172633342308bf48baf0ee464d4573999239d464a45558bca17a42f68b1c87e717fc36e43919642109c58342d5835e276203dc3c300f508764d58785136507fe90f820520f507f61f98d708373412c808407b869a011a00cc1ff00f600640dc821d0eb617bc498839106063f5431e91ed03f906e60dc81ff803201ec2f78716837301ec00c875b0bde24c41c8863d037247a4182919d03fb19a42e841b985aa007402882ff03fe04b437f811506ae467200cc4cb03fa08748ff807b067a0c0c7ea830b0aaa131c33490f7027600642d491070a6206ec0dc91dd0ae61a147e8838b23da175a342c68520ce0e2a1f9cf3707e63cea321c67304e507f63ad81fc8b873f442bf886a83fb190c2b081fd0b8647a4385872b0b591c2e0e685c28c87170c0e685ae8b87170c26543a7874e15f22e1c6430b860cf41c545c380f60e1c07f919d0dfe16bc39285c28dff07ec37f45c381fe131c34c85310b861abc8ee900f0be244042d485490d0a3f442eb46ffa20241ea321c38f00f6467488385af0b5a186c83d450780a61822119c23314a214fc527423394aa29345238a45149619bc31386ff0d2101ee283807b0996131c34c852b04661c5a283c75b00f6131c1c886430d5e18f428384ca8def039437b870b0daa0f3c03c803d1bed0f262b283c88ec33d547a983f11af91d6e19e84ca82af1cbc38a407b80f6055c2654753942628cc1b88a20879343941e4473da01e0e2a398c379025d072e2c181ca8e571a2430447298bfe18c2392c73105d6071a38cc26f1e551c5e86084c6800700e401b80028def03940db433780a60154185409b866e026a2e4c9b3155e019c532441f84020f8a1a6c34d083e261c6c4455da1da468475e407b80f6132a26cc135170d0d2663d813516c9094e91286b680f70cf41a481cd0d0601ec02385c902ab021c108407b867a1a0c0e6815506921cc403d86f70e2e15742c9825309b22a9a38bc33d0d06217410846f7867a056434181cd0692126c37b855d0b261c5c09a8ef709b2297237ec7d70f351bde24d8683067a07341a48ef70aba164c433821084a704ac37b407b8d060cf403d893d042101ee0aa86fd067a07341a4873102b21c64129813516ba17242c9807a84a7352403a8a9914d21ba42e48253131e292a38cc33d02b20d24398855307861c5c09a83b51126296238bc3c31d36352403a81c480f72d7c5988ad300f60aa40a146fd867a1a0c42c82108def0edc737887e82ab0cf43418155126a08420acc04520b20c2a0aac33d0d061c5c0aa8969042105561a481cd0dfa0d24322812b0f4a1bdc0aa81a9220d05560aa8159026a01d453146fd89361a744f389d105ca1a0477b8a350b261bf451d4717867a1a0c4a682108dfb14fc1d983308df708d4585465d8ba632445e18b65190614ec3408f251131107e6ea83ef1b09060e8b2849b0ce61a041728182827b14fc2ff813c825f04bc1c6841e838f0c0c1828051038d161e1538628871b161c1c68337159a2e4465c8681148204d464c86451b2e1e843cd84fd0fba1d140cb8ce304120c6c32e8d5320810e362c38cb91482326437d812b0c8a2e443d281350dee05540d4838c8df726640f94587867a0d242cd85868cb71a841b183128c972d8454e8209192511d61db8ff51c2d107e0978157148231c4566807519ce31c45208c9908ea107a303c36314e9055e0ab84c68b93256c0fd85558e7a0c2a16bc673101e1f441db85550cb63b320abc34905ae2e3c51f8c97196e31bc3b1849b026a12bc3d286f702ae01d456542d785ae0cf41a485878d0607342aec09d04210fde1d983f685af0cf41a4873105ae284c5b08c430e1e2a7403a8d49222a228c1c842d78b26264c16b8a3318ca2afc26cc47500ea107a16bc33d0b260f0c1a48731077243fc16b83b90b260f0c299852b1146464c7b48d85089203a426c8475189d13660cc85691fd212ec3d08f630fa23f442c3857f0aaa15747b28f351ed614f4047829f22c50b5e1dc897d0ff634641c891151b0a363450d8a07093611d416b8ecc86930cf490086870ea6044c2e1412f986a13640e08349025e27d4606812b184a305c38c87a50e9a1bdc3e08155201a451425d8339080a3bc226cc4c3025d12a609584278a72162220fc3b302560fe472084b2825f27d4606812b180229fc03a8c1722ca1e9437b8157025e451419c82eb0d0e0cba1bfc3670e490b4e34e8fec85972cc41ac8b368593)) (q (ReplayFast.packedGroup 6 0x33342308f4319b103260648af30bce018a064c0c905760c7c2f387170b8a077c3398493101e1fd40bd826c863f2b6c5928aeb019a2c52064cabd1542295453c85c70ce6179c690400b959a2b2452a8a790b8e002a031c717183e303c60d8ba11852032433980628473171434888210eda133c75c85e50bda0c7c58b81b315e1077e6418b65192a2a845e180cd82ba112a049c0930609027615a82f48127024c066833f0032027426481bb8a1a13e42428535097206ec21f86b882d7138435940c78fd6132204ec0cd0612027408684c90fd617ec063850d0b821ae2063c50d2172077a04ec0cd061213242b187ea8127024c04880bd018e02740de833f084903361828309019a184c0b5823886230c445124239821a05b40a380311a7a079c02682390a5e1cac18881e106e220da351c8331931184e19f801902d6043401881470992079c242804d047210c493c8eb317aa189c3378691102e1f343a686130e4a127475887531bd228c44e689bb0d4627822a6c53f0a991c9630f8de90ca72d740ea461f830a1c3c0ea46138d22205c3e686130c3e1d4c92c8a1e8c3f1a4440b874d0f9a184c0958e690965184e63f8de918f905ae19f812f8b3e0062066c4c90b4e0c1419f8379061234f40268613019a055c0f0812f104e125c0b5861f07e728f44f489d3144a0fcc4e044dd83c2194c41a867d0cfe2dc224bc0d301aa125a188c3111905055e3138b2717aa1a4440b874d0f5a055c26e87b10e4a108c51147b190ba3ac42118c9682af189c348881d0d921f7440b874d17aa055c4298eb90b6a194482785ff10b626d47588ad48c270c1419f83090be21abc42c85fd0c46466c30a90eb005e10740a3816d009a34f43d8861f13d2274c51286131381187e39583110c3e2b6c5928aeb16222954104813502ba39c2188cab516ea33246538209026a0c4242fc5ed0bca2caa3d8c62710ae1a4440b881d0e9a1eb436487b109bb137450a8a231c6e279a3d8c631055e14c41c744dd90ba13747588c7889bb128c3d8815d09b9217665286451901216e31882b510a521662f8907b2336467406186b90a4e0e3a42bc8570bda17944df48578d22205c3a685ed0bca2c243228b0e819b48940664855856a002a429c7070cae1a7c3508a6c863f17b45878b13063e2c5a11cd08102c6198411c485181060adc78e86730ad51e1e1dc8c8c85af0b5c023473f96fe41d45b8456b904a1e1c41487a30ad6209439f863c843f2fcc0c28a41043e332a427c36706c62e823bfc77f17850cc664d85d705ca1a0424d853b0661065e2868196900705740bc46358a36200c31a484d8d3e1a844ee484b9be6177470a484785da34a409c80d5249e122a421c349142d0ade5e18b65181e2c2c64d86fb056d20ee5fa8b2b046246d4673472f8e2e0c4a36ec72f0db90dde2dc801d06ed206e2bd85d3104a2f0c5b28c0f0df620b23d9c83b18611dfe3bf8b648927124c1b3881b1741124e38b880d092620a2327c6a90bc60852249c79f0f66193c421849322ca329a421cc7b1906415c646464f978645945e742158e2e339465d8bf5193633845c982150936193a10acbf504622e4c10a8ccc87e70b940ae83f289633bd4258463d986e290c0d6863c90834224406456b908215aa411cc3517e6332c64c848114811f9684088228e7f17141cf873f035a1f92420c9f90256303a27ac4f5085a3ddc06a915f09e120d641a8bee907f2fbc65a8cc9171a1864592483d996a004464a47bb8a1a13e43dd84f10cc622ea26acbef199213545c6483b97d60dac5c348399862337c5f58b871c5e2c7a41bccdf17d62e1c6628b1f0c3232ba41accb51992152c5924833992a14fc34248318d3e1a845cc45d58baa173c311919a905b0d9c6f08810905728f450b89e905bb0ee416e479793d22fbc5e184a917d51b9e00e8796873f1e1c1cf87f50461156e339855b142d13be4e989e905ca13ba327c2e50eae082a2b5cc1b22ca303a2adc673190632641a484231a09144e2ad8d8b0a72338a277c9d3147a287450b867f079b14e424d864e84bf0f34253825f0ad5129e28684f90a26129c24384ef0dce44ba3d2c7a515e62d1c60d8ba1183e186461a40cd82921ae406980cc89b31364657482799ce2e4c65d8b2b199a18645fa42178bfe085a412c6a10d3a2fca411cfa10d69206e60f8493181d204e5f1836b16fd1cfe713873f073d202e6688cc5195e28dc78d8b86900335fc35a416f82de069435c47f58d560e7c3b682b315d60dac56d47f395e62bac4e08adb043e2c52230c23108c11fbe4fc8c330952303a3f4c16b034a1ada3f2c9e906d6274a39fc1ad1381184e05187e4820b1cfc025810483cb17cc14285d50ba2007c309403b807607923f2c15d1aa909363588615049a188c35c42ab8cd619941558759246a1ada358c6b1240a173a3f0c691102e1d343e68ed922d232c40088c928f17046427c878a80e719e433b807318ea0dc465547df9da61a421bbc5511c41058e2f7860f02c64204324866123da0eb20b1d08102c60dda37ad1650de91f5e90286b88f871f5c40843eb8d2e171433785551032203434f86a10dfe2e641f58ae0899f1a8434f86ff15c22e642678bd08f7b3ae4762867716711eee8af9131245215aa3d8cbc10f1a12ba3d4cc1d185630bc34f8394844f089c1aa47a586d2) (ReplayFast.packedGroup 6 0xe545f4410b8192002c085815702db16ac30785f3090a19248408661075a173c13787d70b720c220abc6cf0bd210920a3c6cb176d042e5dd870b0e022f4c5e48be5093a1ef470783950d8610e43d78be909ae183c27e86b88193002c0fd85430276079412280c9081e0062064c1fb027625bc064866505e2420414385ac819307ec88d409d998a2b0c66d8b87019a30c2049ccbf041a330a043c08716e219f45c640878cfe1a0465a400b8992032404380930cca0844049875902160274243800b0a9a19ac33291df05e20bf40a3852f0622055c58584731651055e2a6858503c20e440f687d30faa1e8c39c8eb104d5055656484a91541042e04987590016042c31385d305c605545ea8691102e20543e6874d02ae05b43098aff0d8214ec7fe416d83da350c6f48753198e3ac4649415797aa1c140b68157160905b637a816d093a1b047588a330a7e28c20b6c12b143d055e63e8c731776152c64741558c4e08743488233102e1d343f181550d9615cc54e415595323ac4558410b8c4e024c3ac800b05c608dc2aa85d3021605541b886910d4a16d432888170a723b4440481ed093a126c58641558aaa1c143858eb88217155438383708193002c064809d0106112c2e9821f0371032600580930eb20274041854d0f4a121c230809b056207b40f8810a813b024c00582370b4d002e04e809305f6002c3328154813b132404982f1001600641778087050e19a42b385d903ba167c335866523be0b8c3ac849717aa052c04e82fd02ae0e340f088270622137412683f31e4a17fc29f88330ce6201c3d18eb0813b024c17881dd001600642cf849702961d640b6866b0cca477c1858127015a16e421882508017024c04e818303ce0bec064827b0106170400540c98306079c04e85c501260bc4334823724da17c42ea817f0852032431382388307027404981dd030609ee2cf84c48307112c041827b024e04640c1427b867e0c2a0eec2f105de19a4332866b046e04ec27283c10b5902760498759013a2144055c59f0995027613d804d01260bec0f382f10eb205b411b81dd0156214c31382d90b8a0272055c62705b2171404e80aa84f7024c3ac85c504f6020c13e84870f4a167c25a427d812609ec3ac885084f719a42f882ab027509ce29d8e6284d72c2c37d826a843f0c7441c41b98ba630c45418ba1181e1a841ef4183810620945a38c3318362e8460781831869057e0418825161619cc0af4119856e19cc26740ab8bca17b4529409b81062e442498c3481271324049809b0c81024e04d8093060601442bc812d0156046490640ab81261694055801901360c0c0dc873d024e433c2dc821f0862167c128cb2702ae0784243855b104e1cc41f984dd04fa1caa10fc5430be221642ea88d50c29077638b81dd043e0c7c579421f8e2e077416c885f04e60ac47018ed51a2a05cc1cf41dd9542171c3218a54813b027434888150e8a07742f28eb90a8e20c20eecaf115d22c8c91f8ad8813b17140ee907b0bfa17b475c809d0dfd077634888170e6608bc14e86ff0bda3ae2055c09b0126049c05681dd04f617d43f580830f4a121c3f98e6d043e0ac41a58d4104a2129c11a80aa894f028c6fe427b815a049c258850d09f2129c13d87ba89630b6404185c50f4a209c24387f305760d2e0518e0283bb17c43f585f10a86026c049830300a217542dc86090c2a1ac46e886b88377202c662815d17d5026e04d84c882172fbc0858ba0814333440d98c308137077404990cf024e0cfc04d801909e606ec24280ad0b4a16e400e82bd02c63acc5ea8377086219d4050852f090e153439584b10f421f441c88aeb16222ca41a58b1489630ee4258439183da12e428940a18ba61a4440b87cd0e9a1f8c27a85fb01420e443b5853b0c262bfc73a820f15bd184e3658b00814307b405083b90e4917ee37a865289eb08cc27a91651532187c2b9ca690d262a522a6c1e1106d13d65518aab0da629aa279c1dd0b4d12e66a1898083bb0774264424d83c220fa0eec09306020cfc00c824d0b3e007410d85b9003202b48678127164e125c8af81dd0862055c2ad81e1071a209c26e83f30e56121c13ec27d164a2bac5888b150a7e085a13ecef507e607845ea82b5015608d413e87a10c8a15cc5b891e70a9909f639b827c890f078425c41dd8a1a13e427a848709e6198c23281dc849b00742dc85430be204ec3f5824d0a0d0c7604188250af60c740af43df87be2bca2e0c5c117ea2e4c64d82e50ce620ea2e0c5c115e630cc5d088551869170616c82bb1a2a133a2a3c2bb1a2d12e625c8a548017002c56743df968e30cc60d8ba105ca19fc29c87cb1a850c7615883df0366348418e8bee87bf2f8c1ef8cd682bf171456d8aeb15e6057c58c444b810619645668a8314aa1784225453581062d1c6198c37209e30d2267c083104a3c741cf84090366204c1634273981e2bcc5d08c370ce60ad4350827287bf33541ef8cd089732ad45668aaf14ca186453c449389262fca25ac5f50a8e151410d84610562077c05584b905ca124c69784b5106912e65ac8b7517220ecc32644939996033467140ab97de2cf45ec8bf30412108c0518f31015637e2230c31f14a9112e5668aa114ca29e411a86731059109631383718d223ae440b869f0caa1a8438587cd01662eda064c0c904db)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec17286ec81732af455780b915690466264800b010e027c0cb812f02321cc40cb8d6d1e3a055409e888c82ab35b42fe854d0a7608fc342413d89fa04f411f865d18f504f66488b87195e365c51b40a1814219e4535412f813e046409787050b6a0eec377412f96361c5208cc00b010e165400c40c98dc628543658a34817f10142c7408780161a242e280870fca18342c88083103616642e98083107215ec41282d6810f002c043809b013e112c05f8119186d02fe2258f1d104a17140af82b702320ad43398b471742306c61a86ab05ca08d424d87390eae0d4413481770cb502e627f82f8813f0924005409b8492020a049c5c30b5d021e005824901063c7415b8673032e15aa012c2d914aa2b3453c85c7156a08d40ae8eca8017002c049809b004a17dc168812f02ea17f404f8825019202e40c38087017e2d945b8836f172102fe2e982e5017e15d40bc87a1107902fe64c8cb919c6126c05f40c9810e20945618a6514f20b940b640bf841214e48a440b983d62faa04fc09b0016009409780930172027c31380bf03ba031e5c1835916c102fe35082e5017e0d8c31240bf8c4e1a4440a8745102e1d3409e86cb195a1914519409f8c4e0b440ba85fd025e17dc04f82ca8173024c04d8025025e196405c80bf018e189c3658154818f2a641b185dd0cad02fe538835914d102e632c86270cde2a7455f8a75158a2aac530853909360b946ff409f8d2220743ee80990aea0a945f240998ebe2efa012c4c90172021c0498825017e026c00584971e1a052439880c90132174c0c380250a1a13e41e2841d013e0b940f280c703c232d44c0837283cb325464d81e1877e0aa4827409981923c3441285f903f61ba43f585451d3e35b42ad809902ae021c0f2853f03c207c45b841e5947a33241b1880283c30b94104853f2292083c2ff87470ede0c6a0abcf0d192a326c2ff86a281932fbc59e8bcf17862fd44f4904f0dfa191205cc4c9012602fc00580c90172264c35081568173002c04980bf0192189c2fc81fb0fd607840f2820b0d22205c3a680b902462d9a105c1fb0bf21a4440b881d0e9a1f7405c81231942413c65241e58c4e11a442241e183f617e431381850d220b9440b88150e9a1d1409e81230172328a09ec64b0e1e0c6a064c6270192264c0f0813d03ca2ccc4e1849b05c107963488817103a1f740f283e517c9079629f904f0f1a16245f4413d8fbe04f20f0cbbf17ce2fb41ed8bca8193189c2fc81fb0fd61a4440b881d0e9a1f74064813d0172048c5e2413d97822cc48278bbc81932efc05c8bca817f024c05f8a7906c6082a05fc093017e189c348881d0d920324313813d03bb177c42240c994ee29bc53a850f14e502fe0498659017e295c531820d14bd02fe0058093027a177c3138659017e03240abc6270b6503260ab8a70817f04f42ef86590bf21fac05082e50192077415f80bf1359077624e912a827b19643038ac5072a2b2a064ca9d152a2a6c54984a31c9d0286534899d01920b8204dc0930016026c0418b6516e2126c412884f04b63b945c3409b8016024c09e809b0106213c12d809d01420dac3d98c0f18360dbc61a409d979e2fcc5f5836f1785026e0418087080607746b6867303c2026c12d823f013907860418825159a2b245328a7915062ad429f82e502ba197c3ab8432827b024c0418087104a213c005820b04b6174c425813d0fda1f643fd853503c22e345c88b9305761ca20f0c083104a213c0f28bf317862fd433985db03c1082e0438825159a2b245328a79155e2a84567853f05ca126c33986f083e32e4c10b8b7483d72fbc59e817917e5027604e8bea83cb19c442587ed101a1d1c3b387d90f9e14d416286dc83c320945f78bf317ea1f0c827413d827a2faa0dcc21b1a7a495209eccdf19c2336c5c387b3027905e629d8ef9096d05d62fb80191e16122468485270d71028604385d305ca02843508175077217a477291d9093632d20bacc8d08f2303a0b6cac9155e0f3455040a19586336c05082131861055634888170e9a2a9c32289aa818f339465d85d70e21024e00585f3018e024a088cbc117720b54290400f8e2e174c5ec8bcf17d62f8c5e18bf509fe178c0ba872f171205c400740c9893a4652049c093001617cc37c40938016032404985d302da15c43c28797030e0096012809f96ca2e3425489d2804b0b940438d6d0e2e13bc0dc815505ca0ee41f2901f095a1d1c29c853d0f36483c0128cb519921eac1b1815d0256365c0bc81350e0645440888505013e037c0f541b9810e325463d8aa10692082c10486cd0635061e0438c911586336c6578b87146e0824172864509b21e6c3a2831a82db024c06481b9030e08dc0b6418783ba027442780871ada1c5c2e9864f042a061c5c682dd168d061e427871705ca0ee480f85391866061c26a41df86d60b1a0eec1df181d06e6049884f0e2e03242e98bef17d62f0c0c1c3b90d79024e064800b012615c42d3415794d229cc1948a6a82171b2c5e040938c4e032408586a102ae08dc0dc81830125055e08586a10c4e03240b6815703730dfc35d8b81072a2e120abc16d021603240c1815682db03240b6800a83071a8431386cf0d75055e08580c9001605b4049c7010c4e1a4440b874f0d421ea4049815d0865042e064810b046e055c385870117ca) (ReplayFast.packedGroup 6 0x21c04e879080832f540398fed0bd2010203fc00905d625c402cc04d0016002402c8031021a142c2554059809a002434585630d5e148c35b4025a4da024a005c4c900b20024175868b0cda14dc0109201080e01340f3800b0a92009403f81d10a46224203fcbd51326174c033884f1cc61e42033c6cf1fd9009626585c50b320092005c0090d1601340ec81e709920bac336840700b214dc0109201001601fc0e880950a46019c35985fd0136021c3c88d6d013b208c11f86a2813701cc34888170f9a026c2f4855681372f547f680418bbe0104647407f80b2169a005c0090d161714018855102c6002a012c68b1d662f543f485d307d61e446b68823004a076c6a8823f1615002e2e9855507d618f438b87910fde20ac03f87ed00161d9c1c2400f873a003a04ac54f0c1e1f5c88240678d52213c69c870080b30024175868b0cda48042b091ae8043002401089070d1601646c086b680b3002417580210d1616dc19a922f05e5008600482eb0612075c345817d00120bac010897106120254121827704de132430282490142169a010c0090d160bac01082f3120e240419a88ab0a921b9402c40219af6002434582eb0042199c026919b01a60ae2026c009240246ba010c68b100219b2004c00905da026c1aa8f45004201340fc827704de0e3c8fa806702ea185c21f82cf0991019e35782ed06aa090412383571e8a430427d8fdd0642059427184ed091501360108009013625840268d0906660e92026c00900422584026815b0991013617683550482091c1ab81390e12211a010c00905da0d5c05c809d099200240ad82ed06aa02e405f8f2b0042027c29190ba8043026c00c800902b6145c1768355017202fc7958fe523d20e1c157804d03ce1c4c1ab906b243e08bc1f6837901963d04060810302ce05a47c98543005e19b4215867510d617f42b280c710be172403383110192033c50e89d3147a075401080a3041204dc37b8ddc819f0da413287350f3e3ac2064c84303a9031e42b869705ea205c40e87330e9a1c840638a3b13a23e144d840c790ba3ac406382671611031e75880a3161102fe04d838f001202e426482ed0a6214ac35782270545019e56d8b1100ce270205cc00905da026c4b084c906ae056c09c812501a60304927838f0d720b6c30786e6814b0d9c73f40a18c1e192424185aa801717ac005409f85da25cc853916f06ae075c1278166813b01442bc403386ae00cc35b409b80120bb419f91e91faa01442bc83568133076489240938c46188406c407f8ba601fc56140878bbe47ba041c599099501fe5648a7915420d7c0c140638bd21794560404199821a5451940158bde4712007c2bd24f20c22005c2b515e50026005874b010e002c041800f0012213c00c80930b2a0d8c04e40098106026400780870016018c00c85950f0a024c412813d013a026c0048ce117260cc465d400981361e142e9807f0a76203c3ad84950fce01040f48983077200543c38b6505ca02941d78008802b0ee463d40098fda1fec24d84a5129e1e0400a88490ab2038468385030a02002203fc78500fd026e3008cde81271a242f9861b012611b2031c0830132021c00580a10ba602e4412884b027a018c355876d013630dc11884090701026e41285d30136027c6078c31168e04bc60d409f8ba60aec690809e81731a242a485f30c36174490f80bf0989028604c80c70015027e55e8b7f1852323433981de80c729e45f18bf517d62e840d98322801f026404180870016003c1b1800b010e020c04c800f00c600642ca81bb0492212c12486890e2e027c30084230141027e6b68ccb047e320a031c00b010e020c04c800f1ada1c5c13680c70ba606ec2f1881100c602e43d5809f03be057439f40c78b2a1312007cbcf17c62f0c0078bd909fe17e40fd8595024600643a680cf1741028638b815d0ce2204447787ab0bfa058204dc09b1869027e55a81df16e9026e56681df172102660058197010635b400580870492027c04c884f0e620d8c5e1823f17d5026600580870492020c6b6809f0ba62094786809b01420264398823f16ca0b94052c80d0c021f3c29d8fa30d0202cc63d4099904a3c3404c8789101a1aac29d87cf0eae02cc3bf40a180161a243f4808704920804217809f0106337c662815d0846094c51b84d91cf5027e34485f903f616543a88f5902fa0a2414280a5228d026e6b688251e1a2fcc5e18bd90ce608fc5f585f903f626340914099968e0b943388c1b186a307c340853b02ba128c7b740838016020c04f899301321b8c30e8eb906c6042c5f440998016020c04f89930136026405083630595028633d811906c61a4440f87c70776044204cc09905a6031a04cc67b1d721a8434e8098812705ac35740838b2a0064041861b012607fc724409b8016065c043800b0492026c00c859502aa028437180c90d22205c3a6885d1d620d8c5e040a182be0d8c5ea866f014205e433c8691102e20540a381850d1a2cc20a3c67917aa19bc04c81471db23c0c0f7816c82f30eec5da416d8fc614ec12b84a30d1a202447b82e708460ebc14d415f86c62eec59b89e11cce04ac8e9415597aa264c7f6411986c62f6c59b89e11f2206bc26f881e810f002c04380190b32046203fcc91195e01fc51b413d8ba620945668a6514f22abc5508ac3025f)) (q (ReplayFast.packedGroup 6 0x3cfc79c813f084105fe6b8805b1dc601b479d844901fa036c3c98001800216fc0bf823c8003016c3ca87930daa001c000807883a703f40368f3b01de4aac79f417f92023b220bcc13f1e7d045621b8f38820701b479d80c5087a437c79a40fd81fa0fb40368f3b018a040c09f857f02f240e407884e8820703f40628103022a3cd485185830d6504560368f3b07ea35c40788dcc820701b479d80fd07da35d47e88f35020310d479c40fd87da01b479d81fd1e6e0fbc6af8f3481ef0e6c46a842d078e3c9c2d8856522ea3c12075c049086e265479c406d81b6040c07b80fd1e5a37d46b8803702fe01b40a080791e0a0fb4075816310c503ae0758f3f01fa35c407b8df502fe01b401b80db00f20fb409f8f350afe40e40e640cb82e63b2408a81d280db03dc6fa80cb02023ce40368f3d1aea10ec79a4101a5da032a036c1011dc6036c0818f2d01fa35c4368805b00da061e1498f3281973cdc07e8d7100b6040477180f71bea040c7968187089a032c79c852900be05cc76441878da202240c2c7411e6505fe07e8d7102023b8c060818681d703f46b880f71bea00dc0808ee301b605fc0758f3d03aa218c0c28079031308f40a9905d1c9906160ea8f3708aa03ac79e81031e5a0a5407e8d7100b603dc6fa808902023b8c06d86d1030a1f240c48ec883ab05fc79a80f71bea10047e881cd88763ce2075c0f71bea040477180eb037705ec72640eb82023b8c0c780f71bea03f46b8845701b6040c796829502fe016c46986d5082a03040d7886301d64aa471d83a305fe3f5a0d7cd711dc6065e1e78187847a060e0a98182830b1b440bf8f3502063cb414a80fd1ae2016c07b8df50112040477180db030a1f240c58e8d0876450479c418588aa114479b88c31e7105fe1fd8f3708aa040c796829501fa03dc6fa81011dc6036c205817f02c603aa0c1d0e91c9903ae0448d7100b61f2439d80371e5a257478280eb0ea905fe0808ee302fb063c0c4818b1e7a3b2494d8e8c82f335c479d81fd07ea428c79a41758ce2178c408416d8b3600620b5c687003b0ce400e413d827a1062012c0250c51059e35b86b509fa17f43b2837d0c65059619c86870032166c00e41638aca0f0a0b0c581055a46c20afc9cb08ee27420aec4eb2409033604690fa8137179c7cf400b8012011c2c9801918062a440058bb100d20bb4341804718da056c7ea91e903ce07ec2b091b1024e2bf4336809b056212645ab8f85188a12bc3a6871c80170d0400c8a91180605745ab836b02be318450481ad019a2bf415883830ed21d24192800a819b00646018a91008e372427c85930199057e023800b0032300c0af8afd03f608ec5ab83191411057e00c8c03188a19cc54880350bda3b3c504415d808e015e19c859300ad002e004800b02b70ce4070400b808e002400c8bf9150e056c626859d18a20aec0ae8b4b01da082479682d90bf207ec4ad8fd505162e941b5800a82bb011c0ad805780ae00220adc00902af164c0234003800601e203ec0e500f905562ce8008828f0184047844d0ee903ae0758261035a0b0209ec1af035a309a09cc0090d360c2a09bc339117d04be2f18840816f126c05b41258d32229c26183670d3204bc4d2899d13460b941b58124825f04bc1b58e0514d618e4534412f8d3606b47764125933a26847ba879b20a60d3c0ae88bb134d048e02886088233167402341178dd61dc425d845324e20f4a088c117023226da069c0d30221046615d82b1137d045e15a82b113ed044606082de81572acc54080ab153d04361028ffe81af035c850410b818244da066cc6d16ae2ec40668c5a81db482c7ff40e180324242067d0ed23421aca04fc663013d032e79b84531e7903260fd911680af1a1c175900300ae07dc88b40c78d0e007205fc1cf052e096205cd1cb1ffd01762f391c91f3d00b6343802d00ba0bda00ec2eb003a400c02b81f5222d02ae2408a76803b0bac00e8307021a028e19691b1065e034c0a2401d803a015e197832d00ae43a204ac3b701290286343809f8cd60cb204ec3b5068e149204ac3d50cfa3fa475b87a109fa1f7404a86b281371a2c6a740958bfa225a043c6a10f1d010602087828107136c004407f893e0022039c1cd001101a6800800880cb016c03240678ce20f2a02cc0ed2189010602580408027103c009404d85260df42224041850a4334061825480431a3c004400b9ab63c62004c0090d160bac005802105e6241c2dc8901066a016426440218016002434582eb009a13240108083001247fc010800b0d160bac12f804121020dda020c0ab0043132400482eb0042010400585b900b3142c7e584408043002c004868b05d60084026c301038e0cba010c00b003a008402082190506030c86640418012002c175868b0992181487483348043002c00491ff0042013459385c50b72049c264878b00810136004868b0016008408b85430b4d00862d3800b0b7204b40298021164e00248ff85c5024e1324285804197aa01a41898040804349b40bf813a801700240109173001501060ab8c9880171324005804d03ce002490082eb00b225c4124850b099616644c985d317aa019c427879104e6208a005c4c900fe01340f3800b0cce1264010800924021a2c02c85a708060eb40e885230d6617f4043807300821aa43f08700810f) (ReplayFast.packedGroup 6 0x37d40788015008237d40788d7101ea3cb40028f3d00963b8c0c7806d1e76146407e80db00a63c9c024825704ea25740268f3280a7016c0c785190892023414783d70b16016438686d5036e0aec03e4049808237d40788d7100b603d479680051e7a012c771818f00da3cec28c8449000219a4332866b01b6030c1a98ec91e66022c1be9026808301b479d843d1e6a01040368f3b018a10dc024404b8182030c062819d1bea01040368f3b087a10dc79a804991b63ce2020c06d1e76012476480411bea05dc726804b00a610f479a404b8002012476480411bea05dc72686690cca1822020c005000219ac02484f10d5a13dc76480bd01e63b8c0b88e4d009602b417f82ed06b60bbc21480408093042c0004023823a363a00ac0f9047900363da8508800b00346fa80151dc603ac76481711c9a012c00080051e6a032c011804900da3cec05e84351e720e841ad40eb800a3cd403680011e7604846ca8100801b001479a806d002a3b8c79d80c1001a0402065c0ef000b00146b880f11bea104403680eb1e75022601089b2801b05ec006400782e23b22002c0151dc603ec746818b00d6008c02d800100da3cec06d8d751e6e111c04480f51e5a032c36a858b1e4e078c003808f01163ce476481210009001e0038f32819701ac00080fd00da3cec06d8079007600e4065400780d600547718d751e6e022407a8f2d00da3cec223805b01fa1d043688007007503ee00080c101f30474175814a8047005400086690cca0304011823c802b005479a852b01ef103c2634015818a030c060819d002903be79a80f1002b00546fa40cb85fe3932006c0cb1c9900060068df500023cd400ac06d087a3cea000c8fb0001001e2078565008d000605e80c50002030c0038f37001a022477182a11bea01b479d8437087a3ce479a839b002a1b54886803a802b00040068df500da3cec21b8f39087a3cd490a80bd018a030c0448ee305423cb407e879501de11dc00a840f001503be0068df500da3cec00084371e72139c07e80ef1e7e22f43f840899bea01b479d843d1e6a05cc21b8ec90ada3ce2006c0071e6e00040368f3b01e203d4079800d00923cd4044803b081e058a044c001000e3cdc07880f3001a012479a86d101e63b8c07a8f2d00da3cec223806101fa103c799837d0e820e24486404981e63b8c07a8f2d01e235c40368f3b1e6e111c03080fd01b60314061803d1b7601e42b486d10db61b543cc80490c5618b479f86291e66063495784351e4e172c79c404980da3cec0798ee301ea3cb4223806101fa036c21a847f1e72145c02f8ec901160612006cee3031235c2003c001018a10140e590ec8003031400080071e6e101401583e904e23f5a003c0c1018603140368f3b1e7a1464771819d1bea03e46b8803701fe3cb407e80071e7211dc21e80491e6a3cfc1cd8295001a359c886895c801b3cec21e8f351e5a095c130825d1e0a3c9c02a8962800f01b479d85191dc6030406180c5033a05fa000c06d1e763cf40818f37000237d40068ee3022a001c024c0ff1e5a0224030806d1e76112406d80c5018210f40c18f351e4e0e6c147842d0b620124819872d0dbe23140ca8e8d253a3b22024c39b22ea4434782400d800e0224030806d1e76112406d80c5031e05e43ba86df001a40cc6b88437087a03ec79c8f351e5a012420980f682f3001c0368f3b02f235c407d8f2d051e3c9c08a806d1e76060e21e88d507363cd20bcc18f00da3cec22480c5001a1edc21b843d1e72060c79a400d80d606a407e80c1032d001e0368f3b022a3cfc0068f2d01f635c407f8ee300c203f40368f3b0182001c0bc882f0f2a065e36a819682f3003479680ff1dc6063c07d8d7100da3cec22480c50c0610f479a81790f6e060e28484d111b505e607e80c1208e1b541f083cf03063a32003cee3011201b479d80fd0182001c36881ae801b0224030806d1e76112407e80db052a03bc3c987c90b7e066476489011d1900060818f3700c23cf407e806d1e7603d40798f2d1dc6000479c808f001a3cfc14a862d00b1003679c806d1e763cf421a8f351e72023c0798ee3031e03d479680f11ae201840368f3b01fa0314061800d1e4e0a3c36280590ad218ac31490eb081e011a006c04f1e7203cc77180f51e5a03c40368f3b001a00ec13a8962807735c44ae803b1e090036047806100da3cec22481850da100060798ee3031e03d4796806100da3cec22480fd01b6000423f80ef0c563cfc0e98f27051e162c006904702f1074e46a83a71831003607a8f2d00c2036c062800d07261b7c79a9033009e103c07b417981fa01b479d80f51e5a03bc79f844901b622f423f862b01e63b8c0c780f11ae2031406083d90fee12ec2b48e8d18323c9c1eb87b90a1213447a6842b0cda00bc345814a800303cc77180f11ae201840368f3b089203f406d8793000203d40c38f2c8207040c0bc8f390742074c6fa80f503a9074e79e810302f23ce41d081d31ae203ec0eac1d51e59074e0bc8f3903ae3cb407f8ee303a606ea0ebc3a103ab0a541478f3f11aa3c9a0e9c1791e7202d40368f3b0892074c36887b5246e3eb20e9c06b01fa03041e790e9047905fe21b8df482f301b479d8437086a37d479a80f51e5a0a540bc410380da3cec79e80fd020637d407880f501e63cb40bf80ef03a6))) (q (q (ReplayFast.packedGroup 6 0x2ee2006c1d105da00cc4b04007820a2582001c33d000300bc0008f3b001a001c1b68ee28003000c79c84210002003409f839907c6119c011400180020164006400180820034000845b01ce1242006c0071dc6003401d90971b1d003601d8e4d1d1a04240018f391e6e11340038ee3000a000400a8f3b001a3cd421d8df5003e218c0148f3d082a006a00fc0071f7a3b8a006ce8d002a3cec79b80db001a37d200dc52d239d00360038ee3001a037401d8e4d0212000c79c844d000e3b8c04780050002102c299848d239e02f479e8199008640d200ac0031e72001c7718437086a37d41ae8f34801b3f046b84007800202d46fa8007228e3cd2003c0031e720054003818f00063ce401d8e4d000a006c79a803f004a00341f68417080235c479b80e500f21b540a3400d80363cd40018f39001a006c00f8f37009225e4431401f8002007a024c0250076393400d8f35007e001c0c780031e72001402481470daa01e4025401fa1c2007c054402580961054035801b00020094431845b0086418a012c01b1e6a001c00080251e6e116c056848e804b001401d8e4d007e02c403c86d1051a000c79c844f000236ec08b85691d1a061c796809f009a117c31f8025008d013679f86030016010e323863b00f900e62ce83c2803700ec726817b072e37d2006c43b1be9001e79e800d005e001c00d80b5008607f200dcf3d005e000489e4007800a00ec7268f3d009a35c401c80e500f21b4436a801b001a3cdc05a8df5009e016c746818b00a60694003405b9e7a006c05a8df5009e003479b8005007639340268d710072039403c86d10daa069c0be80538122000c79c844d00c2023c00087c9051a061c06c8f2d08d63cfc06691a91e4d0136036801a8093037c07282c91be9006e000801b08ba00bc024848e8087010c6fa402f881e00ba024cf3500063ce42948014805f105400dcf350006005479c400d880a0004006805908ce0f8c00f90ed0002003479d8d751e6a13342c980811ae20fd4023400d88ce14a4200848e800700ec72680491dc6000c0bd8df48007012477180031e6a00ec72680050002013479d802f01aa110c2318f3d031e14640b890cb01523b246b8801b24be00340b4402f80a6012477180970076393400080af02e23b24275815d085e00bc00f83a9012605bc49980a680a70124771804d1e76000c79a800500023cf4224818f0a32432c0548d71003e497c215800d8da21344006404d80923b8c22c80770742438a024c0c11e7601240298f36809300140018f35009235c492f86d501d2016c0428df5009a3a346c780eb033e006c764808b00be064c799405f888e025c0008775051a03642328f3f019a0a5479391a91e590136223804d000a000c79a80491ae2497c36886eb0daa03a402d800107a63cf4295805f00e23b24146808b03221dd2026c03b1c9a041c084804c80930124042c003018900a61e984bb0de61dec87a40038076393400280db1bea021479b80cb1e76038c0bd81771dc63b247e08d7103fa000c36880eb1d1a045c0148f3c81d7046c6c740cb810a116420580ca813f00ec726819f0346027a073cd7101d63c1400280010c56191c31d8f2d12ba3cfc073829502821b643a186c7058637d412b912881d7159420683c281b700048a340cb80ee092c77140c59e6a10f479d80c188b2105412540bd800243748e78f4880ef116400080771ae2105c24780bd009101de0608f3708b200ec7268005000201ac03b86d102f637d40549139072e349400f84eb10c610b479e81171d1a44ec835824722e501de072803b1c9a00e40358459000a000403b807907da218c248839b221a191c4ae40c18076001c72640bd816a14cc77140b5807606ea02cc05907320ffc20f913e815f00ec72681a1034a027e0038ee280b33cd479d84351e72014e2028fd0807700ec04f805321163cd2029c0531bea01640e640ad805614a44468e3a80b300ec04f8fd080a70004866403b813e014c79d803b1e6a00048a391f900b237d2029c09f00a61c9c79a405380a614cc77185291e7a00048478d7101ca3cdc00283f1007a01e436881171d1a044c86786050289027e02984c3001102161ff8fd080fb3cfc14a8f2c80a7014c20a84c680a73cec07b8f350077000421e90cd1be9008e75e84cc800b008c79d8415000a3b8c0118f3b0a6601f2011c023000a3b8c00080850a6206fa011c053000a3b8c0d88001000a3b8c04281bd013e02bc05a837900a6432c0118f3704ae1abc140827f1e5a2574843803a810b014c8658005010a3b8a04fc053000a3b8c0d88053219635c4074837900463cdc223806105021abc782827904fe027a042c19f1d1a014c6b8814f0109027e796895d202e3c9a011c0532196014c0028ee3004602161998e4c80fb00640e040239ae201f479a80051dc6053c746819f0046363c01784050292027c1fa83e70a82011a03ec053000a3b8c1998e4d029e3a340cf802307fa052404f8fd7227d01b60008fb480b30e6c08a40538002373479a8fb51ae2103c0298e8d029e1c9c7264053881e00147718001033e00640de404d9b1e3a32002c005009735c4020c8fb1e6a010420b8f3b087a01268658df4808300040424015886a3cea002c00500d606a40e3823c800b01ac0d481531c9a08f417590ce80030304000804b0082) (ReplayFast.packedGroup 6 0x165c4f1809513b500de2f28035000e00cc00f8029109a2764406879f1eea276a01ac0090066130c00f4033801200d42ce89e10b46001c01989e3013a276a01ac9db006a001c4f3847b0066278c1ea83f713b100d601989e313b2002419485a113c100ce004859313c2165c4f3834513b100b633989d8804f272c2d085931452008410480ed02b60002005c9ef08ea27b2003c009000e046400540078012006401689b9000e27140248046800f009c503803313ae011c0fd8006806727ac01082bb004e281c1af84d304922812016c9eb00420aec1b2803513ae00b44e284d3006500b63158027140e0ce40ab85a90a8617c401682eb06721a1c051823a806b00d404189c4806b18ac12b82d913d63f14186836500420aec0138a07006a011c2c98a0503fe0824689805c806700dc0234027804e013402340278012011c01b804b13720084019800b01361fec3f18143004e275c117916e80970064025404d8066002c00485ff006d012e0238033001600844f582bb0bb600242c98a050bfe18c43fe87db209e2714024c1fb047500de2c98a04804300843a58009135a012401f89a30d0600dc4d58095134901262d18021806e26ac0078009004226a41a289a28043003c01b89ab0bc600844d989a30092130c01f4049806e26ac33880490052269c34f88290f46385c4d2404986c60d9c4ce8073133d00de01b804900320d9c4cf40378012130c01b4049811200dc01489a70d3e26940aa800f098600fc05b89a2806f0224008c5a1098d003e4d8800f0016012c55d8a9f00922a048df83b30f821d347f48aac801f012c0108acf00922a0455d89b1036a0134531868304a62ab409a8e7d00422b3c2d080491502013453189b100962aec556831914ee01fc90e81c311c601a40ce8a9f09360bb409a8021159e1a0c12983ed1582018c00783b90022340c7668dc51a963a5c3cd826306f600dc3a28291062901260108acf00922a7a026c021159e1a1c19c82eb065a0cbc46b8e0502c2069c87488be8097002426189b1009a298c0258a81155a04d4341825301c2002c0928a9f1faa0ecc0b18e9a80ab00a419540538b460462027c05507910136014804b010602ac4d8404b8096130c00c404b80422b3a024caad02da2b1c00c85a106522b02020c3390986038201fc019007e29ec0e0803300162a2c0d9836700121a0c01a848d08ee179468880a50fda1fec0b3403f808e00a40aa8a89001626845428eb10ce61e7c00c8a7b06ce1632019c155008d008e06b8938803f002400f80230b422f6a011c023173605b45ee833d14de154c0b28b35005f06e400d402394de0de40118b3500662f6c0108be3005e2f1c340803f17ba277c0018011026a126c3cd87a71eba130201fcbc70a7200fa019c01f004216845f140238012007c011859b02d5008e2d0801f8066007c2ce8022803f01045f08a6f003e2ea415d89df00ea08b4391880524a5007e0f3802117c600645cd836714de000c5d4801f0756277c0958075035a3b0a00fc0230b262f7409d8bdf0d3a000c33980230b3a29bc5f082bb0bfe007a020c019173500ee34d8d7c80472ea45ed8a6f0032277c03a800900922cd400183b7005e17a41f280410e3a1df45ef83f9007617bc2378bdd0412008c784822a805f00ec017404986722ea45378bdb00060edc4ef80750092361482c8045026d012619c868705d60cdc87840438412001619e8004808314ec5e3803f864e000a01dc5970b262f6c0048b9b17c20aec2f18003217e02cc29d831717bd00be5cd802f006700845f1402f97c2179415d8003166a2f740178ba90b422f6c1dc8fc5004500be5f085e517ba2cd410486370ffa1c7c115807513bd00a62868e050011008e166904d1bad006e1048000801b35e42b790610ef1000e00180091606003419c80c902ca302400d8597018d006e645800316060034004833901923214175830303ce1a1c54b83670576178c1a1871d240608a2006cb5b003647840068009067a06e4000401b801205b4006c023191600242cb8c87005232140018b0300360032014c02302aa322a011cb5b0012008c642859323c203b4012c69b0001008e54b8c0905762d6c0018b03001219c42f18fa917721a0c35a85fd22e245bc3188c89045e1fe200fc5db0ffd006e5ad8d3d23c2005400040038036302400f8c8b0bce0094001807317721a841b08023191a3ae433b9257190d00160dc80048007006c604800306c200ba001c01f1916179c00d8c09000600a440686a1005f01cc5dc40298036302400c866f0ce232342d08c848007006c6048b5b10323e44646816d067a47840dc8002804b007c64585e719121a741b48023191a00947628b5a804b006c604894303e5008e341801b1812250c19e8210803f002400d8c090b46006200dc009003e322c54b82b100362d6c12b859d0b2e321464391e103da22bc787401b8036322c004801f9ffe28342fe80d08037006c0cd8c888037002400d8c8b0bc21a741b28379003e283200dc5e10d3a0d941bc8023152e0ac450681c1035a006c1c24023991a3ae43a58677190d007e0e081ad0566006e3b387ed06723432006cc090aa615a454b801b17721a841af800d191605d43a2923f16b605ac004400d801a002200dcfd5002b1a6c004400d981208ec5ad86710d0617a42fb800d010e)) (q (ReplayFast.packedGroup 6 0x11c01a820106760d342948ebd02c202842be4003800e002c02880010012130c0228683006616e4304812d0ac2488c2d48047000615dc25f834c8017000400484c3000e011400c80330d06003400580230d6e3ffc291802b1b9201ea005c0010012130c34188a7000e0114013825312ba00fc0058036801b002400084c30032001c022802700660b644ae800d000200242618007008a1a0c12988a7006d003600480010986001c0228019004e00cc16c895d007e002e00380090d06003400084c30b26033c022850700150036004800109861a0c2c980cf000e01142af800b869a14a470240078616002400084c300321a0c45382530066079c82c8d370042001c00582d90222013c018400b80120004261868304a600648f488a720b234dc0038029109a00b401081e7006607ec18281630ec61ddc178805500160d7c0068a35057645e2006c3b51dde395c0b88ed68017002c4f940038afe439c75e400180121a6c0049251001a000c0098011001200cc2d48015001e1a0c12985bb0836353420783ed01da000474d8e9d1a92111c074822504463a5474380251d26023414b80171cfa006c00f8ea50ade17340d58a10803f00cc0048683054e441c74c851f05b206342d88257017d006e00480ed00021a0c01982531a92089474a82231d0e00947498297039e023407485bb1d3a111c1c98d0119fe35342d483ed003645bc0178dbb13a2272401680650cfa0ba400f89cc802f004c01980090d06070c68f8016805f352407481a9035606d405d875d06ea0a62012d19d24ce1c6200dc0e9088e00f41c982070412080c0c087f71b761dcc82386bf0eea04a425081ab1d8212ba006c0030026004400480330b520054007868304a616ec20d8d4d081e0fb40768001004a00bc00681350036081c0988133040606046558cb308fa11c436f8775208e0f741de8f62801b00cc006847716dd003601985a90836003c017840f07da16ec01c800d06522e2a006c49b0ce6002407680010d06094c2f18049095a45941d88127029a053c0218ced1b0e1f043e287bf097a1f34364810f061600340f38631210a45a4157838b168501262f1849b0ce6002407680010f421e6c3a687d10d921f0402181a9036a05449418ced1b0e0ec425e810f001a18c4157822122aa45a45a1400d853e0032021c0091d56147201cc03308ee2e12017c00901da00cc017847716c500be09a801b18e90096004801301da00040018015001e013400880090066004c0768001000600540078025041228c41a28a3a804b00cc009815e803f14e4017400f806611dc007401580123aac0048033002216a420d841500261a0c12985bb01da000c00a8f13001e0084037851b024e1f043e2874d0d92007c52c8a9b15322a4c09a85e30c5e3a3c2b78eac803f45945548427154d005600a8fc500110056004801300061a0c31a80151a3e084200ac033002216a420a8f57038604f4779401380120ce402980090d06494400e4005a0b2011445f400380121a0c0098015000a059461089f114fa00742cd804700ea0ce40018035222e0edc82c8d84800b00540198009004a0cf4039801f00061a843398005144e498c4e58a2d00722862017c5e30d4d00160048025000619cc039801f0d420cf40178015006600140078a5b15722adc552803980720b9429c867f0936079c403830b0f4641fa002c025005e0054004800516ee010c6674005804a0064004840f00061a0c129802f000a000c5b4802f06522de201cc49b232e019c3e982e30f461e72002c33d000a0824654813507723a6a012c009005e03b40098024805f002434d8013002a16f4013800902da29f459f8033007200042cd804700ea00bc09c804512ba35240e186e0805f004c004816d14fa16f400a859b008e01d459f803920b2352409a8c12804f0434004402594fa2cfc611820900490056004859300ae002434d80130012168400c8a7d167e00bc6114013806600241bc8015003e012c01382d901ae01240fd85931ffe17f41538587061e150c09d896d00260eac90b822f0616000c09384b30f421e6c36490531f162df41e88b4e804f012c0048057004d014e88b803b80120ce42c982eb0d0607dc05c832c804f0174004805901da182c025805300661a0c01388fb22264164061813b0a3d009e34d895d03f6009c02d803b1d2a0544774405d86f2070202cc0090b26012e004869b001249440048015003e0d7c350805300661a0c2d4816b04a6106c08680030ce6012c02c895d03ce0172025c009006616a420a840f0d060de416c80d701a6012c35b8fff0b0e188c8ee830f09c2144202ec00104122df40978b7680b328a46698b790dae32a200ac00900b2005417691e91faa0044341805d0cce014486a85b90af2226c04c405d801247a47ea868302450046008800880b70aec1588b1680a7014c55c8059a4a20022029c009154a131c2d0800306522ada026ca110412271a019c0090d3600ca025c6830a2900e63058008806f0f0c01081c5250500d617581c9232204da019c009006618ec75e85290b46131a019c0090066165c2d18053006a05641a640358aba0022019c0090b4600e2018c3ed21a6184408f83ed0ec24aa471d8593006100b601a802d006500d601a80190e3500ce01b89e713b200cc00f80090d06130c003815513c2) (ReplayFast.packedGroup 0 0x9000201040019117000200242618003000a0bac341803b003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30736 : (runProg 6 (evenMask 217) (s30736,get4 s30736 0) p30736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h95 h106 h107 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u38 (R u14 Z2368 14) 38) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s30736 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R Z4842 u76 76),Z917,Z917⟩,⟨(R u108 Z1849 108),Z5594,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2828,Z6977,Z2828,Z2828⟩⟩,⟨⟨(R Z190 u84 84),(R Z4136 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1121,(R Z5124 u84 84),Z1121,Z1121⟩,⟨Z2061,(R Z5765 u106 106),Z2061,Z2061⟩,⟨(R u57 Z3034 57),Z7199,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4404,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 Z1328 90),(R Z5269 u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2406,(R Z6195 u28 28),Z2406,Z2406⟩,⟨Z3451,Z7480,Z3451,Z3451⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z4668,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5494,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u116 Z2646 116),Z6834,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3658,Z7834,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z4879 u76 76),Z971,Z971⟩,⟨(R u38 Z1876 38),Z5632,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u127 Z2865 127),Z7048,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4178 u84 84),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u7 Z1149 7),(R (R Z5155 u84 84) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),(R Z5791 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7252 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4475 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6720,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3512,(R Z7530 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4756 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z5519,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2706 116),Z6887,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3939 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1051,(R Z4899 u76 76),Z1051,Z1051⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5667 u106 106),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u116 Z2916 116),Z7079,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4236,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z5180 u84 84),Z1203,Z1203⟩,⟨(R Z2212 u44 44),Z5824,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3321,Z7309,Z3321,Z3321⟩⟩,⟨⟨Z531,(R Z4560 u106 106),Z531,Z531⟩,⟨Z1447,Z5437,Z1447,Z1447⟩,⟨(R u121 Z2535 121),Z6743,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3548,Z7605,Z3548,Z3548⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4782 u76 76),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1754,(R Z5548 u106 106),Z1754,Z1754⟩,⟨Z2748,Z6906,Z2748,Z2748⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5098 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5690,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z7147,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4346,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1234 u84 84),Z5227,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2323,Z5860,Z2323,Z2323⟩,⟨Z3385,Z7404,Z3385,Z3385⟩⟩,⟨⟨Z618,(R Z4603 u107 107),Z618,Z618⟩,⟨(R u62 Z1509 62),(R Z5469 u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u116 Z2590 116),Z6785,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3612,(R (R Z7735 u28 28) u95 95),Z3612,Z3612⟩⟩,⟨⟨(R u65 Z853 65),(R Z4820 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1797,Z5569,Z1797,Z1797⟩,⟨(R u62 Z2781 62),(R Z6936 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,(R Z4846 u76 76),Z926,Z926⟩,⟨(R u116 Z1854 116),(R Z5610 u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2850 u63 63),(R Z6995 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4144 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5130 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2075,(R Z5770 u106 106),Z2075,Z2075⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7210,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4416,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5274 u106 106),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2425 u63 63),Z6271,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3469,Z7501,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),Z4686,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5499,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2651,(R Z6843 u28 28),Z2651,Z2651⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4884 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1914,Z5636,Z1914,Z1914⟩,⟨Z2874,Z7055,Z2874,Z2874⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4194,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1167 71),(R (R Z5160 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R Z5797 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3192 62),Z7266,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z444,Z4484,Z444,Z444⟩,⟨Z1387,Z5308,Z1387,Z1387⟩,⟨(R u108 Z2485 108),Z6726,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3521,Z7572,Z3521,Z3521⟩⟩,⟨⟨Z758,(R (R Z4761 u76 76) u84 84),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5525,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z6891 u28 28),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3984 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1064,(R Z5061 u84 84),Z1064,Z1064⟩,⟨(R u7 Z1986 7),(R Z5672 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2928 u128 128),Z7090,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4314,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5185 u84 84),Z1210,Z1210⟩,⟨(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),Z5830,(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108)⟩,⟨Z3335,(R Z7322 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4571 u106 106),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1461,(R Z5444 u106 106),Z1461,Z1461⟩,⟨(R u121 Z2544 121),(R Z6754 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,(R Z7647 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z811,(R (R Z4804 u76 76) u107 107),Z811,Z811⟩,⟨(R Z1762 u106 106),(R Z5553 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2758,Z6912,Z2758,Z2758⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1100,(R (R Z5105 u84 84) u106 106),Z1100,Z1100⟩,⟨(R u71 Z2022 71),Z5696,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7158,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4354,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1254 57),Z5232,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,Z5957,Z2334,Z2334⟩,⟨Z3401,(R Z7434 u28 28),Z3401,Z3401⟩⟩,⟨⟨(R Z647 u78 78),(R Z4612 u107 107),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5474 u107 107),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2613,Z6794,Z2613,Z2613⟩,⟨Z3616,(R Z7745 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z868,(R Z4824 u76 76),Z868,Z868⟩,⟨(R Z1816 u107 107),Z5574,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6947,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R (R Z4863 u76 76) u106 106),Z943,Z943⟩,⟨(R u108 Z1859 108),(R Z5617 u107 107),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2855,Z7011,Z2855,Z2855⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4156 u84 84) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5135 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u102 102),(R Z5777 u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7227,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z410,(R Z4434 u107 107),Z410,Z410⟩,⟨Z1358,(R Z5283 u107 107),Z1358,Z1358⟩,⟨(R u127 Z2435 127),Z6329,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3498,(R Z7512 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),Z4699,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5504,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2693 116),Z6857,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,(R Z4889 u76 76),Z1025,Z1025⟩,⟨(R Z1922 u102 102),Z5641,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7061,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4214 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1193,(R Z5166 u84 84),Z1193,Z1193⟩,⟨(R Z2161 u46 46),(R Z5807 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 Z3254 127),Z7293,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z496,Z4494,Z496,Z496⟩,⟨Z1391,(R Z5421 u106 106),Z1391,Z1391⟩,⟨(R u108 Z2493 108),Z6734,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3527,Z7582,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4765 u76 76) u84 84),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1720,Z5529,Z1720,Z1720⟩,⟨Z2719,Z6895,Z2719,Z2719⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3996 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1073,(R Z5069 u84 84),Z1073,Z1073⟩,⟨(R u7 Z1993 7),(R Z5677 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7102,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4330 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,Z5209,Z1223,Z1223⟩,⟨Z2295,Z5841,Z2295,Z2295⟩,⟨Z3351,Z7338,Z3351,Z3351⟩⟩,⟨⟨Z551,(R Z4582 u106 106),Z551,Z551⟩,⟨Z1472,Z5448,Z1472,Z1472⟩,⟨Z2556,Z6761,Z2556,Z2556⟩,⟨Z3593,(R (R Z7688 u28 28) u95 95),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z825 1),(R Z4810 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,Z5559,Z1767,Z1767⟩,⟨(R Z2767 u125 125),Z6921,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3780⟩⟩,⟨⟨⟨Z158,(R Z4036 u76 76),Z158,Z158⟩,⟨Z1105,(R Z5109 u84 84),Z1105,Z1105⟩,⟨Z2038,Z5703,Z2038,Z2038⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7175,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4362,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5244,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2344 u125 125),Z6031,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,(R Z7446 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u14 Z653 14),Z4631,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1574,(R Z5479 u107 107),Z1574,Z1574⟩,⟨Z2633,(R Z6808 u28 28),Z2633,Z2633⟩,⟨Z3642,(R Z7753 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z883,(R Z4831 u76 76),Z883,Z883⟩,⟨Z1822,Z5581,Z1822,Z1822⟩,⟨(R u126 Z2803 126),Z6953,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R Z4869 u76 76) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1863 116),(R Z5622 u107 107),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u127 Z2860 127),Z7040,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z247,(R Z4168 u84 84),Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R Z5151 u84 84) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5784 u106 106),Z2083,Z2083⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z7248 u28 28) u95 95),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4458,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5296,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2463,(R Z6539 u28 28),Z2463,Z2463⟩,⟨Z3505,(R (R Z7522 u28 28) u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z723 7),Z4716,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z5513,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2698 116),Z6869,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3902 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1041,(R Z4894 u76 76),Z1041,Z1041⟩,⟨(R u38 Z1930 38),(R (R Z5663 u106 106) u107 107),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u116 Z2905 116),(R Z7073 u95 95),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4224,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1198,(R Z5173 u84 84),Z1198,Z1198⟩,⟨Z2206,(R Z5812 u107 107),Z2206,Z2206⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z7298 u95 95),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z514,Z4508,Z514,Z514⟩,⟨(R u90 Z1424 90),Z5426,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u57 Z2509 57),(R Z6739 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,(R Z7591 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z794,(R Z4772 u76 76),Z794,Z794⟩,⟨(R u38 Z1729 38),(R Z5544 u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2740,Z6901,Z2740,Z2740⟩,Z3754⟩⟩,⟨⟨⟨Z88,(R (R Z4012 u76 76) u106 106),Z88,Z88⟩,⟨Z1077,(R (R Z5092 u84 84) u106 106),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z5683,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2944 57),(R Z7132 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4338,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),Z5219,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2318 u46 46),Z5850,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3357,(R Z7359 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4594 u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5452,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R Z2584 u52 52),(R Z6769 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3606,(R Z7694 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4816 u76 76) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5564,Z1787,Z1787⟩,⟨Z2772,Z6926,Z2772,Z2772⟩,Z3786⟩⟩,⟨⟨⟨Z163,(R Z4124 u84 84),Z163,Z163⟩,⟨Z1112,(R Z5113 u84 84),Z1112,Z1112⟩,⟨(R u38 Z2046 38),(R (R Z5758 u106 106) u107 107),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u57 Z3021 57),(R Z7179 u95 95),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4384 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),Z5250,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2377 126),Z6103,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3443,Z7462,Z3443,Z3443⟩⟩,⟨⟨(R u14 Z658 14),Z4652,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1606,Z5489,Z1606,Z1606⟩,⟨(R u116 Z2642 116),Z6818,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3649,Z7798,Z3649,Z3649⟩⟩,⟨⟨(R u90 Z907 90),(R Z4836 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5589 u107 107),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 Z2816 126),Z6965,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z919,(R Z4843 u76 76),Z919,Z919⟩,⟨(R u116 Z1850 116),Z5595,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2832,(R Z6982 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4138 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5125 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2062,(R Z5766 u106 106),Z2062,Z2062⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7203,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4406,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5270 u106 106),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2408,Z6203,Z2408,Z2408⟩,⟨Z3454,Z7489,Z3454,Z3454⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z4675,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5495,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2647 116),(R (R Z6839 u28 28) u95 95),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z4880 u76 76),Z973,Z973⟩,⟨(R u38 Z1879 38),Z5633,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2866 127),Z7050,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R Z4180 u84 84),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u71 Z1158 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5792 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3181 62),(R Z7254 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4476 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1376,Z5304,Z1376,Z1376⟩,⟨(R u108 Z2481 108),Z6723,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3515,Z7547,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4758 u76 76) u84 84) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z5522 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2709 116),Z6888,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3978 u76 76) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,(R Z4901 u76 76),Z1053,Z1053⟩,⟨Z1977,(R Z5668 u106 106),Z1977,Z1977⟩,⟨(R u116 Z2917 116),Z7082,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4240,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1205,(R Z5181 u84 84),Z1205,Z1205⟩,⟨(R u108 Z2285 108),Z5825,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3322,(R Z7310 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z540 u76 76),(R Z4564 u106 106),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1453,Z5438,Z1453,Z1453⟩,⟨(R u121 Z2538 121),Z6745,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z7607,Z3550,Z3550⟩⟩,⟨⟨(R Z808 u78 78),(R Z4799 u76 76),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5549 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2749,(R Z6907 u28 28),Z2749,Z2749⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4024 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1090,(R Z5099 u84 84),Z1090,Z1090⟩,⟨(R u71 Z2018 71),Z5693,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z7149,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4348,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5229,Z1235,Z1235⟩,⟨Z2325,Z5864,Z2325,Z2325⟩,⟨Z3386,(R Z7413 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z625,(R Z4604 u107 107),Z625,Z625⟩,⟨(R u62 (R u14 Z1510 14) 62),(R Z5470 u106 106),(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u116 Z2599 116),Z6786,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3613,(R Z7741 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R Z4821 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),Z5570,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2783 62),(R Z6937 u95 95),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z938,(R Z4847 u76 76),Z938,Z938⟩,⟨(R u108 Z1855 108),(R Z5611 u106 106),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2851 u63 63),(R Z6996 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4150 u84 84) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5131 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2076,(R Z5771 u106 106),Z2076,Z2076⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7216,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4422,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5275 u106 106),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2426 u63 63),Z6307,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3471,(R Z7503 u95 95),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),Z4688,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5500,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2656,(R Z6845 u28 28),Z2656,Z2656⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4885 u76 76),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1919 u102 102),Z5638,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2878,Z7056,Z2878,Z2878⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4196,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1171 71),(R (R Z5161 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5802 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7267,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4486,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1388 u95 95),Z5310,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u108 Z2487 108),Z6731,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3522,Z7573,Z3522,Z3522⟩⟩,⟨⟨Z765,(R (R Z4762 u76 76) u84 84),Z765,Z765⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6892 u95 95),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1067,(R (R Z5063 u84 84) u106 106),Z1067,Z1067⟩,⟨(R u7 Z1987 7),(R Z5674 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2937 57),Z7096,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4316,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R Z5187 u84 84),Z1212,Z1212⟩,⟨(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),Z5833,(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108)⟩,⟨Z3337,Z7332,Z3337,Z3337⟩⟩,⟨⟨(R Z545 u107 107),(R Z4576 u106 106),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1464,(R Z5445 u107 107),Z1464,Z1464⟩,⟨(R u121 Z2547 121),Z6756,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z7649 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R Z4806 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5555 u107 107),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2761,Z6918,Z2761,Z2761⟩,Z3775⟩⟩,⟨⟨⟨Z141,(R Z4031 u76 76),Z141,Z141⟩,⟨Z1101,(R (R Z5106 u84 84) u107 107),Z1101,Z1101⟩,⟨(R u71 Z2023 71),Z5698,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7164,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4356,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5233,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2336,Z5959,Z2336,Z2336⟩,⟨Z3422,Z7437,Z3422,Z3422⟩⟩,⟨⟨(R Z649 u78 78),(R Z4614 u107 107),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1554,(R Z5476 u107 107),Z1554,Z1554⟩,⟨Z2625,Z6795,Z2625,Z2625⟩,⟨Z3617,(R Z7747 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z871,(R Z4826 u76 76),Z871,Z871⟩,⟨(R Z1817 u107 107),Z5575,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2790 62),(R Z6949 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,(R (R Z4864 u76 76) u106 106),Z956,Z956⟩,⟨(R u116 Z1860 116),(R Z5618 u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u127 Z2856 127),Z7017,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4160 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u102 102),(R Z5779 u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7228 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4446,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,Z5289,Z1359,Z1359⟩,⟨(R u127 Z2437 127),Z6405,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3500,(R Z7513 u95 95),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),Z4700,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),Z5506,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2694 116),Z6858,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1028,(R Z4890 u76 76),Z1028,Z1028⟩,⟨Z1923,Z5645,Z1923,Z1923⟩,⟨(R Z2902 u64 64),Z7068,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4216 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1194,(R Z5169 u84 84),Z1194,Z1194⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5808 u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7294,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z499,Z4495,Z499,Z499⟩,⟨(R Z1392 u95 95),(R Z5422 u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u108 Z2498 108),Z6735,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3528,(R (R Z7588 u28 28) u95 95),Z3528,Z3528⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z4766 u76 76) u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u38 Z1723 38),Z5530,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2731,Z6896,Z2731,Z2731⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3998 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1074,(R Z5070 u84 84),Z1074,Z1074⟩,⟨(R u7 Z1995 7),Z5680,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z7107,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4332 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,(R Z5212 u106 106),Z1224,Z1224⟩,⟨Z2310,Z5844,Z2310,Z2310⟩,⟨Z3352,Z7342,Z3352,Z3352⟩⟩,⟨⟨Z557,(R Z4584 u106 106),Z557,Z557⟩,⟨Z1490,Z5449,Z1490,Z1490⟩,⟨Z2560,Z6764,Z2560,Z2560⟩,⟨Z3594,(R Z7689 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z827 1),(R Z4811 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1770,Z5560,Z1770,Z1770⟩,⟨(R Z2769 u125 125),(R Z6922 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3782⟩⟩,⟨⟨⟨Z160,(R Z4038 u76 76),Z160,Z160⟩,⟨Z1106,(R Z5110 u84 84),Z1106,Z1106⟩,⟨(R u38 Z2041 38),(R (R Z5755 u106 106) u107 107),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7176,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4364,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),Z5245,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2345 u125 125),Z6051,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,(R Z7448 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z654 14),Z4636,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1577 u63 63),Z5484,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2634 u52 52),Z6810,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3644,(R Z7754 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z887,(R Z4832 u76 76),Z887,Z887⟩,⟨Z1825,Z5582,Z1825,Z1825⟩,⟨(R u126 Z2807 126),Z6959,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R (R Z4872 u76 76) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5623 u107 107),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u127 Z2862 127),Z7042,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4171 u84 84),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u7 Z1145 7),(R (R Z5152 u84 84) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5786 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7249 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4462,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5299,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6713,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3506,(R Z7523 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z725 7),Z4724,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5514,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2700 116),Z6884,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3903 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z4895 u76 76),Z1044,Z1044⟩,⟨(R u38 Z1931 38),(R Z5664 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u116 Z2910 116),Z7075,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4228,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1200,(R Z5175 u84 84),Z1200,Z1200⟩,⟨Z2207,(R Z5814 u107 107),Z2207,Z2207⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),Z7300,(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨Z515,(R (R Z4554 u106 106) u107 107),Z515,Z515⟩,⟨Z1427,Z5427,Z1427,Z1427⟩,⟨(R u57 Z2512 57),Z6740,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z7592 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z804,(R Z4778 u76 76),Z804,Z804⟩,⟨(R u38 Z1731 38),(R Z5545 u106 106),(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨Z2741,Z6902,Z2741,Z2741⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4014 u76 76) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1078,(R Z5095 u84 84),Z1078,Z1078⟩,⟨(R u71 Z2010 71),Z5684,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),(R Z7134 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4340,Z334,Z334⟩,⟨(R Z1231 u84 84),Z5220,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2319 u46 46),Z5855,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3359,Z7372,Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z4596 u107 107),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5466 u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2585,(R Z6770 u95 95),Z2585,Z2585⟩,⟨Z3609,(R Z7698 u95 95),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4817 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5566,Z1788,Z1788⟩,⟨(R u62 Z2774 62),Z6932,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3787⟩⟩,⟨⟨⟨Z164,(R Z4130 u84 84),Z164,Z164⟩,⟨Z1114,(R Z5115 u84 84),Z1114,Z1114⟩,⟨Z2047,(R (R Z5759 u106 106) u107 107),Z2047,Z2047⟩,⟨(R u57 Z3022 57),Z7182,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4388 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1316 90),Z5254,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6149,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨Z3445,Z7463,Z3445,Z3445⟩⟩,⟨⟨(R u14 Z663 14),Z4654,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1608,Z5490,Z1608,Z1608⟩,⟨(R u116 Z2643 116),Z6821,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3651,Z7818,Z3651,Z3651⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4839 u76 76) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1845,Z5590,Z1845,Z1845⟩,⟨(R Z2821 u102 102),Z6971,(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3832,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z921,(R Z4844 u76 76),Z921,Z921⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5608 u106 106) u107 107),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2848,(R Z6983 u95 95),Z2848,Z2848⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4142 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z5128 u84 84) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2073,(R Z5768 u106 106),Z2073,Z2073⟩,⟨(R u121 Z3046 121),Z7204,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z386,Z4408,Z386,Z386⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5271 u106 106),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2414,Z6209,Z2414,Z2414⟩,⟨Z3456,(R Z7491 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z4680,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5496,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u116 Z2648 116),(R Z6840 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z976,(R Z4881 u76 76),Z976,Z976⟩,⟨Z1888,Z5634,Z1888,Z1888⟩,⟨(R u127 Z2868 127),Z7053,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z285,(R Z4182 u84 84),Z285,Z285⟩,⟨(R u71 Z1161 71),(R (R Z5158 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),(R Z5793 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u62 Z3183 62),(R Z7256 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z436,(R Z4478 u107 107),Z436,Z436⟩,⟨Z1377,Z5305,Z1377,Z1377⟩,⟨Z2482,Z6724,Z2482,Z2482⟩,⟨Z3517,Z7567,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5523 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2713 116),Z6889,(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3980 u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1056,(R Z5058 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1981 7),(R Z5669 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2920,Z7084,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z322 71),Z4244,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1206,(R Z5183 u84 84),Z1206,Z1206⟩,⟨(R u108 (R (R Z2289 u106 106) u107 107) 108),Z5826,(R u108 (R (R Z2289 u106 106) u107 107) 108),(R u108 (R (R Z2289 u106 106) u107 107) 108)⟩,⟨Z3326,(R Z7311 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4566 u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1455,Z5439,Z1455,Z1455⟩,⟨(R u121 Z2541 121),Z6748,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z7613,Z3572,Z3572⟩⟩,⟨⟨(R Z809 u76 76),(R Z4801 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5551 u107 107),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2755,Z6909,Z2755,Z2755⟩,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1098,(R Z5100 u84 84),Z1098,Z1098⟩,⟨(R u71 Z2019 71),Z5694,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z7153,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4350,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z5230,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2330,Z5866,Z2330,Z2330⟩,⟨Z3388,Z7416,Z3388,Z3388⟩⟩,⟨⟨Z644,(R Z4608 u107 107),Z644,Z644⟩,⟨(R u62 Z1515 62),(R Z5471 u106 106),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u116 Z2602 116),Z6788,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3614,(R Z7742 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),(R Z4822 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,Z5572,Z1814,Z1814⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6939,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z940,(R (R Z4861 u76 76) u106 106),Z940,Z940⟩,⟨(R u116 Z1856 116),(R Z5613 u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2852,(R Z6998 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4152 u84 84) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5132 u84 84),Z1129,Z1129⟩,⟨(R Z2077 u102 102),(R Z5772 u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u121 Z3059 121),(R Z7217 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4423,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1341,(R Z5277 u107 107),Z1341,Z1341⟩,⟨(R u127 Z2430 127),(R Z6309 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3472,Z7506,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),Z4695,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5501,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2658,(R Z6847 u28 28),Z2658,Z2658⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4886 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1920 u102 102),Z5639,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2888,(R Z7058 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4200,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z5162 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5803 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3207 126),Z7273,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z4488,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨(R Z1389 u95 95),Z5418,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2489,Z6732,Z2489,Z2489⟩,⟨Z3524,(R Z7578 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z4763 u76 76) u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u38 Z1713 38),Z5527,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6893,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3992 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R (R Z5064 u84 84) u107 107),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z5675 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),(R Z7097 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4318,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R Z5188 u84 84),Z1217,Z1217⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5835,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3339,(R Z7334 u95 95),Z3339,Z3339⟩⟩,⟨⟨Z547,(R Z4580 u106 106),Z547,Z547⟩,⟨Z1469,Z5446,Z1469,Z1469⟩,⟨(R u121 Z2548 121),Z6757,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7662,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R Z4807 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5556 u107 107),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2764,Z6919,Z2764,Z2764⟩,Z3776⟩⟩,⟨⟨⟨Z155,(R Z4032 u76 76),Z155,Z155⟩,⟨Z1102,(R Z5107 u84 84),Z1102,Z1102⟩,⟨Z2024,Z5699,Z2024,Z2024⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7173,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4358,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5235,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2339,(R Z5991 u28 28),Z2339,Z2339⟩,⟨Z3425,(R (R Z7444 u28 28) u95 95),Z3425,Z3425⟩⟩,⟨⟨(R Z650 u78 78),(R Z4616 u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1556,(R Z5477 u107 107),Z1556,Z1556⟩,⟨Z2629,(R Z6796 u28 28),Z2629,Z2629⟩,⟨Z3619,(R Z7749 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z877,(R (R Z4828 u76 76) u106 106),Z877,Z877⟩,⟨Z1818,Z5577,Z1818,Z1818⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6950 u95 95),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R (R Z4865 u76 76) u106 106),Z958,Z958⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5619 u107 107),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2858,Z7037,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5149 u84 84) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2081,(R Z5781 u106 106),Z2081,Z2081⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7238 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4450,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),Z5290,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2449 u107 107),(R Z6493 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,Z7516,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),Z4703,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5509,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2695 116),Z6862,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3691⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z1032,(R Z4891 u76 76),Z1032,Z1032⟩,⟨(R u38 Z1925 38),Z5648,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7070,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4218 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1195,(R Z5170 u84 84),Z1195,Z1195⟩,⟨Z2200,(R Z5809 u107 107),Z2200,Z2200⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),Z7295,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z503,Z4504,Z503,Z503⟩,⟨(R Z1393 u95 95),Z5424,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2504 u128 128),Z6737,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3530,(R Z7589 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z777,(R Z4769 u76 76),Z777,Z777⟩,⟨(R u38 Z1724 38),(R (R Z5542 u106 106) u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2735,Z6898,Z2735,Z2735⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4002 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1075,(R Z5071 u84 84),Z1075,Z1075⟩,⟨(R u7 Z1996 7),Z5681,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),Z7121,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4334 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,Z5214,Z1228,Z1228⟩,⟨Z2313,Z5845,Z2313,Z2313⟩,⟨Z3353,(R Z7343 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4590 u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5450,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R Z2581 u52 52),Z6766,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3595,(R Z7690 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z840 65),(R Z4813 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z5562,Z1773,Z1773⟩,⟨(R Z2770 u125 125),(R Z6923 u95 95),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3783⟩⟩,⟨⟨⟨Z161,(R Z4042 u76 76),Z161,Z161⟩,⟨Z1108,(R Z5111 u84 84),Z1108,Z1108⟩,⟨(R u38 Z2042 38),(R (R Z5756 u106 106) u107 107),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z3018,Z7177,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),Z4374,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5248 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2346 u125 125),Z6053,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3437,(R Z7454 u95 95),Z3437,Z3437⟩⟩,⟨⟨(R u14 Z655 14),Z4640,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R Z1578 u63 63),Z5486,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2635 u52 52),Z6811,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,(R Z7760 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u90 Z895 90),(R Z4834 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1831,Z5584,Z1831,Z1831⟩,⟨(R u126 Z2809 126),(R Z6961 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R (R Z4874 u76 76) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z5626,Z1871,Z1871⟩,⟨Z2863,(R Z7043 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u38 Z263 38),(R Z4172 u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u7 Z1146 7),(R (R Z5153 u84 84) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5789 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7250 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4473 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),Z5300,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6717,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3509,(R Z7525 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4754 u76 76) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5515,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2703 116),Z6885,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3915,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z4896 u76 76),Z1046,Z1046⟩,⟨(R u38 Z1937 38),(R Z5665 u106 106),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u116 Z2911 116),Z7076,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4232,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1201,(R Z5176 u84 84),Z1201,Z1201⟩,⟨Z2209,Z5820,Z2209,Z2209⟩,⟨Z3318,Z7307,Z3318,Z3318⟩⟩,⟨⟨Z518,(R (R Z4556 u106 106) u107 107),Z518,Z518⟩,⟨(R u90 Z1433 90),Z5429,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u57 Z2516 57),Z6741,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3546,(R Z7594 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4780 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1732,(R Z5546 u106 106),Z1732,Z1732⟩,⟨Z2743,Z6903,Z2743,Z2743⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4016 u76 76) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5096 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z5685,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),(R Z7140 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1232,Z5222,Z1232,Z1232⟩,⟨(R Z2320 u46 46),Z5857,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3382,Z7378,Z3382,Z3382⟩⟩,⟨⟨(R u14 Z609 14),(R Z4600 u107 107),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5467 u106 106),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2586 u52 52),Z6781,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3610,Z7713,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z4818 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1790,Z5567,Z1790,Z1790⟩,⟨(R u62 Z2777 62),Z6933,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3789⟩⟩,⟨⟨⟨Z166,(R Z4131 u84 84),Z166,Z166⟩,⟨Z1115,(R Z5120 u84 84),Z1115,Z1115⟩,⟨Z2050,(R Z5762 u106 106),Z2050,Z2050⟩,⟨(R u57 Z3032 57),(R Z7192 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4400,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1317 90),Z5255,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2401,Z6151,Z2401,Z2401⟩,⟨Z3446,Z7469,Z3446,Z3446⟩⟩,⟨⟨(R u14 Z664 14),Z4655,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1614,Z5491,Z1614,Z1614⟩,⟨(R u116 Z2644 116),(R Z6829 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3653,Z7820,Z3653,Z3653⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4840 u76 76) u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 Z1846 108),Z5592,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z922,(R Z4845 u76 76),Z922,Z922⟩,⟨(R u108 Z1853 108),(R Z5609 u106 106),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2849 u63 63),(R Z6993 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z194,(R Z4143 u84 84),Z194,Z194⟩,⟨(R Z1126 u94 94),(R (R Z5129 u84 84) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2074,(R Z5769 u106 106),Z2074,Z2074⟩,⟨(R u121 Z3048 121),(R Z7205 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4412,Z387,Z387⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5273 u106 106),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2423,Z6269,Z2423,Z2423⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩,⟨⟨Z705,Z4684,Z705,Z705⟩,⟨Z1649,Z5497,Z1649,Z1649⟩,⟨(R u116 Z2649 116),(R Z6841 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z4883 u76 76),Z982,Z982⟩,⟨Z1897,Z5635,Z1897,Z1897⟩,⟨(R u127 Z2869 127),Z7054,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4184 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1165 71),(R (R Z5159 u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z5794 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3190 62),(R Z7258 u95 95),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z440,(R Z4480 u107 107),Z440,Z440⟩,⟨Z1381,Z5307,Z1381,Z1381⟩,⟨Z2484,Z6725,Z2484,Z2484⟩,⟨Z3519,(R Z7568 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4760 u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5524,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6890,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3982 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1058,(R Z5059 u84 84),Z1058,Z1058⟩,⟨(R u7 Z1984 7),(R Z5670 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2923 116),Z7088,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4248,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1207,(R Z5184 u84 84),Z1207,Z1207⟩,⟨(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),Z5828,(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108)⟩,⟨Z3328,Z7320,Z3328,Z3328⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4568 u106 106),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1458,Z5441,Z1458,Z1458⟩,⟨(R u121 Z2542 121),Z6751,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R Z7644 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4803 u76 76) u106 106),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R Z1761 u102 102),(R Z5552 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2757,Z6911,Z2757,Z2757⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4028 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1099,(R Z5103 u84 84),Z1099,Z1099⟩,⟨(R u71 Z2021 71),Z5695,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7155,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4352,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1251 57),Z5231,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2332,Z5869,Z2332,Z2332⟩,⟨Z3390,Z7427,Z3390,Z3390⟩⟩,⟨⟨(R Z646 u78 78),(R Z4610 u107 107),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R Z5473 u107 107),(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R Z2611 u122 122),Z6790,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3615,(R Z7743 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z864,(R Z4823 u76 76),Z864,Z864⟩,⟨(R Z1815 u107 107),Z5573,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2787 62),Z6940,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z942,(R (R Z4862 u76 76) u106 106),Z942,Z942⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5615 u106 106),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u127 Z2853 127),Z7009,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5134 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u102 102),(R Z5775 u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3071,Z7222,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z402 1),(R Z4430 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1352,(R Z5282 u107 107),Z1352,Z1352⟩,⟨Z2431,(R Z6311 u28 28),Z2431,Z2431⟩,⟨Z3495,Z7511,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z714 7),Z4698,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5503,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2665,Z6856,Z2665,Z2665⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z4887 u76 76),Z1023,Z1023⟩,⟨(R Z1921 u102 102),Z5640,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7059 u95 95),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4208,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,(R (R Z5163 u84 84) u107 107),Z1182,Z1182⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5805 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7278,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z493,Z4492,Z493,Z493⟩,⟨(R Z1390 u95 95),Z5419,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u108 Z2491 108),Z6733,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3525,Z7581,Z3525,Z3525⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z4764 u76 76) u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u38 Z1718 38),Z5528,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6894,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3994 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1072,(R Z5068 u84 84),Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R Z5676 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7100,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4322,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5190 u84 84),Z1222,Z1222⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5838,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨Z3341,Z7337,Z3341,Z3341⟩⟩,⟨⟨Z548,(R Z4581 u106 106),Z548,Z548⟩,⟨Z1470,Z5447,Z1470,Z1470⟩,⟨(R u121 Z2550 121),Z6759,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3591,Z7668,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),(R Z4809 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5557 u107 107),Z1765,Z1765⟩,⟨(R Z2766 u125 125),Z6920,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3778⟩⟩,⟨⟨⟨Z156,(R Z4034 u76 76),Z156,Z156⟩,⟨Z1103,(R Z5108 u84 84),Z1103,Z1103⟩,⟨Z2030,Z5702,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7174,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4360,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5241,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2342 u125 125),Z6029,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,(R Z7445 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z651,Z4628,Z651,Z651⟩,⟨Z1564,(R Z5478 u107 107),Z1564,Z1564⟩,⟨Z2632,Z6806,Z2632,Z2632⟩,⟨Z3620,(R Z7751 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z880,(R (R Z4829 u76 76) u107 107),Z880,Z880⟩,⟨Z1819,Z5579,Z1819,Z1819⟩,⟨(R u126 Z2800 126),Z6951,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z4866 u76 76) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z1862 108),(R Z5621 u107 107),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u127 Z2859 127),Z7038,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4164 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5150 u84 84) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u102 102),(R Z5783 u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7240,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4454,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5295,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z6495 u28 28),Z2454,Z2454⟩,⟨Z3503,Z7519,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z722 7),Z4712,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1675 1),(R Z5511 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2697 116),Z6864,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3895 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z4892 u76 76),Z1038,Z1038⟩,⟨(R u38 Z1928 38),Z5650,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7072 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4220 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,(R Z5172 u84 84),Z1197,Z1197⟩,⟨Z2204,(R Z5811 u107 107),Z2204,Z2204⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z7297 u28 28),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z512,Z4506,Z512,Z512⟩,⟨(R u90 Z1421 90),Z5425,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2507,(R Z6738 u28 28),Z2507,Z2507⟩,⟨Z3531,(R Z7590 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z783,(R Z4771 u76 76),Z783,Z783⟩,⟨Z1726,(R Z5543 u106 106),Z1726,Z1726⟩,⟨Z2738,Z6900,Z2738,Z2738⟩,Z3753⟩⟩,⟨⟨⟨Z87,(R (R Z4010 u76 76) u106 106),Z87,Z87⟩,⟨Z1076,(R Z5088 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5682,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R Z7129 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4336 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z5218,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2316 u46 46),Z5848,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3355,(R Z7354 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4592 u107 107),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5451,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R Z2582 u52 52),Z6767,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3596,(R Z7692 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z843 65),(R Z4814 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z5563,Z1779,Z1779⟩,⟨(R Z2771 u125 125),Z6925,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3784⟩⟩,⟨⟨⟨Z162,(R Z4044 u76 76),Z162,Z162⟩,⟨Z1109,(R Z5112 u84 84),Z1109,Z1109⟩,⟨(R u38 Z2044 38),(R (R Z5757 u106 106) u107 107),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u57 Z3020 57),(R Z7178 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4381 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5249 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u125 125),Z6059,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3439,Z7461,Z3439,Z3439⟩⟩,⟨⟨(R u14 Z657 14),Z4644,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1579 u63 63),Z5488,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u116 Z2640 116),Z6813,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3647,(R Z7777 u95 95),Z3647,Z3647⟩⟩,⟨⟨(R u90 Z899 90),(R Z4835 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5588 u106 106),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 Z2813 126),Z6963,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z4877 u76 76),Z969,Z969⟩,⟨(R u38 Z1873 38),Z5630,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2864,Z7046,Z2864,Z2864⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),(R Z4176 u84 84),(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R u7 Z1148 7),(R (R Z5154 u84 84) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R Z5790 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7251 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4474 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z5301,Z1369,Z1369⟩,⟨(R (R Z2478 u46 46) u64 64),Z6719,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3510,(R Z7526 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4755 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z5518,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2704 116),Z6886,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3918,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R Z4898 u76 76),Z1049,Z1049⟩,⟨(R (R u38 Z1948 38) u46 46),(R Z5666 u106 106),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2914,Z7077,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z319 71),Z4235,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1202,(R Z5179 u84 84),Z1202,Z1202⟩,⟨(R Z2210 u44 44),Z5823,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3319,Z7308,Z3319,Z3319⟩⟩,⟨⟨Z519,(R Z4558 u106 106),Z519,Z519⟩,⟨(R (R Z1445 u76 76) u84 84),Z5436,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z2518 57),Z6742,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R Z7596 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4781 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1741,(R Z5547 u106 106),Z1741,Z1741⟩,⟨Z2744,Z6905,Z2744,Z2744⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4018 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5097 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2013 71),Z5689,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2948 57),Z7145,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4344,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1233 u84 84),(R Z5225 u106 106),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2321,Z5858,Z2321,Z2321⟩,⟨Z3384,Z7399,Z3384,Z3384⟩⟩,⟨⟨Z615,(R Z4602 u107 107),Z615,Z615⟩,⟨(R u62 Z1504 62),(R Z5468 u106 106),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u116 Z2589 116),(R Z6783 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3611,(R (R Z7734 u28 28) u95 95),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R Z4819 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5568,Z1791,Z1791⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6934,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3792⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4132 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1118,(R Z5123 u84 84),Z1118,Z1118⟩,⟨Z2055,(R Z5764 u106 106),Z2055,Z2055⟩,⟨(R u57 Z3033 57),Z7195,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4403,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1322 90),(R (R Z5268 u106 106) u107 107),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2402,(R Z6193 u28 28),Z2402,Z2402⟩,⟨Z3447,Z7476,Z3447,Z3447⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4660,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5492,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u116 Z2645 116),Z6831,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3656,Z7826,Z3656,Z3656⟩⟩,⟨⟨(R Z913 u84 84),(R Z4841 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1847 116),Z5593,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2826,Z6974,Z2826,Z2826⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30736 ok30736)
