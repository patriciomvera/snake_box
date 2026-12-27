import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s22503 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119858310889496) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1117018064799334464) (lf 1400875) (lf 1400875)) (lf 1695947) (lf 1153061708850118878)) (node (node (lf 1302673) (lf 1116994973712973882) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 1026943874973302874) (lf 12550824099) (lf 12550824099)) (lf 999920078253867210) (lf 3359031)) (node (node (lf 18143619768329) (lf 8043645206227906461748) (lf 18143619768329) (lf 18143619768329)) (node (lf 846779546229620890) (lf 7231790286609372577804) (lf 846779546229620890) (lf 846779546229620890)) (lf 1859779) (lf 3359103)) (node (node (lf 12953329809) (lf 9371900852629469298742) (lf 12953329809) (lf 12953329809)) (node (lf 14161584323) (lf 7453205266386399789082) (lf 14161584323) (lf 14161584323)) (lf 974899) (lf 981886979388424203))) (node (node (node (lf 1597603) (lf 1008911876090232856) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 126450683002952) (lf 792728653582860428) (lf 792728653582860428)) (lf 123159329734800) (lf 3514795)) (node (node (lf 3288604689) (lf 116561924161620) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 666609712007053320) (lf 34638307581975) (lf 34638307581975)) (lf 69825498701915) (lf 3178821)) (node (node (lf 8043618172539877081226) (lf 8043735278220454035508) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956087) (lf 828755799320117260) (lf 69823350956087) (lf 69823350956087)) (lf 15504007335) (lf 98967590363188)) (node (node (lf 12013887651) (lf 8265006138411358617658) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964839618) (lf 8560172040397571784730) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2040053) (lf 15301410827))) (node (node (node (lf 73735) (lf 1144034160575987736) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 125358554316884) (lf 16040468655) (lf 16040468655)) (lf 1531270608053633044) (lf 3326223)) (node (node (lf 14161191059) (lf 139649520484438) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 1044919782924828680) (lf 135802505322647) (lf 135802505322647)) (lf 1144037465621381278) (lf 3408215)) (node (node (lf 990895282853200012) (lf 9371981916323250487348) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 140200551866551) (lf 828750302298767380) (lf 140200551866551) (lf 140200551866551)) (lf 16040878251) (lf 15302230027)) (node (node (lf 15369281669) (lf 1026940574290886714) (lf 15369281669) (lf 15369281669)) (node (lf 12101532530700077006856) (lf 7453250307880231714852) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 17114783975) (lf 123151745466379))) (node (node (node (lf 1663115) (lf 1144013272942362676) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 1144030862041071700) (lf 106114751766673) (lf 106114751766673)) (lf 16644833492) (lf 3227941)) (node (node (lf 14295408773) (lf 819754093060210740) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 1044939574134423560) (lf 16711688377) (lf 16711688377)) (lf 123709890896033) (lf 3309935)) (node (node (lf 12819112095) (lf 100061330079798) (lf 12819112095) (lf 12819112095)) (node (lf 175926222913568) (lf 828750302432985110) (lf 175926222913568) (lf 175926222913568)) (lf 17114718415) (lf 1035926877187244043)) (node (node (lf 127005875298467) (lf 954868679890862144) (lf 127005875298467) (lf 127005875298467)) (node (lf 936861435992506508) (lf 1071984267011932264) (lf 936861435992506508) (lf 936861435992506508)) (lf 9445854497302812360888) (lf 126459138850827)))) (node (node (node (node (lf 286731) (lf 112162266054680) (lf 286731) (lf 286731)) (node (lf 102815948431523) (lf 119860458373192) (lf 102815948431523) (lf 102815948431523)) (lf 1958095) (lf 1148553160883421374)) (node (node (lf 1433739) (lf 105564659695680) (lf 1433739) (lf 1433739)) (node (lf 29140480991253) (lf 1144039664308437082) (lf 29140480991253) (lf 29140480991253)) (lf 15101305051) (lf 3359035)) (node (node (lf 50031738740763) (lf 954862082686779444) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 8559955859918876213260) (lf 12685107373) (lf 12685107373)) (lf 128108474179749) (lf 3506559)) (node (node (lf 1008911880453079184) (lf 1026940574022451254) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1859779) (lf 7010528444612839030810) (lf 1859779) (lf 1859779)) (lf 1666396739890462770) (lf 1116994971498381370))) (node (node (node (lf 1409359877) (lf 119852807815192) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 125358956036168) (lf 1433647) (lf 1433647)) (lf 6107619411) (lf 3211529)) (node (node (lf 14026940557) (lf 15302492332) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091763) (lf 999880487445102600) (lf 105015777091763) (lf 105015777091763)) (lf 69825364451407) (lf 3539273)) (node (node (lf 10403094669) (lf 125356405866548) (lf 10403094669) (lf 10403094669)) (node (lf 69823216672799) (lf 909828289194442764) (lf 69823216672799) (lf 69823216672799)) (lf 9076870068535266394278) (lf 102266125246522)) (node (node (lf 160531180961796) (lf 1035930175722291258) (lf 160531180961796) (lf 160531180961796)) (node (lf 1026937276964839556) (lf 828759099197227040) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8523817079) (lf 123158993305611))) (node (node (node (lf 9739988966106397196292) (lf 136354743648280) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226791) (lf 139651667968086) (lf 12819226791) (lf 12819226791)) (lf 14295916693) (lf 3277079)) (node (node (lf 12013756563) (lf 1117012565899018330) (lf 12013756563) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 999887084514967560) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 193520556818512) (lf 3440987)) (node (node (lf 2214846491) (lf 8043618185729653817398) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833759) (lf 7674593213570546450452) (lf 140200551833759) (lf 140200551833759)) (lf 15973761194) (lf 136350985707640)) (node (node (lf 8412526040113556504708) (lf 1117018064396681274) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 999900283755282474) (lf 120410416455883) (lf 120410416455883)) (lf 2039929) (lf 1008926169741606923))) (node (node (node (lf 112711552868493) (lf 954863188104085558) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 1144039663905783892) (lf 3691421747) (lf 3691421747)) (lf 1794139) (lf 3260711)) (node (node (lf 1237015) (lf 8043600170231632674868) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629402) (lf 1044946171204288520) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 141302345375905) (lf 3424627)) (node (node (lf 14966579355) (lf 1144014369366540342) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 855785094336987158) (lf 106115691389089) (lf 106115691389089)) (lf 1144045712428351662) (lf 837769590141796363)) (node (node (lf 12416589991) (lf 9371900858127027437632) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 8191291221909447508030) (lf 1695823) (lf 1695823)) (lf 1810621) (lf 136354743804024)))) (node (node (node (node (lf 1204357) (lf 1008906378532012056) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 139651667968072) (lf 12550791339) (lf 12550791339)) (lf 53331750363153) (lf 17249018081)) (node (node (lf 1695919) (lf 116559775957064) (lf 1695919) (lf 1695919)) (node (lf 169328347742228) (lf 1117018066946818144) (lf 169328347742228) (lf 169328347742228)) (lf 15101305045) (lf 3522875)) (node (node (lf 10671579283) (lf 1035926877187407924) (lf 10671579283) (lf 10671579283)) (node (lf 1581245) (lf 7010456379322219577356) (lf 1581245) (lf 1581245)) (lf 1099004218327990436) (lf 102258473893899)) (node (node (lf 2886000675) (lf 1035953270835429430) (lf 2886000675) (lf 2886000675)) (node (lf 1459205866317692932) (lf 7453277323980437848090) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 2007219) (lf 105562445103168))) (node (node (node (lf 2483200005) (lf 15302492184) (lf 2483200005) (lf 2483200005)) (node (lf 7449485359) (lf 1035951066443415624) (lf 7449485359) (lf 7449485359)) (lf 14295916739) (lf 3195149)) (node (node (lf 936845490254913676) (lf 981901278542774356) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015777091735) (lf 936831191234035720) (lf 105015777091735) (lf 105015777091735)) (lf 140202833862875) (lf 3490127)) (node (node (lf 10805747853) (lf 8486484157588052852788) (lf 10805747853) (lf 10805747853)) (node (lf 140200686117051) (lf 8191264172823892541452) (lf 140200686117051) (lf 140200686117051)) (lf 66527500755017) (lf 13691617291)) (node (node (lf 99517413499043) (lf 1008918479200059450) (lf 99517413499043) (lf 99517413499043)) (node (lf 1884354) (lf 936849888300892192) (lf 1884354) (lf 1884354)) (lf 8523800679) (lf 139651667968011))) (node (node (node (lf 1138699) (lf 112162267037748) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 1144034165810774106) (lf 4362477615) (lf 4362477615)) (lf 14295802005) (lf 3244315)) (node (node (lf 29138736029701) (lf 1144037462198173792) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639157) (lf 111063023042568) (lf 12416639157) (lf 12416639157)) (lf 123710025212113) (lf 3375457)) (node (node (lf 2080595991) (lf 918839889314185270) (lf 2080595991) (lf 2080595991)) (node (lf 9371810785588751483038) (lf 936849887495585812) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1957999) (lf 837768496066019380)) (node (node (lf 10847144907794593103878) (lf 105558888218688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698520779) (lf 909831590682116158) (lf 14698520779) (lf 14698520779)) (lf 25233924200) (lf 1117012562409111563))) (node (node (node (lf 13758734477) (lf 125356540788790) (lf 13758734477) (lf 13758734477)) (node (lf 3959873587) (lf 1144034160575987798) (lf 3959873587) (lf 3959873587)) (lf 1558297154224209946) (lf 3244331)) (node (node (lf 84023517546408279781031942) (lf 7084387492795500675124) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105016045559979) (lf 5682263784414951669772) (lf 105016045559979) (lf 105016045559979)) (lf 6913024035) (lf 3424633)) (node (node (lf 1318945) (lf 1008918478931623990) (lf 1318945) (lf 1318945)) (node (lf 141300197695649) (lf 1044936278686892054) (lf 141300197695649) (lf 141300197695649)) (lf 7449944113) (lf 1008906378532012043)) (node (node (lf 15637880997) (lf 1144019866924793920) (lf 15637880997) (lf 15637880997)) (node (lf 6375989323) (lf 7674755369545411149892) (lf 6375989323) (lf 6375989323)) (lf 1720444884563640414) (lf 1144040757645852683)))) (node (node (node (node (lf 1335435) (lf 112162668757016) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 1035944469373550664) (lf 97318390292621) (lf 97318390292621)) (lf 123159329751244) (lf 3162371)) (node (node (lf 3288473613) (lf 15302230088) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 1144040764491153510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1810645) (lf 3440961)) (node (node (lf 14698111123) (lf 1008918478797406260) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 828750301761896460) (lf 1564735) (lf 1564735)) (lf 13208400242012188368994) (lf 126450682494987)) (node (node (lf 15235063971) (lf 9371981917422762115126) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1044936278955327514) (lf 125908377247941) (lf 125908377247941)) (lf 1859795) (lf 1035933474257109003))) (node (node (node (lf 13221601413) (lf 15301525528) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 139653278580808) (lf 7449600047) (lf 7449600047)) (lf 981901281160872082) (lf 3211535)) (node (node (lf 1812127763) (lf 1144030865128407124) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 101165404733448) (lf 105015642841255) (lf 105015642841255)) (lf 1144037465621479630) (lf 3424597)) (node (node (lf 14832377997) (lf 1035953270701211700) (lf 14832377997) (lf 14832377997)) (node (lf 140200686117039) (lf 7674521155976508391444) (lf 140200686117039) (lf 140200686117039)) (lf 16712016103) (lf 119858310889483)) (node (node (lf 11611185285) (lf 1144026468021420090) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 8191210140623480274976) (lf 44535120437257) (lf 44535120437257)) (lf 7986667575) (lf 1035944469373550603))) (node (node (node (lf 614411) (lf 1008905284121002036) (lf 614411) (lf 614411)) (node (lf 106114751783085) (lf 136354744336504) (lf 106114751783085) (lf 106114751783085)) (lf 1540295949585891350) (lf 3211553)) (node (node (lf 12147925139) (lf 1117019162968784998) (lf 12147925139) (lf 12147925139)) (node (lf 16711622839) (lf 130854232637448) (lf 16711622839) (lf 16711622839)) (lf 141302345490641) (lf 3514795)) (node (node (lf 6375596055) (lf 8265006136212335362102) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 7674728321559367811092) (lf 35738356162593) (lf 35738356162593)) (lf 13503584176538181550126) (lf 954862082686615563)) (node (node (lf 15503515811) (lf 981896881838440512) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082885) (lf 1044942878038360132) (lf 114912724082885) (lf 114912724082885)) (lf 16712130745) (lf 125359358738443))) (node (node (node (lf 647199) (lf 102266124697658) (lf 647199) (lf 647199)) (node (lf 12148170899) (lf 136354743648342) (lf 12148170899) (lf 12148170899)) (lf 122610245066955) (lf 3391797)) (node (node (lf 12215107735) (lf 9371783757939645825076) (lf 12215107735) (lf 12215107735)) (node (lf 102816351084699) (lf 6272559594774731063308) (lf 102816351084699) (lf 102816351084699)) (lf 15369789603) (lf 3539321)) (node (node (lf 10625756950164884619280) (lf 954863182332723254) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9445602263833815416992) (lf 8191291199919214952470) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 663601) (lf 864793387331960843)) (node (node (lf 127555161342116) (lf 9371927879724791709760) (lf 127555161342116) (lf 127555161342116)) (node (lf 14027448523) (lf 8560226109981379395658) (lf 14027448523) (lf 14027448523)) (lf 141304358887615) (lf 102266124582936))))) (node (node (node (node (node (lf 155653) (lf 15302230040) (lf 155653) (lf 155653)) (node (lf 10994520702000933650442) (lf 1144039662563606592) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 14966972619) (lf 1153061708850118846)) (node (node (lf 1433745) (lf 105564659580992) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 9371954915616207143002) (lf 12550824083) (lf 12550824083)) (lf 999920078253867162) (lf 3408183)) (node (node (lf 18143619751945) (lf 8486367063997741006900) (lf 18143619751945) (lf 18143619751945)) (node (lf 855786745484361882) (lf 7453151215494289850380) (lf 855786745484361882) (lf 855786745484361882)) (lf 1859747) (lf 3383707)) (node (node (lf 15100813457) (lf 1008906378532274230) (lf 15100813457) (lf 15100813457)) (node (lf 15235326147) (lf 6272640667264605274138) (lf 15235326147) (lf 15235326147)) (lf 811091) (lf 125356808290315))) (node (node (node (lf 873787397950750852) (lf 125357210992664) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 846773498580123788) (lf 136347495612488) (lf 846773498580123788) (lf 846773498580123788)) (lf 1728595) (lf 3547567)) (node (node (lf 5436088337) (lf 13691617366) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 909804095508938760) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 69825498701911) (lf 3227973)) (node (node (lf 10805797013) (lf 9371900851529957670964) (lf 10805797013) (lf 10805797013)) (node (lf 69823350956079) (lf 7453250294686092181516) (lf 69823350956079) (lf 69823350956079)) (lf 16577847527) (lf 100067101294603)) (node (node (lf 15235113123) (lf 1026926280639512634) (lf 15235113123) (lf 15235113123)) (node (lf 954875284410613892) (lf 8191264180520473935898) (lf 954875284410613892) (lf 954875284410613892)) (lf 2007269) (lf 15301959752))) (node (node (node (lf 188423) (lf 125359358738456) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 1117009269511618644) (lf 11745452199) (lf 11745452199)) (lf 1531270608053633044) (lf 3195157)) (node (node (lf 10403111059) (lf 1008926174841929818) (lf 10403111059) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 101165807435784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1144036915530023070) (lf 3424599)) (node (node (lf 990895282450497676) (lf 918836590779252790) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 140200551866543) (lf 7674566191972782178324) (lf 140200551866543) (lf 140200551866543)) (lf 16040681643) (lf 15302230155)) (node (node (lf 99517413499013) (lf 9371927876426256826426) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1044936279760633894) (lf 1663051) (lf 1663051)) (lf 17114783927) (lf 15301525515))) (node (node (node (lf 1206973497100812292) (lf 837769597792239670) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12953460881) (lf 9371927890719907987540) (lf 12953460881) (lf 12953460881)) (lf 2031828) (lf 3162407)) (node (node (lf 14295670933) (lf 918834391621746740) (lf 14295670933) (lf 14295670933)) (node (lf 1116998273120780468) (lf 909834881834975240) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 17248821457) (lf 3482023)) (node (node (lf 14966595743) (lf 981884780365283382) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421873) (lf 7010483406417541988374) (lf 106115691421873) (lf 106115691421873)) (lf 17114718383) (lf 1116991671687872523)) (node (node (lf 1035927981531652258) (lf 8043735284817523802176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 990906280989769868) (lf 7674728344649111994430) (lf 990906280989769868) (lf 990906280989769868)) (lf 2105589) (lf 126459139154022)))) (node (node (node (node (lf 286739) (lf 125356405587992) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 123158993305672) (lf 11611234467) (lf 11611234467)) (lf 16040845519) (lf 17249067257)) (node (node (lf 1695883) (lf 981890283426496576) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 9371981937213971415130) (lf 169328347856932) (lf 169328347856932)) (lf 14832853205) (lf 3391803)) (node (node (lf 10404224882845061103626) (lf 98961818452020) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1548475) (lf 8781316788803793485836) (lf 1548475) (lf 1548475)) (lf 1099005867797004484) (lf 3539327)) (node (node (lf 1335331) (lf 9371927874227233570870) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 7453250302382673575962) (lf 14161633475) (lf 14161633475)) (lf 2023669) (lf 1144016568389681163))) (node (node (node (lf 2483101701) (lf 15301410840) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 1117012562409111624) (lf 3288719403) (lf 3288719403)) (lf 5839151123) (lf 3227913)) (node (node (lf 11879587985) (lf 126457528811622) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 1044916484389896200) (lf 101717107957927) (lf 101717107957927)) (lf 69825364418639) (lf 3195211)) (node (node (lf 12684845205) (lf 1144013269855027252) (lf 12684845205) (lf 12684845205)) (node (lf 106115691405495) (lf 936849886958714892) (lf 106115691405495) (lf 106115691405495)) (lf 1908841) (lf 105564659515403)) (node (node (lf 11611185315) (lf 954875283671515194) (lf 11611185315) (lf 11611185315)) (node (lf 15503843523) (lf 855785095008075808) (lf 15503843523) (lf 15503843523)) (lf 8121147495) (lf 15302492171))) (node (node (node (lf 79791760533807327459983364) (lf 139653278580760) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452263) (lf 1008926176989413466) (lf 16040452263) (lf 16040452263)) (lf 117112149942421) (lf 3293463)) (node (node (lf 14161240211) (lf 1144034163663290458) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1044923081459761160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 193520556818464) (lf 3490139)) (node (node (lf 2214846487) (lf 8264979114614571089974) (lf 2214846487) (lf 2214846487)) (node (lf 7084410014100092207262) (lf 7453250299084138692628) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15973564586) (lf 139649520484363)) (node (node (lf 1368103) (lf 1144039662160953402) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1044936280029069354) (lf 13893214411) (lf 13893214411)) (lf 206716307161192) (lf 125358956036107))) (node (node (node (lf 11610988677) (lf 100067101556790) (lf 11610988677) (lf 11610988677)) (node (lf 3959857203) (lf 9371981933915436531796) (lf 3959857203) (lf 3959857203)) (lf 52232909840411) (lf 3309863)) (node (node (lf 30238650343447) (lf 1026920782678638644) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414164371814563866) (lf 999913472794427400) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 9445746397716005126304) (lf 3252619)) (node (node (lf 12819095703) (lf 954875283403079734) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 882806692101259286) (lf 141300197744817) (lf 141300197744817)) (lf 909417) (lf 837769595577647158)) (node (node (lf 15637815463) (lf 981890277923536960) (lf 15637815463) (lf 15637815463)) (node (lf 5436465227) (lf 8560226103384309628990) (lf 5436465227) (lf 5436465227)) (lf 140753864720572) (lf 139653278580747)))) (node (node (node (node (lf 1335429) (lf 125356539822104) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 116554004594760) (lf 12550758563) (lf 12550758563)) (lf 12396644407632502259728) (lf 17249018049)) (node (node (lf 927837191354318986) (lf 11543429192) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 101716973740181) (lf 1144039664711090272) (lf 101716973740181) (lf 101716973740181)) (lf 15101305037) (lf 3350935)) (node (node (lf 12550660251) (lf 1144013269854912564) (lf 12550660251) (lf 12550660251)) (node (lf 12685058221) (lf 7453178237092054122508) (lf 12685058221) (lf 12685058221)) (lf 1099005867796758692) (lf 13690404875)) (node (node (lf 11208532131) (lf 1117018064128245814) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 882806692369694746) (lf 117111747289283) (lf 117111747289283)) (lf 2023651) (lf 981890281211904064))) (node (node (node (lf 4630683653) (lf 136353133035544) (lf 4630683653) (lf 4630683653)) (node (lf 3154468903) (lf 1144037459110920264) (lf 3154468903) (lf 3154468903)) (lf 14295916691) (lf 3244301)) (node (node (lf 1204243) (lf 1008922876307046484) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 999881586956746760) (lf 101717107859607) (lf 101717107859607)) (lf 123710025195679) (lf 3244369)) (node (node (lf 12684894357) (lf 9371927873127721943092) (lf 12684894357) (lf 12684894357)) (node (lf 106115691372719) (lf 8560199054298754662412) (lf 106115691372719) (lf 106115691372719)) (lf 8121032777) (lf 13691617419)) (node (node (lf 125905692565667) (lf 125358017298490) (lf 125905692565667) (lf 125905692565667)) (node (lf 1884366) (lf 999900283084193824) (lf 1884366) (lf 1884366)) (lf 8523800663) (lf 116554004594699))) (node (node (node (lf 106507) (lf 954862088592457780) (lf 106507) (lf 106507)) (node (lf 4362477585) (lf 125359359623264) (lf 4362477585) (lf 4362477585)) (lf 9003002017000365523092) (lf 3277083)) (node (node (lf 46732801155093) (lf 126459139424358) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297269) (lf 114361557975048) (lf 136901614297269) (lf 136901614297269)) (lf 15101321425) (lf 3408225)) (node (node (lf 4228112411) (lf 7822284278442500816950) (lf 4228112411) (lf 4228112411)) (node (lf 9371810785588483047582) (lf 999900282278887444) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 8523735143) (lf 864790088797028363)) (node (node (lf 10847144912193109417990) (lf 125357211058240) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698537163) (lf 909834889216999492) (lf 14698537163) (lf 14698537163)) (lf 141303956300009) (lf 1117012563684425818))) (node (node (node (lf 7527046280383705464964) (lf 1035927981396901942) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282405043) (lf 125359358738518) (lf 12282405043) (lf 12282405043)) (lf 1558295504352788506) (lf 3309867)) (node (node (lf 100066162565266) (lf 837768491569725492) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015911276715) (lf 5903624713299868942348) (lf 105015911276715) (lf 105015911276715)) (lf 15504023779) (lf 3449251)) (node (node (lf 35736342700049) (lf 125358017265718) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595545776) (lf 7674701301061115166742) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449747505) (lf 125356539822091)) (node (node (lf 15637881009) (lf 8265123235300205346880) (lf 15637881009) (lf 15637881009)) (node (lf 7449731147) (lf 8560199085085080240196) (lf 7449731147) (lf 7449731147)) (lf 1720444884563640382) (lf 1144050653250650123)))) (node (node (node (node (lf 1597579) (lf 125356808290328) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 119852807929928) (lf 103915460059301) (lf 103915460059301)) (lf 114912791199888) (lf 3195139)) (node (node (lf 2214731785) (lf 126455380754504) (lf 2214731785) (lf 2214731785)) (node (lf 9002857884217955877012) (lf 1144050660095803512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810637) (lf 3506497)) (node (node (lf 14698373275) (lf 125358017249332) (lf 14698373275) (lf 14698373275)) (node (lf 35738356244535) (lf 7453205258689818394636) (lf 35738356244535) (lf 35738356244535)) (lf 108203214782563847118798886) (lf 136347495104523)) (node (node (lf 11476983971) (lf 918839889582620730) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 7453340374375221149722) (lf 117111747289221) (lf 117111747289221)) (lf 1859763) (lf 13690798091))) (node (node (node (lf 11074183301) (lf 139646433148952) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 1117019159478976584) (lf 11879702699) (lf 11879702699)) (lf 1744981) (lf 3244303)) (node (node (lf 10134659219) (lf 119858310889558) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 882790193923571720) (lf 105015642841239) (lf 105015642841239)) (lf 1008928926708908190) (lf 3490133)) (node (node (lf 846764701211852940) (lf 1117018063994028084) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200686117023) (lf 8559964871516177481748) (lf 140200686117023) (lf 140200686117023)) (lf 16712016101) (lf 119858311290970)) (node (node (lf 15369347237) (lf 9371900854828492554298) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 8560145022098342395936) (lf 57729259970569) (lf 57729259970569)) (lf 17114800375) (lf 1117009263874179083))) (node (node (node (lf 1155211) (lf 125356406571060) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 139653279219838) (lf 12953460911) (lf 12953460911)) (lf 16711950549) (lf 3244321)) (node (node (lf 14295408787) (lf 1144050656337707128) (lf 14295408787) (lf 14295408787)) (node (lf 12953526453) (lf 882809985133166600) (lf 12953526453) (lf 12953526453)) (lf 123710025113761) (lf 3359079)) (node (node (lf 6375858207) (lf 1026926280371077174) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 8560226080294565445652) (lf 175926223028272) (lf 175926223028272)) (lf 17114718439) (lf 98961818288139)) (node (node (lf 12282355879) (lf 125358017347648) (lf 12282355879) (lf 12282355879)) (node (lf 114912724082829) (lf 936859785516154954) (lf 114912724082829) (lf 114912724082829)) (lf 17249018089) (lf 1035951066443415563))) (node (node (node (lf 647215) (lf 112162669690938) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 139653278580822) (lf 12550856883) (lf 12550856883)) (lf 122610245066907) (lf 3424565)) (node (node (lf 100066162565266) (lf 864790089333997620) (lf 100066162565266) (lf 100066162565266)) (node (lf 855787295844221098) (lf 6493920523659648335884) (lf 855787295844221098) (lf 855787295844221098)) (lf 1892579) (lf 3187075)) (node (node (lf 87046201075363972919787536) (lf 1026937275487518774) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033730115) (lf 8560226081394077073430) (lf 5033730115) (lf 5033730115)) (lf 7047094321) (lf 112162668757003)) (node (node (lf 127555698213028) (lf 1026943873228472384) (lf 127555698213028) (lf 127555698213028)) (node (lf 1712335) (lf 8560289163674697580624) (lf 1712335) (lf 1712335)) (lf 140204310388959) (lf 105564659515416))))) (node (node (node (node (node (lf 286725) (lf 136350985551896) (lf 286725) (lf 286725)) (node (lf 1342097980609806346) (lf 9150620994035402981440) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 16040714443) (lf 1153061708849987774)) (node (node (lf 1695889) (lf 112163072344128) (lf 1695889) (lf 1695889)) (node (lf 6863008549520194945170) (lf 1035953273251348570) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 999920078253801626) (lf 3424567)) (node (node (lf 1261025489527685140) (lf 9371810779537410097204) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953559227) (lf 7674512144379207122956) (lf 12953559227) (lf 12953559227)) (lf 128108474425541) (lf 3408255)) (node (node (lf 15101075617) (lf 125356540084278) (lf 15101075617) (lf 15101075617)) (node (lf 1663171) (lf 6494019610548032061466) (lf 1663171) (lf 1663171)) (lf 811059) (lf 1035930175722176523))) (node (node (node (lf 1089541) (lf 1144019866924613656) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 139646433149000) (lf 846771849111306380) (lf 846771849111306380)) (lf 5839167571) (lf 3383707)) (node (node (lf 10805715085) (lf 119860459044954) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503578646) (lf 101165002031112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 69825498701855) (lf 3293509)) (node (node (lf 10805797005) (lf 981883680853770292) (lf 10805797005) (lf 10805797005)) (node (lf 69823216705591) (lf 8191120057635816423436) (lf 69823216705591) (lf 69823216705591)) (lf 16040911015) (lf 100067101990966)) (node (node (lf 8338730055520019054755) (lf 102260353335354) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026932878448541828) (lf 8560226083593100328986) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2007253) (lf 126450682888203))) (node (node (node (lf 319495) (lf 1144037459110920216) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 123158993305686) (lf 12819226795) (lf 12819226795)) (lf 186922681532436) (lf 3162391)) (node (node (lf 12013723795) (lf 125358956707930) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 855771894291628040) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3490135)) (node (node (lf 990895282853150860) (lf 7822257256844736544822) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551866527) (lf 8560009907512451268628) (lf 140200551866527) (lf 140200551866527)) (lf 15235375275) (lf 126455380754443)) (node (node (lf 125905692565637) (lf 1026943872825819194) (lf 125905692565637) (lf 125905692565637)) (node (lf 1486230763019452426) (lf 909828291207708714) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 16577781943) (lf 126450683002891))) (node (node (node (lf 11611021453) (lf 100067101442102) (lf 11611021453) (lf 11611021453)) (node (lf 864788446912544912) (lf 1026943874570649684) (lf 864788446912544912) (lf 864788446912544912)) (lf 2031840) (lf 3211559)) (node (node (lf 117110136283269) (lf 7822239241346715402292) (lf 117110136283269) (lf 117110136283269)) (node (lf 1531963) (lf 999906875724562440) (lf 1531963) (lf 1531963)) (lf 15101206689) (lf 3359091)) (node (node (lf 10671579287) (lf 125356539969590) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421857) (lf 7674566193072293806102) (lf 106115691421857) (lf 106115691421857)) (lf 140203773452495) (lf 1116991672963498036)) (node (node (lf 12416508069) (lf 1026937276158607424) (lf 12416508069) (lf 12416508069)) (node (lf 990904631520952460) (lf 8560172060188781084734) (lf 990904631520952460) (lf 990904631520952460)) (lf 2105565) (lf 136354743648263)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837769590141796376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 15302492232) (lf 12550774955) (lf 12550774955)) (lf 1712209) (lf 17249067233)) (node (node (lf 1433759) (lf 125357211877440) (lf 1433759) (lf 1433759)) (node (lf 169328347856916) (lf 9372063002007264231514) (lf 169328347856916) (lf 169328347856916)) (lf 14832853197) (lf 3440955)) (node (node (lf 10404368998033136959498) (lf 981883680853655604) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953559221) (lf 7453160222693544607756) (lf 12953559221) (lf 12953559221)) (lf 1099005867797004452) (lf 11542921227)) (node (node (lf 2617548835) (lf 1026943872557383734) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 7674611231267590848538) (lf 15235375299) (lf 15235375299)) (lf 2007267) (lf 112163071459339))) (node (node (node (lf 4630585349) (lf 119860458373144) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 1144034160575987784) (lf 3288719399) (lf 3288719399)) (lf 6107586627) (lf 3260681)) (node (node (lf 14027071633) (lf 136353133461624) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957911) (lf 101165136265224) (lf 101717107957911) (lf 101717107957911)) (lf 69825364418591) (lf 3244363)) (node (node (lf 12684845197) (lf 8265123228703135580212) (lf 12684845197) (lf 12684845197)) (node (lf 106115691405487) (lf 999900281742016524) (lf 106115691405487) (lf 106115691405487)) (lf 8121032807) (lf 11543314439)) (node (node (lf 12148056227) (lf 112162668986426) (lf 12148056227) (lf 12148056227)) (node (lf 1687746) (lf 882806692772347936) (lf 1687746) (lf 1687746)) (lf 8121147479) (lf 126457528238091))) (node (node (node (lf 9740205138888510980100) (lf 819754099771097140) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040583343) (lf 125358956970074) (lf 16040583343) (lf 16040583343)) (lf 14832804037) (lf 3490073)) (node (node (lf 7748434236364146507923) (lf 125359359361120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 104465953177608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401457250336) (lf 3539291)) (node (node (lf 4228128799) (lf 1026922981836144694) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588751548590) (lf 7674638249566820237332) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 15168258218) (lf 819754091852234763)) (node (node (lf 56628540203047) (lf 9150620990736868098106) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221763) (lf 909828291610361904) (lf 120410282221763) (lf 120410282221763)) (lf 206716307161192) (lf 125358956437594))) (node (node (node (lf 13758472325) (lf 981884785868357686) (lf 13758472325) (lf 13758472325)) (node (lf 3557187619) (lf 9372062998708729348180) (lf 3557187619) (lf 3557187619)) (lf 1558297154224275530) (lf 3162411)) (node (node (lf 47832447000599) (lf 8486322028001467220020) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414162721943142426) (lf 1044957166320730120) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1859683) (lf 3375481)) (node (node (lf 14966579351) (lf 112162400550966) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744801) (lf 936849887629803542) (lf 141300197744801) (lf 141300197744801)) (lf 909361) (lf 100061329932299)) (node (node (lf 15637880999) (lf 125357211172928) (lf 15637880999) (lf 15637880999)) (node (lf 6376005711) (lf 8781587032269226901566) (lf 6376005711) (lf 6376005711)) (lf 2089087) (lf 1117019159478976523)))) (node (node (node (node (lf 1597573) (lf 1144014369366392856) (lf 1597573) (lf 1597573)) (node (lf 6862972516324592599178) (lf 981901273039798344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 123709085573325) (lf 17248821441)) (node (node (lf 1187857) (lf 119858310889544) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 9150621011627589025888) (lf 101716973625493) (lf 101716973625493)) (lf 1843421) (lf 3375425)) (node (node (lf 14698143899) (lf 112162266333236) (lf 14698143899) (lf 14698143899)) (node (lf 1548469) (lf 8191048000041778364428) (lf 1548469) (lf 1548469)) (lf 1892455) (lf 119852807421963)) (node (node (lf 11476967587) (lf 1144039661892517942) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 909828290133966874) (lf 125907840311491) (lf 125907840311491)) (lf 2023635) (lf 125357210992651))) (node (node (node (lf 10000375941) (lf 119852807929880) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 126459138850888) (lf 4228243495) (lf 4228243495)) (lf 14698569923) (lf 3293453)) (node (node (lf 1543675923) (lf 125358554054740) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 1044917583901540360) (lf 135802102669479) (lf 135802102669479)) (lf 140202833862863) (lf 3375445)) (node (node (lf 14832378005) (lf 1026943872423166004) (lf 14832378005) (lf 14832378005)) (node (lf 106115691372703) (lf 8781559983183671934988) (lf 106115691372703) (lf 106115691372703)) (lf 136904835916005) (lf 116559775957003)) (node (node (lf 125906229436579) (lf 1035940076964331578) (lf 125906229436579) (lf 125906229436579)) (node (lf 15436726466) (lf 1044936279357980704) (lf 15436726466) (lf 15436726466)) (lf 8523800631) (lf 981901273039798283))) (node (node (node (lf 221195) (lf 98967589929012) (lf 221195) (lf 221195)) (node (lf 1369129474381430800) (lf 1117015866581385312) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 1540295950055694418) (lf 3326235)) (node (node (lf 46732801122309) (lf 136354744074360) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953526455) (lf 122058139484168) (lf 12953526455) (lf 12953526455)) (lf 17248821471) (lf 3440993)) (node (node (lf 6375596059) (lf 864791189785149494) (lf 6375596059) (lf 6375596059)) (node (lf 9371806279240076607646) (lf 1044936278552674324) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7449927759) (lf 98960878764043)) (node (node (lf 11745419427) (lf 1035933474257174592) (lf 11745419427) (lf 11745419427)) (node (lf 14698504387) (lf 936856486981271620) (lf 14698504387) (lf 14698504387)) (lf 141303956299961) (lf 1144034160575987723))) (node (node (node (lf 647185) (lf 1116992774689718326) (lf 647185) (lf 647185)) (node (lf 12550840499) (lf 1144037459110920278) (lf 12550840499) (lf 12550840499)) (lf 12765570287405265141786) (lf 3244337)) (node (node (lf 10604437650) (lf 8043618184630142189620) (lf 10604437650) (lf 10604437650)) (node (lf 105015911276699) (lf 6051198665889813790732) (lf 105015911276699) (lf 105015911276699)) (lf 1876195) (lf 3473785)) (node (node (lf 53330676293657) (lf 1117004869988712502) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 8191210135125922136086) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 860241) (lf 1035927976698888203)) (node (node (lf 101166882275492) (lf 1026940574693539904) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449862223) (lf 8191291225207982391364) (lf 7449862223) (lf 7449862223)) (lf 1720444884563509310) (lf 98967589650456)))) (node (node (node (node (lf 1335443) (lf 1144016568389681176) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 123151745466440) (lf 95119232770189) (lf 95119232770189)) (lf 1008921229322190992) (lf 3318163)) (node (node (lf 3288473609) (lf 136350985551944) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424645268) (lf 9372063008604333998182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1826911) (lf 3522881)) (node (node (lf 120409073901723) (lf 1117004869854494772) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244527) (lf 6272631652368769122316) (lf 35738356244527) (lf 35738356244527)) (lf 16040927463) (lf 136348770959384)) (node (node (lf 12013854883) (lf 7822284280641524072506) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 7674701303260138422298) (lf 125907840311429) (lf 125907840311429)) (lf 1728691) (lf 9328836680))) (node (node (node (lf 13221666949) (lf 1008926169741606936) (lf 13221666949) (lf 13221666949)) (node (lf 11879702695) (lf 1144040757645852744) (lf 11879702695) (lf 11879702695)) (lf 186922681647172) (lf 3260687)) (node (node (lf 10403094675) (lf 15302230102) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 909811792090447880) (lf 100617327796375) (lf 100617327796375)) (lf 1144037465621479582) (lf 3539285)) (node (node (lf 990879889287708812) (lf 1144039661758300212) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105015911309487) (lf 7453178241490100633620) (lf 105015911309487) (lf 105015911309487)) (lf 136355080093924) (lf 123156845821963)) (node (node (lf 12148056197) (lf 125356808519738) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 8191291205416773091360) (lf 57729796874249) (lf 57729796874249)) (lf 16712130791) (lf 1117009265149542484))) (node (node (node (lf 1269899) (lf 1035926881885274164) (lf 1269899) (lf 1269899)) (node (lf 12953460909) (lf 1117019165116268646) (lf 12953460909) (lf 12953460909)) (lf 16644833492) (lf 3277089)) (node (node (lf 117110136283283) (lf 6863008549512073887796) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184565) (lf 936853181466918920) (lf 136902151184565) (lf 136902151184565)) (lf 15101305041) (lf 3457383)) (node (node (lf 10805829787) (lf 9371810780636921724982) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 8781587009179482718228) (lf 175926223028256) (lf 175926223028256)) (lf 16040911055) (lf 981883680853491723)) (node (node (lf 15503581351) (lf 1117004870659801152) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 999913478834339920) (lf 112713566560397) (lf 112713566560397)) (lf 17249018041) (lf 1117015860944044043))) (node (node (node (lf 81605370723245044590002182) (lf 1008908582655885370) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 1117019159478976598) (lf 12282388643) (lf 12282388643)) (lf 122610245001371) (lf 3506485)) (node (node (lf 18143619768341) (lf 918839889179967540) (lf 18143619768341) (lf 18143619768341)) (node (lf 855787295844221082) (lf 828743704692031500) (lf 855787295844221082) (lf 855787295844221082)) (lf 15504007363) (lf 3219847)) (node (node (lf 15100813471) (lf 8486457137089800208438) (lf 15100813471) (lf 15100813471)) (node (lf 1614019) (lf 8781695096670051434518) (lf 1614019) (lf 1614019)) (lf 974947) (lf 954865381221548043)) (node (node (lf 127555698294950) (lf 9371954901322555981888) (lf 127555698294950) (lf 127555698294950)) (lf 14966989007) (lf 140204310388927) (lf 11543314456))))) (node (node (node (node (node (lf 155659) (lf 139649520484376) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 13690912840) (lf 11745468587) (lf 11745468587)) (lf 1827023) (lf 1153061708313116862)) (node (node (lf 1302667) (lf 954868685662224448) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 1117018066544164954) (lf 1482805) (lf 1482805)) (lf 990912328639266970) (lf 3522871)) (node (node (lf 1269787) (lf 112162266218548) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 8191020978444014092300) (lf 12685107381) (lf 12685107381)) (lf 125909316706469) (lf 3441023)) (node (node (lf 123708011454609) (lf 1144014369366655030) (lf 123708011454609) (lf 123708011454609)) (node (lf 1728707) (lf 828755800259641370) (lf 1728707) (lf 1728707)) (lf 679987) (lf 1116994970222805003))) (node (node (node (lf 872488965) (lf 13690798104) (lf 872488965) (lf 872488965)) (node (lf 846773498580074636) (lf 1008926169741606984) (lf 846773498580074636) (lf 846773498580074636)) (lf 6107603027) (lf 3178761)) (node (node (lf 11879456909) (lf 123158993928288) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 936830091722391560) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825364451415) (lf 3457353)) (node (node (lf 12684894363) (lf 1008905279020646452) (lf 12684894363) (lf 12684894363)) (node (lf 69823216672815) (lf 8560054939110678544396) (lf 69823216672815) (lf 69823216672815)) (lf 16577781927) (lf 102266124582923)) (node (node (lf 1351717) (lf 125356808405050) (lf 1351717) (lf 1351717)) (node (lf 1026937276495052932) (lf 828755800662294560) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2007221) (lf 119860458373131))) (node (node (node (lf 40133852274697) (lf 126459138850840) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452267) (lf 136353133035606) (lf 16040452267) (lf 16040452267)) (lf 14295916741) (lf 3227927)) (node (node (lf 14161207443) (lf 1035947772606201946) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 936836688792256520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332689952801) (lf 3391835)) (node (node (lf 1302559) (lf 837769592020877366) (lf 1302559) (lf 1302559)) (node (lf 140200551833775) (lf 7674584206371291693076) (lf 140200551833775) (lf 140200551833775)) (lf 15973761226) (lf 136350985551883)) (node (node (lf 125906229436549) (lf 9371954898024021098554) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486237360290619402) (lf 936849888971980842) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1144050661371723958) (lf 139646433148939))) (node (node (node (lf 13758505101) (lf 112162401255478) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 1117018066141511764) (lf 1466419) (lf 1466419)) (lf 16644833492) (lf 3227943)) (node (node (lf 954862087049461892) (lf 819754093999734836) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414164371814629418) (lf 936859778536783880) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 17248821409) (lf 3391859)) (node (node (lf 12819095707) (lf 1035927976699035702) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 8560009908611962896406) (lf 106115691389105) (lf 106115691389105)) (lf 140203773452463) (lf 1144013269854748683)) (node (node (lf 15637733541) (lf 9150539929242110165056) (lf 15637733541) (lf 15637733541)) (node (lf 990906280989720716) (lf 7674755366246876266558) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105533) (lf 136354743648267)))) (node (node (node (node (lf 1138821) (lf 864791188308672536) (lf 1138821) (lf 1138821)) (node (lf 11745452195) (lf 136353133035592) (lf 11745452195) (lf 11745452195)) (lf 6510223433) (lf 17249067201)) (node (node (lf 1695903) (lf 1116998272247857216) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 1035953273654001760) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1810651) (lf 3506491)) (node (node (lf 85232590957989897410068490) (lf 125356405751860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 6272586616372495335436) (lf 12953559213) (lf 12953559213)) (lf 9003056068993060733092) (lf 11543863320)) (node (node (lf 2885984291) (lf 9371954895824997842998) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 8191120065332397817882) (lf 1613893) (lf 1613893)) (lf 2007251) (lf 105558888153099))) (node (node (node (lf 2483134469) (lf 123158993305624) (lf 2483134469) (lf 2483134469)) (node (lf 4228259887) (lf 125359358738504) (lf 4228259887) (lf 4228259887)) (lf 14698586323) (lf 3293449)) (node (node (lf 14027202705) (lf 139651668344958) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 855766396733407240) (lf 105015777091751) (lf 105015777091751)) (lf 123710025195727) (lf 3342667)) (node (node (lf 14832328845) (lf 1026940573888233524) (lf 14832328845) (lf 14832328845)) (node (lf 106115691405471) (lf 7453340366678639755276) (lf 106115691405471) (lf 106115691405471)) (lf 7047274569) (lf 11543314443)) (node (node (lf 15369281699) (lf 981896881435787322) (lf 15369281699) (lf 15369281699)) (node (lf 15436726466) (lf 909828290536620064) (lf 15436726466) (lf 15436726466)) (lf 8121147447) (lf 136353133035531))) (node (node (node (lf 9740205143287027277830) (lf 98967589814324) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1450033) (lf 1117012568046501978) (lf 1450033) (lf 1450033)) (lf 14832803989) (lf 3162395)) (node (node (lf 1220629) (lf 1117015864433901664) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 107764488110088) (lf 106115288719541) (lf 106115288719541)) (lf 193520556703776) (lf 3318163)) (node (node (lf 6375612447) (lf 9371783759039157452854) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588751548574) (lf 855785094202769428) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 130857051963562) (lf 837768490630152203)) (node (node (lf 10846928735012479320070) (lf 112163071524928) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980291) (lf 882809992917844030) (lf 13758980291) (lf 13758980291)) (lf 25233924214) (lf 1035947767908483083))) (node (node (node (lf 112711552835717) (lf 1008906383632629814) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557187603) (lf 125358956036182) (lf 3557187603) (lf 3557187603)) (lf 1558297154224275482) (lf 3195179)) (node (node (lf 84022336846697872777953286) (lf 9371765743541136310324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11584834533905444192282) (lf 5534689831825006821388) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6913024067) (lf 3408249)) (node (node (lf 14966841503) (lf 981896881167351862) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 999900282413105174) (lf 106115288670369) (lf 106115288670369)) (lf 7449944145) (lf 981884780365135883)) (node (node (lf 12416589989) (lf 1116998268757917760) (lf 12416589989) (lf 12416589989)) (node (lf 7449747535) (lf 8560289153779092930622) (lf 7449747535) (lf 7449747535)) (lf 69826438225983) (lf 1117019160754192486)))) (node (node (node (node (lf 1204363) (lf 864793387331960856) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 125358553333832) (lf 97318390292645) (lf 97318390292645)) (lf 123709085556881) (lf 1157564758855778496)) (node (node (lf 1140957193) (lf 123156845822024) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 1117019166726881382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14832804045) (lf 3408193)) (node (node (lf 12550627475) (lf 981896881033134132) (lf 12550627475) (lf 12550627475)) (node (lf 1548461) (lf 8781343810401557757964) (lf 1548461) (lf 1548461)) (lf 61029942616103) (lf 123151744958475)) (node (node (lf 12013838499) (lf 9150620988537844842550) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 936849887898239002) (lf 125908377182403) (lf 125908377182403)) (lf 2023603) (lf 125357211607104))) (node (node (node (lf 11074117765) (lf 123151745466392) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 136354743648328) (lf 7449468967) (lf 7449468967)) (lf 14698569875) (lf 3162383)) (node (node (lf 1812111379) (lf 1117009267364134996) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 765696601867108360) (lf 135802102669463) (lf 135802102669463)) (lf 140202833862815) (lf 3391829)) (node (node (lf 12684894349) (lf 9371954894725486215220) (lf 12684894349) (lf 12684894349)) (node (lf 140200686117047) (lf 828744804740546580) (lf 140200686117047) (lf 140200686117047)) (lf 15638257893) (lf 116559776407636)) (node (node (lf 12148121765) (lf 1117004870257147962) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874309) (lf 7674701306558673305632) (lf 57729796874309) (lf 57729796874309)) (lf 7986798679) (lf 125358553333771))) (node (node (node (lf 352267) (lf 981883686356729908) (lf 352267) (lf 352267)) (node (lf 11879702701) (lf 1144037464345657440) (lf 11879702701) (lf 11879702701)) (lf 12618104422856248672278) (lf 3178785)) (node (node (lf 10182981044251920580612) (lf 139653278957694) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184567) (lf 127555697704968) (lf 136902151184567) (lf 136902151184567)) (lf 15101321377) (lf 3490145)) (node (node (lf 4228112407) (lf 8043645207327418089526) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 7674701299961603538964) (lf 1581121) (lf 1581121)) (lf 8523735087) (lf 112162266054667)) (node (node (lf 12282290339) (lf 112163071639616) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 999906881764573252) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130793) (lf 1144034161448697946))) (node (node (node (lf 253963) (lf 1144014372453990454) (lf 253963) (lf 253963)) (node (lf 12148170915) (lf 126459138850902) (lf 12148170915) (lf 12148170915)) (lf 121510733373595) (lf 3375413)) (node (node (lf 12215050386) (lf 8486340042399976734772) (lf 12215050386) (lf 12215050386)) (node (lf 105015911211163) (lf 6124985642184786214924) (lf 105015911211163) (lf 105015911211163)) (lf 15369789635) (lf 3506553)) (node (node (lf 10625612834976808763408) (lf 1144026467752984630) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9445602264933595480224) (lf 8560145016600784257046) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 860209) (lf 1116992772475125814)) (node (node (lf 1044936280432230564) (lf 8486484164185122619456) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12322920488879407095882) (lf 8560289157077627813956) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 141304358887647) (lf 100067101294616)))) (node (node (node (node (lf 1597587) (lf 981890277923356696) (lf 1597587) (lf 1597587)) (node (lf 846773498580123812) (lf 15301525576) (lf 846773498580123812) (lf 846773498580123812)) (lf 123159329751184) (lf 3449251)) (node (node (lf 5435957257) (lf 139649520484424) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 1103463281961631756) (lf 1499191) (lf 1499191)) (lf 53332690034775) (lf 3547567)) (node (node (lf 120409073868947) (lf 1144026467618766900) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 7010510422517748121612) (lf 69823350956091) (lf 69823350956091)) (lf 15638257831) (lf 98967589650443)) (node (node (lf 15235080355) (lf 864793388808405050) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 7674728324857902694426) (lf 125908377182341) (lf 125908377182341)) (lf 1108019663920054450) (lf 15301410823))) (node (node (node (lf 13221798021) (lf 125358956036120) (lf 13221798021) (lf 13221798021)) (node (lf 12819243183) (lf 1008922878454530132) (lf 12819243183) (lf 12819243183)) (lf 186922681647124) (lf 3293455)) (node (node (lf 12013707411) (lf 126455380754518) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 936833390257324040) (lf 105015642742935) (lf 105015642742935)) (lf 9371954918371161129118) (lf 3359063)) (node (node (lf 990895282853200020) (lf 9150620987438333214772) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911309471) (lf 7674539170375017906196) (lf 105015911309471) (lf 105015911309471)) (lf 16040878283) (lf 123156846174304)) (node (node (lf 15369412773) (lf 1144016568389910586) (lf 15369412773) (lf 15369412773)) (node (lf 1477237857751474184) (lf 8560226086891635212320) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 16712130743) (lf 119852807929867))) (node (node (node (lf 1400971) (lf 1116991675178090548) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 1144050658485190776) (lf 11879686289) (lf 11879686289)) (lf 1835220) (lf 3195173)) (node (node (lf 12147925125) (lf 7084369478396991160372) (lf 12147925125) (lf 12147925125)) (node (lf 16711622837) (lf 999903577189629960) (lf 16711622837) (lf 16711622837)) (lf 15101304993) (lf 3285391)) (node (node (lf 10805829783) (lf 112162400436278) (lf 10805829783) (lf 10805829783)) (node (lf 1441187619047604256) (lf 6272586621870053474326) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16040911023) (lf 125356405587979)) (node (node (lf 15503646887) (lf 1144026468424073280) (lf 15503646887) (lf 15503646887)) (node (lf 990906280989769924) (lf 1044949475108126800) (lf 990906280989769924) (lf 990906280989769924)) (lf 16712016057) (lf 1144037459110920203))) (node (node (node (lf 1187979) (lf 125356809224250) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 1144040757645852758) (lf 12282388627) (lf 12282388627)) (lf 120410684874907) (lf 3522869)) (node (node (lf 13745439023113) (lf 864790090273521716) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295844155546) (lf 7010429357724455305228) (lf 855787295844155546) (lf 855787295844155546)) (lf 15504007331) (lf 3416479)) (node (node (lf 123708011454623) (lf 9150539923744552026166) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624713411) (lf 6272613645666841002010) (lf 13624713411) (lf 13624713411)) (lf 974931) (lf 102260353220619)) (node (node (lf 127555698294948) (lf 1035953271506518080) (lf 127555698294948) (lf 127555698294948)) (lf 16040730831) (lf 140203773386943) (lf 11543429144))))))
set_option maxRecDepth 524288 in
private def p22503 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x812371c69d06b91b861c183810b3d1b7e0248c95193917e612685f906a519c633086708dbb1b5c26442cb82023272161c2c30b2e0b2a36dc0450dfd18e602286388c5f052c317404d80820132024c0410091012e020804a839f01140e7420580ae0812086c0550219043e02a810e878b01641e241d3808a074a078c04301e103be02180ee878f01641e3406380a6018a36cc6f30dd11b0e37986c28d0b1bcc34246618dd6198234fc6fb1885003637d800c8d3b1a7c34e46918d3e1a4233fc69f0cfd0fde36c83f68daf1b6436b46cb8db21b2a35dc6d90d751b3e37186dc8d4f1b8c35345898e061622358c7030db5197e36786e08cbb1b7c32e46198dfa197a2c4c6e50b110fde35883f6801b18640064177813601040bb4c91808a324264ec0b900863272085c149021531061fd8cea84a7017c1294c358b42310210dc05f0435136e05684da87af01841eb407380b601ca286c5a30a190a6e2d3829a842b017c10a4c1980be3062289c5a30a25143e2d1850e8a23168c28844538b4a114a14cc5a705310a762d3829c852f169c14b45e18b421782617c5a7186919d61c28c2e8c5718342f5417782ee0122085c055016e042a12ac501004504f631586eb0cea095209dc13d0bd204ea67cc3710bd533760a980450542337267bc50907491abe056841e8d271a4c357464f8df6193a67ac05d02d233c231ec15f0125074602281d080fb18f403e4cf3815e0fec0494cf1815e33be1fe809299db096c0494ceb8a3e0eca31cc63900f932461198c9099d302bc67346ab8dfa1aaa673c05f0476024a31bc04100fa18dc37d8627009a001437f42bf857e0d52672c2a10005338e04780810cd51906320807c992f01f431b86fb0c4e0132649c45108cd1ace65a86b28cb7040432d4c438c6e01f237fcc9303a11b9e37f86e70b1119ae272841e8c970104325404f8082013a325c02b009118be080809b045a000a005c041005a0eec02540038082000c367866b039e002c0028c9680070104317864b000518e662181d28c37003403e86390c3519ce367867299c305b407a46a38dd61a8a66fc195044532de667836082ef32dc0bb4cdd817203ba66dc429093e11ba66cc49f1525335e11f83508407015c1014cd5863e0d6a669c7050d171bfc345465b8082026c0a5817701de191c32d46358ce61b3c31a4cd18b5212843434ccf8de21a62646c4271919188631086ba999b16a42e64ccb8e0a1b1e37f86c68de31bcc378463f8c7e01f2362c6c50db21c2235bc6ff0d6d3326135828c8d2b0d6c344c6950d11331e641828a998b16cc25185f4998709ac1454cc18cfe1a7c37c8c06997f19fc34f86f90b9d32f6138832505d132ee1ff80929973102c25f4cb184d632c2337c20500fa18e4337466d8df619b2333c6eb0ccd32de32d8cb58dd618aa659c10102ed32c61458c5f05d132be3818688995b320c2e646318dfa18c2655c66519531bf43374c439886199a653c18506f132960228ca48c7718ec03e4ca583220742651c0ad09ca0622001c049000603ba650c061193f0fe404946478dd6191a621c6eb0c75191637d86448cc7012403e8c430c4d194e36f86528cb319643314c9d82a203ba64dc6fb0cc518e637e86389933195c0bc40f3817603ca324c6490dbe19a264bc0ef0092325632286598df6189a321c6590dfa190a30ec61d0cd5324e335807d0c3a18fa090c05d024132460c881ce8243030c0904c438df618da606cc0d0b95304602e8120869f16a4608434d869e02341a64687881e14cc62146238c461a1a62fcc5f0d11323e0ce819f0b3d323621f86bb0b9e188631086f69917189463447018b523214312c6250e01322603383e6990f1aec13586210cfa0a32642c5a90be9315662a868899071bbc33cc6ff0cf1320637785ce8c3f1bc430f869906b5189631286ed0b9d31fe127835a98fb109421f4c7b862a17aa63cc5b708a931de0b7835118eb02442604c73819e0a32638c5a90b9d31be61880228d2b189434a4c6d8d7210fa635c6d70c421a6c1ae4c698b6a17d2633c17506b9319634a86818e061a02631c4c90d6e1bfc369467b8cf60d7430f869898c31c0462fc7030ced3176134828c98b703b415246e98dd2162235cc6f30d7131662dd86028c9b18843264c578d961b643474c558e061bb2629c61f0d0a0a92628c6b50d7f1c0c35f4c4f8de619ea626c49b00ce060c0a04c4b8b7231260768456988f0c442f54253848a08520b9c25302e60d82622c48d07a20f7a621c5cb0843132437886f30da9106620c80850841142e2d1850a9883182c2f04c3f8b6a0c841514c3d884a10f261dc011003e0e8a0cbc197032a0c0210dc1950436085226cc38509b130e61848300986f0c3c2f54c35860e09d414b4c338116008a618c1970332167a617c401075930b620580929857124c1f14c2982c612ea613c49307cd136e26d8c2587fa107a274c0ab04c91386120856889b3018420083d689a313a427085ea897b136426885ea875f0df41d744b9897a023c25c4c2387f60eb2610c58f183f126c60ec3170bd5306e24d85ea9833066c10a4c17892617aa60ac5251801304e06080cb027d30462e68c0f8be630363768c0b8e061c02604c5ad0b9d301e2d785ce980b10c42198022980709c418d82e69803066c12181e297ff127c5fec42908d9) (q (ReplayFast.packedGroup 6 0x35be13a829a9a8f1d1402c8d790dde1b1c02a82cf1b061ee469e87cf091a1bdc36b86b70d16015c6a380711b0a35bc6bf87849b0b1234038811b028535c624685a909ea0f442408d710a8d360e66d87f100aa01646b08d7b0f9e122c22983990f5935f61cc84529ae3154424e85f09ad709a419082a48ad71664286850b007e0e041d1430d861a17aa227c3990a210b3e067844f0fb615ac3e78d6b0ec235c43c282cf1aeb1a346278cc89ae31254028805500a6015c1858d710f7216942f587ad0e8a35d43f04d7199b61fc42d4805500b234f421386c9189e1bc435c82910b9a110c0d3852b071e144c3f04d6b8ad61f3c06780e318da1ee2626c20d187115ae22787db019e336c3f885a9189a108c21787b9087e1ad435d8c0b195e1bdc2e582cf0f0a35c42b585f2989b113c3ed8489019e35ac2448cdb0fe216a424e87c5189a1c142fa8d7d0f0a0c7c3cc8615188e015402b85a70b4a1d843dc826b084a0bb421f86b90d1935f666d87f1093a16a462687051ae217d26b9c4f50a8d35c618c848919b61fc4185811b05fa164413d85eb0eea18541908798989b12bc25986790d160b3c3c2811b18990b3e66d87f100aa015c1768cbd05d609ac3ba8319063e1d843cc82cf062a18546b4c18506e93136028830b1ad20bf41808245012631343d64d6984ce09d46b94c8186320bf2227cc810f72033c6b880cf089e32043dc8d7d18da1f3c264849d1af21bbc34586b7087e161c6b44d81891a0f442404d6980aa015c6b44471891e11c26beccdb0fe2108c21f87c50d6e128c69f4c81889e336c3f88c81085e35843e786c7094234fe36984c89903113c0678cdb0fe216a424c80e30ec2173c37786f70cf21b5c66484c90f0a127425087cf08e3046c241444f99021ee40678cdb0fe216a402a8059089e172c37786ed0cf21b1c6058d3f08e217d43e7831901c61d8466487850616046c17e8267051934fe64087b90d8e358433c80cf19b61fc424e84a10f9e122c24180e302361d846648784889f32043dc8d3f0f9e35f424e84510a561034028844f0892120c24080bd0f5a1f841f383cd0a1600d427c80229afb336c3f885a91afa173a69fccdb0fe216a402a8059094234fc2384d7d8dda302c2b785f09af712842384d6180aa0164211842f1ac1320620680cf18da1f3c64086d30d6e11141c78c450f5932060678c6d0f9e32046bd4c6d80aa016469e842718da1b22640c0cf1afa1e1466d87f10b52320402a80570d161adc21f8d7f8b0e0bb26bec48f098e05c466d87f10b520c2c08d8141006a173c0678cdb0fe216a402886ef0dda1adc605843f0bea108c18c848705fa02fc1408023079a1eb26bdccdb0fe2132c25187c49ad3123c1768d69090535e666d8c710fe135de12283509ae31b4c36a86b70de210fc2bf85ce9aa305d42674cdb8f5a1f846a885e500a2015402c80530e8a01c466d87cf07a21acc1f28b1304160e541ce81190045336e3f08d5119b61a3c365868d189e179402a80591ae211cc69e85870f720e6422980cf01c635ca6bac4f500e2179c106854d044a2c3c1e781c50366045c0114d73851a1d826b6c0e108a5353627c84f70045336e6a8860d0fb6182c3f68cdb0f8a16b424e86870f49336e6b687cf19b61bbc6a64cdb9aa218343ed80550d8e336c3e24d4d9ada1f3c6b88d510c161fb42f385e3180e1dd42e18d4d0b3e35cc3c283410c12150417d4d7380aa015c17685810b9d353602a805704ce09ec6a64d719aa218343ed85e70bca015402c842308e61b2436386b90da61eb43a287e100e235bc3dc83990f8a0f9c24f840d099135be21f843d019e0e3c0a283e702e210342674d6d9aa2182c3068d6d085e11726b6cd510bca35ae6ab84809ad3046c3c24d67885e12026b2c5a30bd5351e02a805706120c4c6a34d63861217aa6b0c4730f9d357e667835c9abb060c0be80929ab7038c14d4d598b4630726abc3d10f59355602a8059091212446aa4d519aa2126c3d64d558f9e34f43dc4d53841a15226a8c7e10b4617ac6a7c3170e89353617687849a9713d42864d49841a0bea6a3c7850ec2351613582ec9a8709741b94d4199b634fe36486f10b9d0bbe138832505dd34f621384729a77016c05280929a7312342434d3786fa0eb269ac40702ba11ec0c184ba99df058c0568cee9a670eec0264d3189f6151a697c495028934b60ab82a101dd34ae0b081889a5304dc2f542ad81ee0ab461142558a060952693c5150765349624c85ea9a4708fc13242ad855a0adc690c389070e167a66ec315052d196632c81d08c930a8466e8649039d347e37083a29a3b0fec1da4d1b81ce12640a04d1984e60a5a68bc407076934561be8c229a2709041324d1189ea142a687c35106a60c2c13d83009a1b0cbc0494c2d82de30b2338c18f040a19c40d44d0b8ad2342627d854c9a07007c1d642c18816340a15dc2c10576167a616c24d18591ace27a854c88271acc2094d0786fa341620383ac9a0717fc64e4d0184d60b9a67fc29f069533f614586790d2e0d6a67dc37d074533ae2d085ea99331a7c64c4c9d849a15a2621c0d9035a008a37ec6fd06951c0e2a684f50a06072237fcc3103911bf612686008df7102404946f38bfe09341a946eb803a031414c81c88dd30b941ab834a8dcb32d4024402f805e063c31ac0630c6a) (ReplayFast.packedGroup 6 0x38d62d18dd29c671b5c34d4d6f861635ba718c60b0bd5138e26e84e29c5f166422944e389c617aa716c2a10c5d38ae279850a9c53154c1908da69c4f1af433f82909c4b064436d4ca584663292711c201180538862d78cad18b9387e08d827b05f9387627a85109c371bbc33c8c5c9bfb13cc2864ce58b4e37f25d6c23519c92dae5b58101175918ce31980629afb125c6be4e198b5217c270bc3d10a8d385603883e69beb06346fa46b586160d421b8c3710ba111062dc84250d6a110261ac5bb186938161858e049c27184c2d083111a491ca62df82d70e5133f63258627039a1a7a5d9c26919f92d0618c82cc955b03f45564b37968204040818b3696832d0407f8b6095932ac407e8aa6956704045d94aa995662b2407e8aa896a72b545b780ff16a538462d884c90da2302c707c5530be138362fa86dd8dba1c22705c32118d238261ad8e078d3a1c2a3ccc3170f313816247811b027d380e33c828c9c0337dc6254dff8202040c59c4dfd862a306a6fdc331060a0dda6fcc48f0bd537de35f86d098fb034c63e4df5845a1b6a632cc6506b91ab606480bf027d1a8e35186ac9be730cc1da4df188120ed26f7c08f010a062215fc249057d37b61ee8deb86fe0f5a6f4c5c30c0511ee23d8c109bcf01cc6f2c30b1835378e235810e871b0e342cf4de1873e00ec2884ddf82ea357c2e84ddd862e050469780bd1821376e6ae8dd09bb30c142f54dd78b8218026eac5ab0b95374e30a8c369ba312542754dbf8b860cdc6df4dcf82c2362a6e6c2e10e51086e27a86b30436151a6e5c3d107c937062f283cb07c536f613c80dd053536e618b807104453426190835c99f3018402f8d0899d716f4394c6130bc1196632c804c85b70b6c39446b58d6a1afc22b42db8eee0b6a660c06100b630aa16dc2db18b61d2265fc61319d5316e188861308be16846924789811601fc030805b1b711dae030805f0d66016c00d800f0ed51cee30785ea8e6f126c1f147258aa217ca387c06100be1aca16dc72505b61cdc13885af0e1d1c8624487888e1f018402f85cf0dde1ccc38786e709da1532387c06100ba108c2138d390e750b6e39282db00b601741888143019e038c603872106e31bbc33c8cc885b7125c399428f85c20dc41478dbd0e4a0b6c65f84990e421c3c138873701a6316a65fc2db0e421c3c13885af197e1cdc0698750997f0b6c2d2831119f2346a3b5c3a707c91d4665f828c851f1ca417083710ed637040d38dcb019e0a543a8826919820a3a6e5c30f00b6017c02e813b06de088a3bbc31100b601743bb4c5b99820a323e9c325069d1ef6377867919851e26030805d096212123bbc495030a05023b2c427087d1c762dc8c5a86e31e243bb82710622016c00b800f00ba0b6c38e87651a360dc43de814301ce16942f547bd8932123c3de87d31b93109c069843f1b8f0a346e2c67f0d79346e02d8017001e017468d813a9b8710bc2434dc18622016c02f82249b7f183c3024dbb862636ea6dec30f00b6017c12e82229b7706dc1124c5398a61c1a152c2a50c461be2186c5a7061936e620f83e29b6f128423746218c4210fa36cc6d90e0d1d1618787449b6b32540774db3807201ca2c1c57d0b0611526d8c1a10346167a6d7c6c70da6132a6d6c4d7098136ae02c83f10d3d36a611a815b0c75369e2d885f29b4b05840494da3815636860b180929b3f10241d94d9d8476085c6cdc195042936666c5809300ba0c026cbcd5f180d3656665846e9b2702b40528b049b2300ec0734d8f8a4a078a372c6110bd518ce37286329b17017c12280929af302d405c8af09aaf03246084d4f807e008a66dc60d0c01322e130830f00d2088a3f8c165018603ea3f6c40707651f6e2008d788f9f09cc18a82988f8b059c17b824506951ee617b82528f5b313c34c47a5864a322a3ccc49b00e205123c2c17109951dd62518cc50ec3132c36b87088e8b09741bc4719836e0a5a16ec4910bd50b3e3a287cf059e1f6c66d87f10942016402a8d7b0d8e1b4c264840f0f490b3e16787ed0e8a1f3c3ba87990c260c4466d87f100aa01640c2845b0e321f143dc85b3094e34f463686cb01a61c243b085f505ba0c641ba4775859e1fb466d87f100aa01643d687db08b61c643e287b90b6610942538d3d18da1b2436580d30d861c243b084570bea03a40768319063e1dd43c285bf04f60b4c16347ad99b61fc402a8059094235ec36386d31aae132a3a2c2cf0fda123c6a785a10bd6184c3cc86110fb6336c3f8805500ae1d143d64d5782ea1c623a2c11b1a9e1d1402a805900a6362c6ab8b129b1b09141a9421b848e086a3a2c48f059e1fb42d08cdb0fe2015402b85eb0c22184c3a287db0f32050c08d87ad8f0a0c7c17586910e1633143e247458e8a01c43d64d8b891e04a466d805500b2015c3d683d1090e12145c585990a8e091c20585689b1302a420e4d878a76142a6bcc38507690ea6038822687430e8400a83a89ae302a40394d6180720f741bf83a29aab128426547e184ea0c02167c2cf0fc1351e2538474859f0b3c66d87f11af21bbc37686b70d8e302c6a387db1aaa1eb46c387cf1ac21ee427a8d7107a2108c3598547048e15a41ff843d071e31126b0cd611af9361e02a80591a7a11cc3dc84231af9361621784529b070c7c1754d7f89ce04fa6a3cd470f59))) (q (ReplayFast.packedGroup 6 0x3dec7be811b091e39dc61682fe9efb3a1c10684f50a9a15242028f7b1efa018474783cf1e353a1e10684f50a9a15242028e8707ad34361968d0c9ba712546e94f7d80c20c5c61c82fb02260cb40494f7b862e019413082229ed3005c7b44f798236121a7bbc08301020d4a7bac495061618aa7b9c37d076103a62d980e89893129c6244f71847e0d4a14bcf5d052d3dbe190835a9edb109c21289ea989310a46244f6b86161b927b4c00f01ce3c627b3ce070be53d9619086e31d653bee2148efa981b02142614b41861613f624a86e4882f105c20a809288af13f460640e98d7e302c21484a708ae17d40748b409ec7046c17e4f618b6603b47308f5f8d8a115a640c6ef0dda1b1c6058c8108dd3d760d681bd004536de2508db7199631a277dc5b91df537162da85b914e9110e6e284429df703b477d846e9b2b16cc21484a71b2a17d26a3c4a71a8e332c7304a45894e29127adc26901a60a327acc107027d1d863b085f499d70b846754f578b6616d447348358942128c41a4f55802600740734f5381c6051277dcefb08ad3d4620184ba9b87126408d8dc29e9f127c2654dc781a6371a7a6c13f028200d40734f4b810a1302607cc0f0b9d35062d68d409cd713cc7354f4982ea20027a3c0c701ed380670084c89e8b1704301441d811e10727a1c5af019e32327a0c4a31c1d3cfe79a8f3d8072050a625c429093e312a6c6c3011b1a0bf279dc5b11441373629d8dcc9dbf034c76f4f398632369a350c0d30ec9003600686a107213cde24e860486c305d41b044218842173a79ac13f028602940394f33802600841d14db7884e36da798c5b50be53cbe20184c09e5b017478f4f2b9e360bea4ccc5a90b5e16ac4cc4f2981ea0b0a483c40f120d3c9e20184051db13c967928933093e24aa792c4a309422492791c30b1e260bf4790c161027d3c7e17e82ff00be3c6a78ec05d00be0bfa68dc07f010e062468d4f1b85020a0c0114f1980ba016c0a14f1789f2069278ac18902813c4e09f8143014a0622321c0a9083d05e62a0859e81af035c32181789e23183c19886049e1f16a43a84f0d83ca178269fc49f1a7e2ffa639c18106ed108e211858718e53c2e133828a9c1338242f94f09894e3862783c5291e0b10241d64f039d660c847044c7398e6114a780c5390bc133ae29c8cea9dff09ec1a082fc9dfb09ec1a082fa9df71b0c3644ed98c163b62762c4a11d893be624b806d07360f9a77bc4a714e53bd62cd82fa9de713e40d7850c9de302846fa4eef891610bc776c03f190b00ec2294c81990a041c6404eeb8b4209ec2df859e8c3f187c2e64bb386422eca76ec24f1db9322624d8c88887f034c21f4ee9807e0e9a734c1df1cd13b9e6e384448be3128c2f84ee58b7e0b5c16245318a623b942e746b18d621bb2772c6f50d9e146263fc31918fd3b8e13d8ee18b8a0b22754c4251d523172663ccc7180d3b7e6e38c7c9dbb05c41b04edb85b2178276cc5bb0c0139e6134828a871b123c1858e7887170e2c1c64ed7860a32fa76ac58f0bd539a62e28e689da7093c10f4ed1834e0a2a767c3410b861812371c6e30e153b360dd821e9d0f0dfc7434cc784d2331a765ccc9051a09a44a64e95861e3a52764c0db00453b1e04783529d8b128c5374d6d892e0e6c6b64ec3861e32fa6cbc31b1b2d3b063058de29d7f091475ec16706a134fe3638d3e9d77041c6a24eb9803e00540734eb7803a3042372c5a10dc932de65b85ce9d6b034c6464eb38b6a0c842f94eb18c1a375a757c60f0c01317e62f8d0098ab0c7c6668c551a01320e6648c8319993a2e2968e0f1d161c1a6eac52d1ba93ab663085f29d57154c296834e9d53371421f4ea7998e1742752c6f10ba138ae29a8e2a9c1f16c47074ea383fa085c0fd4ea191f60c844704e9f8f5a0d8274ec58b0bd53a6e04681889d33351462f8cc29d2f0c7c4e44e9584ba089a749c5370a193a4601f83e69c37386c6034e8f873a3a360e285109d171bc46664da78aa6369a744c15d01253a1e0dd85109d0b0c7c6584e8383761432740ce270889378e2dd86049bbb097c1134cd399a617ca67bc4951bb91e962da87a4988700fc67b4635837a310a04cc0990c691bae05d86ea9b5301146d44649846a19220aac1551bc5372e2468dca9b5b058c6d64d478852351a73dc48f1cf539b62458e6c9c9305a47244e15893638523b5c4930ed50afe0b582be9b1f092c6c74e61864231a2379c16f0de5397e3078e6098b309d472f447b82d211ea60cc60b18b1090e1218c189cff00dc0e44e7d9cea1e0a73dc11b090939e608d8e77890616741804e7580aa015c6a24e73881639c612380929cdf06146e84e6d82363932735c5350bc214a42038d3703ca143a732c53b1cc939a613d82c49ccf14e461a4e6585c230d2731c3310c05398619b8de89cbf0c1c17d4e5d82022eb272dcc9500953966205816f0bfe12fa72bc60d0c0939562db85ad0b662a72729c5c5076139462978533152d393e51b852d1469009e013809688f7032c23d4e4d885e120a606c4ff004518ce2d48c0d0be1025e04b86329c97032c23f8c109c93100c23e84be9c8f14041e785469c8b064c0f14e43841a087a720c49b0289198633081a89c7f125c2294e3d8932114a21ec427087938ee36984ce8c4b18942f84e3988d212ea71bc29f0f89) (q (ReplayFast.packedGroup 6 0x125c1cc8fe2a14b12543154d099a123982851c05b00be179c1124fc7860a3f1a850c70f0fd1427e5d5810116d1427607f8b4ea137017c02e827b18711f8e38787e2a133022404382db0695425e2608489090d4256030805f0a99424e02f805d21210a3e02f805d05aa0a3c848c30505fd1f8602f805d060e1f823f1ccf90fc5423e27d859e8fc71f8c29787a2a11b008400f82849c5f125c1cc8e2f089d422e1848219047e0c040b38092a113008c08f8f1ea10f0e4c1e683e49d1b0e7c746508589f206cc2274f67863e3d9c7d35083863e40947d35081880a327283fc5a10b4a118a656c5af195a39e282ec3db0152417283ec0ab044d41ee1908c52933b029c0a24835906a2674422507989f61522769c4fb0ab61522601c31b18060d6c1008ed29a4b169418b8d249a87183c18783371a8541de2ad8e5e9cd7182c7358ed89b47102c6d14edb8b7e3b6a83ac3d11cf507de17181f6a0e7102c2018d309f8705a47e150718b82156c294506f86160c04149828301cd3fee010801900260c2c795464b827a192a7afc5a51ff538662508e188d4716cc7af85f481af10942d98cc509463d7a05ac0b50296035a1bdc37b078a1a8c1c84fed85a23462320c05f048e3fb2051c14d01461902836c3fb07651a56601831b0d2941ae3078fe90c0934267038d08a0d30c4427e506781720432832c3110281418e6d88214a0c3100c6f5505f9b62094a82ec3f90835416e040808f0835413e008904ea0b309c4174505782da03e282ac03f00460e5c81e505380ae015458750518a0e40f2827c01f07494136010801f050a1b820d1c1a30a95412e1ec841aa09313cc29a850c9f6f3c4c0af813e8187030c7db504787ea0fbc264455987ea1562822c043008a0a9a821c4890962120a820c0bb01ed380e0698e02a07f092c722503d807e0722451cc3d114540ee07187ce8db31b642fa503988060f5a3e9c5530a5a1f4a81bc41f07960f9281ac25d1c853a4e27a8e92a0670f54240503199d60b8429d8729205f30040fb4d89807e3eba64fc3db1b11314e2da8c5318d102b60ae805d015a327a694c1391a51325e0208c96a05b147c1d7502b816e052408641a3842a068c2a3502986da0d942f5502789ea1522812d0110d2d39362458e4ca047183c810c311203f169469250038622400a79bc3191e6d407627d8d52a03716cc6298cc4a03309ec16450178b3a0bf25b7ce071f4d2ace5b78ab315a9405618582fca027172423250118d16401a807c5c908c140361e88d38a017123c62350098b1637e2803c26b05d140162128454a007123c65f500181fa0d72565c0ff01fa2b2a7ffc59b0b260b227fec26b0b113fee24585ea8c4318842e54ff984e20c6c1514d49861235227fbcd53041a3bd27c5c0711f153de62478f789cdf18547374e438612390a6f1c60b1bc53dfe2478f7e9f670c1c7d94cfd808a33f2735c5bd1cd53fd61dc802d009519a6334862d009200140e84e9f9d3e332212cc26104b2024a7f3c60d09123f9a6e3cc7d04d6371a6f1c5bb0c0209346f14ff3862e13f238cc3130e31159e2e085670c053fc618985ea9fdf00f41d14fed815a32ea7f5c1871fd1357e6af85cc85bb183416e4da38482368a7f4c33b0672024a7f3c4b109d53f962508c689e2b017402d8f149fc7016c03083e49fc30e642854f2d8616017402f80870112343c7964fdf89e63f762e281df1e0d3f6e27b83970a153f6627c81af03ae09f40d24fd786220614697480d863e20327eac16f06a13e8e78d8fa29f2b0e7c7ca4fd39aee05840b381409f4712647d180229fa3020c74d4fcf82ba30427e6c145028202f46c84ead807a039a72ac27f18212cde0b0813a9587008c08b8f1e94ff395453f4aad863e3ab46614aa5966e2b0c5568aa49f970e5c7e4c43108a53f1e02e805f06013f162f381449d6f3adc10a4f1580fe021c78a4faf80c23eba25fc4bf1c923f0e0b782fc9f8312147dfc3fd09813ef618d88ee9f7716547834f7f82323dfa11dc23b0482152220ec08108393ee618c834e9f6f059407a4fb5807e142a7d9c27505313ec60b38c109f5f0dfc0114fad85920b140b580f49ef713d47bd467b8cf60a2a606c08118193eae79784869f53044409f815f019935ae2da8d6a9f4f0c7c1ae4fa5822a120a7d1c0db022e3c8a152c5a9054a31c27d0c5c51f2e167a7cfc2c91f3b031c2cf4f9b810602041a84f9981b2008a13cc27704f2008a7cac315072e3e527cbc27d1f2d3dee7bd85489f2f09fc0114c0f8b52303a312c5a90c493e560718dbd9b7a0a6c13b80229f27038c14e4c8d81a616ac6464f918852129c63c4f0b8cf23c2a319c49d0c65334e038873685d70c7c66982ea928f0c7c1908946907b0c7c173481d8636207241ac835107a129c41b499d908220ee24f883a92a7267419289529f1f045424340c18b7e3e3a05fc0bf0182167a7c7c27f05893e360b184c09f17126c1f24f89982204ea7c3c48f09013e16135826912953e0e3de8ccc9ef713d42a6840503763dea7c0c31f1b4d33de6ae809300ca33da7bfc437090529fe2d58a7e9ef70c5c286821f0a6e1382743c8df064a23c273bc31709ea08342a48f7b1d0e046c2478e7705fe09342ff816f1a1d3a1e7bf8e869b6f0c846db4f7f841a3df618b8071037608927bdc4f5041a15242a68061062e) (ReplayFast.packedGroup 6 0x2c31f464b8fc6002c048863f99e615bc58246378fc6002c30ec2410df515d614f8521854203ea1b7c57b15f50986116809d0a2a42ea11acb090a3a2c2a114d0d5161101ee03d8aa082f7010c00580f480f7026c579809d15f605ec582800b15fa0dbc651407598222bc2027c0af009d006600c800b00ea0904678401980860064007801b0fc62c2428e8df280eb2bcc5508afb046a2bdc1148aff06b22a84080807500f6192a114c4d3001608a211ac10100ea01e403d8043001618bc716829f15fe1bcc1ab8229098a434c160865d0a2a19a2114c5ff07d2130210bc24b049a2bdc7168afe816715ec5844043846a010c57b85250a3e2c2c86f8b08808708a4577801f008605646828b068087007c00b822915de010c1508aff016608d428a85210aea0a7c0058afd04c22bec1b38cf3160a05ec7128af90f8a2bc402a86db031a2bd410b83ac84c309842048d0284c32c2c00f857304c115d611f824515f62be404e8e248a430fa4681441395fe362c57c41d38ae64342021c01f0762340c2038b0704522bbc1f4815907f62c140bd80b308022c0c02c80430c7e18742048b0b0a2a15bc584851f03a62bda1dad02d16110b2e32c86388567437457b42ad81562bcc080800284c3308c58242398bf6167a114c229046b007c1d84229801608a42e280f88453031c0628a9f211d055629085270b3d02ce059822902aa2c2a114c01f045105560aa80b2845314946f841558462438a059caf704662be411a8aff04520bdc11c82371616002c0598b070bfe425c21b84c281672bdc1198af9046e2c2c2a18b03046a2bfc11482f715e20b9403d80b308d6055432a8693078d08a657b822d15f6002c00b8229047208d457f809304662be411b8b0b003e007412982611aee156c6f8423995ee08dc2048b0a839b08dc585800b07fe33a20bcc5fd02f1051e1f783f3160a2c0c0308cf2809f090465d400b9542013c0058b05011e0ee486d404f80162c1402783eb2179013e55081cd15e6002c582817b05662bdc02780550002001c578816502ce2bbc57f81011cb634b2027c00b160a013c087c5751611013e0e68af300162c140bd82b315ee023c11c8b0b0a3a0ebc580804f046a2bfc0b7810f160e3fd42638412809f002c582817b009e0acc57b81470c6d08e60058b0502f6013c1598af7028e42b20e6c00b160a05ec02782b315ee051c0ae816115422bc457f8055046a18da0bdc09f1541013e5508515028e023c02783b50fb60df45818b0100b205ea027c2b315ee08d40e68aff021e013c165417b805a325a005caa100162c240478afd0bbe43a20b6c66b15e5002e005809b19c62bca027cc95009d002e1598af70cbe051c54f86751606016400582391616043c57f816d15de3c1400f82ad15f905b611a82a10c7214546cf410f82c205ac579810115dd002e33a8b0302da2c1c32f808f021e002c86d410f80b20acc57b8045028e023c04086270c5a32d4322864f1b5619746d48233045a2bfc0b0816b02ce0b2c5798aef15e2107c6bc846b098a043c34a817a8cbf01d40b686df160d05b61598af7028e05b40b7816315de197c57f46df87e242f232fce5d15e50ace55082b3047207b65858afd03da07a45848afb0af62c14292906c813b027455042b38566439c5858559a1ae363a159d0b915ea438c550802b053e027402486270c8a0b2c57e82b315de1b7c87090c515e10b2e0b0816b02ce2bcc1658aee847343bc85f8b0904722bcc8758afc8473023c877810115de026c0a3804102d62bfc11c816515e2015431f865f02da2c1c2f78d270ab143a669b83ad08ca118c1c3849108a542fe0a3808f0102437c57b82370a2e42fc577810115e605740b08af115fe01541508639013e43a285fc237028e057c579809b21da42fa877c3f3217943b61dd83bd1602345458250eb811e02040f98afb0ae643a63358b04a1cf2bf40f481ed15f643962b88b08a1c7437457d50e1a1ba4382165c2cb15e1438657d8aa115fe0d64117809b0c9742e43258af4a1bf436486ec1e915f9436e69b8b00a1b315c457d50d78a4a00846f850d583e62bf2869d0cd02f53e760628f9ca1a30b0458550cf86ce1bca866c10101f51ba6115864b0dd2080a84bc16f0bfe150c84b84c2a1972bf40f28af4a19301d403c83eb07da0fbc5818b07161601843ed8da319de2bea674c22d04662bec6748af89a9f1b846a740fb81f62bba6c2c4991b09431e04f804ca18b057457950c3855e2bf210bc085048a085c1324e2580ae3892860caf90f8a2bc285fc517215a196600080090cb133be28a85250a3a2bdc584822d0fc6157c6778b0515420ef485dd0bb217b19d458150bb80b20fac31b50b983ca2bf285bc1ed15f942d66ba9006a1670c5c0328144a163131c5d34e979d2e2802722c99514060c6c4e54825904a256c19289a2904b0c8418f894c903b203440e8824902b39140ff480d901a2052857cc07132926864ac8325134132ce04d8cb2901f0c244074fa5891e3e921efc49b07bd2dae5b58acea15b08dc31b50ab898a1172407cc3902ce0bea406c80d101d27c60d38e4292970c7c190894a93d326044dd831b13d126fe4df8987063627c279dc5b31e753c660718f18a153077c0fe4f19862a126478c430380c2017c02e82ff060617a42ce84869b77016c02f8dbaa14f)))) (q (q (ReplayFast.packedGroup 6 0x3be1ea854681670c2c05940eb864a09c407682a4816711c47bc8fc31e5d02c60b784c0813b08342a6407f8046140c109807b87a2153203cc3931c7901de24c806d07360f9203ac30b203d012e2cd85930589010e0dd8e92808309346d24025901a20741908325102d00661888376801717947e2400982ce2cda003c0391f5d00162b484050a99000e1e58d308003000457b90dd0005000657e8001039a2c141168afb03e6043a001cafb000208bc57f822b15f208c4585822d15ee430c60a400180ea000400190c91b25000e000800500ea02c485e817b15de0fcc1f88002800b001c000807902f62bbc03a809501062a8400580af0156051c5828af316160fb40028101160e2bdc57e90cf175a2bfa003c00100f205ec5778075012a2a8414f800715ee0ab4000829f000e2bdc004840d00ea4324058400982f62bbc03a8aa1160a364c0578af30c5e2bea003c005160a310458481ed00ea001458280af21b100161f683ef160e2c2c29287ec80072c2c00c8b068003000c57b800100ea05ec5778aa102022bcc055807b15f500060bd8aef000a0534002804b00062bdc00082b900ea05ec5778159160e05445788a9f0fda34d40aa400180ea00140ab86270cda05ec577815115e2012c0018af70002027457d809501062a84005800915f2001c865400983021f12003c18f0dd10016025800315ee000403a8095154201043318025005a00ac03f8b00800305ec5778075012a020c550804300162a7c02b805900aa01dc000800715f22c0c578804903360bdc31387b91822191423b80ef216640a467f4003809605ec5778aa1016618b432e8afd00060d5c1b48af3029632ca001caa10016001457a818d00ea0254041804b0166189c64d81cf053e002433680fb15f61ba457c81d102f62bbc00187c519fa0544578400982f62bbc0028af5031a02cc3138c9b039e2bf40258075012a2a84020810101d62bcc34f8369001102ce0028af5154200ac0bd8aef00ea0254042804902022bcc6c9816d21b5001603a817b15de2a84002810115e6364c0558afb15fa07c4059400980ae01540048af915e238dc0e7400580ea025407d8afb03260d5c09e8075012a2a840248157000200120c9c0fb15f6012c001800500ea05ec577814b15e6364c0ac8b07009615ec2b9823503a5055e03a817b15de052c5798d9302b22c1c04a8aa11fea341c580400580ea02540428aa1008218ec3318667000a349c0e8400382f62bbc03a80951542015c02a807715f22bc471b800281f7012c0bd8aef00ea025455080ab15e6052c0018afd053e0d9c04e805700aa430204ec17b15de01d40558af3029602540428aa10082198c01690da809701d404a8aa1008205ec5778aff02ae03ec34f8627009602141018b01013a2bdc15086390a2a0eba04ec04b02f62bbc57f81571542010403a809501f61a7c313820316020274012802b00ff2bd40c9807500fe010c1be8022813b012c0bd8aef15fe055c550804100ea025407d869f0c4e080c58080430016198c8668af3013a364a101caa1005a01d404a8aa10086002c0b680491b2608da07dc059217901ee1598d9280972bfc03d8af700962c0403a80851a6d02765508075012a021407d804c809702740038001053e05ec577815700ea0254550820315f602bc0558b0515e60ee40808db50095080e04e8007053e05ec577807515420acc6c98af306b2196a04ec17b15de055c03a80951542010434f86270cae080c04e816d1601080e0bd8aef02ae01d45508b051b2602bc5798afb06b232ca04ec17b15de055c5508075012a021403f8043153e2bf415582b5013a2bd40158c9701f70ef41da409d8326353a03dc17b15de2bfc0ab8075012a2a845d6829f02f62bbc57f815700ea02540428aa102022bcc6c990db005a05b41dc8c970c4e002464d81ce80eb01ec04e817b15de055c57f815115e201740ac8b07185a2c2c03a85731609027603a8b0501f601ec1658af7045a2a8404e80430016080c57c8217160200b41dc816d192e189c02c800919362c0c0e78401053e362c2908afe842f0df41d68075160a01ec2048228840701d458280fb00f60b2c57b822d1542027402080571c4a18ec28a8cb502da2c041be8df1045105b601683b9218d01d610b8074829b052c57940758cea2c0c1fd800b02da05346c58af905962bdc0c880fb00f608b40218ca50cca32a4355820305ca0f1c234810900e905b633a8b0300b20fec07d807b05962bdc116809d0016085c712816d0825085e28a906c82db03ec03d82cb15ee08b404e8043001615d431c414d95fe056c0a68b0709b62bca07dc17b15de0fa403d8aa1001643bc58580fb160e0fb41f88b051606328410b816c81f743bc585817b15de01e403d809d1a0e2c0407d8b05003233bc6cf40fb954201e403d82cb15ee0fac1dc8b0304c21f6a075c29f0086002c07580fa86df0fe482542cb8596092c585807b216e4392165c2cb160a002c1fd809300361f8c584851f1a390b2e03d82b3849e42dc1b78b08845315cc585407b95f601ec1144237a19a2bca03dc2b300f61f8c00585170c3a2c2a03dc63716161f8c550800b0c7e2bdc11b864b19ce024c57c807b047e015c6528aff0cce193c0bd8aef02ae0a8487782ca8c9f2a841dd8b011a0e43bc6d48b068c7f18dc585823d0fc6) (q (ReplayFast.packedGroup 6 0x28a44d382e712ca170c51b84270f421e7c29685ab040a18842e580cf0dde226435b86c7001a10f42aa803306f611b4239849d020e18042f285e700e2050a102ca37134e28a43d0879f0aa200362d584270c42172c37786f50d161adc367843d006614642c284f109de0e4400686a5016e19cc17482ed063a0812173ca3704e20c6c44c8c070dde1be4345869d05ce36ae1ad8201049e36e26d4d0390a8d2fde2b08ed897e713ec2ad854e97432fdc5f9846b174132d61848cb480ff0e4c1cd807e8de7166c13d86f30a9136961068ef50139368e1cf8de108a5368611d80a704c90b0616082f72019363e20584c085830f4403d854b09f60b02238c48f08e133be0718cee88e30c1c08d8d8f08e2037c6674d93993640cc0114d8f9ade09d4183811b20ea0a946268f349af3122425885990b26120429f8cda80ff0e94806811f00fd35a612a859e9acf06fc6a54cdb8962336a6adc06518ad162e788858b060a42926a1c55b1bad31ae63584ce9a6b3f3c0a24d2d81be3e62693c0bb01e934767ce80f49a33038c7d94d1589320c32653c6150622329a07dc0e301f6167471e42dd8b4a0b72681c0e31c7933fe1858e1e99fb06dc07d4cf384d23b7a1d4c31707510d7e719835e99e318347a24cef89ae3812674d0a508c1339e13a8f6299c7038c18a8e3d0b3a0a62667c59d193632ee1098300997300f479e4cb5841a313417f85910b3609ec0b785eb0bf2354a17cc59f05f2418a2c1c6c30b0532ce2a3854d048e418a654c55b1cd5329633a8d728897169405f844b0d5518d600f87cf0c6a3fb2650c317043d24b602e8e88924f3c94493892c86ab0d2c75783549627014c02c8b12944f16b45134c9f980a114a4f1c42913c5180e30184ba993710dc21a80228c07130c3068602992f13d457dcafb0af5325629d8eda991f02742028d5293e3093c4f84c87811e0f5a639c62b08c931be281820b0a91318684e8acc98af0c241068222926f017c739441f8102023c20f4927926e129c4934c499dee2a4a620c4a1093e28923dec7bd0b9530361a68f1b1b192efe09d8145091e3ec25d6c60f1bf52e0e10690268f9f0b443e74b678b3a10c42198f5d01f51b8e3718da696bf165c2cd8528968b170c2588e56966f06ec70e4b0b820e2c12584c50303492c1e62b8d7a95fb0c7c57e44cb8da61a5c0ba8c671e6e132a582d02506b92c0e119819104092c0620283d695ff05841594afd86ba333c6664afb8abe34c257cc1ab0372008a0aacc8f02aa077c1424af7990e1d9257ac321063e2372579cfbd11f12bc618d9058956f2d145658b668c5f2e145bf8b8316be18bc55b4aef89ea14ec7414ac38a8a167a550cc0103c6092c8134a9f834e3a12412c8251c8929fe18f900694970c946344a278b5e16a44c34955881e292a40ec1750cd517c62d985f0902f122c843480d862231ca375c5990dd519b62c6866c8c4f02bc31347b9880e36b2394c2d51a851c9627d90708333066482843f987f2327a373c01b0dcd1b7e2e486de87d718341f544bf8916359a0b2c05320a504860b281208807100c25f46fd86162b0a37dc27f1f3d14c62d685308dd710d47dd422b8b66312204cc22b01311ba600886ea8dcf003c79646df8b5229fa36dc37d1f911ad650d8a2d0946289a1f1c6751a2a0f8a23ec5470a9a1024738416d88fa05b2355c03b18dd1a7e01c837f07ba0e92337c2f70102020c7d88eb7017a42ca1b5c1671b150d8e1b1836b0bd519b62c9859b0541115e07080db08ad19ae7d38ccf18e119a62518e0c8ccb0c6c32c466387323f6c285859909f238f46b68ec885471a14151400d89e2003232fc2d506e50606188826303020de21b9c60f06e519762508e0c8cb72efc2ef8bb083c307840d2465984e21c7232bc5b3063e335432ace070be9193e249862a8c97033c7ac46458b7a13cc29a90491e1a3c1a31fc4931ac518e6187825d1d9918de1d083a7007230aa316d09f1599189e1ff841e8c3b156c698457d8616123c08d8f348af715342a38575848e15a21dac4510769149602b866e8a4302ac0c4451fa11a348228bc2130349136e01e84511876039a259c53b0e510b4e1698d1888ef176c2f5437386e61812209c2710dcd0fce276857d0e4a15221f8c7bd18e10fbe025852887db0c7c66240b18162178c1f683ef07e609340b785ff07e20c442ff816f049a303408d835505aa1032058c5ff07de0fcc188840b016218542f5440d84c60de21f9c24d02de17fc1f783f108160d4408d84c287e3050483286b487df123c24a8e5887db17fc0b7824d081630b46c5805d1a1e41943bb848f19710fae2e084b50aca18021b9c60f06ea0dcc6d18602878f0c5427e43b5807a3ae41d343699a420eb21b3c2951b210b2e29c8eda856b18546ec42b38dfa1812156c3f907ad0aae0a08035027d0a9601d803702850a8669083b084c3251c4aa4237894236bc23742358a9a08942028dec845f3944727422d89663e92114c021042a091c723421785ee11ea101c20d061208920e6c0df039907b673c8c611d65074e1cd8e3e83a30c5c09f41cf862606dc7f641cd838635ba0c9c061080636820bdcb6d16a203fc569416d82d23d420acc1691821055e13d8e54829b18541888d68828f030c23285bf058d04f630987291dca07ac1b9410f8b4e3fc207dc3151ab5) (ReplayFast.packedGroup 6 0x8d42a4413d85ae04f2742c05b21150c0e18190888cc7429c3314e5b9e3a3caa6eec5371cb5366678c8f948ce71654339429380d2377213bc59d052609da4f1c3151f250a760de803d053909de03c827701ba074c13c4343868a0d0c6cc49e193c6278257fcaff1cad3a0e0c284951fae02f483241c7861605120dac5e7043d03ee07180fb1c7a071c0da4e7382363632738c1431bde24b2736c311092a168c3154e6b81da35aa734c3fd07fe0d5272fc1670bf131267628c48823b047472f84850b3a3f0a72fc11d090d34362cc8d0d1a99277e4ef831b137139766e781bd035a30e26e7c31519ba0a7406f827898730c54696827905310db618b81170dfa050c61c813f00ca139c1b68def1b9d02ce2e480b2836b06d46024e5b89e63f8272cc5a30c9d395665f811509620aca1d1d04d0745394670d89948a0f168c2838cee9c9f17242314e45810a09926f8c4b50125345e6f88d170c0138fe81386b30ac20f5a71bc037007605123d6c3970f5938ce21884331c490a5e71982970a5613d474185330a5a226a719c2970a5638b66888daf9b5e34da623c4950c2a311a713c1bf1fd938960e081af004513e627b84f901b91eb6279839f0f59343606d8e3c99ff34b43e740cd82320332677c4470b3d339e1ca850a996f170c1a484b70c09322e24485ea98b300440394c4998922a02607c2ab00e6419250bc0811e9520762d2842f0b3d1eb62d28c051f411c061a380928dd70cf419f809281cb09cc15880f501760a6206ec0e501b913062608169090d1ba65b6810115a510862d484a10841195601f81f88c6b10bc62c4625858a0b240b584fb1a390fbe18c865506b9037606e8022847f171411f824107dd0de666187ad19a90a5e2e48297045d0b360839010852f077c29982970fc614ac166831105aa18540c2837506f20c64199833504c6024c6eb8a1f0c4a28a42538700859b14cc0ef85c51bae274c31a8c0f134e0c6413d82cd202918d618f8c0e8c4b125437583f1895e0f4c2404297852e285a166c0c305990a5e1f883150a5a14cc3f18635039e234c16882730b8a077c14b82c505921ba419a80f487e31724117881d05aa1894299852b03be269c6eb890f07e2069c0fd4c598b4a3bbc37f4a8581b6327a40ec6250a661ba64d38dd713a62074415462598b20cac67f830b0a5a1f8c10286e915322a142d484a10c4a15bc2104c598a66274c2998dd7105616a40ba8cb6981f31c437c869d181e28e62b8835a8dd30cac16a8e68852f30bc0e783070b4e09ec3f185c503be0b243748d21052d28d637d8fac942f14cc51749698e4a090c769457786123fda206c187081911c60678e3c816711c40598a39113208bc3d1830504ba28341068e43203a13ec2a68c8b037215741e78d0d1e5511c651c80b308e22264487800d12d21bbc33c896504d20a2c0d3903488e300346eb8969147222643768c0b041a11c462c8f39146911c6106901d0aa23ee462c40ad893602b222ec20d05fd02d607e80b4839b09d40e68c4d022e11b2059cdd712ca28e44e980b3121e226422e8a0d0aee01c45d981a70405117619085af069e15b430f40b39bae25944e983211472003422e80b314521c042538a1e88bb28e413a800d0dce0c2c50b845d1452046c238445d88ba2262238cce71b1a05bc23840b3885e39b413a8cef0165110e21384431991287635a84a1094e28725b3cf1916cd387e18b8e0780e2126c0a04a39947228da6fdc0ed2035378607684a718a528e64d38965001a28e441580eb143d377e12e8dd98c2a061400c410f8926043a6ebc00d147125a62e68ccd0b5e25a26dac55d0abe024a6d7c55d080234c26d6c6751a61365e8278c9e9a6b05d46cb4cb78aee32da67ec25704be024a676c60d09d6416c159473b82be03e215cc2b903e90c760898258801b0c74188800d0932169439d4cc7866e42647f44cbf9f62304425b8e56991b34d40a14c7b9822419221ec33919ed0c7618e800d087a182c03a443d913210f44e94751819e308221ec43d063a0c2c51b875112ca083477e475184d2301c66385af0ea21be40d380cf0d3a3084506443d863a0034487827519f90c7618e843c98cb0c6c0ba8c650cb130863cc8edd075100ce18b80328f43002c15980090c091e7e0618fb6887b10f423246a5a11a0da2339c59d06d1197e6ed8d5d012602a4697445582ce3c8221ec9a7146e274c32f890f04d6003450f85ad0c1a126460486ef0dda1be43a8868b0d7e1a74067843d06320c6c4b285c30c0a12742588a290852115221ed007087a0d7232fc00d0c1a12642d28c7a8c43098c676458b8962162a30ece2718f9003623185a1001a182c2aacde5141913c606182c688db09546a9445d836e073c6b78f4312c9003618e800c8723182c67240ad80e21e6470a8f8b015a050a102c5c3040900360068a0d0722117221ec10702e2074444c43918c1a12c444c8c211b010dee188849b197d0036006831d941a2264173c60b0b42307a006c00d142d081619b865e801b00345068a29146e081448782e712ca397c2ad8a35191a20aa173c90f0b5e3ad441542058c1e3392006c00d142d00ce0388224801b283451489a7146e274c1738965001a28d4019852b03be1c92019c61d0786109c019849d08da3a9436440338ab6170c7588609145e0c646ef882a801b))) (q (ReplayFast.packedGroup 6 0x37616280dd05a21f84306810f01b2235206ec2c514b20366749808981120b7c06e8275185e3ecc06f8d1901b20e9206ec08905be037418a80df039e09cc3e782d301b206b44d040df81ba02241c887e08113022418380df1c4e073c0de40df8112037406f81b700e2080a06fc2c511aa1f84044830701ba0a6472c84668113037c3f082d1039e03ec04480dc81bf037418a82c50b4e193c06f88d501ba169c18a864f01be26841e3849b1e2a06fc13b8c32879b126c64d83cd1a723e1c7c781291f7e1cda06fc3c709360c5478a81b7052601c41d480df006503ee16280dd01f63c640718b6703a60c5403c8dad1b790a660df84f884f30e7428841bd858a235206ecc8701ba09d46178fb31a32036414c81bd04f20e960d6845e837b321c06e8d19062a169c0de4299858a321c6d480dc837b429422f40dd837a037422f41bd862a321c6728279039e389c45441ad8b7e18442f081e71f59037618a8c870b4e278c0718ce316ce03ec24c81ad036e06f414c80dd074a3bda6d4cf21185d359e5b480910af534d674b8a9a99ff075c0ed8b68874b166428083a508a533b671f837f0d650ace1598cec99e312c47bf859d0b2e33c2564cdff159117ee2fd84be8567135c1594c8785be0b1452c8c871acd0ace15981610c0931ce6398a0099e3183472a9042990f0b7c18a8c8705a21f8416f8cf0990f03ec29e4c739e6e2a421c1c0150026158c2b082151e550c4e2f485e71d12120a12bc253048a0d2c0108c8681bf095c105831301be34b472383cf07063e2a189c49b1ce23902162c2c5039e1f842d38313214a404a226c44d18e533c62d38ce8905f20bc41342c5858a17247964cdd8ac6181a4c7c5fb1b511dae1eb90611e0d08a612a8229004503be519805f04aa03bc01142c599e2263c81d8e4e82d71714072c1df1dc20b140b580e4811309cc66e81ad0f9e037c06c89a10ed602241148cfe99e31f848098ce58b4e0c5485249c78ab63ac467884b7069619d41228bf293430c541e3849b1e2a271a4c7c2d10fc2263c454860d19c9263e1e382d10b92263c401888d10fe233469a8870931f169c3f0830708ca193c45441e583e20794392494b931e252c4d04f379092264c4e48c6514f13cbe0ba8c6a834b13d40d28edc9c473e9c7b386970aa21a2c71190269e5b03ec2314d8d8fe236340b582fc9e570f5c2a64f25845a024a78ec4fb0a92090c294435385f60d4c769c2fb02ce0c0255bc10116ed1f8655b8f730fc13b1e14e87f1027d39763368ed29b5f02440f14ab79b5e1f8613c87e1156d36b60db88d4956f0b7c2314aab8a3a36b214ecab7053a2aaa722c51d09b234c26ddc4bf106930e6281808893fb08ec13247198b8e167a370c7f120ae393236dc6db064a0c844cd46db92860c7c4a846279c8a114a044c08904a909e618a862709fa09e468c846284f3189c27e82790532038c38c86db0c4e1b8472e876b0e651b862e38cdd037e1c642d386e1071627f445442798b36425472e80151b7606dc13c8c389b77189c27e89e308c51b6e36d8cf91cb91b6e3138dbb092a3b1c36d84629d8f189c07184631b77184476644358236123c21a83d5090d251e0488ec68c4f189c68c845e8c4f0f1c313894709363c5472e837d13f9251e4a38e5d1b761cca4a3c37d128d30ce0df8e1c8c4f01841c28e5c8707008400f83831e3a06dc6818627075127f624d8fe31f16271e72e89bf8a0208a61148c92931f271c4fe831b131d267e04180850ad1098613089be928f338c22f42a38b6a17cc151870684c309841928947133d27a61088c9292a727a44a9831f0642251211ec1ff047a07ea044c05f011230ca790c1bf14b13c762a68c410a8d39162cc909518091b9624986e49b9f0244722427984ea09e41148dce9e1b023404082649e0f15843034dcf8b36324c13c4cd999b22a2268ac4010a9d30ce2808a33186615a2649c3cf0a9931867d58482987306fc4544bbf95ae2ed40808b7096d3085400241c39b9e06c40e18c38967731845b4429b8f12095213bcc9308ce09dc14d4ae988d62ba255bcab70206040459d457b9bd615ea565c01f074d2ad60058bbf06ed0f1e55a83c7156a184c68a845e956b169c6238464853b2b2c55a40dd853a01841bf80dc9e0336745ec4ef78b2e32ca417c40f105d3b4e33a8ed29deb19d4777cd9f1ae5037613c80dc948b125c1f2495592aa103c5224ee58cea3c142a74edd9c3a3ebc3594ed39b3e153a002c0050a913106123821497b328cc27080050a0230ca519c5490a96018412a4a1d807a0e9a35aca1d0d6a31045194acf9da62f641de83b7159d2f6656b83b917b13b6e53c8a87094e2a6a206c6150819037606e82989bef1fb46cf8ed8989737dc6254ed397be2b4c1dd8bd49d9b16f416f8f009acb123c6b24d0da14e0e6468646b18d621732762c5c319b53ade00689129d6b0c946d34eaf9d6615b47b7462b891218aa752ce2f073242140e28c9e9d131f143034d998dfa366401149e19eda27826d2ce251d25353607080db1a99366608b84551819340e70a8faf19a508f611e81e28fc32d9c68140fb837e03ea062c0f701f203147d444f9889e429c27c8e2e847f08f411f41cd8fc20732663c331198d03ee6cc8f1901f5339e1848da4996f183465b4b1389ee339a16bc055162501e62188078846b) (q (ReplayFast.packedGroup 6 0x3ec76a85fa81f7046c07d4633891e3dfc0d243f18b2a0fc2315c5a5188d18966028d688c3b02f475642998532315a300ce470a92084c01145fb87a23de22fbc49b07a2385c83a811d1b1d171e664864b200d14c62e386fc868740541418f4c85a310bc15b42c5858a0b44608406f8612083418e853102aa0a0c57c406986120834101806f00d2055402d8f1b1cb63b4c1a1816b0796152a18ec309041a390c101815500b601bc78d8e5b128e0c722e5c20d06a5171e1098e5a80ff10bc03f8c448b4f39e4427457b8aa24072160c3d1013a339c2cc82c08acf10bc70b8d810aa218ca298c20d203a157c1a9444d8502113228bc60d196e170c0b586011bd212d438044ff9a9231fc72144f9840220f226ac20118a912be2a98530891b034c30e444d8a06145a056c3170159078627f81e087fb14044f441558a02324a06cc0d902a907de04481f6874b022437f437385e61bca0d2c1a51b250b06160907486db024464b43478b6619a218ec0a71d090ade3bb849507e23c92152c09d191e0f5a14cc20d19ce42442bb8405063908b61068d53101e36d4002420f849a0dda0d2c05d00c212120c5c3171ac9054e7498098819b0c2c77e40998b92119404c85a30b921c3c70e84f5019a170c1b68462819b38743878495046a026404482731c9e0e7c1cb86df0b9a1bbc345822d019a35647bd82a50402008c22884e709aa07447bf810702a6351447e8d83123d054e36f89b90b9a266c377868b136a26bc1a384a71d15033627a8e1d1c9e02641168cff0e1e0e5c1cf8f97046a09cc0a98171030627f40fa8299085e20740c582b71aba069406d80cc834b1c3c011820f03490a6636f85cd0dda302c457887b0cd622ac2a98298831712bc1e984be82a7026472784f51c3a08b40a9801d01b6359c5b48119010636cc09d415389ea38747278099045a11440a9857b010a023c6d98f8882a7393c70e82730112026427a822d19fe1c3c1cb839f1f2e0694100802303161b7c2e686ef0d1619e423483731372247c3de8d451992340405b815300620e4608686610ca10dce04482350132393c27a8e1d045a09cc67f870f072e0e7c7cb81a50402214443d8c55110908b63878e1d072e0e7c7cb84f5061639dc18a822c86db0e7c1cb8f9719dd0d1e48a8a7f13590c560eb8516860f10a47fe42df8b32353471e42d3893200440708c8c85a3316415942c5830a12541888c0e83c309f40f042b3830a12547418c7a846b172423280df8b46311a05ac3370b860dca04cc0df0132168c2e48e1d10ce0c5c2268099016a25dc2d4897112be1a1c251896c816b037c04c80b50c1a349443340b58b46172406f8e1d073e0e5c27a870f093202d418b8d25054a008c27380430d5a0b1205ac09901be168c6238499016a09cc74985d10dda302c431895112ee3e0443940dfa01e13d470e8099011209cc2d18c4701be0acc1688317046a4294100895111c6250c62a897685a30acc06f8e1d09ea3a4c16f8f331acd0ace04c8e7710cd037e2d184951c3a1c3c04485c907220acc18b8d59214a0a940218c3b1d5a037a159c09910cd0a9e78d8499004611441b640998b920264232422d89320e7c1cb802308a2037608b8f3e813308b404c85a3062e429413984950b92387427a8e77188e356406e8e930af6023c71080cf09ce12540e88c111aae0b1461d422d81320c5c2d190a504ee39dc06e8e1d1aca428c15282730b5e172c37786790112172462e80cf1d26037e2738317092a0744697811900d6171c826802281bb09cc2d785cb0df21a743768c0b0dde1a2c0448e93074a300c48287d31205026624a80890b4617243878e1d09ea311c04c82d30c1a4294676830b04860b7c1cb82e301be35cc2b085631aba0c5482d804f03e902d670e839f072e1c3c1858f1b016a11446cc40b589ea145c74983468133168c62384f51c3a1c3c13985af0b961bb434086ef0cf2125426280890b920e441fe826918ba39e401882d30c1a429467884b11efe0acc2ca830705a2368c116904301ba10ec1718faf025a049c2a1816b03163f9c78b8095015e072c15380b516322e9c04c8ba8860f38741c782730b5e172c37786b7060d0b4e13985af0b96168c62386ed18163a4c16943fd811221421d2c8f911ee38a44784391988e1254185811b086a18ac65c8f1f199e08b46064383881e295a1a3c4f518022a840ea8004862b13ac223898f20c50c4e184820d046908e61e88e1700f6082c0118c9b1a7236040648238860f228c45042df9c3a13d47998c3b04ae158c1c182151db90b4e45588af110a38a443342d18bf635ca162c4470e310a961058f7a8533276478489d684ef185464542738a56352a12bd0271ae608540488dea83cb156c81341cf89a6105c1a38e56837f32446558b02837b0ffc1fe8606836f05ac2a541ad854a3cd20b5c5630ac2024a087c60f0672159a07dc3d1091a403424285990bee385a072c4911f95037e12b876a81bb0c4c813408981120364183827501ba0b440b540dd81121f8406e82df1ccd03762d380d90fc20374071830719d1037606c8d6f0fc23ecc0f2808881b3022406c82df1d9a16f42f3860b0fc209cc07240d988ca037404485c504e603640ef85a70c4903761e38089138e1f8206cc2c501be0f1c16282d101ba036463940dd858a037406fc1bf1b59) (ReplayFast.packedGroup 6 0x1a44e88a1f1446224c19ec25d037627a211cc28d0b0e10fa034c33d14420fa4511852d0b56173444986f90d3a287c27a8387144a1e7459b81bb071e054c227823900d2284c50d89a50ea2110a1f4c41f143d0f363058c94870f0cf45108553070e269450f83e903da25841e68a23083f2bbc44943cd91e20c641e643e9870e269419e8f3b034e0fa4704824f1c86224a1f4c32112c20c641c389a5079b0f944494387867a3cec135831f070e2ab42f981a70e0a1c2c345869d107a3354100824f1942224a1c3c33d0aa628821c1c08912150cf619e8a1e86db17142d187ad04f6347a19ec04311250cd615482e28667173466685ab147907160e281b300450cae251865685eb167c61880c91b110b4e22b8e3c85932b4456a846b157106060c08c4914f506560ca808903910b1e1988298857f31342cd809c857b161427c83f2823b0c2c24783d10bf641d408e858f0b3212f433042b58d660db46cd4239966e0e5402184f500f6385c1e88239040e085466942a18d4a0eb2142c08301020d2a132c51d1b3d08ce17a828483cf0bd46ab41db94b625cc19089da8303312466c415782c2058c76041479bde267c74d8568826339cc26140c19a42345a056c2070449027e0a289fd028501fe0088aca80c70e2c1eb404d9bde1aba01dcb43158e03fc5b2400b801600ec232860b059500ee0058df708c9002e232855f0296002c23285bf0e02117c026803b01c2036c7d6859b04f634942ed81fd122a07ea026c4990b7e1c0445085a11c7a013418b879f05863ffc16484551dd61bec7898c7719ae055c25f8d8903e9013624c863503ea3c3406085211a46335c05381c6807716fc380803b03ea3c340608d272032335a005c1df08ca06046fb81df08ca02b422f85bf0bc2179400584190b42052c03f83b50892038406d8acf070e106425c82330d6a35a456a8bd717ba0af4016809f009a2acc31481310c62018c596407f83be11942df85e10bce17943cf838700fd02b6232845f062e168424c847680ff106425c823302f62d4c35a89550705002e23285bf03b6075c0a581e70bc2117c2f284650b7e168400580e101b60ed40118d03083e328c1e6400b80e2117c2f385e50016050c056807900fe05740ab839b1f46051a03fc4650b7e01fa0f3c1eb03ce0ea20c0c18104ca22a20c0c465030230d2132c18108ca117c0ed81d702960a8401d83b503fe09940578c88854316fc2f085e70bca077c0ed87bd05a6203c13d8f2309e2166417b80048303060422f422f87fe3b620c0c18103be14f42d285bf0b3a0a820c0c181045e22a2119c4b9083220bc41a8bdc845f077c29e8eeb03ae052c280861a842b0ffc2b4418183be075c0ed82151cb9051e75e8146829701142598463008a12cc2d182d508ca18542488e35056a0c4460d8180813302641cc8512829338bc04c40b58b2a0b1a022c2d5016a0b540228a290c2a2c0c3a28a35066a0ccc2e287010656094c0a482630679052616a8ca6808b28d451488af16060afc195833505aa0a7c58486210a7a08bc1f48bc303f62b5c5da80451b3a026c5e58057192208cc333863b029605245b880c317312c2629e81fc857f0cac16a86150e8a0afc29e822f177e200a581ca3506ca28a430a84df154341fc2f54a3594520b540a64a29915e1192478c297069d22be2e482d518b623c430988ae832301140c845258a6a17820c8c191046614921e6c31700e23e2c1e6814102ae0e2a3b2c4a118c61d924fec15d0a410a4e70a829311ed27a61d481528473168c27a8e8f0471278e30e8e14870f1fb43ed83b1070e12024ecc7db20da3dcc1ef49c78c22325215ac5a3056923c647888d4937313d400249b5871e34424d7cc510ec9268629b8fde8ec316c43b040b5862202d24cec53709e62c4c7ee499b873a38724c7c4f51c2d25c62518e108cdb19b47b9850a92db141416f49518b7e14d47158dfd09e616840ef86fb06fa3892278c27b09e20bf231ac5bf0e0222840e4903d19090b4e2df86350e02072473f82d29287375c2508a28923f0e541ce8f96922b08ec78048fd84762f62213c129044508de213823691ef40dc20c48f186f622a219ec4fb1b6a3454049422d84f635241a08c4d067a238c116825f1ab5238e280811704aa2be40358202915f1d1426f8ec291571bec011413d84f60cac182813c914712640708cb91c7903060608f2885a3030c630425b84fa075c6188db11611060630a8ca7029a060412d833505a20b12450c5bf0b420b1e2cc859d146901fe21788671b0240342cd8a1701863094163807f18ed157e2df85a10a72077c27d85290abe28d413d859d081219d46598ea31a1522161e78f8a8c3735b47d143238646186a1f2c27b1a910f8e33a83e307c921ce2458862868309ec1a08d4890cf360470b807b201a285c0b4893690c710bc630480f8b4a074c1d247e183be3b8201dc03b03911f4e6da8528862b09ec18a47cf9466153420280408f7b07ec0ff81db0ed70994274899c8e33082c31941cf996e170c0e7470380d60b4a380c01d04fa075c7d646ff87260f3c1ef46f38cf21a2c2e346df893601b4748461d80e20c5c24d87990c3a0502356c20b006519ae33a83de8cd307240ca87028cc330ac2a3854d00ce24da325c117060117de1e7802281f703ec18585fb0b3217da07dc49b0616))))) (q (q (q (ReplayFast.packedGroup 6 0x61424a86f310561a0c32c80688573375c192824b134d0ade14f822113a60f1c4878dd70496269c52587050cf21a2c7658e79019e069c44c851b1419092e11089d3053e02cc51b86130b421552110c24b145e08846eb896500d20c842da84a31c1615e4706424b844202cc51b824b11320c243728a0c8497269c6eb831f1132283428e8089121d0886044890f1bae2264506822103ea269a110c7a3045907d618f851c83d7184416541e584ba18e40dd903083c724d448c81c510b106f62ef8e2c833f0b644a8410f8ab617042fd810e830f02441eb417f8bce17943b5416189ca0132095c0ff15ad039e4e289b1038a21f2072c4971d49004e30684b11a8637dc044816101ce3f9c09580130e4212c40728cb70b862d140278d7908c616942178e4d097e361440e82f5066a0ae2072c0130112058409580e71fce1c8425882e301ca05fc1258187009e20520bfc0e502c2092c0f1819f207e3004044801305c6039c7f3812b03d614f423186b30d6a1b8482e8aa504422012072c08900260b8c0b0812b01ce3f9c39084b102fe14f4231818701ca12fc6c2804f07b2310c0fa417f81ce3f9c09584b102fe061e0408463097e0dbc6c2417f8112004c171816101ce3f9c390804f03f9058625880131af218347628cdb0c0e165482187c50a9104ae306848902c21654821812b1d39058624484b102c21674306858f0181039e07385c31d8a1c842b0860281cf039c2588e570b2a12240b0c7db0901039e0c1816100261c8425880e7008209342028e7b0695039e66d85952086049c306900919b5004e39084b10c1a06f4009817f1fd6061c66e809280273f9c258860d0026376472b8607048202bc0f240138622183424480131d3a336a009c5fd0026408c231401389120c447f383f1037a331c0548141056e11fc1e384b11af202bc7bf8dbf0b16168422d80e70b3e004c11942b79fce0fc40de8cc7096202bc65384bf05c2118a0dec3f1096236fc2c5860d0122021404781851fce10540de83ff056d0fc625887211cde1d1408a871906720c3c306858b1b7e0fc432f8129078e3dfc6e985a50a250fc624483f11cd11d1630684892086163c61b47198c1a37640de82588df7312c7a746dd82d611b235ac44f02a51ac604486ac84af310412b46ad90121ab440546af9b9610bc6c2812920191ab60e287f48d4b3ed428646738b62382227bc4f70a21164644088db063e223a1aac5eb0b220bea062d0411e8e0312162cdb520390ade1aa82c503cb165415b410f8c1e168c0878d430b820792333c1c50bd1159e21784370ace35b412a466189e634dc28541e583ca41cc33990628a4b145c0e78c888a37126c18b80710a4a00ca28cc5ab0d62146a277c4ef0a3100560108015039118ee03582228c6b38ac824803f19f518c65708ab71775186e18f88f08c13299451f81c511650de624783788c0735742588cdb049a395a073c31101ce2ad22fdc60f1cc5130626084b88b1b16843058de488ab168c60d420780e2372c21b83d11c2e31bc2a585990b3616342c98207201a11546a782268a4b050c1008eba86f3046c106837886e309ac2e883711d4e149437c45f1999219dc657826b062e00cc1d48201049e0bb474f810702e2381a2f4c1bb02a510de08c8437201906ae0d58632843f0c5c113821f00d61c622f1c1a704e5172e2de84628abf06ec6a584f50abd15a66c589370c05157e0dd844f0a76168c2338317182d115624d8cd319ea12020e2c31708aa381c3cc80bd0389115622a8569038a036c2af41c58b9613d4747870f038a1ab401145cb872a22122b4c49b0e1e3a9422a855f95de118222ac70f0936168c18b85eb00e242942688f7b1b82081c6ae438d881e34fa1bcccb507190cb619689cd11b239dc54b432d91b20cb45028379132e0c6c0448455127d14960d3869d0ea114862f2831700ca41f4859451d8a3a033c66486770cf232bc34b8dab1a01147624d8071062e1e640a1817116150de61bc831911b2022449f832d140a115622a8201152e2974680868d0d16313c34b81bb0ea233221bcc379153a14746f4860d0bce17942f185c30c12236463787ef152e297427a8e8f1ae6391c1e5898f1f2e008c2cf8c29182514761bc8a9d0b8623643f78561062e115454b8a5d0a86150410585a31d1e126c3278cd31f160e5448f80230d5e304c2cf445591b22a5c7be8a5c86f314741bc8cc30cf21a5c22a437991b20de40d3824f0a490de61968a05063e0d6c1bc8697034e1a2c680820111b200cc52e4455865a281446c831714ba3e9c66a8171049e381c1d48107153d0cb652e832d08aa273446c87ef152e13d47478d49041a055478d432d88aa273446c832d06622a5c10689b888ab148454e8a9708aa2972290ca970a42265c19280df14762a54207834714f914961d48a5c8a4312f454b451d811224fa289ce951d722be20e6c5cb1a9209340e6450199f236d227ccea112250d4e25186dd0be107562288eac833b07540ce83528997111c1d344c388d212e225ec70f029512463bb814a86cb18542f4836509d511de13d8fc70295115e0708c0488ab0c442d1860f1835110e0b78d8a887f317c664441f9c66167a1f6c5bd0a490fa60d38d4a879b034c26582398cf21adc11c4387879a00321c1cb6f07d901a61c1806913a20e1c1bd8a06870f) (q (ReplayFast.packedGroup 6 0x48c12f865883570f54028848f0b42307457c8520834b0c5c11282230356027a0c4c5950b3a16841b440ef8f1e1f1c18f877e815b045402880ad0b3211fc23e40ad82320454002848f000e0c5c02882d1031205140568d911c6e06ac0d881a501de0f5425840ad80a2016402980ad01262bbc1e98b0d16362a8c08088308357364414a81c2800b123c003831700a210bc0d58141022a046410c8f8707aa0f4c00281891ea60872002c42f04323e1c2d0848f183a0c5c0a081190106001471e809f0a42089c6c44005885e3e1c1ea848f062e168407081a505ea082c11280050b7a1aaa10ec3170312024c0a280e10bf60bd411d4219862e050408c8115085e123c50b816d0982102c0c48c6f028a03840774141891e0504726816310e506ae2d08e30800f0c5c2d081ab0c1637e400381ab0c16022402a805915de1e0c3e5875f1cea1a3c69286cb1a7a1eda0dacc4d041a0a0c17f83450db906ae03881ab0f62001c3d4805500b2015c0da878c800f0c5c003806500d601c43d4805100aa015c62682bf041a166c14183f914662e3417f87cf185a2dfc2638b8e8357001c038848f03561074038805500ae0de43c685470ba62e345ce821d043209147ea821e8ba7103c3cd454780e214063d8831f0ef510761fc841d1f810b160448752835701c43d440078d42182c00381ab022a0464032806b05ea151c2a6820b126e18ca0d5c6a10c1601c402a805900ae06ac3d4878d0f6206d63bd87a7160e360a0d5c0070d42182c035811705ea0272003c1b50d42182c724806b03561404350860b036a08747bd8071000e1ec402a87950f061f2c3e1831f1b29001e0388639025204bc032806b00a2044c08b82c508da001c8408c9f07ca1e543f580550ee61edc6db87ca8a031a8430581b5043a3dec0388a5289c30194035807106f2044c08b820d1c860b1431c82f511f906d61c280510d421acc34f860b025204bc03585d3036a1384313845e89c30194038860318de04541e9850109c1174e092812f00d60c5c2d0820b043215140118c130192167c2e985bf0b7a175481746b38bb6352a350c12f0b4230721c6cff301120e32309caf10e990e3622d84fd06161cd438f870d01a61b8439340b1816241a405880df0fcd02c635986cf071a1c6c36786b3071a1f44028805500b2014c02b80890ec61bc43dd861302e2408c3f98d7b09421b3436586910e1239d43c38e0f0f5e1d1c1678071203a083414c80b11649184e35986cf071a1f4404487630de21eec36786b3071a1f4430990230fe5184e02a80591af61b1c3698d54871b022435e86a1071a016402a861317fe35ec22f90230f8d184e30986c90d9a1b0c3488e7519d60b3c35c8429093e31e235cc7b300ea1dfa1c6c0590eb60e343aa46a18d420dec3ab46a180b2015469e86cd0d221b2435c86130b421a8473a87111bca1c4a35ec6bd0f7d1b866ba8e748d7b1d7438a86bd1c261ed235ecc7d1b8e1af43c0867f027a3d6c3b746cf8d661f743e487c10852015402c808908e6078c36686911cea039c09e86e10ee216ec788849d0d9d1b863ef813d0ee21b843e046f181a631b2370c055094e1b3e77d87168d67400c2a5c7e70e8e07143d74405880a1a7c6c48202880b083467382bf1cbe152a152c599086610bc2188639054a101401146a59a822ffc08383c3057d197e6378659862e123c10f8e370c65073613a81cc8bef126c1ef83e700da17da2e0c5c103c518ee03888f71c2900ee564803a8bf7038406d81290bf6089e66f82268c730084301c5030c05017e02f85fc8c07082c2fe45f780c217da2fec549160215322fdcd1b0045098e307826310190e9e1d38039044d178e1d883b3004236ba2e0ccc901cd163e04481e28b1714ec33142e381120b8a2aec55d103516062c08561852e17322aac5af0aa9157640c81c50ff1155662786f11cf2178c2e6452785b2022400545138166209c0e287fc89df399400644d5864a3cc2265c4951ab112c620584c0882b0c5c31d43818702132a119c0c90465101618b8702862b140c18a4323811e0c8a1f8c013197d0f660a89066823b047407d40e5a14e03920f3c16703cd000e2ae800281b3149c06c436d8b6a388a191c0911cd10bd627d8c38856f37ec2c38f6084df16bc5d98321034e0ada136c24b01a302cc1ec82f501a239dc44e40d187e2054c0dd81c1035e227c06881739a22056e29b8ef481a311dc0a981a7052e1c3c03485ad0b9a1bbc33c828b04de09b414886f90d3a1bb460586f50d9e0db4396872f1106226c3fe8e0f0aa6369c068817302b612ac277832287e3267477a43d985ea09ec4e3853b0b7e352c688850708bd0bd617a83d78a763bcc16c85bf0b4613d43878aef1a963444352895119fe0ad41bf88aa85eb0bd419982970cce037c1eb8e93034e227c7c1887887af21e444f829707ae186c44143d78aa2154c81384d513a90cd614b85d08293069c0678148866722740e28a0e82933a4c0a442f5897a185c19a8297057221e417a81a71d260ccc3768c0b113e220c7c0889a866b12f430b889d0abe283a17acf83113d0ae60dd855f02a50ade139861e849702cc4af81c510c9088614b8ccc816702cc4b2822113a61e8c02240b38442274c15b829f016628dc30985a1049628bc8058942849708844e983110496269c15c83c7121e) (ReplayFast.packedGroup 6 0x1c16789990a5a1732003c00518e2015402b87eb0f16001c74940c1800a01ec19a40b19cfa1d7a056ce93059d01ee37786c70d16029c02a8059015a01ec06680890c1e045473b80b12046062c73a80c0822b183c044830f00a21d7c73a878306620b1c1069091025e0d52066c6ef00f600143768c0b0d16014406687730fd616bc0888783041a038c18c829900e21eaa071c5f31b4e038a088c05500ae0bba071c55120f20b3a066c07b0dda302c04480cd0aa2038c3a6876709aa39dc3a740e380f61bbc3458e751cee02c2066c4f500f61bbc34580e30dde1a2c73a80cc81cb1dec072877c81c7022402a80570e9a1d9c5c182ef0e9d03366a980b080f7015400286ef0d8e1a2c02c87410e4613d403d808902a61ad438f87351cea34f4393811d0e7101ee37786c70cf2015402c81a700f61ce469e87350e62033430786150e9635ec39e40cd892e0c3473c871e80f71cc427a898f00f6091c08e8d9a81831d6469e875c815b029c37784bd015902c60e2877a815b1a2c044875f1cea11dc3c140a7858a1cac3ca800500aa015c73b81c50ef2001c0a9409181121c7a036c68919a900f60448758806f02243b340118ef639dc3d54007834e3a62002c54b01620e3400380ad0182022400885bb0c1600143e4875d00ea1ed41e68714800b0224002871f000e0044305800500ea1cd4378870c8023004404480c1015a00dc0368005015a03040448011007a00de3e4876f0eba1f5401b82690e2a37ec3df403d8e461d2c190803c80db015402c87df0ee2351c3e0403d80aa01646bd8ccb1fc900de3b783210fa9004600885a1000e09ec2df803700b2014c071803d000e024417b806d042202b4002830b0b42016409781250bd605fc16c8bd1175e0d645e6409180aa016405380110b42001c13d85bf006f0e2c01b80c1007a151421c8eea802301b4003803d042209ec2df80c1000a0c2c2d080510022007c08b85311dfe0cfc25c811700a2015402c8f230bca126c048806301262cf416b8ba3014a20d455e81031701024608b8011010a37bc6f3813a806f001c01e821304f616fc2d08051006e3e8c00f8624806f02440288039006e38742934091800e1264036803d0b7e0c2c0a182f705b213c2036c06d05b2015402c8053172a04a4594406d800e00f4109827b0b7e03042d080510716151477580bf08ae10e201ec007000a030416c827b06160c0408b80cd0b7e168402c805300ae2f14590838b080604945e4803d022201b401c82ad1c3a02443ec411180ae168413d85bf00b22f141c58051062a008a01ec05700b22f140298b21006e00f404887df0f92129c3e040ef81a61822060c007000a047439840a785b22e52003c007000a015404480ad0e4e1c7c0539082815b001439540a78e7a1cac0ba870c812342c45e34007800e00143a5403d87b635c2003c00500a2015402b80071e4e00f40488ec11db2378c2a18b8f014e0a140208b7f02ca015402b83f9171a131c39e40a786920144049829f00aa015c0b28b871a76029c15882af0c5d024601e8007000a182c2d08091015a306402b80551712059429f8d291b422dfc0778b84815b001c00280910bfe152427d87da81233c9c2dd85a10a8630640b7905f08f212ea01ec0070b7600142d0803d0a863b6460c821720bd00f6003809102da014c02b8ec11bc6059c1a582d91641001e30580050b42001c01e80ad000a015402c8057171609140d1805900aa015c5c58005015a094c0d0855b0c1616ec2d080c0815b0014003860b0b42015402c8057183202b45c58b9b0a8234a46d08b81172203be1ac872a815b001400380918c16168401ec12d025e17aa003c5bb0b420164029805716460b5c0038ec1183211ec2a08cb2800f014c02c805716460b5c07187c4800b168402c805300ae001c00280ad028200f459182d701223b0476c8fb103ce032c0bc40918122001c01e82d700a6016402b8b23015a03bc5978f9b06d503be02c803d00a6001c0888b35000a02b40a080ef16610446003805300b200f4048800502822cc469b81111c560602088c05300b2015c2ba8b22812302b4003803d02822fdc029805901220b5c75e8b2f081201640298b31166a35cc2f787ea807b10040028007007a059402884d9006636e467e8111079e2be201ec03d0b7a1f6a01ec141015a00142a18ed90b4200f46bb81151aae392c561411582823b640568005000e01540298b15162e03bc588403d828202b42a18ed9000e0c5c028805500a631bc0b4849b1c8e3f4c01e8b15162e050c58885ef019e34b408a403d89360c5c7238c6f0102001c028815d02223904011803d0c7505a600284d881df17bc07787df093e1f520a0c005000e01540298057028205a40b782d7161e150c60c84b88283001420384ba81c70b6459440ad800e02b4028820d191e238c0b240ad80a2315c1068165022633f2002c379091e001c18b8051000a0b9c0e280ad102e10bc0a08d6d0232008c113824f013e033c07181150f061b840f1875306561d6a08ac78b0dc21d9a056c089000a001c0568115062e014402c805300ae0f446e582070e6e2c8c320861c815b0f4416b4005862e1684002860b1bf100162478007062e015402980570f1a00145878fd30a022c42002c0ad142e02142478119000a001c02881891f0e0f540d2820b0356))) (q (ReplayFast.packedGroup 6 0x69c661887a815b029c19a86ef0cf213cc35a81a70522033c2798fcb0a6e3f72053c089133a010c42840a592260c94479400180023262051c0011de1024600080a2810b00046fa407d800201f203dc99f042a0ffc1b78afa80f312d42b44077a0f20cb2039c88b1e92230a028c89500a2199c006803c80b3020c0428cf680a300f40288a2a80af146c3448c2080ab02244974053936a0fa4740405180a2182c044890d001a285464a8963105233cc0344051801a162c504403d945a00f45468a890cce232a027c1531336343435a403d811221044998a71007a298c21280d3009e27e4675845f1516014433c8e03199209a44e1813d131501462db86c108b203b4248898a809f02244998a63084a2a2402789c7131609a42dc80ed1c061b0422c404f94c62a0c0ba840f007f00dc71d403d807a116c5418a7110821f5c170840f0296262c076831109320dec062841916d900f63eb845b007a00fc64a8526807f116c3eb85db0a4e3f6c0cf83b0807b116c541840f13f221040ba8a710b42262c0768c6513860c2c24c80c514a237942ee8b6d009a2d8201bc0d3047100b60168d32806b161c35140118662181c0278bac800b0014424400789360f4421b842f00ee0a6c4334005906607144024001800a0004377833500021bbc0028c07000e1dcc73b8722800f001400880070ed2000437785af0b9a14ac3c5852d0f060b3c0218968800f00043778683000a001c01a85af1ff217340e5852b007a00dc392852d059d00f602b8005000e00d402a8e99034e000437785af0b9a14ac34a824f0d063fe40e583570b9207da01ac0010dde00142e880890e9a015c02a8e99034e09cc3b9401180021bbc0028011199a015402b8007000a16a417580010d2e15c466a401180021bbc00280070ed233343828eb30d2e15c47b74001811200440008005007a00d41a082210ac216b43e34035802200f40008005000e0d5c1bc80350b9d00f6345800700aa00f401f86130e9d00fe01e80010d16001473a8c070ed100f6000868b000a15842d6875b1cea1dfa01ac6c7000a15fc2d780c0802302240088005034e1d0413980010ba100460008679000a1c7c73c828b0b021c8a000c0890022000438f4011806a000400886ed18161b1c0038357000a022401e81e306f21d6c352875c807b0c241068007000a0b743ad87670b5a038c18c832107ca1d3201ac089006a000400885a50d16001c002805100aa015c3a78d8315e20bb43b3874d04ce170c03d84f50d6a3a342cf81b3180900d604880018d1639d40008727006a000414380110d1600f40d380b10732387201ec68b1cea0a1c21d86790522033c07280b0806b00043458e750ef5000600886c70cf2029c01a8001034e0a4414580cf0b0e361402a80590159000601a8001000a0044363867902a61264211803d061601446c2811b086a038406d8f1b1976008a01ac001014e0014008803502a61d0201ac2870cf201440d38199007e0a4473c80cf0e820e5c391803500e6029424c830b0afa3cfc298866f0bf900d600282970a1201640298675166500060538005050e004433c805300ae00040d38e79006a0e6c1cc8669032a1dcc34f8297164e07c45904035802219e400081a70522033c03c828b0b0e014424b84531b0a10cc712810e8003004424b867900020e6c70e8423006a0f44087c6c7007900d624b86790736108c3638a45006a361401e40ad88e61ce2000c0510cf2004405685a50002008400f8e470c4a148c4ec40018022029c088810f00a200041098ec8800309a42c2800500a2000408e811502ca02f412a80230d6a047a08ec05100aa016402b8b8b0a9a02f412a411580a20f7470e8773022a3b22000c2690b0a125c0288e2f000204741ee8c9f023f04543b9411d80b2015c5e08289169500060298057163a0a240004115800a0a5c028801d089a140c0f0860103960b3c2a885188223029c0088679051a033c087ce2f0e81033608b8254815b1674133828d019e01e40e98f1a814f001c1ab8379000e004437c869d0cf2029c0d384ff0b3a099c2cd828d062611c2053c6791cee1b1c1458587007b015402c84730f95004634580a7002200f43be8e770f6d00f673a803c8023029c008805900aa1b1c69e868b000e0d5c05687a706f21dec73a80890ead02b602c80550d8e34f43e5868b058201ea008c0a70d16071404487571cea0042053c7350e62024402c80550d8e34f439c868b1cea0474393407b811202c2003c00500f6173c00280a70b5e16a42d582cf000e02b404490770ecd02b6044874c800f00142d685af0eda001c05380050b560b3c2d4847720ee1e2a003c05500ae39d434786cb019a3a640d380ad000a16a42bf8007014e015402c87eb0f9636fc24e8474815b00142d580ac819b39d434786cb000a16bc2bf80070183015402c84730edd001e002807b0182001403d800718121f0a003c0a7000e0c1404485a304ee3a4c0e081af09e614dc0218051019a122c182850b1ebe3f6c82a860f0606047c1978862819b403c00240c19baa0b3a003c005014e030404480070ebe1d343a780cd0ece183c15c871e819b0444348870b1d6a135416785510086263c4284007800a030403d8007180e1dca003c0c1000a029c03d80070c1e0ae439185af00f6029c00285cd0a5a043c1674007800a) (q (ReplayFast.packedGroup 6 0x14402b89c700a9015e02a803f807e2bbc028403f801a230c1ab8051081e200403988a50b16230c01f88b080ab0144462805505ce293202ac03d118a01544e0831f0a3a293202ac7cd0459014602880df011203444fa892f00aa02144e088c500ae2932042c03d022a231202ac0df011224bc3e680d113ea05740a68ccd0dda1be460588c500aa2704116808480ab0c7c0598c5480a3037c04480d1029a069c02a853313ea03340284055834e01540a680df195a1f344c483350dde19e466189c1045a231202ac0df00a903360a685a9052e26244978321019a39e206fc0d1029a199c06f888a81bb0c2c0d78499180a3f2c64f8d7d01ba389206fd07f01be053427a80ad0e1e199c0728153034e06bc0b38e4f180a21b419a85c30dde3c2c2cf416782a6069c0a680df01ca00f40a6866710da0cd437786790516161405388bb118e12bc0064153829a04b60278e4e81cb199c07240df829a199c04480df00a2393c02781a70a6632b442b40df829a199c04480df04de215a06fc14d06423aac333808910ae231c2aa8e930e0e069c75985711959021618b898901a227d408a803d039a38a4042892e81ab13d42fe8d9b030e0ad2068c14d002200f406a812d1382037c044892f029a03440a68ccd19063e0c37780cf034e1a2c28d8a4c825b037c12e80d5041a36e452640df918a035606a8153029903560a6833d097a0574096814d002200f466686f70dae1bd435386ef0cf2037c25e833d0b520d5c461886d116239e47108f5b01aa00340d38687081e387425284cf071e05dc1e0415d81a205320a9c089067a215a0a6c14d149d01de2a8855300ed015e02b85f0829b2a1c0e288c8828341fc31f412d828221b2068c5330019033633b867918161a5c51c85f281670d3c6418f830aae00c433840a582de0dac606406b9cf2264a034c3bb001b022400680a5016500360a680cd143201ac006812d0a2612547b589a91b8e01a2066c12d08b60032052c12d0a7238b2035c12d001a0534488806b12263adc1f585350cc101ae034812d001a01ac22d890880d704b40a68911001a10ec03584930c6a243a035c0a5084a01ac47085b50bda003409684f911f63dac47985130cca1a0c311868b08261c2c15e40a580d623842f6812d001a18442d08ed7014a23cc28982711bc2402c486406b829a244409681eb001b003404480d102a601a406680d1001a022403588fb025a16fc2f3860b122616cc251851302ea0e0c47985dd07de13c20a9c14d12220b2c096406b81120534068806b12210346006812d070e034400640cd825a0534518845f016638ac1cc8a0a80af033c02b400d825a033467580b3001a220c0e289ce801b054c006889f016607145084153849603340968153113241240d3815d02cb07b42b68bb2819b02cc0a6812d15de226a006c12d001a32a403480cd025a182c0a689d512ce28c4289845f18ca01d44d4414d829a054e0968aef0165053644c8153029a227c2a9889f025a022429d884f04da0fa40f6415391060f1c427814d1106227c0968513016609b46e6853b0b26143403481a71cf233cc33b88911816116c7f08f41114d0536096800d0c1632540a680cd110621940a9812d001a14ec289812d0c1601a422d800d112e319403a866310f5054e0a68865029a04b4006853b0a2605740a9889082bb0224427415384d2034c4da8ee6829b04b4577800c819b13bc096406b99d604b2032c06500d60f9413d86eb189a03346474149920e078a0a0ccad02923882096c12d016504f657e8171063e171a096c13d053e13d4387814104da04b419a86ef0cf2168c72785c30d6a069c1458267083d0506096808909ea0504427414b9c5202120a0ce4f03761ad209ec12d049616bc2e7808904961bbc33c813d034e06ec2d3413d89ea04b435a8e4e825f126c2278399038206bc5428e24825b0ccc059411f916a393c53382e7148102b60e080ac823b0a0465d4115841a0c2c08e822518ae097c0dc8115057e01840da4115841a0c2c08e82250372315c12f805d02290476185805b00ca01ac0da8115822e044c36e410f8dbe0722072c08910ad020635f80ed08b1016624a8c1c803302241d14011802239b4809401180221724307902108c1004618880e50c1e1ddc0c280190102004473784b504b22eb421e83768023045400c8081030a1ddc072860f09a6004402c810f0c0a0c8c835410f8c1e12541888e9c81030cec6ef4019892a1ddc188860f0032020404784b71d3a41aa00cc8a9030a0394307810f023a181c25a8018823b1ddc19c8331082e0acc73780671be1043e30781850622043c3bb84171cde12d42ff82630125045619a86f70dae36fc24e83370622183c39482d5040a0dd40a687850e7d044677483a6821f090410740e58026404a00cc31100320dd4147862081c737bc31e40e1917e29dc07080e30bd20cb2071ca77117e06ec53b8d4b0a7629da070ca77038a22fa042ceb31cc20fd419082690d3a19fc311835b06ba39e461f80a1029e021204cc09912da1ad2060c9e5110e030457789e68183221c33389e481630e5c27b40ad84f2054a053c0a704f6168c2e28d211341029e4ce80ad014e0cd437786b70cf2054c0d38cc3135626b461e838f02a6069c6618b3710f502b605384f30d6a010c0588497015902c619a86ef0cf2) (ReplayFast.packedGroup 6 0x158c28b80a9025e01fa033c45b0012330402d84d7096a12dc00985bb0112024c0338c8916821cdc1bf80a9027601fc6ab847b09ea0332054ca1d03aa13d405f405b81523b642dd8e570676016c7888ff305b600241b282e1081a05aa090c65503f20e040ae40a980b63b642dd800908b6022430884951ba2060c57f830b1ed2055c0b54063881205ca02dc5bb1cae3b642dd82651e0a30d415480d48013116c04480091d72308a004c4d31db20ffc6f185bb1cae139404480630012016c0e78b4102e5018e2dd84d31db20ffc7f984dd09ca116c00986110152056482d8ecf028a04ec09083f11aae30ec03181a305b22a9440140a98b76134c76c83ff015213742728159034205120d1c21b1c39002609d800900ba105a0d0c30b0f4102a63bb906b01523f5a0ccc5391bed06562dd8495038e0fc20c5cabb08d62b8a0c4c3171f9901e600984b700f1061e2dd8df7030a042c29c82cb05e607e460a8c18830b16ec0448df7059605ca0acc4d3015208bc20d407f8276056422d807e825f3b6425a8c1902de004c2dd8d73204e362c14282f106e61b94031409993da02645778888813327bc4f6807b066a1bbc33c87910112029c47f8e4f093202640d389d705220e6406782df1f9604ba0c0c0130079006683f801880b341fc02c417fa0fe3dd2031d07f00c505e683f851e82ef41fc60e4173a0fe0a8205ad07f016905b683f825a82d341fc6b44167a0fe42920aed07f0749054e83f8d1c829b41fc327413da0fe0be2096d07f0575036683f80d8823341fc1b1410ba0fe0da207dd07f183d03ae83f8d28817f41fc05f40e5a0fe379206fd07f1ac5037683f84e281ab41fc69040d1a0fe1342066d07f0b3d031685a80e681670c5c46a409196ea2ee40808ade810b354444640819c8a1364777407b800e393a039c3e307f6190a01fc39f072e1c3c24c905501b603740d6811901a9001e00382350b920b8c03980070e1e00fc044807b072e0e7c284808120aa036c06e8f05204e367412181fc8103001c01f85091de501ee0b9800680e7199c003406f937e04ba01fc12d000f404c003803f111a41fc7278007007e256c24c87970b92003402c831713da183406282e31046280c076853301d62dc44d1853d00de276a01fc08900e623ac01f800d10e20454299894d06e225ca039c5c908ca41fc2d7803f0c1a01642e786ed002600f440188bd0852020201fc03f11ae01cc044803f0b5e003442d85330b9a1bb437c8c0b029501ce438803f800e0224727800d09320c5c03d86ef0dda19e43458c0b0d7e00fc4758995130a14cc09e894d06f200f47c88f090af6264201fc00d0a66393c51383170932001c04485cd0dde1bb437c8c0b0d3a01cc6af8171007e0d6c1278085012224f437989ca812331a41a7849d094e154432f803c810b24a437989bc807f17343768c0b06f200f4042893d007e24a2042ccad13e2187a039ce4f000e34940448319104a0c846a4893d0b3a0a041418e21080a11c201fc4a718d1001e01f8051000e200c008807b0dde00dc45a40078c560144438800d007e0144003803d00e6004403d86f70dae1bb43408c0b0dde1b1c2d78269208a233446b84a10f4a12847f28e19084235541948327208e1044048807d0d26194c0858d7b08de10b41e24073802201ec37786791ca2332470d803d131a253478784a1060a161c1338c80800f014401f801100aa01ec3778679000e332470d894d01f622a2003c01100f61bbc345848b00a2033c6c2800706223cfc083811b00e6235a03dcc71215d001e02a8011000d01ce4388cbd10fd015683f8c4680a3404c022d07f1ba500fe83f83c7001a00fc6e988eb0b5e004449e81e30d0e128c494403f878e216a01ec051007e003402a8073008a27cc207808513ee14bc059860b0bba176c01e855317be2f8427a807b1a2102ce03980510a7601cc27a804500a2117c6888aef1de6198c03a8fdb04ae17f2029c0d300a5011602a803f00a201144ab881f13d603b42dc845b13c2030422c86c10cf23d6c0448900810b015401f80730086222a039c055007e27d202ac05506f6014202ac051149a0794452404580a2015425987cd00890156028803f00aa27d429d866c80ab00fc3c98051033e27d201fc089007e0144497807303c6184402a803f124a02cc49084250d5a021447480ed0b7201444988df7007a11643628e288167014401f807308b6078a039c03f124a021447486ad00a21314632807311ea163448b4085807e0144044892f09ea361c044803f010a24bc028853b20fe09ec13f827d0b3a13d402885bf0a1a36240dd8cb2810b022401f892f09ea01446c3803f011224bc028853b20fe022401f892f09ea01442df859f0a1a02142df8506810b00fc497856b038a215a039c03d064200fc4928927056d015e297800c80ab06f41f6403f850e015c02a8357010a0c5c68d803f0a4e014202bc057016605d401f8073019a069c4c48269064219ea066c03f14de02cc02b8175010a01cc2f6835709460e0c6848949063a25ba059c03f1502015602a8085807e231202ad07f00a2184402c403f80a200fc30884cb007e015c02a886d010a22c40698ea91175021622d805080e741fc028803d0c1616ec02b8073118a0164692811f079a2a02039c051007a32a46fb4057900220b40e2883e80ab)))) (q (q (ReplayFast.packedGroup 6 0x2140a683fd02aa105c01f85f70032051201cc01306160214232811d025e0394231849501ba139c37f8ef9007101b602a8464803b405c01e4019872a0e7437e4013822a046402280130226045c00c803f00b201b43738f710bf2056200cc119008a0074009811702261b9c24a8e770616083417d8ffb0b3a166c13d8059191e00642028eed193e33f4213401d9a920464009827b0236041c02286e7003a1b2438380830aee0f0c2a88d3d00fe030475980b2803b313c08c8275021a099c00980451da2006637384e10405004e185845d023201143738e770616075c0f080131146006400e86e7041a11b41268d0e803b125406d801c8033125418580711c3e00640688143032e036c6814013823201143738495061607940388e1f011203440a18eb9184e32e400941e59cee055a0f0c1191cee05f470f815683af167462641199cee04640ab4159882a11b208cc20d00e2126c0728db90c2e04640ac41ad835a2f6a0e9c11b0332068a0e7cf4700790736044810c806b00d462941cb95da2ba456041ad97ba11ac5cb40c98086111c27985bd019a126427985bd07320e5c3f1852b0396179c6fe8da5089603240d641cb872e19120e4c19500d5071e2518321056d070e0708a99151e24e442389ff094609a4076907a8383022448141b988c6184423185cb0bc1058e0b18e38801b0efc00641b787720032023c047001906d61de800c83670edc00641b1881e00320d7c469087106ae2348c10807b120c01e41a3890a00f20d0c487007906761e4803c83370f4401e411b823600f20ccc48f00790656245803c831f122401e40e39fa2038a0bfc19b02fd047e08f8a6882db0c2c0b641878bbe19820bfc1d7033905668498298800f3e04003410d82b204340e28000818b03140f1416d8506192a003c04302d10006003800080ef001c03b4005800e00120b5c0070b2105a6003832c82bb001c8504159800e217a0abc00714b1051600388d4827f001c521413b800e25d2097c00711590436003891c81d3001c52340df800e277205bc00714a902ce003897e815f001c45b40ad800e233a054c007111d029e00388da810b001c3a44081800e297a03fc00714d901ee00389b680b7001c440404f800e21d201fc2f71d7d00467bf803c800f393c003803f009e0e4c7298e4f009e111c01f8e4f009e172400884651a4a114427387988023393c003803f009e0e4c1cd807b066a1bb424c8089010201fc7cb80db086e033401e84ed0022021442d887f00b622f2042c30b01ca045c6bf401180f600447278007066a1bdc36b800d119a103c042880280ff05b40b4827b0451013e027901280fb0c5c0388292809f00fc027807b0102393c00383350dda22f403f827b02fe235c03e80a711a501f601f8e4f000e0cd437686bf00f901fe03d8011111a020401f8e4f000e21fc03f852511ad029e2e281df006603a4049c42f0079020603d874280fb3e44357803c809f0c5c06e8e14807f393c00383350dde19e4044803f0b8601f4333804f0e1e13d405681a7035e301406682670516214203ece4f007e1264809860d00a305dc454403f9c9e001c0288a5b007e00447278007136601fc4ed407b9c9e001c028c0a71de900fe00886e700a2393c003822d06160224454804f00fa00fc0408d1080a3393c33a8dc28023004403d8093046a014405488a9119a235c727800d052e159c668803c8153024c0288e4f0e66125c3c44093892201ea03fc3350df21a7466a856d0c3501f61098fd880bf10bc218859900be0a9203ccd85007900ce16980cc8033125c1d480df061200cc10480191c2a0374057863a80330e4c00c406da13608b2035c48100790196726803c80b716b418340399d9204fa018c29f0db6277a000c4650166000401c40139e363132000c8d500262a6c03f8013153629e42d980011db617d4382870b0cf21a741ad824f00621fa47218c57034e019403540319392004c1ab8d3500f22352009c0a908c900060008a9b00261192000ca790126000409789c8800316cc09d8a01011224ec172831f04d600042fa87050e161a2c34e82e906ba05c402d4001811224ec135813b14020c7c23484ad000219e4345828d051620f417480b70062063c1c84001895a12ac24e813b14020c7c26285b3011224ec3f286970e0a0d741ad85f302e20284118800100fa194c08690b5019e034c5338d85097e1a7c036410d895a022449d826b0276280418f85b308d20434815842b087e0a34100867707e61622049c13b0126280209dc8d5008a119200ec01d1b2d04be46a82c114b102ce02a8a008153183446a80fb14b10276702803c812701fc5488a79198a1c2c34e8c67109101fe46a83570bda01fc69a408391c6027203fc31906420f944c940798a3a2962036c48f01660512033c06d14fd016e4e486791992123c067810703a2235201cc089127500661cd82a6802b2f5c5e9846b17250026004805b1a0a0e240cc850b1fe6016c00c87ed096a341404486110cea00540c38bf28033016c3f68199186a07a439240098012116c1d080670b7600e43088c9516820062033c0090112136c22d8c3b00b6135c0ca813a8013019c004866a80cf16ec02d8067010601e40048cc1096a12dc009807f1bda06da03fc05b09ae02245a0805500ce020c22d80091982004c2dd873706fe) (q (ReplayFast.packedGroup 6 0x7a45a481ef168e0634553809501362d0c0548def1fa2025c4968b3916ae2cfc0238648814b000455380270bbe2d6c0348b59037a3dca027c0551b9d01064bd896b038a21a201ec001004e0b64008c05500820224008806f1eae013c01e8098809f02247ab8041002201bc19088e7007b128c26486d50d864012008c04f007a00440448b5716e61ab407f8adc809f015401e8089008217b402780a501060c2c6c6828301ed029682b8be8809f009c2508199008900f618c808900820d1c02a86ad1e5e0262008c00100aa00f40678089008213142f680271d720b64055834d1eee251c0cc811b06161b9c04b82ab1e9a41bc0528010807b000401382d901121ac40678041004e02ac0cc80af010601145b9803d0246013a01ec001011202bc04180270082033c0558199008a2dcc2ef8347173a054405c83d90ca2191c07885b51c1a1274008803d03aa0d9c2cc850f125102be02a80890082033c05581991eaa3ae42f6830b0dce1bf408d9015055616743dc803c81571d94472806f0b6a1972054c0550156038a04bc0551a550106044804103c5020e02a8af51d0d010602a80010106009c16c804111be0c7c5a088dc810712540008055004e177c356804106420b64037809901da3a1c18c808316f6025c24e84d716ca2ac403481030881025e0768b79094e0076185811b0039020e000861120ae1cec275406f80aa030419088e4808b000416c87f120ae073a020c001004e1ab416c8041008a415c26b8b73009f2edc0808adc808b000402080270d5a125416c861109d62fa439d8b730cea2f9c022859d00d611ac5ce812709f9011600080270bbe2fac2ec80d515ba03fc0348b5717c60ed4099806e8083000402a80270bbe176424a82d90c2217b41a68f77128e1b9c02284eb1bb60104124810b00aa00042f6802705b2251c5af83b2808b01541a6830b128e3ddc24a816f09ae110c022816d050208cc7a6404580aa0d344a3830b026100a602a800115de1fea010ca1703320c2c08d80210685009e0008027005214ec013808310623854401402997aa02cc5ef4027809e01140548b5115a600a40008ad30106009c2ed80eb012e2caa013c00115a6020c61a87b9004e2cac6b08139024a02ba027c001008a013c3088079015b1fb46e84079800214e40dc404f88be0116056800108b601e45558c35008a013a03cc00108b602a403c8e67008b020c0028044815302a45ef80b108a22f54059c06915a502c600080a901123ae41d885bd0bc2184422f40ad800219d422d80830fda37dc6dd8bdc8153000404480a9010614ec29c87db07be20c2054c1d501520ed2041c675010502a600085d70a0a02fa041c0a9176202b40bd81350106135c09180af835a068a041c05501522ec4056817b026a117c6f784490106048c0b181a0815b015400080a91762057c06180f5003e031c056845b1bde0eb2056c0a91762117c26b84df007a19d40d640a981122b4c08186e916a202ec67086750186349c0d6808f00ca3ae41d6404f9a0e013a053ca9311a2071452b40a188b60002046c0010832052432d40859bee0002033c055094606c403383530992240c2a886d31a621b1c1e18bfd033502060d88f2e80f70b6400040218042130c0cc811b05fa16740d04077817a04a40d5819d07c1016e0d8897080ab016c02a845e80df11547f740678362384201fc0ef03c500e601f805f00ce01bc0348039157d01be5f8846b173d019e0da81b30315017e02f81b503662b9202fcaeb00d22fd201fc1cb174206dc01f405b9c26000200cc001019238aa002c00510762112002c4a7094220da000c0191ee6000402180048033000459b80058002001409790a709ea0064037404f8cea00ba019c65700ce1274253810700c9008601081928007000c019404589862f72019c4970126066c260819b005f024c0e44021811a31d2009c9af0455001e06581ae800b42ac00c8007015a0154044810d000a02a402d8001014e004c3468691189e1c2c6618f81034e0082009c16b014e02a402d812f000213d468090070402153403b819b0212004c053820100ee05ac054812f00b60004027802f133a05a2017c4f5040215341e590270a2a16c43718673193a33fc55680a1037e09440d3802f163e0f7470e401389ea08042a683c304d60db47598f03054602843848579032212a41fb4007803200040e28013016e020403d804501be3dec18f8201000e34040e6400781be1a443858006800b119c3068005002603ec05780130c1a03ec072805b01a62bdc0c040239c7a00cc06d80d916bd004e009818108c9004e0978013062e01ec0b380b70166037c042813f00be03a424f802302ea0012011c15709ea04bc74680df02ba033418d813b004606ec05840cd86ba1a6c36b81b109990216044812f021a004c03d826b010902ce0978089021a004c03d826b204604fc042cdc90009020e2248123035a072200ac015036e0b22039c073083101fe2cd8597081214a2036cacd00da06dc04783af179d01b65d58acd0c5a040c0798b4e807f2e945fd846b17f100e6573846b15d5008e2e18f970199008674981688033004c01080190072045c036830b010a04bc0a284f51c4a14441ce80231e3605fc1098f168043004c232830b029a04ba00cc013025e008401c81170226004c03684650616) (ReplayFast.packedGroup 6 0x2c0994015810a00160018033098a0014003806c800b01240278005011205e46824005805a00cc05c8005088e11247a38093002a0404012849f00be0a72002c499009e00b40448033098a02e433a802f02e6023c07c80230056114400c803b000a2fa200cc4c50062001400c40318c6202440da84c7158900ae01680148047013c044867502e6023c07c808b00c600bc025802d00660404012849f004600c4015845300ee00e2015c02d08a20a740da8aa88047013c0168bbd16f203f401584510045012e027808902f20ec2019c03301420422019c0a10066026453a89831b8a02240f180e70096016402285f30aa23294539404b94ea260c04c80e11f02011441b40498112013c1fd8172806702842c780a100ba3e1407380a70b6601240198061032a012a030c5b3085204d436c85f50b061c1a025c0a7050e00b407380b900ca0004083804b018a2c14803868d0d221a1438585f30bea0fd42a9814f01463fe440880fd0ae22dda024c0490162378438e8065059a1a0a02ec4c30126065424e8287014e16cc2fa87050cf217040678d0708a501663ff8043107101460ba835f1aa1011613487050e0e1c2c33c86850d3a0a348008d6a80030114000404f818e0002016c09b0001006e0168000800f2aac000800700a200b402c4015802a006c0d981b715c1006e56e806917d500565f18adb036a2f92003c0bf00a2135c27284df009e00540c1817d014213ec6da801b00f6077433a8d5d0a9e074c1d58039000e04f200ac05d00c2005203dc00109f601ec04480bf0036090c0bc8ee4809f0004028818302fa139405f80a1009e00b41d08cc1010e36d40728f1c810f03ec1d04051800204a403d804f005a02fc091805101f6039424d8aa11e3a03d409b83e70ab20482028c001005a013c22f849900a101fe000802d01f5013e000802d009e0284039c1171626049a027c00101a20462025c1e3021232c4073401b817e13ec3e9400f820e08dc08d400b8aca101c06c400380f60006000801b01160eb2000c00f0002032c001808901e6002a00fc00108bd003e00f8003001e032407988a9001e000c06480ef13b1007e071800f801e000c0ef8aab215207ec11f801f05861f84771827f16be01fc06f80bb1b3a03346858087070a2be200fc003001e077c027801f009613ec096401f80060224043801e8097000c06082c30096054a027c0b50005007e086800a801f003c22f800302b6030408e8d4b1a2209ec283401798fa0372007c00301820224380800b001e005c00d8df2802b00e40d14003800603dc07c801f002900665f781b515bd005604783ac8007000c0ad8015000600640dd815b0bc60ecc02781fc8033000c0ad8e931de608f200ac4f30a16005404f8ddd003211440568b7102562d5202dc6d300ab0d842bc8d50804f25f406988ec800701cc2f68003002a0224013881300aa20e402d8842804f000c00a802700db03441d94027811201cc2f68003154a0ed45b58095004e06dc3f683b31b3e2b5456c810b0bde01b204ac00320d901ce0398003010901ce0018015014e06c483680268007000c00a8073083206c40134073817e2aac04a85e5002a01cc03883e280e702fc55580950bca01cc05b866b009e34da05bcaab011207f40ff81d9021d027e00a845e80fb013403e4003802a2aac06a80a7013e02240f18a53108602dc4c68a7304d20c846f08002813f00545558089017e02542f385e514a62334038807d02460f9c66983b506fe027c088407d80e218740c4807c815b1064417802680f326347548a72802b01e47b98079002a032483680ac80d7032441880fb1005005603c80a1011201ac00a8eb9076103ae08583b2802b005427280790002056c075867507660f840858b3b106103ae06480ea802b139401384d7092a01ac07f81250cea00540d1406b89ca05f426b8079092a032404a85950cea0ec4035801f007204c40d540ff89ca00040ad867507c2044a03cc0a100f103760ba80bc812f037404b406b8cea1fb4035408381062bcc0554031806203fc4bb4135893e129c053405580aa070a004c05503810006004800082670614000403180aa00c2098cb41000104be02a81a4825301547e8409f80aa027a093c6450001048e02a8160823b0f5c0004119830e000208bc6350001013602a804c822b01540a3411380aa076a086c19f0001042e02a8946821301544a5410180aa098207fc0550db503d602a84e881e7325400040f195de0002077c2cb0001009602a802481d301544a940e39fe6000206fc0551f35037602a8f7681b713f400040d99db2000206acc350001034602a8dee819b015468940cb8c160002064c6110001031e2ec8000818316fc00040bf8b7a000204cc055013102f602a80c0817701541a840b980aa0d3205bc05513f502ce02a88228163015441040af80aa240a055c055120902a602a88de814b01544ad409b8bbe000204ac5e10001012602a8958808f01544ae402d8bba0002015c00100562d340138aa70bbe2d6c0348b5906fa3c142b88b5c8057000401381f30056116c5538b5b014a01a433a8b5906fa18da015c02d004e07a45a481ef168e06343148619154e00ac0d4402d800201540238027154e07bc5a3802b03e62d6c16c802d00922d6469b808f1bde03e401d404780aa009c0f98b5b0fc6))) (q (q (ReplayFast.packedGroup 5 0x7c01f40018002004c00580110006078c18c80cf01060094007800912560c8404c400983c6109400480ab094606c4700400983c605d400486fb01a23e3400e400f861623bc0548175001e0bfc106884c8023000400580030262020a004c175038e319437d809d11f10006008800b0002038c4304001802e0054076801100120a7c0058013019e00d4253818f0002027405c8b6302062aba00ac0110012005c00980cf092a005407089290086215200ac29f00ae215418b8ec68013005c14f873b000e002c00489411256015c07680eb16ed002600b8011000e00242a980e310b900260038171002a3d940044015853e1cec0b880150dc6026200ac0ed0031004600b829f0016078c00d8007012e04540268005036200445f68beb002a02aa00dc1e3002e0a7c009800b005600bc0ba808d1776006c07280b8805f001401781e2805700140f18013001600ac0ba802f817a02ac01780988057078c00b800b0026033c0d884cf0da2302c01580570012250400a8eb28057002c0f181b1099e1b44605802b18d602aa015c005017e078c0d8829f0b6a00447f285f3083202742a887991e39005e009800b0056000c00b402f81ae03f43ba4017800a078c47780a902ea213400b8761004e010c4754017800a078c25081990362005c008402b81c6000c426401d83320072012c00500de248a00ac5710ade0142009c0150112004c078891b00fe004a011c00514c226ec63289808027004c044801510b5004e04480150026008c064800500e619b2011c00503c606c46a886d30d6e214c4da84448027001400a800b0156004c0f181b1007a106403380988027001400a800b015602f400180a9019202640768013031e000400c8073015d006628a855300ae367c5be4015800a006405e80150006014c0524019802a008c00c80250006260c6e380e700f239dc437402581c6006400a800310d612340d38d4b10e100660028023003200543048003000a002c4bc85b3026200140748945087e33241008677181617cc6d3855120f225f2011c015003f0014001801f0d2e00dc020401f800a000c020803700b500660028015001600640018980803300640058015003e008c00189770192371c43b8141129d008e00a800b0006261a00fc0370da61a5c02a80a6803300540058003008d005e002807d083100560028015017a09a476f8098802b317433c86970cee302c757800500160054530800518ba19f435d864d0cee1a0407686651ad604144dd80170616036c304401598ba19f435d86790d2e19dc6058c7d0036002c7578a4914f6157c460400b803e0016002801b00e9001600a80050036) (ReplayFast.packedGroup 3 0x29844c080bd007e008c63383190011003e00286850d3202f424a813101d202e41ae8b7702e2030c0e888b8801b0014009800101a6002c003898114c209a405e86650e3a26ec18c81310013001401f81750df60014010801c800f001400480010026034c05e800f000e03f40818011008a3acc6b5814b0d0a1aa434c835b0ae215cc0064011800a038c4344007800a004c00080d3017a002400786e306ba1a643428015000e03240398011116a278c5204015800a034c05e80271cd60382008c0050192004c00080d300e622d426e8176801f0014040803e80130014000801301a602f400580e9064204c400280d3017a)) (q (ReplayFast.packedGroup 2 0xa2002c0010166001400480070936022400086ad0016003418b80711ed2212c0fa855d041a05b40aa812e801b00044014009800201aa003c8310003022400180050002004c069800b000e0034342869900120324007811f000a01ca007c0050026034c005898114c203b40678a6b00ae003a004c00501a6) (ReplayFast.packedGroup 1 0xb4000800b000a000c07888068007001c002800101121ab400480030fee0fa40b2400981e20012003c0050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22503 : (runProg 6 (evenMask 217) (s22503,get4 s22503 0) p22503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h78 h84 h99 h100 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s22503 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4776 u22 22) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5641 u50 50),Z1023,Z1023⟩,(R u99 (R u71 Z2016 71) 99),(R Z3258 u125 125)⟩,⟨⟨(R u71 Z320 71),(R Z5233 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),(R Z5817 u50 50),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2342 u125 125),Z3572⟩,⟨⟨Z551,Z5344,Z551,Z551⟩,⟨(R Z1498 u125 125),Z6893,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u121 (R u117 Z2550 117) 121),Z3880⟩,⟨⟨(R u78 Z798 78),Z5472,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1694 65),Z7301,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2941 57),Z4391⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4831 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1125 u118 118),(R (R Z5675 u100 100) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2082 u100 100) u120 120),Z3337⟩,⟨⟨(R u7 Z342 7),(R (R Z5258 u22 22) u38 38),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R Z6713 u68 68),Z1358,Z1358⟩,Z2404,Z3632⟩,⟨⟨Z651,Z5374,Z651,Z651⟩,⟨Z1560,(R Z6972 u28 28),Z1560,Z1560⟩,(R u99 Z2655 99),(R Z4192 u22 22)⟩,⟨⟨(R u65 Z854 65),Z5514,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1759 u100 100),Z7375,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4491 u50 50) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4882 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5711 u38 38) u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2160 u44 44) u58 58),Z3390⟩,⟨⟨(R u65 Z422 65),(R (R Z5284 u22 22) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,(R Z6777 u68 68),Z1386,Z1386⟩,(R Z2452 u107 107),Z3718⟩,⟨⟨(R u78 Z702 78),Z5411,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1592,(R Z7072 u28 28),Z1592,Z1592⟩,(R u117 Z2758 117),(R (R Z4231 u22 22) u50 50)⟩,⟨⟨(R u84 Z906 84),(R Z5560 u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1844 u44 44),Z7506,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u121 Z3055 121),(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5207 u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R Z5760 u107 107),Z1222,Z1222⟩,(R u108 (R (R Z2291 u76 76) u107 107) 108),Z3491⟩,⟨⟨(R u78 Z484 78),(R Z5315 u100 100),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1438 84),(R Z6854 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2495,Z3824⟩,⟨⟨(R u71 Z739 71),(R (R Z5445 u100 100) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7192 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u117 Z2865 117),Z4295⟩,⟨⟨Z958,(R Z5608 u107 107),Z958,Z958⟩,⟨(R Z1973 u118 118),(R Z7768 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3119,(R Z4675 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4788 u38 38) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1054,(R (R Z5655 u38 38) u100 100),Z1054,Z1054⟩,(R u99 (R u71 Z2022 71) 99),(R Z3263 u125 125)⟩,⟨⟨(R u71 Z325 71),(R (R Z5238 u22 22) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1296,(R Z5827 u50 50),Z1296,Z1296⟩,(R u126 Z2377 126),Z3589⟩,⟨⟨Z615,(R Z5353 u100 100),Z615,Z615⟩,⟨(R u126 Z1535 126),Z6899,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2602,Z3885⟩,⟨⟨(R Z809 u76 76),(R Z5482 u50 50),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z7334,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4416⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4841 u76 76) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R (R Z5681 u50 50) u100 100),Z1129,Z1129⟩,(R u57 Z2095 57),Z3352⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1368,(R Z6745 u68 68),Z1368,Z1368⟩,Z2415,Z3660⟩,⟨⟨(R u78 Z683 78),(R (R Z5384 u50 50) u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1572,(R Z6995 u28 28),Z1572,Z1572⟩,Z2661,(R Z4200 u22 22)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5527 u100 100),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1764 u100 100),(R Z7434 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z3019 57),(R Z4527 u38 38)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4892 u50 50) u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1172 71),(R (R Z5724 u38 38) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u108 Z2166 108),Z3427⟩,⟨⟨(R u65 Z430 65),(R Z5290 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1391,(R Z6790 u68 68),Z1391,Z1391⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3737⟩,⟨⟨(R u7 Z707 7),Z5423,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1598,Z7102,Z1598,Z1598⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4248 u22 22)⟩,⟨⟨Z915,(R Z5575 u50 50),Z915,Z915⟩,⟨Z1899,(R Z7649 u28 28),Z1899,Z1899⟩,Z3071,Z4623⟩⟩,⟨⟨⟨Z289,(R Z5212 u22 22),Z289,Z289⟩,⟨(R u57 Z1239 57),(R Z5778 u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2295,Z3503⟩,⟨⟨Z493,Z5319,Z493,Z493⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6872 u68 68),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2500,Z3837⟩,⟨⟨(R u71 Z746 71),(R Z5453 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,(R Z7248 u28 28),Z1638,Z1638⟩,(R Z2876 u120 120),Z4315⟩,⟨⟨(R u84 Z1001 84),Z5616,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,Z7788,Z1977,Z1977⟩,(R u126 Z3209 126),(R Z4688 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4806 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1064 117),(R (R Z5662 u38 38) u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2048,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5248 u22 22) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5841 u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u126 Z2386 126),Z3596⟩,⟨⟨(R u78 Z626 78),(R Z5358 u100 100),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6923,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R Z2611 u118 118),(R Z3995 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5494 u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1735 u38 38) u50 50),Z7347,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u121 Z2953 121),(R Z4436 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1139 7),(R Z5688 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2117 121),Z3373⟩,⟨⟨(R Z386 u68 68),(R Z5269 u22 22),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1373,(R Z6759 u68 68),Z1373,Z1373⟩,Z2430,Z3686⟩,⟨⟨(R u78 Z689 78),Z5392,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1583,Z7024,Z1583,Z1583⟩,Z2674,(R (R Z4211 u22 22) u38 38)⟩,⟨⟨Z895,(R Z5535 u38 38),Z895,Z895⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R Z7448 u28 28),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107)⟩,(R u57 Z3029 57),(R Z4551 u38 38)⟩⟩,⟨⟨⟨Z194,(R (R Z5197 u22 22) u38 38),Z194,Z194⟩,⟨(R u56 Z1191 56),(R Z5731 u38 38),(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R u108 Z2177 108),Z3445⟩,⟨⟨Z454,(R Z5297 u22 22),Z454,Z454⟩,⟨(R u84 Z1422 84),(R (R Z6842 u28 28) u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2482,Z3758⟩,⟨⟨(R u7 Z716 7),(R Z5432 u38 38),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1603,(R Z7132 u28 28),Z1603,Z1603⟩,Z2825,Z4260⟩,⟨⟨(R Z940 u20 20),(R (R Z5589 u100 100) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1905 117),(R Z7735 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4643⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R Z5216 u22 22) u50 50),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u57 Z1248 57),(R Z5795 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2319 u46 46) u61 61),Z3521⟩,⟨⟨Z519,Z5327,Z519,Z519⟩,⟨Z1475,Z6885,Z1475,Z1475⟩,(R u57 Z2522 57),Z3860⟩,⟨⟨Z758,(R Z5457 u38 38),Z758,Z758⟩,⟨Z1651,(R Z7255 u28 28),Z1651,Z1651⟩,(R u56 Z2885 56),Z4343⟩,⟨⟨(R u84 Z1011 84),(R Z5624 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1992 7),Z7803,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3232 u61 61) u64 64),Z4707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4815 u38 38) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z5667 u100 100),Z1105,Z1105⟩,(R (R Z2077 u100 100) u120 120),Z3317⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5252 u22 22) u50 50) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1337,(R Z5856 u50 50),Z1337,Z1337⟩,(R u126 (R u78 Z2393 78) 126),Z3616⟩,⟨⟨(R u78 Z632 78),(R Z5366 u38 38),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,(R Z6936 u28 28),Z1553,Z1553⟩,(R Z2634 u35 35),(R Z4031 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5502,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,(R Z7360 u28 28),Z1755,Z1755⟩,(R u121 Z2961 121),Z4451⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4870 u50 50) u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R (R Z5697 u50 50) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2131 u107 107),Z3384⟩,⟨⟨(R u1 Z398 1),(R Z5276 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,(R (R Z6769 u28 28) u68 68),Z1378,Z1378⟩,(R Z2448 u107 107),Z3710⟩,⟨⟨(R u78 Z693 78),(R Z5403 u50 50),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1588,Z7048,Z1588,Z1588⟩,(R u84 Z2701 84),(R Z4223 u22 22)⟩,⟨⟨(R u84 Z902 84),(R Z5541 u38 38),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,Z7458,Z1831,Z1831⟩,(R u57 Z3034 57),Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5201 u22 22),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1210,(R (R Z5741 u38 38) u50 50),Z1210,Z1210⟩,(R (R Z2213 u35 35) u44 44),Z3470⟩,⟨⟨(R u78 Z472 78),(R Z5305 u22 22),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1429 84),(R (R Z6847 u28 28) u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2488,Z3763⟩,⟨⟨(R u7 Z723 7),Z5436,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z7147,Z1614,Z1614⟩,(R Z2851 u53 53),Z4275⟩,⟨⟨(R u84 Z947 84),(R Z5600 u38 38),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1951,(R Z7746 u28 28),Z1951,Z1951⟩,(R u108 Z3107 108),(R Z4651 u50 50)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5223 u22 22) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1271 121),(R (R Z5805 u50 50) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2332,Z3564⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5339,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1490,Z6889,Z1490,Z1490⟩,(R u121 Z2542 121),Z3864⟩,⟨⟨(R Z780 u14 14),(R Z5464 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1658,Z7284,Z1658,Z1658⟩,(R u56 (R u54 Z2894 54) 56),Z4371⟩,⟨⟨(R u84 (R Z1019 u68 68) 84),Z5631,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u71 Z2007 71),Z7835,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3246,(R (R Z4770 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4778 u22 22) u50 50) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u22 22),(R Z5642 u50 50),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u71 Z2018 71),(R Z3259 u125 125)⟩,⟨⟨(R u71 Z321 71),(R (R Z5235 u22 22) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),Z5822,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2344 u125 125),Z3574⟩,⟨⟨Z557,Z5347,Z557,Z557⟩,⟨(R Z1499 u125 125),Z6895,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 (R u117 Z2551 117) 121),Z3881⟩,⟨⟨(R u78 Z799 78),(R Z5474 u107 107),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1695 65),Z7320,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2945 57),(R Z4399 u50 50)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4832 u50 50) u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1126 u118 118),(R (R Z5678 u100 100) u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2083,Z3339⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5259 u22 22) u38 38) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),(R Z6725 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2407,Z3635⟩,⟨⟨(R u78 Z679 78),Z5381,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1562,Z6976,Z1562,Z1562⟩,(R u99 Z2656 99),(R Z4195 u22 22)⟩,⟨⟨(R u65 Z856 65),(R Z5515 u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1760 u100 100),Z7385,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4492 u50 50) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4883 u50 50) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5715 u38 38),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2161 u46 46) u58 58),Z3413⟩,⟨⟨(R u65 Z424 65),(R Z5285 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1388,(R (R Z6783 u28 28) u68 68),Z1388,Z1388⟩,(R Z2453 u107 107),Z3719⟩,⟨⟨(R u78 Z703 78),(R Z5420 u38 38),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1594,Z7077,Z1594,Z1594⟩,(R u117 Z2761 117),(R (R Z4232 u22 22) u50 50)⟩,⟨⟨Z907,Z5565,Z907,Z907⟩,⟨Z1871,(R Z7595 u28 28),Z1871,Z1871⟩,(R u121 Z3057 121),(R (R Z4599 u50 50) u107 107)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5208 u22 22),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1225 84),Z5767,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z3498⟩,⟨⟨(R u78 Z485 78),(R Z5316 u38 38),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1443 u76 76),(R Z6857 u68 68),(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u108 Z2497 108),Z3830⟩,⟨⟨(R u71 Z740 71),(R Z5446 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1634,Z7193,Z1634,Z1634⟩,(R u117 Z2866 117),Z4307⟩,⟨⟨(R Z969 u67 67),Z5609,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1974 u118 118),Z7771,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3200 126),(R Z4676 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4793 u50 50) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),(R (R Z5656 u38 38) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u71 Z2023 71),(R u126 Z3291 126)⟩,⟨⟨(R u71 Z326 71),(R Z5239 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5831,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u126 Z2380 126),Z3591⟩,⟨⟨(R Z620 u14 14),(R (R Z5354 u100 100) u107 107),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6900,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R Z2607 u118 118),Z3886⟩,⟨⟨Z811,Z5487,Z811,Z811⟩,⟨(R u65 Z1703 65),Z7337,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2949 121),Z4419⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4843 u50 50) u76 76) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R Z5685 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2099 57),Z3353⟩,⟨⟨(R u71 Z368 71),(R (R Z5263 u22 22) u38 38),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,(R Z6746 u68 68),Z1369,Z1369⟩,Z2418,Z3663⟩,⟨⟨(R u78 Z684 78),(R Z5389 u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1580,(R Z6996 u28 28),Z1580,Z1580⟩,Z2666,(R Z4203 u22 22)⟩,⟨⟨(R u84 Z891 84),(R Z5532 u38 38),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1803 99),(R Z7444 u28 28),(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u57 Z3020 57),(R (R Z4531 u38 38) u50 50)⟩⟩,⟨⟨⟨Z163,(R (R Z4893 u50 50) u76 76),Z163,Z163⟩,⟨(R u71 Z1174 71),(R Z5725 u38 38),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2171,Z3428⟩,⟨⟨(R u65 Z431 65),(R Z5291 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,(R Z6791 u68 68),Z1392,Z1392⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3739⟩,⟨⟨(R u7 Z710 7),Z5424,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1600,Z7112,Z1600,Z1600⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4251 u22 22)⟩,⟨⟨Z917,(R Z5576 u50 50),Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z7650 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z4627 u50 50)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z5213 u22 22) u107 107),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u57 Z1242 57),Z5782,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2310,Z3505⟩,⟨⟨Z499,(R Z5321 u50 50),Z499,Z499⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6875 u68 68),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2504,Z3854⟩,⟨⟨(R u71 Z748 71),(R Z5454 u38 38),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,(R Z7249 u28 28),Z1641,Z1641⟩,(R u56 (R u54 Z2879 54) 56),Z4316⟩,⟨⟨(R u84 Z1003 84),(R Z5617 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1981 7),Z7789,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z4691 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4807 u50 50) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R (R Z5663 u100 100) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2052 u38 38),(R u126 Z3303 126)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1317,(R Z5842 u50 50),Z1317,Z1317⟩,(R u126 Z2388 126),Z3613⟩,⟨⟨(R u78 Z628 78),(R Z5362 u100 100),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 Z1544 126),Z6926,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2612 u118 118),(R (R Z4007 u38 38) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5497 u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R Z7354 u28 28),Z1743,Z1743⟩,(R u121 Z2955 121),Z4440⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4857 u38 38) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),(R Z5692 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2119 121),Z3375⟩,⟨⟨Z387,(R Z5270 u22 22),Z387,Z387⟩,⟨Z1375,(R Z6761 u68 68),Z1375,Z1375⟩,Z2431,Z3691⟩,⟨⟨(R u78 Z690 78),Z5396,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1584,Z7025,Z1584,Z1584⟩,(R u56 Z2683 56),(R (R Z4212 u22 22) u38 38)⟩,⟨⟨Z897,(R (R Z5536 u38 38) u50 50),Z897,Z897⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R Z7450 u28 28),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107)⟩,(R u57 Z3030 57),(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5198 u22 22),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1202 56),(R (R Z5732 u38 38) u50 50),(R u56 Z1202 56),(R u56 Z1202 56)⟩,Z2187,Z3446⟩,⟨⟨Z456,(R (R Z5298 u22 22) u50 50),Z456,Z456⟩,⟨Z1424,(R (R Z6843 u28 28) u68 68),Z1424,Z1424⟩,(R u108 Z2485 108),Z3759⟩,⟨⟨(R u7 Z719 7),Z5433,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1604,(R Z7134 u28 28),Z1604,Z1604⟩,(R u56 Z2830 56),Z4263⟩,⟨⟨(R Z942 u20 20),(R (R Z5592 u50 50) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1911 117),(R Z7742 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3102,Z4644⟩⟩,⟨⟨⟨Z296,(R Z5217 u22 22),Z296,Z296⟩,⟨(R u121 Z1265 121),(R (R Z5796 u50 50) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2320 u46 46) u61 61),Z3524⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z5328 u100 100),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1484,Z6886,Z1484,Z1484⟩,(R u121 Z2535 121),Z3861⟩,⟨⟨Z775,(R (R Z5458 u38 38) u50 50),Z775,Z775⟩,⟨Z1654,Z7260,Z1654,Z1654⟩,(R u56 Z2888 56),(R Z4347 u50 50)⟩,⟨⟨(R u84 Z1014 84),Z5625,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1993 7),Z7806,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3233 u61 61) u64 64),Z4731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4820 u50 50) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,(R (R Z5672 u100 100) u107 107),Z1107,Z1107⟩,(R (R Z2079 u100 100) u120 120),Z3319⟩,⟨⟨(R u7 Z339 7),(R (R Z5253 u22 22) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1339,(R Z5862 u50 50),Z1339,Z1339⟩,(R u126 (R u78 Z2394 78) 126),Z3618⟩,⟨⟨(R u78 Z635 78),(R (R Z5367 u38 38) u50 50),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1554,Z6940,Z1554,Z1554⟩,Z2635,(R Z4043 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5510 u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z7364,Z1756,Z1756⟩,(R u121 Z2962 121),(R (R Z4471 u38 38) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4875 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),(R Z5700 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2136,Z3385⟩,⟨⟨(R u65 Z415 65),(R (R Z5277 u22 22) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,(R Z6771 u68 68),Z1379,Z1379⟩,(R Z2449 u107 107),Z3713⟩,⟨⟨(R u78 Z699 78),(R Z5406 u50 50),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1589,Z7051,Z1589,Z1589⟩,(R u84 Z2707 84),(R Z4224 u22 22)⟩,⟨⟨(R u84 Z903 84),Z5550,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,Z7459,Z1834,Z1834⟩,(R u121 Z3045 121),Z4583⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5202 u22 22) u50 50),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1213 84),(R (R Z5742 u38 38) u50 50),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u108 Z2280 108),Z3471⟩,⟨⟨(R u78 Z473 78),(R Z5312 u22 22),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1431 84),(R Z6848 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2489,Z3784⟩,⟨⟨(R u7 Z725 7),(R Z5437 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7165,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u117 Z2862 117),(R Z4279 u107 107)⟩,⟨⟨(R u84 Z948 84),(R (R Z5602 u38 38) u50 50),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1954,(R Z7754 u28 28),Z1954,Z1954⟩,(R u108 Z3114 108),Z4655⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5224 u22 22) u38 38),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),(R (R Z5806 u50 50) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2334,Z3566⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5340 u100 100),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1495 u125 125),Z6890,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u121 (R u117 Z2544 117) 121),Z3866⟩,⟨⟨Z783,(R Z5467 u50 50),Z783,Z783⟩,⟨(R u1 Z1666 1),Z7285,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u56 Z2897 56),(R Z4379 u38 38)⟩,⟨⟨(R u84 (R Z1020 u68 68) 84),(R Z5632 u50 50),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7846,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3254,(R (R Z4771 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4782 u22 22) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5645,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,(R u71 Z2019 71),(R Z3260 u125 125)⟩,⟨⟨(R u71 Z322 71),(R (R Z5236 u22 22) u38 38),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1282,(R Z5823 u50 50),Z1282,Z1282⟩,(R Z2345 u125 125),Z3575⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5351,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u126 Z1530 126),Z6896,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2589,Z3882⟩,⟨⟨(R u78 Z800 78),(R (R Z5475 u50 50) u107 107),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7332,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u57 Z2946 57),Z4403⟩⟩,⟨⟨⟨Z35,(R Z4837 u76 76),Z35,Z35⟩,⟨(R Z1127 u118 118),(R (R Z5679 u100 100) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u57 Z2086 57),Z3341⟩,⟨⟨(R u71 Z362 71),(R (R Z5260 u22 22) u38 38),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1364 u28 28),(R (R Z6738 u28 28) u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2411,Z3639⟩,⟨⟨(R u78 Z680 78),(R Z5382 u107 107),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1566,Z6979,Z1566,Z1566⟩,(R u99 Z2658 99),(R Z4196 u22 22)⟩,⟨⟨Z859,(R (R Z5523 u100 100) u107 107),Z859,Z859⟩,⟨(R Z1761 u100 100),Z7390,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4888 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5718 u38 38) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3422⟩,⟨⟨(R u65 Z427 65),(R (R Z5286 u22 22) u50 50),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1389,(R Z6784 u68 68),Z1389,Z1389⟩,Z2454,Z3722⟩,⟨⟨(R u78 Z704 78),Z5421,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1595,Z7080,Z1595,Z1595⟩,(R u117 Z2764 117),(R Z4235 u22 22)⟩,⟨⟨Z909,(R Z5566 u50 50),Z909,Z909⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z7646 u28 28),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z3059 121),(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z5210 u22 22) u100 100),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1232 u120 120),(R Z5768 u50 50),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z3500⟩,⟨⟨Z486,Z5317,Z486,Z486⟩,⟨Z1447,(R Z6860 u68 68),Z1447,Z1447⟩,(R u108 Z2498 108),Z3833⟩,⟨⟨(R u71 Z742 71),(R (R Z5448 u50 50) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1635,Z7197,Z1635,Z1635⟩,Z2868,Z4308⟩,⟨⟨(R u84 Z998 84),(R Z5611 u50 50),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1975 u118 118),Z7774,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3202 126),(R Z4685 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4799 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2030,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z5241 u22 22) u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5837,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u126 Z2382 126),Z3593⟩,⟨⟨(R Z621 u14 14),(R Z5355 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 Z1539 126),Z6911,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2608 u118 118),(R (R Z3983 u22 22) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5488 u50 50),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),Z7338,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2951 121),(R Z4427 u38 38)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4851 u38 38) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z5686 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2100 57),Z3355⟩,⟨⟨(R u71 Z369 71),(R (R Z5266 u22 22) u38 38),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1370,(R (R Z6754 u28 28) u68 68),Z1370,Z1370⟩,Z2420,Z3665⟩,⟨⟨(R u78 Z686 78),Z5390,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1581,(R Z6998 u28 28),Z1581,Z1581⟩,(R u56 Z2671 56),(R (R Z4205 u22 22) u100 100)⟩,⟨⟨(R u84 Z892 84),(R (R Z5533 u38 38) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R Z7445 u28 28),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107)⟩,(R u57 Z3021 57),(R Z4535 u38 38)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5193 u22 22),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1175 71),(R (R Z5726 u38 38) u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u108 Z2173 108),Z3437⟩,⟨⟨Z436,(R (R Z5292 u22 22) u50 50),Z436,Z436⟩,⟨Z1393,(R (R Z6839 u28 28) u68 68),Z1393,Z1393⟩,(R (R Z2478 u46 46) u64 64),Z3741⟩,⟨⟨(R u7 Z713 7),(R Z5425 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1601,Z7123,Z1601,Z1601⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4255⟩,⟨⟨Z935,Z5579,Z935,Z935⟩,⟨Z1902,(R Z7691 u28 28),Z1902,Z1902⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4628 u50 50)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z5214 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u57 Z1244 57),Z5788,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2316 u46 46) u61 61),Z3517⟩,⟨⟨Z503,Z5322,Z503,Z503⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6881 u68 68),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2507,Z3858⟩,⟨⟨(R u71 Z749 71),(R (R Z5455 u38 38) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1642,(R Z7252 u28 28),Z1642,Z1642⟩,(R u56 (R u54 Z2882 54) 56),(R Z4335 u107 107)⟩,⟨⟨(R u84 Z1005 84),(R (R Z5619 u50 50) u107 107),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1986 7),Z7790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3211,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4812 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,(R Z5664 u100 100),Z1070,Z1070⟩,Z2058,(R u126 Z3306 126)⟩,⟨⟨Z334,(R (R Z5250 u22 22) u100 100),Z334,Z334⟩,⟨Z1328,Z5845,Z1328,Z1328⟩,(R u126 (R u78 Z2390 78) 126),Z3614⟩,⟨⟨(R u78 Z629 78),(R (R Z5364 u38 38) u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6929,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2613,(R Z4019 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5498 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z7356 u28 28),Z1744,Z1744⟩,(R u121 Z2956 121),(R Z4447 u50 50)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4868 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R (R Z5693 u50 50) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2126 121),Z3378⟩,⟨⟨(R u1 Z389 1),(R (R Z5271 u22 22) u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R Z6762 u68 68),Z1376,Z1376⟩,Z2435,Z3707⟩,⟨⟨(R u78 Z691 78),(R Z5397 u50 50),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1585,Z7026,Z1585,Z1585⟩,Z2694,(R Z4215 u22 22)⟩,⟨⟨Z899,(R Z5537 u38 38),Z899,Z899⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z7451 u28 28),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u57 Z3031 57),Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5199 u22 22) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5736 u38 38),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,(R (R Z2210 u35 35) u44 44),Z3449⟩,⟨⟨Z460,(R (R Z5301 u22 22) u50 50),Z460,Z460⟩,⟨(R u84 Z1425 84),(R (R Z6845 u28 28) u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u108 Z2486 108),Z3760⟩,⟨⟨(R u7 Z720 7),(R Z5434 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1605,(R Z7135 u28 28),Z1605,Z1605⟩,(R u56 Z2831 56),(R Z4267 u100 100)⟩,⟨⟨(R u84 Z944 84),(R Z5593 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1914 117),(R Z7743 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3104,Z4647⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5220 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1268 121),(R Z5801 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2321 u61 61),Z3547⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5332,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1485,Z6887,Z1485,Z1485⟩,(R u121 (R u117 Z2538 117) 121),Z3862⟩,⟨⟨Z777,(R Z5462 u38 38),Z777,Z777⟩,⟨Z1655,Z7262,Z1655,Z1655⟩,(R u56 (R u54 Z2890 54) 56),Z4351⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),(R Z5626 u50 50),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u7 Z1997 7),Z7809,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4768 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4825 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R (R Z5673 u100 100) u107 107),Z1108,Z1108⟩,(R Z2080 u120 120),Z3326⟩,⟨⟨(R u7 Z340 7),(R (R Z5256 u22 22) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1340,Z5868,Z1340,Z1340⟩,Z2401,Z3619⟩,⟨⟨Z641,(R Z5371 u38 38),Z641,Z641⟩,⟨Z1555,Z6947,Z1555,Z1555⟩,(R u99 Z2645 99),(R Z4044 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5511,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,Z7365,Z1757,Z1757⟩,(R u121 Z2963 121),(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4876 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1161 71),(R Z5701 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3386⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5279 u22 22) u50 50) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,(R Z6773 u68 68),Z1381,Z1381⟩,(R Z2450 u107 107),Z3715⟩,⟨⟨(R u78 Z700 78),(R Z5407 u50 50),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1590,Z7062,Z1590,Z1590⟩,(R (R Z2713 u100 100) u120 120),(R Z4227 u22 22)⟩,⟨⟨(R u84 Z904 84),(R (R Z5553 u50 50) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1837,Z7480,Z1837,Z1837⟩,(R u121 Z3046 121),Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5203 u22 22),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1219 84),(R Z5745 u38 38),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u108 (R (R Z2289 u100 100) u107 107) 108),Z3472⟩,⟨⟨Z476,Z5313,Z476,Z476⟩,⟨Z1433,(R Z6851 u68 68),Z1433,Z1433⟩,(R u108 Z2491 108),Z3789⟩,⟨⟨(R u71 Z733 71),Z5442,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7166,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u117 Z2863 117),Z4283⟩,⟨⟨(R u84 Z950 84),(R Z5606 u38 38),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1957,(R Z7760 u28 28),Z1957,Z1957⟩,(R u108 Z3116 108),Z4667⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5228 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5809 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2336,Z3569⟩,⟨⟨Z547,(R Z5341 u38 38),Z547,Z547⟩,⟨(R Z1496 u125 125),(R Z6891 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u121 Z2547 121),Z3868⟩,⟨⟨(R u78 Z788 78),Z5468,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z7292,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u57 Z2939 57),Z4383⟩,⟨⟨(R u84 (R Z1021 u68 68) 84),Z5637,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,(R u71 Z2012 71),Z3255,(R (R (R Z4772 u22 22) u76 76) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4783 u22 22) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5654 u38 38) u100 100) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u99 (R u71 Z2021 71) 99),(R Z3261 u125 125)⟩,⟨⟨(R u71 Z324 71),(R Z5237 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,(R Z5826 u50 50),Z1288,Z1288⟩,(R Z2346 u125 125),Z3579⟩,⟨⟨Z599,(R (R Z5352 u38 38) u100 100),Z599,Z599⟩,⟨(R u126 Z1533 126),Z6898,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2596,Z3883⟩,⟨⟨Z804,(R Z5480 u107 107),Z804,Z804⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z7333 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u57 Z2947 57),Z4415⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4838 u38 38) u76 76) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1128 u118 118),(R Z5680 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u57 Z2089 57),Z3351⟩,⟨⟨(R u71 Z363 71),(R (R Z5261 u22 22) u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R Z6743 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2413,Z3656⟩,⟨⟨(R u78 Z681 78),(R Z5383 u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1571,Z6980,Z1571,Z1571⟩,(R u99 Z2659 99),(R Z4199 u22 22)⟩,⟨⟨Z864,(R (R Z5526 u50 50) u100 100),Z864,Z864⟩,⟨(R Z1762 u100 100),(R Z7424 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u126 (R u121 Z2998 121) 126),(R Z4523 u38 38)⟩⟩,⟨⟨⟨Z159,(R (R Z4889 u50 50) u76 76),Z159,Z159⟩,⟨(R u71 Z1171 71),(R (R Z5723 u38 38) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u108 Z2164 108),Z3425⟩,⟨⟨(R u65 Z428 65),(R Z5287 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1390,(R Z6788 u68 68),Z1390,Z1390⟩,Z2463,Z3735⟩,⟨⟨Z705,(R Z5422 u107 107),Z705,Z705⟩,⟨Z1597,Z7090,Z1597,Z1597⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4247 u22 22)⟩,⟨⟨Z910,Z5571,Z910,Z910⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z7647 u28 28),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R Z3069 u107 107),(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u78 Z288 78),(R (R Z5211 u22 22) u38 38),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1235,(R Z5777 u50 50),Z1235,Z1235⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3501⟩,⟨⟨(R Z490 u76 76),(R Z5318 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6869 u68 68),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u108 Z2499 108),Z3835⟩,⟨⟨(R u71 Z745 71),(R Z5449 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z7200,Z1637,Z1637⟩,Z2869,Z4311⟩,⟨⟨(R u84 Z1000 84),Z5615,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1976 u118 118),Z7782,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3203 126),(R Z4687 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4800 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1062 117),(R (R Z5661 u38 38) u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u56 Z2047 56),(R u126 Z3294 126)⟩,⟨⟨(R u71 Z331 71),(R Z5245 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5838 u50 50),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u126 (R u78 Z2384 78) 126),Z3595⟩,⟨⟨Z625,(R (R Z5357 u50 50) u100 100),Z625,Z625⟩,⟨(R u126 Z1541 126),Z6920,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2610,(R (R Z3984 u22 22) u76 76)⟩,⟨⟨(R u1 Z817 1),Z5493,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z7340,Z1712,Z1712⟩,(R u121 Z2952 121),(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4852 u38 38) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R Z5687 u50 50) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2115 121),Z3357⟩,⟨⟨(R u71 Z370 71),(R (R Z5267 u22 22) u38 38),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R Z6755 u68 68),Z1372,Z1372⟩,Z2429,Z3670⟩,⟨⟨(R u78 Z687 78),(R Z5391 u50 50),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1582,Z7003,Z1582,Z1582⟩,(R u56 Z2672 56),(R (R Z4207 u22 22) u100 100)⟩,⟨⟨(R u84 Z894 84),(R Z5534 u38 38),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z7447 u28 28),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,(R u57 Z3022 57),(R Z4547 u38 38)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5196 u22 22) u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1182,(R Z5730 u38 38),Z1182,Z1182⟩,(R u108 Z2175 108),Z3441⟩,⟨⟨Z440,(R Z5296 u22 22),Z440,Z440⟩,⟨Z1421,(R (R Z6840 u28 28) u68 68),Z1421,Z1421⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3756⟩,⟨⟨(R u7 Z714 7),Z5430,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1602,(R Z7128 u28 28),Z1602,Z1602⟩,(R (R u117 Z2771 117) u125 125),Z4259⟩,⟨⟨(R Z938 u20 20),(R (R Z5587 u38 38) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1903 117),(R Z7733 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4631⟩⟩,⟨⟨⟨Z292,(R Z5215 u22 22),Z292,Z292⟩,⟨(R u57 Z1245 57),(R (R Z5790 u50 50) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2318 u46 46) u61 61),Z3519⟩,⟨⟨Z514,Z5326,Z514,Z514⟩,⟨(R Z1473 u61 61),Z6884,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u57 Z2521 57),Z3859⟩,⟨⟨(R u71 Z751 71),(R Z5456 u38 38),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,(R Z7254 u28 28),Z1649,Z1649⟩,(R u56 Z2884 56),Z4339⟩,⟨⟨(R u84 Z1007 84),(R Z5623 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1987 7),Z7794,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3231,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4813 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R (R Z5666 u50 50) u100 100),Z1103,Z1103⟩,Z2071,(R Z3315 u120 120)⟩,⟨⟨(R u7 Z335 7),(R (R Z5251 u22 22) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1336,(R Z5855 u50 50),Z1336,Z1336⟩,(R u126 Z2391 126),Z3615⟩,⟨⟨(R u78 Z631 78),(R Z5365 u38 38),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6931,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2620,(R Z4023 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5501,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z7357 u28 28),Z1746,Z1746⟩,(R u121 Z2957 121),(R Z4448 u50 50)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4869 u76 76) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),(R (R Z5696 u50 50) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2128 121),Z3382⟩,⟨⟨(R u1 Z392 1),(R Z5275 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,(R Z6767 u68 68),Z1377,Z1377⟩,Z2437,Z3708⟩,⟨⟨(R u78 Z692 78),Z5402,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1586,(R Z7043 u28 28),Z1586,Z1586⟩,(R u84 Z2696 84),(R Z4216 u22 22)⟩,⟨⟨(R u84 Z901 84),(R Z5540 u38 38),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1830,Z7456,Z1830,Z1830⟩,(R u57 Z3032 57),(R Z4567 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5200 u22 22),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1209 84),(R Z5737 u38 38),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2212 u44 44),Z3469⟩,⟨⟨(R Z462 u14 14),(R (R Z5302 u22 22) u50 50),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1427,(R (R Z6846 u28 28) u68 68),Z1427,Z1427⟩,(R u108 Z2487 108),Z3762⟩,⟨⟨(R u7 Z722 7),Z5435,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,Z7140,Z1606,Z1606⟩,(R u56 Z2834 56),(R Z4271 u38 38)⟩,⟨⟨(R u84 Z945 84),(R (R Z5599 u38 38) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,(R Z7745 u28 28),Z1919,Z1919⟩,(R u108 Z3105 108),Z4648⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z5221 u22 22),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1270 121),(R (R Z5802 u50 50) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2330,Z3563⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5335,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1487,Z6888,Z1487,Z1487⟩,(R u121 Z2541 121),Z3863⟩,⟨⟨(R Z779 u14 14),(R Z5463 u38 38),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1656,Z7263,Z1656,Z1656⟩,(R u56 (R u54 Z2891 54) 56),Z4364⟩,⟨⟨(R u84 Z1018 84),Z5627,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1998 u35 35),Z7815,(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z3245,(R (R Z4769 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4830 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u118 118),(R (R (R Z5674 u50 50) u100 100) u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R (R Z2081 u100 100) u120 120),Z3333⟩,⟨⟨(R u7 Z341 7),(R (R Z5257 u22 22) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z6030,Z1341,Z1341⟩,Z2402,Z3620⟩,⟨⟨Z644,(R Z5372 u38 38),Z644,Z644⟩,⟨Z1557,Z6962,Z1557,Z1557⟩,(R u99 Z2649 99),(R Z4191 u22 22)⟩,⟨⟨(R u65 Z853 65),(R Z5512 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,Z7372,Z1758,Z1758⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4489 u50 50) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4877 u50 50) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1163 71),(R Z5710 u38 38),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3388⟩,⟨⟨(R u65 Z421 65),(R (R Z5280 u22 22) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1384,(R Z6774 u68 68),Z1384,Z1384⟩,Z2451,Z3716⟩,⟨⟨(R u78 Z701 78),Z5410,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1591,Z7063,Z1591,Z1591⟩,(R u117 Z2757 117),(R Z4228 u22 22)⟩,⟨⟨(R u84 Z905 84),(R Z5558 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1843 u35 35) u44 44),Z7481,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,(R u121 Z3048 121),(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5206 u22 22),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1220 84),(R Z5752 u38 38),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z3489⟩,⟨⟨(R u78 Z483 78),Z5314,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1435 84),(R Z6853 u68 68),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u108 Z2493 108),Z3823⟩,⟨⟨(R u71 Z736 71),(R (R Z5443 u38 38) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7176,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u117 Z2864 117),(R Z4291 u50 50)⟩,⟨⟨(R u84 Z952 84),(R Z5607 u38 38),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1971 u118 118),(R Z7761 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u108 Z3117 108),Z4671⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5229 u22 22) u50 50),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5810 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2339,Z3570⟩,⟨⟨Z548,(R Z5343 u107 107),Z548,Z548⟩,⟨(R Z1497 u125 125),Z6892,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u121 Z2548 121),Z3875⟩,⟨⟨Z794,Z5471,Z794,Z794⟩,⟨(R u65 Z1692 65),Z7295,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2940 57),(R Z4387 u107 107)⟩,⟨⟨(R u84 (R Z1022 u68 68) 84),(R Z5638 u50 50),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,(R u71 Z2013 71),Z3257,(R (R (R Z4775 u22 22) u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22503 ok22503)
