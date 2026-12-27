import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s36593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100064618266676) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 1117021361991925804) (lf 12013854883) (lf 12013854883)) (node (lf 114912455598217) (lf 1130496975025029142) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114800375) (lf 7969903243938975268876) (lf 17114800375) (lf 17114800375))) (node (node (lf 900799099506311300) (lf 13422878804) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125925) (lf 126457260490810) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972615) (lf 1130500274902138922) (lf 14966972615) (lf 14966972615)) (node (lf 3260681) (lf 7453178242589612261398) (lf 3260681) (lf 3260681))) (node (node (lf 11879456905) (lf 109961631989784) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 136353132740684) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451415) (lf 6493920521460625080328) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 936859778536783904) (lf 3244351) (lf 3244351))) (node (node (lf 85232590957989897410068490) (lf 7527091322972686172188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028256) (lf 1130493675550572552) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545429098538) (lf 7453277314084833198088) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539327))) (node (node (node (lf 1204357) (lf 16644104244) (lf 1204357) (lf 1204357)) (node (lf 3691307043) (lf 15301509172) (lf 3691307043) (lf 3691307043)) (node (lf 58829979607107) (lf 138001058578458) (lf 58829979607107) (lf 58829979607107)) (node (lf 2105595) (lf 7010456383720266088468) (lf 2105595) (lf 2105595))) (node (node (lf 42333143932933) (lf 123154631229524) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228259887) (lf 136351924830266) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 1130517867491098672) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227925) (lf 8191102048734865047574) (lf 3227925) (lf 3227925))) (node (node (lf 14161240211) (lf 918836583665713176) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 16643735636) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 7674521149379438624776) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211591) (lf 7969786163542802956324) (lf 3211591) (lf 3211591))) (node (node (lf 2214830093) (lf 8265060165114212745244) (lf 2214830093) (lf 2214830093)) (node (lf 5033730115) (lf 1130525561388253192) (lf 5033730115) (lf 5033730115)) (node (lf 15906726093) (lf 8781541966586139164680) (lf 15906726093) (lf 15906726093)) (lf 13422878744))) (node (node (node (lf 1409359877) (lf 1053942377423388726) (lf 1409359877) (lf 1409359877)) (node (lf 303113) (lf 8633913996089433210934) (lf 303113) (lf 303113)) (node (lf 44535388872717) (lf 138001863180320) (lf 44535388872717) (lf 44535388872717)) (node (lf 141304358953151) (lf 7010501419716539875348) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 139275) (lf 123154362794074) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 136352327434304) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106603545) (lf 1130525565012131902) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211553) (lf 7969930271034297679894) (lf 3211553) (lf 3211553))) (node (node (lf 30238650343447) (lf 128649974677528) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559213) (lf 15436906582) (lf 12953559213) (lf 12953559213)) (node (lf 15504023779) (lf 936823494652723208) (lf 15504023779) (lf 15504023779)) (node (lf 3178841) (lf 8191327237512327004198) (lf 3178841) (lf 3178841))) (node (node (lf 4228112411) (lf 1053967667600113692) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1130525561656688652) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407344877774) (lf 7674512144379207122956) (lf 131407344877774) (lf 131407344877774)) (lf 774704906874748956))) (node (node (node (lf 11074183301) (lf 1053944576715079738) (lf 11074183301) (lf 11074183301)) (node (lf 837764100167843978) (lf 1144014369366655030) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465223) (lf 1130517866685792292) (lf 5436465223) (lf 5436465223)) (node (lf 3162371) (lf 936849887495585812) (lf 3162371) (lf 3162371))) (node (node (lf 1695903) (lf 15436906635) (lf 1695903) (lf 1695903)) (node (lf 169328347856916) (lf 16644636756) (lf 169328347856916) (lf 169328347856916)) (node (lf 794715) (lf 5460866824533992112136) (lf 794715) (lf 794715)) (node (lf 3375413) (lf 7969903251635556663322) (lf 3375413) (lf 3375413))) (node (node (lf 18143619768329) (lf 128658162139160) (lf 18143619768329) (lf 18143619768329)) (node (lf 96114251527134608588390430) (lf 136355146186842) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407143526567) (lf 7305658325498614562824) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260783) (lf 999917876880851032) (lf 3260783) (lf 3260783))) (node (node (lf 35736342700049) (lf 136352865026092) (lf 35736342700049) (lf 35736342700049)) (node (lf 1468220762757849094) (lf 1103489670777962516) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 2007219) (lf 101164465258508) (lf 2007219) (lf 2007219)) (lf 1008892087766876188)))) (node (node (node (node (lf 548869) (lf 105562444922932) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 109963645501492) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 1130507970141470742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114783927) (lf 6051207677487115059220) (lf 17114783927) (lf 17114783927))) (node (node (lf 1138699) (lf 15302459527) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 9371864826031473524794) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 1130512369530224682) (lf 1712209) (lf 1712209)) (node (lf 3244301) (lf 792716001010778134) (lf 3244301) (lf 3244301))) (node (node (lf 1204243) (lf 126454306406424) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 125358016512076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658223678075989245982) (lf 7969660047360073564168) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375425) (lf 1071975465952673824) (lf 3375425) (lf 3375425))) (node (node (lf 6862900449933387776138) (lf 900822190524940316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691389105) (lf 1130500272620437512) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407546245291) (lf 882806691161735176) (lf 131407546245291) (lf 131407546245291)) (lf 85763786211339))) (node (node (node (lf 1204359) (lf 139646432870411) (lf 1204359) (lf 1204359)) (node (lf 100066766635142) (lf 123151745499188) (lf 100066766635142) (lf 100066766635142)) (node (lf 99740291233317385788735498) (lf 1130514567479771162) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105581) (lf 738671705165398036) (lf 2105581) (lf 2105581))) (node (node (lf 81000834017446539126980612) (lf 15435726859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1053968769125007418) (lf 7449468971) (lf 7449468971)) (node (lf 14161559698) (lf 1130534360165761072) (lf 14161559698) (lf 14161559698)) (node (lf 3211543) (lf 7453277321781414592534) (lf 3211543) (lf 3211543))) (node (node (lf 46731190542357) (lf 1053944574500093976) (lf 46731190542357) (lf 46731190542357)) (node (lf 105016045559979) (lf 1053965465221333076) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332287299617) (lf 6272586614173472079880) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162443) (lf 7010555472807673069606) (lf 3162443) (lf 3162443))) (node (node (lf 103914386137229) (lf 85767947452444) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 1130485979237498892) (lf 14161584323) (lf 14161584323)) (node (lf 15906480301) (lf 5534689831825006821388) (lf 15906480301) (lf 15906480301)) (lf 5637341195))) (node (node (node (lf 2483134469) (lf 864793392365174842) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 9371810780636921724982) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 138003205521440) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773386943) (lf 828753600833699860) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 385031) (lf 15435776011) (lf 385031) (lf 385031)) (node (lf 105564995944592) (lf 9371999937318829768768) (lf 105564995944592) (lf 105564995944592)) (node (lf 1549287205854937112) (lf 1130534361507938372) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3326241) (lf 792718200034033690) (lf 3326241) (lf 3326241))) (node (node (lf 84023517438318590189256710) (lf 15435743256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 139654620758102) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772475619) (lf 6272631650169745866760) (lf 15772475619) (lf 15772475619)) (node (lf 3211615) (lf 7453277332776530870314) (lf 3211615) (lf 3211615))) (node (node (lf 6375858207) (lf 9371999917527620468764) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 1130488178797658132) (lf 125907571875973) (lf 125907571875973)) (node (lf 909393) (lf 675616912067182604) (lf 909393) (lf 909393)) (lf 85771235524636))) (node (node (node (lf 188423) (lf 918839882200645639) (lf 188423) (lf 188423)) (node (lf 1053944578863022218) (lf 8634085132875273601078) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6375989323) (lf 1103478676869480486) (lf 6375989323) (lf 6375989323)) (node (lf 3227907) (lf 7674737328758622568468) (lf 3227907) (lf 3227907))) (node (node (lf 2214731789) (lf 128658296627306) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 123158724870234) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794709) (lf 6124949611188743929864) (lf 794709) (lf 794709)) (node (lf 3506485) (lf 792724797103849504) (lf 3506485) (lf 3506485))) (node (node (lf 48930482233365) (lf 774704903586414620) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117047) (lf 1144050659827368032) (lf 140200686117047) (lf 140200686117047)) (node (lf 131407143297191) (lf 8191102041038283653128) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408241) (lf 7969930293024530235454) (lf 3408241) (lf 3408241))) (node (node (lf 87046201075363972919820312) (lf 1117004869317263404) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 927851487757353094) (lf 1103496267847827476) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023603) (lf 972854491231813644) (lf 2023603) (lf 2023603)) (lf 136349911965724)))) (node (node (node (node (lf 286731) (lf 5637570571) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 112163608428596) (lf 125905692565667) (lf 125905692565667)) (node (lf 972891882211803272) (lf 1130522263792844822) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1153058410315284696) (lf 828744804740546580) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 614411) (lf 112155823800331) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 102260621885498) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 1130525563669954602) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162383) (lf 936831191234117654) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 837764092583575576) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 136354744336460) (lf 136902151184567) (lf 136902151184567)) (node (lf 123160269275294) (lf 6051207670890045292552) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522881) (lf 7674593222366639472676) (lf 3522881) (lf 3522881))) (node (node (lf 837756402512576650) (lf 864776896133988380) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 141300197695665) (lf 1103489669972656136) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407411765419) (lf 972878683709308936) (lf 131407411765419) (lf 131407411765419)) (lf 9060122648))) (node (node (node (lf 1335435) (lf 918834388870463542) (lf 1335435) (lf 1335435)) (node (lf 3288653861) (lf 16644866100) (lf 3288653861) (lf 3288653861)) (node (lf 1053954476615417994) (lf 134701180551200) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941693) (lf 855765297221861396) (lf 1941693) (lf 1941693))) (node (node (lf 112710479126669) (lf 139647037456468) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 918844288031883328) (lf 1450033) (lf 1450033)) (node (lf 12544182333624451366932) (lf 134704134553680) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326231) (lf 909828289865531414) (lf 3326231) (lf 3326231))) (node (node (lf 85771907383428) (lf 13422460952) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 16644882516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345490641) (lf 7305604282303086018568) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342667) (lf 855785095410728998) (lf 3342667) (lf 3342667))) (node (node (lf 846763051944411276) (lf 1053928081825890332) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 1130494775330652172) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324303) (lf 6124985642184786214924) (lf 69826438324303) (lf 69826438324303)) (lf 123154631229464))) (node (node (node (lf 4630814725) (lf 102263910203450) (lf 4630814725) (lf 4630814725)) (node (lf 58827831894059) (lf 918834385582129206) (lf 58827831894059) (lf 58827831894059)) (node (lf 130305886822541) (lf 1130496975964553252) (lf 130305886822541) (lf 130305886822541)) (node (lf 9408965512754617893054) (lf 7453250299084138692628) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1187979) (lf 16643735563) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1053954476413370444) (lf 3959857203) (lf 3959857203)) (node (lf 15034163400) (lf 1130534361642156102) (lf 15034163400) (lf 15034163400)) (node (lf 3457321) (lf 936833390257373210) (lf 3457321) (lf 3457321))) (node (node (lf 819742003734659206) (lf 123151745499160) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211759) (lf 136354475016282) (lf 35738356211759) (lf 35738356211759)) (node (lf 125909316706469) (lf 7305649318299359805448) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408225) (lf 7305766433879904206896) (lf 3408225) (lf 3408225))) (node (node (lf 12819095703) (lf 837764094731173932) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 1130493676355878932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 202317522141232) (lf 6125012663782550487052) (lf 202317522141232) (lf 202317522141232)) (lf 864776899690758172))) (node (node (node (lf 1237127) (lf 125357211607104) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 9371999931821271629878) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1130507971215212582) (lf 7449862223) (lf 7449862223)) (node (lf 3293443) (lf 7969903248337021779988) (lf 3293443) (lf 3293443))) (node (node (lf 3288473609) (lf 139653412905086) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 139651399532634) (lf 105015777091735) (lf 105015777091735)) (node (lf 696349) (lf 7010393326728413020168) (lf 696349) (lf 696349)) (node (lf 3424567) (lf 909820588183601184) (lf 3424567) (lf 3424567))) (node (node (lf 32437539397651) (lf 109961632186396) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144299327646) (lf 1103463281693196296) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1071983720075411622) (lf 7010528434717234380808) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3449251)) (node (node (lf 2617548835) (lf 94564040491052) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 1130534358286712852) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 828753600296828940) (lf 1859763) (lf 1859763)) (lf 94567060373548)))) (node (node (node (node (lf 548899) (lf 123154362794036) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 128656283090996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 1130493676758532122) (lf 50032947060803) (lf 50032947060803)) (node (lf 1153058410180837560) (lf 7969669061156398088212) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1663115) (lf 9060401236) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 1008908577555562554) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085524113) (lf 1130507971886301232) (lf 123709085524113) (lf 123709085524113)) (node (lf 3293455) (lf 6493992586751244533782) (lf 3293455) (lf 3293455))) (node (node (lf 10403111059) (lf 128649974415384) (lf 10403111059) (lf 10403111059)) (node (lf 16644513974) (lf 123151745499220) (lf 16644513974) (lf 16644513974)) (node (lf 139652943691934) (lf 828744803935240200) (lf 139652943691934) (lf 139652943691934)) (node (lf 3227973) (lf 828759099465662500) (lf 3227973) (lf 3227973))) (node (node (lf 2214830107) (lf 918844285615964188) (lf 2214830107) (lf 2214830107)) (node (lf 1153027620231119024) (lf 1103496267042521096) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9224444023324234301610) (lf 7453340364479616499720) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 102258473893899))) (node (node (node (lf 1597603) (lf 1008906381149601846) (lf 1597603) (lf 1597603)) (node (lf 401447) (lf 7527109351664846848054) (lf 401447) (lf 401447)) (node (lf 5436448843) (lf 138000520839200) (lf 5436448843) (lf 5436448843)) (node (lf 1720444884563640414) (lf 972858889278324756) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6346382602072256233604) (lf 15301959766) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 401453) (lf 8265060184905422045248) (lf 401453) (lf 401453)) (node (lf 52232641372183) (lf 1130511271360757822) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277083) (lf 7305766419586253045782) (lf 3277083) (lf 3277083))) (node (node (lf 85771907383428) (lf 112156226453528) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 128649974726742) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589668568) (lf 792708304429383688) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260753) (lf 936849888703545382) (lf 3260753) (lf 3260753))) (node (node (lf 2214846487) (lf 1053928081825939484) (lf 2214846487) (lf 2214846487)) (node (lf 11953868503918561476612) (lf 1130507969470382092) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407411994831) (lf 7010429357724455305228) (lf 131407411994831) (lf 131407411994831)) (lf 128649974185991))) (node (node (node (lf 13221568645) (lf 1008908577555300359) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 1008906378532257846) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062962225558880396) (lf 138001058660388) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17249018081) (lf 8781442893991406600212) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302667) (lf 125359359058016) (lf 1302667) (lf 1302667)) (node (lf 12282388627) (lf 13422510164) (lf 12282388627) (lf 12282388627)) (node (lf 6376087627) (lf 1130534361910591562) (lf 6376087627) (lf 6376087627)) (node (lf 3309867) (lf 828753601236353050) (lf 3309867) (lf 3309867))) (node (node (lf 819742003734659206) (lf 139646433181720) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216705591) (lf 139653278580826) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099004218327990436) (lf 6272640657369000624136) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359083) (lf 8191246178216592326704) (lf 3359083) (lf 3359083))) (node (node (lf 35736342732825) (lf 1116998272247398444) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 1130500273425743892) (lf 1630279) (lf 1630279)) (node (lf 1666396739890462770) (lf 7674539165976971395084) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 85767544340491))) (node (node (node (lf 1677860873) (lf 136352327884864) (lf 1677860873) (lf 1677860873)) (node (lf 97318390292645) (lf 9371810782835944980538) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 1130517866820010022) (lf 16040730831) (lf 16040730831)) (node (lf 3547567) (lf 693636808134836246) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 1144042957541720170) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 139653413404798) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034767) (lf 666607513789169672) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440955) (lf 909835981346619424) (lf 3440955) (lf 3440955))) (node (node (lf 50031738707987) (lf 136349911253020) (lf 50031738707987) (lf 50031738707987)) (node (lf 1144019321196298398) (lf 1130488177992351752) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925227) (lf 8781415865796572561416) (lf 1925227) (lf 1925227)) (lf 3359103)) (node (node (lf 11476967587) (lf 125355869028396) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 1103472078725873686) (lf 119311039013063) (lf 119311039013063)) (node (lf 2007269) (lf 7453277316283856453644) (lf 2007269) (lf 2007269)) (lf 125355869397036))))) (node (node (node (node (node (lf 90117) (lf 102263641554996) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 9371999926323713490988) (lf 15235080355) (lf 15235080355)) (node (lf 119310502109321) (lf 1130500273559961622) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712130791) (lf 8191327223218675843084) (lf 16712130791) (lf 16712130791))) (node (node (lf 109960357789828) (lf 13422460939) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739125901) (lf 918836584605384762) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 138001058709546) (lf 16040714439) (lf 16040714439)) (node (lf 3326217) (lf 7674539171474529533974) (lf 3326217) (lf 3326217))) (node (node (lf 14026940553) (lf 918820090991050776) (lf 14026940553) (lf 14026940553)) (node (lf 135801968320663) (lf 1144026463994544204) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364418639) (lf 828743704423596040) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277119) (lf 972888576092618784) (lf 3277119) (lf 3277119))) (node (node (lf 87421711769747) (lf 819740900128636956) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926222913568) (lf 1130494775062216712) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545428901930) (lf 7674638242969750470664) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85771235328007))) (node (node (node (lf 1335429) (lf 16643424267) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 15435726900) (lf 3691372583) (lf 3691372583)) (node (lf 99739700883462732043010058) (lf 1130507970409906202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056429) (lf 7305604288900155785236) (lf 2056429) (lf 2056429))) (node (node (lf 42334217805837) (lf 15301926996) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 1144016568389943354) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322158224) (lf 1103500667773452336) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3277077) (lf 6494019608349008805910) (lf 3277077) (lf 3277077))) (node (node (lf 7748434236364146507923) (lf 102260621656088) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 139646433181780) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018337) (lf 7969669054559328321544) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 6494019617145101828134) (lf 3227975) (lf 3227975))) (node (node (lf 86322065875085) (lf 1026932875696111644) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1130534357481406472) (lf 5033746499) (lf 5033746499)) (node (lf 15906726061) (lf 8191264170624869285896) (lf 15906726061) (lf 15906726061)) (lf 13422911512))) (node (node (node (lf 2483101701) (lf 1053942375476805643) (lf 2483101701) (lf 2483101701)) (node (lf 401417) (lf 9371783759039157452854) (lf 401417) (lf 401417)) (node (lf 5436448781) (lf 138001997414432) (lf 5436448781) (lf 5436448781)) (node (lf 141304358887647) (lf 7305649324896429572116) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 385041) (lf 123154631229530) (lf 385041) (lf 385041)) (node (lf 105564995944592) (lf 1008911876090445888) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348761) (lf 1130534361105285182) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244321) (lf 8191291199919214952470) (lf 3244321) (lf 3244321))) (node (node (lf 47832447000599) (lf 16643686424) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559197) (lf 128658162139222) (lf 12953559197) (lf 12953559197)) (node (lf 15772459235) (lf 972852292208558088) (lf 15772459235) (lf 15772459235)) (node (lf 3211609) (lf 828759099868315690) (lf 3211609) (lf 3211609))) (node (node (lf 6375596059) (lf 136354743943196) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1130534357749841932) (lf 125907840311491) (lf 125907840311491)) (node (lf 139654017663182) (lf 7969660049559096819724) (lf 139654017663182) (lf 139654017663182)) (lf 774704900767711243))) (node (node (node (lf 13221666949) (lf 136351925231674) (lf 13221666949) (lf 13221666949)) (node (lf 1053936882281627786) (lf 126456051744822) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 6376005711) (lf 1130525563267301412) (lf 6376005711) (lf 6376005711)) (node (lf 3187075) (lf 972878684514615316) (lf 3187075) (lf 3187075))) (node (node (lf 927828394321723526) (lf 128658162409578) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 169328347742228) (lf 139651399532628) (lf 169328347742228) (lf 169328347742228)) (node (lf 745557) (lf 5534653800828964536328) (lf 745557) (lf 745557)) (node (lf 3391797) (lf 747687700647411744) (lf 3391797) (lf 3391797))) (node (node (lf 48930482233367) (lf 136355146186776) (lf 48930482233367) (lf 48930482233367)) (node (lf 96114251522628260181950494) (lf 1144042956669141082) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 127008828350631) (lf 7453232278088559411208) (lf 127008828350631) (lf 127008828350631)) (node (lf 3285391) (lf 7674737351848366751806) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293657) (lf 918828887621337132) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027664488512300269574) (lf 1130511268542185492) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2056439) (lf 855760899175350284) (lf 2056439) (lf 2056439)) (lf 125354794778635)))) (node (node (node (node (lf 155655) (lf 13422878772) (lf 155655) (lf 155655)) (node (lf 3557072931) (lf 1053944574500094004) (lf 3557072931) (lf 3557072931)) (node (lf 936859236700815496) (lf 1130512368188047382) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781943) (lf 6124994653782087483412) (lf 16577781943) (lf 16577781943))) (node (node (lf 106507) (lf 15302459403) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 102260621869114) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223439) (lf 1130514568553513002) (lf 6510223439) (lf 6510223439)) (node (lf 3260685) (lf 101165136347158) (lf 3260685) (lf 3260685))) (node (node (lf 1543675923) (lf 1053928081825431576) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 136353132789836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862863) (lf 8191020976244990836744) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408193) (lf 6494001601647080685604) (lf 3408193) (lf 3408193))) (node (node (lf 711654513434574986) (lf 7527109337371195686940) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197744825) (lf 134702523547656) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307900137643) (lf 891813890416492552) (lf 130307900137643) (lf 130307900137643)) (lf 85771235328024))) (node (node (node (lf 1335431) (lf 837769595577647158) (lf 1335431) (lf 1335431)) (node (lf 126455045701766) (lf 15435776052) (lf 126455045701766) (lf 126455045701766)) (node (lf 927853687049044106) (lf 1130517866014703642) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105533) (lf 747678904554356756) (lf 2105533) (lf 2105533))) (node (node (lf 81000834017453136398098442) (lf 16644104276) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 1144040761672581178) (lf 4228243495) (lf 4228243495)) (node (lf 5973385237) (lf 138001461477438) (lf 5973385237) (lf 5973385237)) (node (lf 3227927) (lf 7674638250666331865110) (lf 3227927) (lf 3227927))) (node (node (lf 46732801155093) (lf 136351924568088) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276715) (lf 136354475016276) (lf 105015911276715) (lf 105015911276715)) (node (lf 12986944728738332016672) (lf 6493947543058389352456) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195211) (lf 7305703377987562766374) (lf 3195211) (lf 3195211))) (node (node (lf 86321998758028) (lf 1008892084881096732) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235326147) (lf 1130488178260787212) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 5682263784414951669772) (lf 1957999) (lf 1957999)) (lf 9328820248))) (node (node (node (lf 4630618117) (lf 918836587893719098) (lf 4630618117) (lf 4630618117)) (node (lf 58827026571307) (lf 109963377279030) (lf 58827026571307) (lf 58827026571307)) (node (lf 130306155323589) (lf 138003608223776) (lf 130306155323589) (lf 130306155323589)) (node (lf 9445881521099734106334) (lf 7010510426915794632724) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 385055) (lf 15436177498) (lf 385055) (lf 385055)) (node (lf 12886352016) (lf 112163608494156) (lf 12886352016) (lf 12886352016)) (node (lf 1549291054346960920) (lf 1130514570432561222) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3227943) (lf 101165404782618) (lf 3227943) (lf 3227943))) (node (node (lf 84023517546408279848181766) (lf 128649974693912) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356244527) (lf 125359358738522) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007363) (lf 6493992579054663139336) (lf 15504007363) (lf 15504007363)) (node (lf 3277151) (lf 7453367404769078444074) (lf 3277151) (lf 3277151))) (node (node (lf 10671579287) (lf 819749696221659180) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 134700106776596) (lf 125907840311429) (lf 125907840311429)) (node (lf 909361) (lf 6493929530858903093260) (lf 909361) (lf 909361)) (lf 819740903416971292))) (node (node (node (lf 319495) (lf 105562176651328) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1053967669344944182) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1130500274633703462) (lf 7449731147) (lf 7449731147)) (node (lf 3252619) (lf 8191246162823429537812) (lf 3252619) (lf 3252619))) (node (node (lf 3288473613) (lf 16644882571) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 15302459482) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794701) (lf 6272523563778688778248) (lf 794701) (lf 794701)) (node (lf 3522869) (lf 101166210138144) (lf 3522869) (lf 3522869))) (node (node (lf 48929945329673) (lf 774704903854850076) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911309471) (lf 16644882660) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805189808295) (lf 8781397851398063046664) (lf 135805189808295) (lf 135805189808295)) (node (lf 3482023) (lf 7969903275824812474438) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972919820304) (lf 94564040474668) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486430125394151096454) (lf 1130517865612050452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056419) (lf 6493992581253686394892) (lf 2056419) (lf 2056419)) (lf 94567060111404)))) (node (node (node (node (lf 548875) (lf 9328820276) (lf 548875) (lf 548875)) (node (lf 125905692565637) (lf 13422460980) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1130525562327777302) (lf 1663051) (lf 1663051)) (node (lf 1153058410315284664) (lf 7010438369321756573716) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1155211) (lf 112156226453515) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 1008908577555529786) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085573321) (lf 1130534359763107882) (lf 123709085573321) (lf 123709085573321)) (node (lf 3211535) (lf 972859988789952534) (lf 3211535) (lf 3211535))) (node (node (lf 10403094675) (lf 94564040146968) (lf 10403094675) (lf 10403094675)) (node (lf 12886417590) (lf 9371999943915899535436) (lf 12886417590) (lf 12886417590)) (node (lf 139653010940062) (lf 6124994647185017716744) (lf 139653010940062) (lf 139653010940062)) (node (lf 3547567) (lf 7969741127546529169444) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 864776896402423836) (lf 1286173) (lf 1286173)) (node (lf 869299194305118384) (lf 1103490769484300296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 129207851638955) (lf 999900281473581064) (lf 129207851638955) (lf 129207851638955)) (lf 9328558104))) (node (node (node (lf 1597579) (lf 100064618512438) (lf 1597579) (lf 1597579)) (node (lf 2617548809) (lf 128658296356916) (lf 2617548809) (lf 2617548809)) (node (lf 1053955576127045770) (lf 137999715434528) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153058959936815292) (lf 891794094777696276) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 112710479093893) (lf 9060434006) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622125) (lf 109964048367680) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721031) (lf 138002669437008) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162395) (lf 936849887629803542) (lf 3162395) (lf 3162395))) (node (node (lf 85771907383428) (lf 13422510104) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029082) (lf 1144042956669141076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345441489) (lf 8781343808202534502408) (lf 141302345441489) (lf 141302345441489)) (node (lf 3178833) (lf 882806693175001126) (lf 3178833) (lf 3178833))) (node (node (lf 103364630315148) (lf 136349911515164) (lf 103364630315148) (lf 103364630315148)) (node (lf 14161633475) (lf 1130496974353940492) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324271) (lf 6272559594774731063308) (lf 69826438324271) (lf 69826438324271)) (lf 15301926936))) (node (node (node (lf 9463472261) (lf 102263641817146) (lf 9463472261) (lf 9463472261)) (node (lf 58827831861283) (lf 1035940076695683126) (lf 58827831861283) (lf 58827831861283)) (node (lf 1062963875027697860) (lf 1103478676735262756) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17249067257) (lf 7010555462912068419604) (lf 17249067257) (lf 17249067257))) (node (node (lf 1187975) (lf 16644137050) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 136353133690956) (lf 3959873587) (lf 3959873587)) (node (lf 16644833497) (lf 1130517869235929162) (lf 16644833497) (lf 16644833497)) (node (lf 3162411) (lf 972862187813208090) (lf 3162411) (lf 3162411))) (node (node (lf 86871553228934) (lf 15301558296) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211743) (lf 1144037459110920282) (lf 35738356211743) (lf 35738356211743)) (node (lf 130307497435301) (lf 7674584199774221926408) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490145) (lf 7969849220534656024624) (lf 3490145) (lf 3490145))) (node (node (lf 14966579351) (lf 8633913990591875072044) (lf 14966579351) (lf 14966579351)) (node (lf 1026930679425286276) (lf 1103473178103300116) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974947) (lf 828747003226963980) (lf 974947) (lf 974947)) (lf 109961632899100))) (node (node (node (lf 1368199) (lf 126456723202112) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 864793388808405050) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1130511269750145062) (lf 14027448523) (lf 14027448523)) (node (lf 3318163) (lf 7969930269934786052116) (lf 3318163) (lf 3318163))) (node (node (lf 5435957257) (lf 136355146457194) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 136354475868256) (lf 101717107859607) (lf 101717107859607)) (node (lf 630813) (lf 8781280757807751200776) (lf 630813) (lf 630813)) (node (lf 3522871) (lf 891809487940616224) (lf 3522871) (lf 3522871))) (node (node (lf 50029725442067) (lf 125354794975260) (lf 50029725442067) (lf 50029725442067)) (node (lf 1144019871287689398) (lf 1130484879457419272) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1108012517094375590) (lf 7305676339897124077576) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3187075)) (node (node (lf 2885984291) (lf 136350985273388) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 1130488178931875862) (lf 114912455614661) (lf 114912455614661)) (node (lf 1728691) (lf 6494019602851450667020) (lf 1728691) (lf 1728691)) (lf 94563637493771)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301246987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 139651399532596) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829040083011) (lf 1130494776270176282) (lf 58829040083011) (lf 58829040083011)) (node (lf 2089211) (lf 6051225691885624573972) (lf 2089211) (lf 2089211))) (node (node (lf 1155085) (lf 9328836692) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 125356808552506) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322191048) (lf 1130512369932877872) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3326223) (lf 828752501456273430) (lf 3326223) (lf 3326223))) (node (node (lf 12013723795) (lf 16643424280) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 15301558356) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 7010438362724686807048) (lf 1843297) (lf 1843297)) (node (lf 3260741) (lf 7010555471708161441828) (lf 3260741) (lf 3260741))) (node (node (lf 15944730714125) (lf 109961632448540) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620096901296) (lf 1130517864806744072) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9224435015574619766954) (lf 8781505937789120135176) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 102263909990424))) (node (node (node (lf 7158066364012550996100) (lf 126456052113462) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319497) (lf 837769592289312822) (lf 319497) (lf 319497)) (node (lf 44535388921869) (lf 16443179040) (lf 44535388921869) (lf 44535388921869)) (node (lf 1720444884563640382) (lf 6125057704176870785044) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7526974222789667537028) (lf 15436144726) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362477613) (lf 105559156752448) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 1130512370872401982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293467) (lf 7453340372176197894166) (lf 3293467) (lf 3293467))) (node (node (lf 10470203524) (lf 6040485912) (lf 10470203524) (lf 10470203524)) (node (lf 12953559227) (lf 16643735638) (lf 12953559227) (lf 12953559227)) (node (lf 140752589668560) (lf 101164196823048) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342673) (lf 972878685722574886) (lf 3342673) (lf 3342673))) (node (node (lf 4228128799) (lf 136349911564316) (lf 4228128799) (lf 4228128799)) (node (lf 1459208065340948484) (lf 1130512367516958732) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 140203773485263) (lf 7231790286609372577804) (lf 140203773485263) (lf 140203773485263)) (lf 128649974185995))) (node (node (node (lf 10000375941) (lf 125356808953914) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 1053942375477051446) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062963875027648652) (lf 1130507971080994852) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17249018049) (lf 882806691967041556) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695883) (lf 126458870685792) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 123158724870228) (lf 12550824099) (lf 12550824099)) (node (lf 6376087579) (lf 1130525566220091472) (lf 6376087579) (lf 6376087579)) (node (lf 3375405) (lf 6494019610548032061466) (lf 3375405) (lf 3375405))) (node (node (lf 18143619768341) (lf 136354475016216) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705583) (lf 128658296356954) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 6494001586253917896712) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391851) (lf 7969903263730184568880) (lf 3391851) (lf 3391851))) (node (node (lf 53328528777241) (lf 9371810775139363586092) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027664488512300269574) (lf 134702523645972) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2023669) (lf 7969687071156861091852) (lf 2023669) (lf 2023669)) (lf 85771235786780))) (node (node (node (lf 9739988966106397196292) (lf 112163608428555) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 918844287629230138) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 1130522264866586662) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 6493947550754970746902) (lf 3178761) (lf 3178761))) (node (node (lf 9731940489) (lf 139654620831870) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 112156226519116) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 6051198663690790535176) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 936857579513495584) (lf 3473723) (lf 3473723))) (node (node (lf 85231410240267290920763402) (lf 6863008536317934354460) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 134699301470216) (lf 1581121) (lf 1581121)) (node (lf 61030076801067) (lf 828759097586614280) (lf 61030076801067) (lf 61030076801067)) (lf 3383707)) (node (node (lf 12013838499) (lf 1053936877918961708) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614601) (lf 1130493676490096662) (lf 114912455614601) (lf 114912455614601)) (node (lf 8523800663) (lf 7969786150348663422988) (lf 8523800663) (lf 8523800663)) (lf 125355869429804))))) (node (node (node (node (node (lf 155653) (lf 102263909990452) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 109963377033268) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013001) (lf 134702523662358) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712130743) (lf 5682272796012252938260) (lf 16712130743) (lf 16712130743))) (node (node (lf 109960827576454) (lf 13422878806) (lf 109960827576454) (lf 109960827576454)) (node (lf 103915728511141) (lf 1035940076964118586) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 1130507971483648042) (lf 16040845519) (lf 16040845519)) (node (lf 3178765) (lf 747680004065984534) (lf 3178765) (lf 3178765))) (node (node (lf 14027202705) (lf 85767544340504) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 126457528107084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105784551419033653416149022) (lf 7010429355525432049672) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 972891874627551264) (lf 3309887) (lf 3309887))) (node (node (lf 102815008792731) (lf 1035927980322766876) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691421881) (lf 1130496974085505032) (lf 106115691421881) (lf 106115691421881)) (node (lf 1630361895557480490) (lf 7969786148149640167432) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 16644136967))) (node (node (node (lf 1597573) (lf 16644137012) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 128649974677556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 1130511268944838682) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056381) (lf 7674539170375017906196) (lf 2056381) (lf 2056381))) (node (node (lf 80999653353768227677749252) (lf 15301509131) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 9371954898024021098554) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229187940496) (lf 1130525564072607792) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3326229) (lf 7453250300183650320406) (lf 3326229) (lf 3326229))) (node (node (lf 1220629) (lf 1008908577555300376) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 125359358738516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 8191029983444245594120) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260743) (lf 828755801064947750) (lf 3260743) (lf 3260743))) (node (node (lf 103914386186389) (lf 1035940074950852636) (lf 103914386186389) (lf 103914386186389)) (node (lf 13356277955) (lf 1103463281961631756) (lf 13356277955) (lf 13356277955)) (node (lf 15906676941) (lf 8191327221019652587528) (lf 15906676941) (lf 15906676941)) (lf 112155286503435))) (node (node (node (lf 4630585349) (lf 1053942377691824182) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880531165192) (lf 864791190053584950) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 114912724082885) (lf 138002265882656) (lf 114912724082885) (lf 114912724082885)) (node (lf 140204310388959) (lf 7969732111551181389844) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 647185) (lf 15301558283) (lf 647185) (lf 647185)) (node (lf 12886352044) (lf 126456722833472) (lf 12886352044) (lf 12886352044)) (node (lf 53332287332377) (lf 1130512371275055172) (lf 53332287332377) (lf 53332287332377)) (node (lf 3277089) (lf 8191327228716233981974) (lf 3277089) (lf 3277089))) (node (node (lf 47832447049751) (lf 6040502296) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 139653412798550) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 999873890375434248) (lf 15369789635) (lf 15369789635)) (node (lf 3227993) (lf 7010555475006696325162) (lf 3227993) (lf 3227993))) (node (node (lf 4228112407) (lf 1053968767111741468) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 1103464382010146836) (lf 125907840344261) (lf 125907840344261)) (node (lf 139654017630414) (lf 8191020978444014092300) (lf 139654017630414) (lf 139654017630414)) (lf 85770967089180))) (node (node (node (lf 13221798021) (lf 109964048785472) (lf 13221798021) (lf 13221798021)) (node (lf 1053944578930204810) (lf 1053942375477100598) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7449747535) (lf 1130534359360454692) (lf 7449747535) (lf 7449747535)) (node (lf 3195139) (lf 1071957876316946452) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 16644866187) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 13422510166) (lf 1499191) (lf 1499191)) (node (lf 745549) (lf 630578716770140168) (lf 745549) (lf 745549)) (node (lf 3424565) (lf 792723697592205344) (lf 3424565) (lf 3424565))) (node (node (lf 48929945346057) (lf 1144042956669141016) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115691405495) (lf 139654620758106) (lf 106115691405495) (lf 106115691405495)) (node (lf 135805726941383) (lf 7674593206973476683784) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309935) (lf 7674755366246876266558) (lf 3309935) (lf 3309935))) (node (node (lf 87045020344130017658339344) (lf 8265060173910305767468) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007083520195) (lf 1130512368053829652) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023651) (lf 891789696731185164) (lf 2023651) (lf 2023651)) (lf 126454307315740)))) (node (node (node (node (lf 548871) (lf 112155286732811) (lf 548871) (lf 548871)) (node (lf 3557138469) (lf 109964048203828) (lf 3557138469) (lf 3557138469)) (node (lf 972888033719779464) (lf 1130514567211335702) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1144050661371723958) (lf 6272568606372032331796) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 221195) (lf 15436677255) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 1008908577555513402) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 1130517867088445482) (lf 6510223437) (lf 6510223437)) (node (lf 3293453) (lf 855766396733489174) (lf 3293453) (lf 3293453))) (node (node (lf 1812111379) (lf 136349911056408) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1144026463994593356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140202833862815) (lf 5682272789415183171592) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440961) (lf 828753601907441700) (lf 3440961) (lf 3440961))) (node (node (lf 837756402579759242) (lf 837755298638151708) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 141300197744817) (lf 138001058430984) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407411962059) (lf 909828288926007304) (lf 131407411962059) (lf 131407411962059)) (lf 94567060045848))) (node (node (node (lf 1597575) (lf 864791193073483830) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 16643735604) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634004080183119200394) (lf 1130525562596212762) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007277) (lf 792714901499150356) (lf 2007277) (lf 2007277))) (node (node (lf 86321394720901) (lf 16643686411) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468967) (lf 1117021362931449914) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 138001998348358) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 7969786155846221561878) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 1144016568389681176) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 1144037459110920276) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179345) (lf 828747002958528520) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244363) (lf 7674638259462424887334) (lf 3244363) (lf 3244363))) (node (node (lf 103364630364308) (lf 125354795237404) (lf 103364630364308) (lf 103364630364308)) (node (lf 13624729795) (lf 137998104789004) (lf 13624729795) (lf 13624729795)) (node (lf 8523735147) (lf 666609712812425228) (lf 8523735147) (lf 8523735147)) (lf 9060433944))) (node (node (node (lf 2483200005) (lf 102263641767994) (lf 2483200005) (lf 2483200005)) (node (lf 58826892337187) (lf 109963377328182) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912724033677) (lf 138004682096672) (lf 114912724033677) (lf 114912724033677)) (node (lf 9445881521099734106302) (lf 7969741118750436147220) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 647215) (lf 128649974726663) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 112163608543308) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930377) (lf 1130517868967493702) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260711) (lf 855768595756744730) (lf 3260711) (lf 3260711))) (node (node (lf 84023517546408279781031942) (lf 16643702808) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356244511) (lf 126458870366298) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 828752500516749320) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 7969903260431649685546) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 8633895976193365557292) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878649893058) (lf 137998641659924) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449747505) (lf 828744804203675660) (lf 7449747505) (lf 7449747505)) (lf 837755296490422283))) (node (node (node (lf 581639) (lf 105562176667712) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 1053968768856571958) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 134702523793446) (lf 6375989319) (lf 6375989319)) (node (lf 3260675) (lf 8781541973183208931348) (lf 3260675) (lf 3260675))) (node (node (lf 5435957261) (lf 139653412872318) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957927) (lf 15436677210) (lf 101717107957927) (lf 101717107957927)) (node (lf 794653) (lf 6493884492663606050824) (lf 794653) (lf 794653)) (node (lf 3359031) (lf 891803990382395424) (lf 3359031) (lf 3359031))) (node (node (lf 48930482233353) (lf 1026915283509805084) (lf 48930482233353) (lf 48930482233353)) (node (lf 140200551866551) (lf 1144042963514409066) (lf 140200551866551) (lf 140200551866551)) (node (lf 1108016365720846534) (lf 6494019600652427411464) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391859) (lf 8191327260602071187536) (lf 3391859) (lf 3391859))) (node (node (lf 87046201075363972919787536) (lf 1008900880974118956) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035937878814244998) (lf 1103500665894404116) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056371) (lf 7453223273088327909388) (lf 2056371) (lf 2056371)) (lf 94561490010123)))) (node (node (node (node (lf 286739) (lf 9060401204) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 13422510132) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 1130534358420930582) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445854497302812229816) (lf 7453160227091591118868) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269899) (lf 112159514902604) (lf 1269899) (lf 1269899)) (node (lf 8707655931444491223180) (lf 1053944574500323386) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 134702523875376) (lf 123709085556937) (lf 123709085556937)) (node (lf 3244303) (lf 999881586956828694) (lf 3244303) (lf 3244303))) (node (node (lf 12013707411) (lf 13422198808) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 15435743316) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621381278) (lf 6272568599774962565128) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3178821) (lf 8781397866791225835556) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236565) (lf 8633941003393546321948) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231151800) (lf 1130512367248523272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224444023324234498250) (lf 1071957875511640072) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 100064618266648))) (node (node (node (lf 1335443) (lf 100064886947894) (lf 1335443) (lf 1335443)) (node (lf 319525) (lf 136355146186804) (lf 319525) (lf 319525)) (node (lf 1679437) (lf 137999849668640) (lf 1679437) (lf 1679437)) (node (lf 2089087) (lf 909808493555613716) (lf 2089087) (lf 2089087))) (node (node (lf 112711552835717) (lf 123154362794070) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477615) (lf 109964048416832) (lf 4362477615) (lf 4362477615)) (node (lf 52232775720983) (lf 138003608961118) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 999900282413105174) (lf 3195163) (lf 3195163))) (node (node (lf 10470203538) (lf 16644636696) (lf 10470203538) (lf 10470203538)) (node (lf 9224227824150619963546) (lf 123151745499222) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564909264) (lf 738665108095631368) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211601) (lf 891813892429758502) (lf 3211601) (lf 3211601))) (node (node (lf 1302559) (lf 1008892084881145884) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1130500272888872972) (lf 15235375299) (lf 15235375299)) (node (lf 13503584176538449985582) (lf 6493920523659648335884) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 15301017611))) (node (node (node (lf 10000343173) (lf 102260621656075) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 8633995060882726027318) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 1130500274499485732) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249067233) (lf 7305703368091958116372) (lf 17249067233) (lf 17249067233))) (node (node (lf 1302673) (lf 139647037456474) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 1144026468960944204) (lf 12550856883) (lf 12550856883)) (node (lf 16644776136) (lf 1130522267282505802) (lf 16644776136) (lf 16644776136)) (node (lf 3195179) (lf 999883785980084250) (lf 3195179) (lf 3195179))) (node (node (lf 100065692762246) (lf 128649974726680) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823350956087) (lf 128658162139226) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820260036) (lf 7969732104954111623176) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 864785692227010604) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878448541828) (lf 1130494775867523092) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974899) (lf 7010456379322219577356) (lf 974899) (lf 974899)) (lf 918820090991050763))) (node (node (node (lf 1630343) (lf 126456723234880) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458404) (lf 864793389076840506) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 1130512369261789222) (lf 14027448519) (lf 14027448519)) (node (lf 3350935) (lf 8781587009179482718228) (lf 3350935) (lf 3350935))) (node (node (lf 3288604689) (lf 1144042957273284714) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 16644866248) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 5534689829625983565832) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 972874282441244704) (lf 3359035) (lf 3359035))) (node (node (lf 50031738724379) (lf 126454306603036) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019871287689374) (lf 1103464381204840456) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1108016365720617126) (lf 7453250292487068925960) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3219847)) (node (node (lf 2886000675) (lf 1144008871808516140) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 134700240994326) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224480056518695862450) (lf 7453250294686092181516) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94567328809004)))) (node (node (node (node (lf 1106053) (lf 15436144692) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 6040485940) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 1130496975293464602) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056427) (lf 6125012668180596998164) (lf 2056427) (lf 2056427))) (node (node (lf 42333143965709) (lf 6040485899) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719403) (lf 126456320180282) (lf 3288719403) (lf 3288719403)) (node (lf 8265082710607389065360) (lf 1130514568956166192) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3178773) (lf 6494001593950499291158) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 100061598367768) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 15435776084) (lf 16644571321) (lf 16644571321)) (node (lf 6510338129) (lf 7231799291609604079624) (lf 6510338129) (lf 6510338129)) (node (lf 3342661) (lf 7305703376888051138596) (lf 3342661) (lf 3342661))) (node (node (lf 18143888187405) (lf 109961632497692) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1103500665089097736) (lf 1597507) (lf 1597507)) (node (lf 9224444022773874507946) (lf 7453376393276635529224) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 105557411430411))) (node (node (node (lf 1089541) (lf 126456052146230) (lf 1089541) (lf 1089541)) (node (lf 3288637449) (lf 8264979114614571089974) (lf 3288637449) (lf 3288637449)) (node (lf 42336231399437) (lf 16845832224) (lf 42336231399437) (lf 42336231399437)) (node (lf 1720444884563509310) (lf 6493992585651732906004) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 7527046280383705464964) (lf 15435743243) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 1008911876090396736) (lf 4362477585) (lf 4362477585)) (node (lf 1777753) (lf 1130514569895690302) (lf 1777753) (lf 1777753)) (node (lf 3326235) (lf 7674701301061115166742) (lf 3326235) (lf 3326235))) (node (node (lf 1237015) (lf 15301509144) (lf 1237015) (lf 1237015)) (node (lf 12685107373) (lf 139646433181782) (lf 12685107373) (lf 12685107373)) (node (lf 140752589619408) (lf 855758700152094728) (lf 140752589619408) (lf 140752589619408)) (node (lf 3539285) (lf 999900283486847014) (lf 3539285) (lf 3539285))) (node (node (lf 6375612447) (lf 1144000075715526684) (lf 6375612447) (lf 6375612447)) (node (lf 1459212463387459588) (lf 1130514566540247052) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 140203773452495) (lf 7305577262904345001996) (lf 140203773452495) (lf 140203773452495)) (lf 128652189450264))) (node (node (node (lf 11074117765) (lf 126456320548922) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 100061598629942) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 1130512369127571492) (lf 1695823) (lf 1695823)) (node (lf 17248821441) (lf 891813891221798932) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302663) (lf 126458870718560) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 15302459476) (lf 12550824083) (lf 12550824083)) (node (lf 6107521051) (lf 1130534362313244752) (lf 6107521051) (lf 6107521051)) (node (lf 3457325) (lf 7453250302382673575962) (lf 3457325) (lf 3457325))) (node (node (lf 13745439023113) (lf 1144037459110920216) (lf 13745439023113) (lf 13745439023113)) (node (lf 96111964126363120197550110) (lf 16644882522) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820014244) (lf 828753600028393480) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539307) (lf 7969930285327948841008) (lf 3539307) (lf 3539307))) (node (node (lf 53328528777233) (lf 918844286689706028) (lf 53328528777233) (lf 53328528777233)) (node (lf 1468216364241534982) (lf 138001058529300) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 2056437) (lf 738667307118886924) (lf 2056437) (lf 2056437)) (lf 85767946993675))) (node (node (node (lf 79174032212100) (lf 112163608944716) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577771) (lf 109963645714490) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972619) (lf 1130525563401519142) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 828747003898052630) (lf 3211529) (lf 3211529))) (node (node (lf 11879456909) (lf 774704900767711256) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 1008918473160163404) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701911) (lf 6124985639985762959368) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 972886377069330464) (lf 3522875) (lf 3522875))) (node (node (lf 85232590831888008332066826) (lf 7084369465202851627036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 137997836353544) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 7010555456314998652936) (lf 61030076604459) (lf 61030076604459)) (lf 3408255)) (node (node (lf 15235063971) (lf 136350985306156) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 1103473178237517846) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523800631) (lf 7453376395475658784780) (lf 8523800631) (lf 8523800631)) (lf 126455381057580))))) (node (node (node (node (node (lf 286725) (lf 105557411659787) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 1053942375476805684) (lf 15235113123) (lf 15235113123)) (node (lf 972891882211819716) (lf 138001058545686) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114783975) (lf 675621310113693716) (lf 17114783975) (lf 17114783975))) (node (node (lf 109960827576452) (lf 123158725189728) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390243469) (lf 8633995063081749282874) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 1130511270018580522) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195149) (lf 765694402843901974) (lf 3195149) (lf 3195149))) (node (node (lf 936845489248239752) (lf 85767678558232) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076653869361651925158) (lf 1008918473160212556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424664121374) (lf 7674512142180183867400) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 999917870841004064) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 8633895967397272535068) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691421873) (lf 1103478674856214536) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407546245323) (lf 8191147077034557440008) (lf 131407546245323) (lf 131407546245323)) (lf 85770966892568))) (node (node (node (lf 1138823) (lf 139647037456436) (lf 1138823) (lf 1138823)) (node (lf 127005875298467) (lf 16643686452) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 1130512368456482842) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2105589) (lf 7969687075554907602964) (lf 2105589) (lf 2105589))) (node (node (lf 81000833945388945089052676) (lf 15436144724) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 1144039662160953402) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1103512762401538096) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 7305703369191469744150) (lf 3162391) (lf 3162391))) (node (node (lf 29139004497941) (lf 126456319918104) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414162721943142426) (lf 126458870366292) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510223393) (lf 6125012661583527231496) (lf 6510223393) (lf 6510223393)) (node (lf 3342663) (lf 828759099599880230) (lf 3342663) (lf 3342663))) (node (node (lf 103914386186381) (lf 8633995046589074866204) (lf 103914386186381) (lf 103914386186381)) (node (lf 13624713411) (lf 1130484879725854732) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 8781650052977196253192) (lf 15906676909) (lf 15906676909)) (lf 9060384792))) (node (node (node (lf 1409392645) (lf 136351656796214) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8633941017687197483062) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 138002668584992) (lf 114912724082829) (lf 114912724082829)) (node (lf 140204310388927) (lf 6494001592850987663380) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 253963) (lf 15436144730) (lf 253963) (lf 253963)) (node (lf 11879678096) (lf 1144019866924826688) (lf 11879678096) (lf 11879678096)) (node (lf 12691792317210438565912) (lf 1130517868833275972) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293473) (lf 738675003700281370) (lf 3293473) (lf 3293473))) (node (node (lf 84022336846697872777953286) (lf 123151745466392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 1144042956669141078) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 6125057697579801018376) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 7305703380186586021930) (lf 3277145) (lf 3277145))) (node (node (lf 6375596055) (lf 1144040759659315228) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342661) (lf 1130485979774369812) (lf 112713432342661) (lf 112713432342661)) (node (lf 1144045712696983758) (lf 8781316788803793485836) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 85765396856843))) (node (node (node (lf 73735) (lf 109964048203787) (lf 73735) (lf 73735)) (node (lf 8633913990596238000266) (lf 1144014369366687798) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 1130496976098770982) (lf 5302214727) (lf 5302214727)) (node (lf 3219847) (lf 7453376399873705295892) (lf 3219847) (lf 3219847))) (node (node (lf 1140957193) (lf 139653278687358) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 16644636758) (lf 34638307581975) (lf 34638307581975)) (node (lf 745501) (lf 6051162634893771505672) (lf 745501) (lf 745501)) (node (lf 3473717) (lf 101166075904032) (lf 3473717) (lf 3473717))) (node (node (lf 18143619751945) (lf 6715389547731715719196) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200686117051) (lf 136354744500320) (lf 140200686117051) (lf 140200686117051)) (node (lf 135805726941351) (lf 7969741112153366380552) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375473) (lf 7969903271426765963326) (lf 3375473) (lf 3375473))) (node (node (lf 87046200935750735069642768) (lf 1035940076024594476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127007486189767) (lf 1130514567077117972) (lf 127007486189767) (lf 127007486189767)) (node (lf 2023635) (lf 936825693675978764) (lf 2023635) (lf 2023635)) (lf 136349911932956)))) (node (node (node (node (lf 155659) (lf 9060384820) (lf 155659) (lf 155659)) (node (lf 3557072901) (lf 1053947873035026484) (lf 3557072901) (lf 3557072901)) (node (lf 972891882211819656) (lf 1130517865746268182) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136905775325369) (lf 6493929535256949604372) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 352267) (lf 15436677259) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 1053944574500307002) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292496) (lf 1130522265135022122) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3326221) (lf 891795194289324054) (lf 3326221) (lf 3326221))) (node (node (lf 1812127763) (lf 1144000075715018776) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1117015866581188684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139653010940110) (lf 675614713043927048) (lf 139653010940110) (lf 139653010940110)) (node (lf 3473729) (lf 7305658340891777351716) (lf 3473729) (lf 3473729))) (node (node (lf 837755303000948874) (lf 8633913981795782049820) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115557171377) (lf 1130507969201946632) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407411962027) (lf 936849886690279432) (lf 131407411962027) (lf 131407411962027)) (lf 94560952975371))) (node (node (node (lf 1204363) (lf 109963377696822) (lf 1204363) (lf 1204363)) (node (lf 126456052375686) (lf 1053965465221333044) (lf 126456052375686) (lf 126456052375686)) (node (lf 1053955576194228362) (lf 1130534358689366042) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2007229) (lf 101165002129428) (lf 2007229) (lf 2007229))) (node (node (lf 95118293082253) (lf 16644137044) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 9371999934020294885434) (lf 7449600047) (lf 7449600047)) (node (lf 5704818709) (lf 138002266783818) (lf 5704818709) (lf 5704818709)) (node (lf 3293463) (lf 8191147084731138834454) (lf 3293463) (lf 3293463))) (node (node (lf 83418980732527781374738436) (lf 1053947873035026456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816351084699) (lf 16644866132) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345490649) (lf 7010456377123196321800) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260747) (lf 7969786164642314584102) (lf 3260747) (lf 3260747))) (node (node (lf 103364630364300) (lf 126454306865180) (lf 103364630364300) (lf 103364630364300)) (node (lf 14161600707) (lf 1130493675819008012) (lf 14161600707) (lf 14161600707)) (node (lf 7449960527) (lf 6051198665889813790732) (lf 7449960527) (lf 7449960527)) (lf 123154362794008))) (node (node (node (lf 4630683653) (lf 102260219002891) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 918834385179476022) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 1130494776941264932) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445881521099733975230) (lf 8191102047635353419796) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 81605370723245044590002182) (lf 128652189450330) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 126457529040972) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007624) (lf 1130525565549002822) (lf 136354476007624) (lf 136354476007624)) (node (lf 3309863) (lf 891797393312579610) (lf 3309863) (lf 3309863))) (node (node (lf 100615985488019) (lf 139646433148952) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956091) (lf 1053965465221333082) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772442819) (lf 7010501413119470108680) (lf 15772442819) (lf 15772442819)) (node (lf 3342687) (lf 972878686393663536) (lf 3342687) (lf 3342687))) (node (node (lf 14966579355) (lf 7084387488397454164012) (lf 14966579355) (lf 14966579355)) (node (lf 918844288368394372) (lf 1103472078591655956) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 663601) (lf 7674521151578461880332) (lf 663601) (lf 663601)) (lf 837755301926486044))) (node (node (node (lf 1122439) (lf 1008911878707740736) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 1144040761404145718) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 138001058676774) (lf 7449731143) (lf 7449731143)) (node (lf 3285391) (lf 7674755343157132083220) (lf 3285391) (lf 3285391))) (node (node (lf 2214731785) (lf 139653412798475) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 16644636762) (lf 105015777091751) (lf 105015777091751)) (node (lf 696397) (lf 828739306377019400) (lf 696397) (lf 696397)) (node (lf 3408183) (lf 936839987327189024) (lf 3408183) (lf 3408183))) (node (node (lf 1269787) (lf 9371720694350722990108) (lf 1269787) (lf 1269787)) (node (lf 140200551833759) (lf 1130480481410842632) (lf 140200551833759) (lf 140200551833759)) (node (lf 1108016365720846502) (lf 828755799051681800) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3252619)) (node (node (lf 1335331) (lf 125355868979244) (lf 1335331) (lf 1335331)) (node (lf 1035941177416278150) (lf 1130525562193559572) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859795) (lf 6494001588452941152268) (lf 1859795) (lf 1859795)) (lf 837764098019508268)))) (node (node (node (node (lf 548883) (lf 6040223755) (lf 548883) (lf 548883)) (node (lf 125355869642914) (lf 15436677172) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829174317131) (lf 137999044313114) (lf 58829174317131) (lf 58829174317131)) (node (lf 1121531563521802424) (lf 7674521155976508391444) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1400971) (lf 126457528541260) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 1144016568389910586) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556881) (lf 138001058758704) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260687) (lf 6125057705276382412822) (lf 3260687) (lf 3260687))) (node (node (lf 14161191059) (lf 15435464728) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 16643702868) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621381278) (lf 6493929528659879837704) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195205) (lf 6494019616045590200356) (lf 3195205) (lf 3195205))) (node (node (lf 18143888236557) (lf 9371810766343270563868) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231151792) (lf 1130514566271811592) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9224444023324234498218) (lf 7305766411889671651336) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 102263641554968))) (node (node (node (lf 1597587) (lf 100064886997046) (lf 1597587) (lf 1597587)) (node (lf 3288653833) (lf 1144042956669141044) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921925) (lf 138000118136864) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438225983) (lf 936830091722489876) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 112711552966797) (lf 123151745466379) (lf 112711552966797) (lf 112711552966797)) (node (lf 401455) (lf 126457260539968) (lf 401455) (lf 401455)) (node (lf 48934106488855) (lf 138004682702958) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 1071957876451164182) (lf 3244315) (lf 3244315))) (node (node (lf 10000416900) (lf 112155823800344) (lf 10000416900) (lf 10000416900)) (node (lf 9224218816401005428890) (lf 15435776086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709958062288) (lf 747672307484590088) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244369) (lf 909828290939273254) (lf 3244369) (lf 3244369))) (node (node (lf 2214846491) (lf 126454306914332) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 138001058463756) (lf 1613893) (lf 1613893)) (node (lf 140203773485287) (lf 828743704692031500) (lf 140203773485287) (lf 140203773485287)) (lf 15436144664))) (node (node (node (lf 11074084997) (lf 102263910252602) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 100061598613558) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697804) (lf 134702523777060) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17249067201) (lf 7969786154746709934100) (lf 17249067201) (lf 17249067201))) (node (node (lf 1695889) (lf 139647305891930) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 13422477396) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007624) (lf 1130525565817438282) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260715) (lf 6493992588950267789338) (lf 3260715) (lf 3260715))) (node (node (lf 100066162565254) (lf 16643735576) (lf 100066162565254) (lf 100066162565254)) (node (lf 34638576148527) (lf 16644866138) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820260004) (lf 8781388844198808289288) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539297) (lf 7969885249331675054128) (lf 3539297) (lf 3539297))) (node (node (lf 999903581552459926) (lf 864785692495446060) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026932878649892996) (lf 1130496974890811412) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811059) (lf 7305604284502109274124) (lf 811059) (lf 811059)) (lf 85770967351324))) (node (node (node (lf 1122313) (lf 136352327852096) (lf 1122313) (lf 1122313)) (node (lf 1351106279510458380) (lf 8633941019886220738618) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 1130514568285077542) (lf 14966989007) (lf 14966989007)) (node (lf 3449251) (lf 8191327227616722354196) (lf 3449251) (lf 3449251))) (node (node (lf 5436088337) (lf 1144042956669141003) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 128658297127018) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034775) (lf 5682263782215928414216) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 130854232637472) (lf 3391803) (lf 3391803))) (node (node (lf 50031738740763) (lf 1053928081825628188) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019871287656606) (lf 1130485978969063432) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 9076870067985174806694) (lf 8191120055436793167880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 11208532131) (lf 1008900880974168108) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 137998775877654) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040053) (lf 7305703363693911605260) (lf 2040053) (lf 2040053)) (lf 94564040146951)))) (node (node (node (node (lf 1138821) (lf 128649974415371) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 123151745450036) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1130500273828397082) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056379) (lf 828747003763834900) (lf 2056379) (lf 2056379))) (node (node (lf 42334217707533) (lf 123154362794068) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719399) (lf 1053944574500356154) (lf 3288719399) (lf 3288719399)) (node (lf 941365585509941392) (lf 1103496269726875696) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195157) (lf 828753600967917590) (lf 3195157) (lf 3195157))) (node (node (lf 12013756563) (lf 1053942375476805656) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 128649974726740) (lf 1531963) (lf 1531963)) (node (lf 6510338081) (lf 7453160220494521352200) (lf 6510338081) (lf 6510338081)) (node (lf 3162439) (lf 7453277329477995986980) (lf 3162439) (lf 3162439))) (node (node (lf 2214830101) (lf 126457260245020) (lf 2214830101) (lf 2214830101)) (node (lf 4765294659) (lf 1130522262853320712) (lf 4765294659) (lf 4765294659)) (node (lf 15906726117) (lf 8191246156226359771144) (lf 15906726117) (lf 15906726117)) (lf 105562444922904))) (node (node (node (lf 872488965) (lf 1053942375476805639) (lf 872488965) (lf 872488965)) (node (lf 401445) (lf 1035930181090885686) (lf 401445) (lf 401445)) (node (lf 5167996941) (lf 138001460477984) (lf 5167996941) (lf 5167996941)) (node (lf 1720444884026638398) (lf 828752501322055700) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 7527046286980976582794) (lf 16644104278) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 532529) (lf 126456722784320) (lf 532529) (lf 532529)) (node (lf 53332287348821) (lf 1130517868430622782) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178785) (lf 7969849206241004863510) (lf 3178785) (lf 3178785))) (node (node (lf 30238247673875) (lf 15435726872) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685107357) (lf 136354475016278) (lf 12685107357) (lf 12685107357)) (node (lf 1859683) (lf 891787497707929608) (lf 1859683) (lf 1859683)) (node (lf 3539287) (lf 1071957877524906022) (lf 3539287) (lf 3539287))) (node (node (lf 2080595991) (lf 1117015863359963164) (lf 2080595991) (lf 2080595991)) (node (lf 1459212463857246212) (lf 1130517865075179532) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 139654017663206) (lf 7453151215494289850380) (lf 139654017663206) (lf 139654017663206)) (lf 16644104216))) (node (node (node (lf 13221601413) (lf 1053944576446644282) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022243) (lf 1053942375477067830) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 1130514568150859812) (lf 5436465227) (lf 5436465227)) (node (lf 1157564758855778496) (lf 909828289731313684) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1695879) (lf 136354475335776) (lf 1695879) (lf 1695879)) (node (lf 169328347856932) (lf 15436677204) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 1130534363252768862) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 7969786158045244817434) (lf 3522861) (lf 3522861))) (node (node (lf 48929945346069) (lf 15436906520) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608856825886) (lf 139653412798554) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407143526599) (lf 7010510420318724866056) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211631) (lf 8191327243009885143088) (lf 3211631) (lf 3211631))) (node (node (lf 53330676293661) (lf 126457260376108) (lf 53330676293661) (lf 53330676293661)) (node (lf 1468220762288046086) (lf 1130507970007253012) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 2007267) (lf 792710503452639244) (lf 2007267) (lf 2007267)) (lf 85771235835932))) (node (node (node (lf 900799099506311300) (lf 13422460935) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 109963645763642) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1130534359494672422) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 7010456384819777716246) (lf 3227913) (lf 3227913))) (node (node (lf 14026940557) (lf 819740897712504856) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 125358016462924) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909938767) (lf 6272559592575707807752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211583) (lf 1071965570347876384) (lf 3211583) (lf 3211583))) (node (node (lf 85232590957989897477251082) (lf 900819991501651996) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926223028272) (lf 1103472077786349576) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545429098570) (lf 7305703361494888349704) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441023)) (node (node (lf 11476983971) (lf 136354744074284) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013061) (lf 1130494776001740822) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986667575) (lf 8781541968785162420236) (lf 7986667575) (lf 7986667575)) (lf 136350985707564))))))
set_option maxRecDepth 524288 in
private def p36593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x315460c8c3318c6317c08780f50019411e039861f0c360de41778fcf00fa411662c9043992e08f45c650418c4a188c65b82930c3e186c7fb837905de0bfc6034ff7806a402c01c861d01c207540e8843318062fec5f98c0d182609b42be84df13f53efe7df8c009f9f1894310861f0c3603547e74fbf986e320460e8c91191603d4151808d021e003623884df001932de30f861d207d1bce31286230c3e18743798ff701263efc8098cb7052640fe0ff8268996f404c81b8cb6a07b07cc047844d088e332466c80510742006a81dc37b03c940de30f861b07120bbc1b950139f7e31947fb901318fe08cc5d180531f153ffe1bd82e506e53efe7fb86f3050e32a402e90131f7e31fc11b8ffe9f7f01cc0fb8fbf045140a60df81469fff3e2c5d14ff79fee03647ff4ff797861bcc81a8c4d01d2022c3128623206e324c14c90291ffe03740ea81d1039a337c60a8c2f035e065c7fb816102b640ea7fbc10f00d23fac7fb861d0c36405c06782a518fe08a417281470d4e1aa433186670d7e1ad40f3817d02f613ec12889c89fff1bcc81a861f0c363ffa81dcbf1174601847d750298de640d430f861b20523ffe7ff8374a0532f0c3798c4d006a402c6178197206e324c3128623053207dc63f82a500d600e40748ff70116187407081d503a210cc66f8c1519b23fac08784df205140e63ba86b4a06f2f0c3799035189a03a47fb808b04d6187c30e861b04f209a46328035007201248058c2f032e029434286630d6640dc1ba80e103aa07442198cdf182a336408784df02f940de3798fff206b189431190338c3e187414b829b205f025c81750138de61894311861f0c3a186c06880d506ea0b04809829720630a6c817c1f904d1404e379861f01aa186c1ba82c119523f84312862101f60e6c8098ba2a05b11f428c471f8ee61c7a815c46100da070c06786910d2a198c33587330e46123c27b83daa05305f406790278d6a19be3ba8692801b05f435a86b90cce19bc349872f019e003421146f38de632da812c6b90ec61cba811c6bf03cd405e0878069202d3f5e31286210c3e186c7eb50218c3e186c1ba80e306f611740f2901f819e40767f886bea037187c80ac09503193fbe7f7819701262f0a807c5ed0bc601c4039830b1fcd1bce7fe8c930c3e186c3798027005201bc06980dd1f9a2e8c1ba8c2f071231347f7901519511bce30f861b0de632a41c4837501aa0b0a379cffd19261bcc1368c6504de2f0c02e8093189a403c5d19015032602e48098fe0a02b019c07a8ff7053a023c80a81d503a2073466f8c15185e3fac0b09019821e033c80bc6910d261a5433186670cd61afc35a86ab03ce05f427b8148a02b187c30d837920270bbc808c23718fd403e02e900d81f601f2805c1cd1f9940260888150a00f1ab43b186cca00b1a9c3b9867aa0071b04800c7750d3d3ffe1c48cb69ffb187c30e8ffb812e09927ccc447085d1b3e04c8f988ce719cc3674ff380a601f23adc7770eb527861788150843b187c7f94217842e008c10e46f393c21bca7fcc4031fa13fde0da861f036e06e46178c151feb02547f94fe38a32337a4f0c9e11fce3f8a7f9c11903213fc63b986909fdf064c0ca819717e22f0c7f6c05b01713fae30e846d08d23fa66688fab19b13f9e30f861b01ba0de27f1c9e11fc2187c30d83731fc62e8c65b8389195208dc11e8c7f1fcb3f6c6324fe3940201f27f0c61f0c363f7e06a83789fbb01cc7edc1f704513f6611b8ca89fa301bc04149e18c4617ac2ee8fd113c22e8c0378a010106100c2aa49e193c218842f185dd0c260bbc11d8c7e9faf04047e7c39b06e9280631185eb0bba015c02c855a93c317ac2ee86230aaa27843ff89fd0c3a28041e283c11f9d3f4631085e30bba3f4430889e09fab009401c82149fa701647bf49f38a0227ca7e8c6230c4218742f585e30bba155430883c5078228044fe87ff1f9f27a4218841d19b13f3630f8fcb812a06427e4c4810a313efe1778cb68de727e427189ee8cf319e437942039f7e1bd2100c201040617d27dcc3431f713f1e37984bb0cf21cfa7e2c0b108b51b8e3bb86e29f8718142fb865b062218520fec1fd00753f062fe863c8ddb1dec3764fbf8ef61b827dec14305d51bc630d86010c9919de33b86f105d51dc630f8333066a0b6c13146e58ee21b927ddc20704c53ee605881ae897717fc2618143097512962f585df1eed126e24d80d709493ede329861285d317f41aa82e89f6b008401b83ce9f6707ec0fc8fa89f633ea404b81f904c53ebe0378fad820201f27c1c3ad1f053eae04c847b075a10ca30cc6590c310cde30f833d066d3ea630f83369f4f035406b85109f4b186c32b8fa3868218ca7d0c07507d13e7e3928f9d8ec61ab20fec1fb03fa17d27cdc07508f60fa27ccc47d08653e5e03a86110c060fc27cac40500fd3e4e24280e29f23045c2544f8f8cb6186230bc6030c2d3e3601b81389f1701bc03e4f89899a18627c3c5f70c312abe30d861d0c3e2aba7c2c06f020202027c1c09908f610aa298c5310c653df65cb84df1741144e04c83a71ef9143e28980e10a1d3e06037847507f60faa7bfc06f0206100403f4f7d888a11cc2154f7b88ea0fec1f44f79868a18ca7bbc3430c653dd60ff82609ee716a431947798ef61de27b8c12103153dbe16983490645) (ReplayFast.packedGroup 6 0x198c87288fd215e0bbc5ff8c351836439c5c1823d02c2313c0308215006a436a873c05521bd42be4f082b1010625a630d861d0c3e43641bc496788da11a485748fd8cc6189430d861f035a439c03982ef1fc20de411480d903aa008c05c8bd111fa25bc4b5896712d2050c2808c12a1cf18940d68bff186a306c5ea815b032a23f2331c61b0c3e198a872c2b10106186c30f81cd20160de401a802105de437c5c1821521c708f462750e181f6423286ec61b21a318742e150cb8226402a85bc1f704293fb606a80d91fd92f465e890b7174e06545d550b7833a065c5e44bd1979a305c0cd8bac93c3434486590df0042015402b90b72016278486e823117a2056c5fd50dd8462437286fc06f0c36187403e80d70b85437630f89111226015c8438c1902ea23f2868c62521a2008480589e1046e42ec5be8b7700ba01840d78b6f16e606740ad88fca1a3434486e89e180e207444f050dda1a2402c11b8b7d16ee2de486d815b026e2dca86dc6250c3e244c488817511fa04dc0d650d981c2170a868c03521a1435e62281b91819435603782f11fc201f2869c2d1214d434610a90baa13f427c5f981b717ed43360da8c37036e06e460e821d1801416e82d90cca19f051c087810b1791433603590b98d9a0892369c7730da5427685c909d1765432e2e586f2a193075428c50c780de18747d58cd302060fec04250c58c3a322c7d58c88a187187421790a3086a00fc05350c183ea089285fcc0117ae2e1485ec15d028d42ee1188237170142e6139826f18a142de02b8231186542d636190ab8ede19fa836c07102ad020e30f861b0106198e0e882f106f1020e006866b0cc62ffc04181b9186919ae30f861d011202340478c1b18ce0734836466381ca03c45c1806f2155020e0068bff00d21bcc85882a3019e1a4434a86630cd61afc3558723216a319c0418c3498f7173463c408380d242c485b816102b6058c5c18bd518f601bc02a808307fa100c7c58c7518e6035406b839f21520f8a85bd0a500d2187c30e861b028e0524172837306f607b428d850f18fa12e427b84fd18ea2d8c7d5857d18ed42d630f861d012e09941349035004600ac0fc8c4f047a40345c150b382c20792858c61d08d611bc857cc771f5631d2856c069019e418c0a650ab81e203ac5c18ff317614296084810f214942a630d84b90a3231f2853c2df04060c92852d00b1835428e30e80991f5610bc5dd84471999428607a80f116f9427e0dc81bf182d42761368baea1371dd43435099999a424c66d509780ba02e284ac7750da9424e240906ea12306dc0cb80cf014e423e34887730d09423604980530171422e30f861d0c362aac2d68aa8a11301c403f90878c4a014c02a81b09f3311cc7cc508588d611bc66546758e4e033c33a869aa1071a5406750818b9a323283fc0cf20fb0f7434a907b8ede1c8a83cc06b00da31d283bc1ef04d13e66049861d1f3141d631286210c3e186c2f685e306160e6c1b95073874641c625c83e2a0df186c28c506d9f9a41ae01a8268a0c31874235846f20bf32747d58c9a992f15f41d184df0851087604a821c8ccf3eac667400d801a40d47fe86f30cce325c64150598d56051a824c109021e402c60e4c978de6003433380730c4a188430f861b011e325c1cd837306ea0b9417f80d5036a07540e68c07187a412482f815b00fa01545ee502580fa015402b8bd09fef12e46564c978de600343338c969f9f015403e49fb813211cc0714667a06a3ff403986250c3e187430d82ef1fc20de411480d901c206d40ea81cd004600e40f781f7035e10cc7e786671872307c5da8c551902329464e819709be09c44b5466780d23fdc4fd866704da09bc5d749fb80d227ec62f4ff78c4a06bc5d98c51183a30dc6458c9104e6065c26f896a9f9f074406c8ffd1fee3002006c073001a07dc812800d0de61894310861f0c363f3c82c81b503aa07440e6839b06e60b948305069a0c6033a82ed05d019d41963b786aaa0c3024c65b8c9720ca4182833c4b9180d419602e904ea0930a8c6038c3d184201a408780f5028e4124831c6ab0ede1a52830d045180e417e5c68069054603c461e8c2120920584087905d8d2e416e7ce8146a0b33f3c00681f700ba024c03986f301c608ac64b80730bd6178c2b6847507ce020412185cd1735415e2e68c2aa0ab414c61681c717e5414e0df81c31825411e2be8c0ca08b02340478c1c9f7f017410a400d801a3efa821c7730d4d3efe30d861f06f20bbc82380532089003600686250c46024c65b829300e61bcc06a81b503aa07440e68fbf011e0aa4829822905de3fcc821505380e631545fd8c191866318c07a847120a640640ad816117a22e0402d807ca0a7024c0c981950172016c5e8505180a6413a80cc0692031413e039807ca09b033c7f8cff10cf5412e25c814ca093301c65a806908e2033a820c073204b0bbc1144fbf80e608a41778c82801b18943118093196e0a4c379861d004600d401c900b208e035407081b503aa02f405c8433086a064c00681d11f7d003601a900b03de008c3128623196e0a4c039808f05524104034800d13f6307c6528c9d021e11c426f857d084e40940be46b98ec61ae24fdc23d04da199c03e8b968ccf0aa4047861d08d615f44fd82570daa199c34980cf01ea305c26f8c4a801b)) (q (ReplayFast.packedGroup 6 0x83c1ac89c916662f22107c62513a607a40d68bc90c3a296c4c341e98c42189416f8a4715920d1c47c839713a61bd430f809506ae083c42181cf031a06cc07e81e916aa29ac8748b7283d3210c0e78fcd0212025430f818d03260b7c37a89d311f2083c30e8357107e291c0dd861b02b6051c35387730d7e07a447ec51b0a1d210e16f86f513a623e410783570c3a210c5f7815b123d210e30e8a650c3629c42808a5e841f186c30e835714e20d6c532821d041e210c0e78c130c6e13ec5348c14908718843128a4715920d1c8858396841f187453288430c3629c441f821d012a18843128a4715920d1c1cb861f17f6281c105820f041a2734420818d1f9a06cc05b8037021209ec52a84311802303412b84190ce31b6400d874d0ce1210610e861b0c3a23f23afcc130c6e30521abc21d012a210430d861d06ae0d6447b8a03162603840e78c1316da2ffc65b8fdb045230045fd803903de28dc106843304ae303436a84690b861dd43af8c1496db08745018b1301aa0d6404a86210c4a291c5648347072e187c5b6818f03662a3c3108625148e2b241a38397204b0a1c1634b6d81aa08745e380950c3618740108183151e27240ce8ba9050e02e2589c21d140618843128a4715920d1c1cb88411f9a00d41148bff22162a3e11a8bfa94070b9c30e861b06b2280c5ea815b12c9280e4208fdb06b2186c30e8a0316d91b46373876b0da1280e2ee85eb0c46155a47cc9d305be1bd442086250c36187430f8a8f06ae0d645b188f911ee305c10e8bf705ce30d465b8fdb045230dc6198035007207bc51b820d031e064450182570366038405b86d50866170c5898775188a313420a875f8ebe16d280fc24318052cce51b812d16653fc60678fe79fe201ea52dca07025a296a535c8410c3a01f45008a6a951f187442289d305be1bd44208a4715920d1c31286210c3e0e5c60b8bcd043a2fdc5478b7d020201f4624c02100a62d1e0d9818e951f18740ae891e93a70b7c37a88410c36187430f8fe7012a08748758113031e3f340c981b5039e2d545578c4913a605846258a8f14e2299431b84fb14d23132547c61b0c3a0d640a18b4693a718943118b6f151e0b9c5c18fdb196e2e045c2829904e2274a547cba10c3618745388a650c6e13ec5d18a69951e29a2624cba917ee304c5bb808b01d2019c6248a5f8c36187452f8359168d3126523861b0c3a3124538850114c9312630d861d06ae0d645b184f709fe407c0f54c118ec61a5a5cfcb9f17ee05b45bb4b9f82ca058c5be48f5982231240b08b9e9083186c30e88f506b221027f3c6f505be291c56483470c4a188454a8bf316aa3f845bc806f00aa01f408083969fc3058460b4b558c36187448f835912c92abe06a80dd1f9d2a56038811102a92a3e30d86210c3a436c29d48fd81c2073c609863710bf170c60a46f58c3a187c54f84e3151d0b7e30e861f05be217c8808c230dea2f7c88389288deb187430f8a9f155e044c7e681cf0dea330242fc61d05be187c505885f10c2186c47e90ef0c3a187c3128bc9035a263c0968a8e91fb189431190cb18421bf460f8a951832083411888fd183632dc1494a95a1961bf460f8fe11fb6018460d823700fa2de2384c62501aa2d5416146fd8c36187c1c483728deb140454a42df8c3a1bf4503861d0dfa17742f5862305a20c9437a877b0dc20b7c104855714d51bf6384861d05a61bf41048fe7214e283a7f3c61b0c3e44141bc91051fce3f8437e8209039a07440ea8c1717e630b44a5815b02c240945bc51058dfa44046119105193230fc886910b812a187c0c8910b0319443610480dd01aa073c660894b220e05848128b8ea217189401a8021022644265aa8214a20b189431082b1072d2d5614381b29687020c63546fda20a0b4c19286fd0e261e047e085dd0bd6188c2ab861d16aa14045a150d59792305c0ad816717e62de402b90d4a20b0b4c19286f50ef61b8430d861d146e2594170812b16651c2688282d30e11252e30d861d12ca2554280894aa20f056c61f51058c3a281c1688709864a1bd43bd8709057e0dfa881c699019d4406611821d181143fe5f990cb178d43f616882e0a1f710cc65e50f784d23212556c61d0c3e2ab2523c37b0c3a187c52390f7155d2b2630e861f148e29da4e9c61b0c3a187c56489d2a1f30e246104ac994060d644e64a478c361874523834906b22b22523c61b0c3a29c41a78a46a1ef0d5452050f585a20b7a879ccbd08d6330a878c0950c3a187c13250ef839a0de210ec1cb043943ae04a861f21d543b604a861f007e01045dc8bdf21d7044c0d1818ea1d305840ae8bcca1cb186c30e90db88f2170a34fc69f0eea19f27fbcc1d0afa30a215ec2b1057a003447e823918dd3f5e06a8fd6857b23f415e8c6f046208dc62c8b8d00ae437a7becf7d16f127ce246841d19a50af630f861b057a0de447e861d05fe16fc30d856913b6301c65a89f31fee27d24f9c9db196a178c2ee86210c2627cc4fe49db8c3618744eac4850b850af647e8ffd0562189430d86210c3a187c07081b5039a07440ea85c7208a0e6c83a856906e60b944ea8cad196a11b415a82bd180e308425c810f2159275630d89db13ae27542808cb4a15f11e4071504b853a0a7c6335049890a14524f0c0691922322482481c7209523f615889e10106) (q (ReplayFast.packedGroup 6 0x88c0778c9918b6280c642808f0b86330c238857d019e32f434a8fab08661dbc65d839d0e4641c25e3c0cf203a07b220dc1cd043a106c384c2372075106e10e81cf182644140e68c0905562fdc077816f09f206d407080d900ce186c30e861f220e033c34887730d0a1c245d4803f08361eec5e38113031e064c05380a5086a09ac21790f1181a30042be885e883708743848ba9007e073c6099105039a30241558bf701de06d40339107019e1a4c3ba86650d221dcc35f868502de13e406a80d90c3e088420d818f03260794052837b04d60b0a20dc21d17ee038406c861d006e0424089843300362f1c606841b033a029a384c21d039e304c88281cd18120aac5fb80ef036a019c88380cf0d221dcc35f90eb178e059c1198bfb0e12083a883c08f011630045aa8ba8a20b1874234846d181a3eac60550ff8326063a877c469019d40ee64c82e718051c260c9821d036a2fec5fb903b0e11439e0da80d50c4a188c14c8c3320760b0a85cc2a503ea42e2817c61b0c3e43ba5eec10f037e023c19082e702f624bc83286b68cdf006c067866f0cc91b663a686d882ab17b42f1816702c22f74603811100e2054c0aa81d1060d315630e861f18aa40bc64050d58222425a867c7010ede1b2c112503fa07e30ba501c1f91405429e0388154a12f01c40e98152a07f0c8464950278866327238cc76f0e313f860fc829697931c1c3934b9f81fa2d5463382a718e22db61c482ca96ab024c30e861f04f60992599c61b0c3a2cca5a3c111026d2cce22e90b11627170c63f4a718e0a1d3435d4a6ba11e033a534c1f90429297e34980ce94b70c84067902702f529560778c34946f04340858c1b043a2ffa507cc8106423262505c097196d281e0c98197041e2eda501c61d0c3e025c13c82668f7705743dd4a0187120c3a4e9c1f7208123d65cf88f4939b0c840bd49c180ce039c052807b136342ac344492f821e051a47bc32104a9210630d861f039a0dd237ac5c319511b1e04782548d333044067418d812a189430f82c301aa03f40c68fcd022606ca346c0950c4a187c010806100ba2d1a2eac34f06fd13e6033820b043a02540f482e50bda178c30d861d0c3e17541bd892f01c206d40e681cf061e32dc37a807910822d8c47b868d02ce05845e391011826300408982a7031e0d840c987050e9a1a6436380cf09f207aa346c067043a025430f8bf7187e312c61b815d054e2f341b081130e0a063c3a681930d321a34067846308d211b48618c44908307340e780e10c3618744208c3f12c7312c31b894b8b863132420c1cd02c2210488046f583d2175437a83110c3a258a497c1e90baa1bd4188820b0c3a24644b146f78eee1bda494c06701de06e40f28147123f419436149199f9a044c10e89188deb082c10e81e90bda178c18490cb0dea24668748bc70f77059c5fb46f58bc61774310861d0c26258a2eac20b03d2187448f86f5125e17541bf823d0f7624622eac61d0c3e24a430d89650e161c443bb87130dee1e0419285d5129618f248fc21d012a18942f685e30c46187c121891f02ce05845e390ff180643ac089830f0322035465b82c311f20a6248fc21d012a187c61c8bf702ba2f340898191107f0354165420b83d21894310883f183e305c1058b79046e308460d82ef05e6308c1cb8bf302c21bd2105c83f183e082c5e4806f00aa01f408190e718561734617483f84162f2441f806f00aa3eb241fcb79107e43e441f81e90bda178c30e891f17e60c241888c1702c2258a48fc20b17920444312891f183608cc60c8061026206bc4bbc0fd204920fe41f87bd123f07a41798c20907f20fc48f8fe117e5258639d89418e0e1a3a41fc06703d20b9430d861d0c3e305c1ba883f01de06d40e881d517e630b40b0807b0cf61dcc35387290296051c25c800f002e309c7d58c2908d210a42808964923f308c37ac61b0c3a187c37a490b80ea11d41d283e891f3018409b48438db21d34346483f807e010c5d586d798320b7e07e82870585083e04980fd050e425a105cc2105be306410581250c36187430f820f16f201bc36b8057201a01f45e880d5132a27244c78375069e308a107c20f041607a430d861d0c3e282c51b8a0f12320d3c0ae8c2305e22fca107cc21107e083c5bc483f85be082c0f487bb02ba2fcc17987bd8476306a3ddc61b0c3a187c4b28929125e1ee61a790d285bf082c0f4861b0c3a187c16f8c21041e2de411e8233183e306c81b82f318462fcc0ae86f592ca24a41a7892e841f049430e820f0daf01bc31281b1210e403216fc20b03d2186c30e861f141628dc5078c21069e308c17782351835082e0f4861d18420c4451a86f516f20494105812705be306436b823f183d1b5e03786250c3a04040d6807d1402270216fc6f516f2308409290d505bd082e37a8b790c3a187c494820b18361b5c60c90d3068e0b7a36bc06f0c3a08c44b08c1f14023eb2105c61d0f76187c49487bd0f72186c4b286f516f230840f4812505ca0bcc1778bf318460714867835b0d5a1d8c36b82df1832082c1068257207e307216fc6250c420b7c7d783968deb07a461083110c3a258c0b38c1686af306c11b8c1e85bf0494312861d00ba06c41078919144a04a44bb420f841e049c09589b0841f2504096890a83d318944e981e9035a187430d86f505be) (ReplayFast.packedGroup 6 0x1b5c4978233046e1aac3b786b7021e064c346817d02f6137c4a58c55194a091c0ea8a0e92972d5416f8c6318a207545ee8c5a8daf0d4411b82330dad1a360c9816101de0d440da80670c36187434687630d5a1b14497814b03ce30a428d8fab0a1e309c25c8c2c8d1b058407786810d1a22da36bc6d7183d1a3634b862506a206bc07781b501c20364033861d0c3e01143468fab085e3e6422480b7198a331c1328461190e0a94067468d8086317c11b868c916f019c03d468d85be327220dc62506a206bc0c9816101de04f40da80e101b2019c30e8c1b011a043c49786a70d5a1aac3b987630ede19ec34b86b702f605f420d8c77085e11248908c72883702340da85ed0bc6137c63e81d5061e31c4523834b083e033a1a8c1b501c203642f685e30c3a187c10e81cd039e106c4b183510d1a0c3c52a8c7118fa30d4892907118ce43c4134826b006a00e40c78433032631dc04888b706fa444c63590ff16aa1d8c5d8868b014922de0b0912514aa079449486c5146e1d8c5ea868b21d602945d8468d92c6073c070861b0c3a282c89487bb223a1a323ddc621011e022c0488c371766322c8628f99097214ec6468525116d1a36505835112c607340da80670d1a321461b80ef02c2252c06786950f761dbc00290589297282c070861b0c3a0abc2e18c928f77258c5058c3702c203bc0e68c8522520d440da80d501b2019c30f86910d2a1dcc3b786850d7e1aac0a3901d02120dec1be818f1902064c161912f04d60292346c963039a08740da80d900ce187c4a590690f76058461f912b179a0a9c01f8113019e063c34881930ee61a14052826b04e21a34619506992960d444b181cd036a019c873800521da051c1539068a1cf252c894835112c607340da80e101ba0364033861d0c3e439c0c78035006e042421981470d5a1d8c34b8725019e0a9c154822b197a330c2b490731975252e073894aa1cf01dc8739117039a439c899819322520d444b1816f09f206d403380cf0d221a5434b912f0ee61dbc3b189c10d7e1aac381826f049e052c61c8c9903ce13f41b15133854e0a7464c50e7832644a40e681b501c2019c30d861d21ce252c89780cf054e0aa42e18cc2a263149425c8a92a25f0d444b181b500ce186c34886950d2e1dcc3b787630d7e1aac0a3814b021644ac87f81e7225b13f44ac512b975a43ac5e6494b82de13e4070861b0c3a03bc0798c47175a3e644a58c44a1cf064c505816f09f206d4033809b01ce2704135824b04e2033c34887730d7e439c346c1f70d1a0852894ca0b06a2258c0e781cd036a035406c80670c3e33046258c9101de058404782a72252033c34886950ee61dbc34286bf0d5640740a3837b06fa0424002810b194a063c5f782c3032643ac13580a5178144a60e780e10c3618748938cd71f56333c23785c319bd449e070861b0c3a119c2358ccf19be44662b485c686a30d440e782e5083631f488c824118c53f6e2be8cd686a3258c20d81cd036a038406c80670c3a187c7ed8a5518e230d40b08967224a41c463390f104d209ac01a803903f2063c2198c4f032631dc04883510eea1a1c0528bb116aa08f463543518d261b04067835103c941c620d8967039a31c452a816f09f206d407080670c36187404782a7019e1a543b7872320e231dc2be8b12a24b00fc0208bb121d62f52891c0672243011403d50718836259c4b180e101b2019c30e8fab086641c463a49678c3a259a7edc0e10c3618747ed911d88e2170c7f5501f855e324a7edc2411fb5252e2be894a9fb73f6c391876f0d2a0b940e681b500ce446488e8c5b1866023c15380ef019d3f6e172896301ba407c1208fdb223f038406c80670c3a317c7d5843320e2317288eca0b22323142838c39d20e1407e50582e502de13e480f857d2232446e1208c50a23303747ed501f85ca407c4b14fe585ca03747f2501f81ba019c114822f03ee41cc80f824118c9407e2b4824118b9258e80f82e512c5441e1ce83dca03f087480f821d039e304c88281cd1812106c5ff8a0b18020a9c5fb80ef036a019c04780cf0d2e1d8c38180e10c36187442f81b501aa18dc1b090b986f60b2a4b1c21d08362ffc06e8fdb04822fea20dc1cf039a08740da80670836258c5fb8c09182603bc15591052172441c06786950ede1b2c1198bfb1406430460050b9843a258c11b8c0292c701dc4b190b9222f03bc8508c38a173258c20d821d039a17b42f1821f061e073c0338237046632646528c3918aa42e43b186ad0d8a43fc889901ca22b11c47f551138c36187c533834f147544366228fab188543fe36286ad036a0364033861f02c2051c0a5810909ee063c0c981e692c703541658233221a106c0e781b501c20364033861b0c3a187c1bd90ff0556258c8898c5118c609a40f785c3219e319431b8360a227073c5018c91140606d407080d50c36187416385c3050e324c5d984710c6e022c067836122231a5c3b18702a21f30dc5018c32a21b035407780e7186640945d649638556106c0e781b501c2019c30d861d21721d8c35686c50e060d844b1901d836a0364033861f02c2407287fc41b039a06d406c80670c3e30fc62d80ef02c2280c64290b90ec61ab4362901d828e079408490fe883705bc27c81cf039a06d407080d900ce186c30e841b05ce30fc66082370466)))) (q (q (ReplayFast.packedGroup 6 0x2f3630d861f0c6e0c8426d8aa28e03187430f8701187d2c4e2be8a9e90bf020c0e8866b06a2187430f80ef01e2039c0798c17187e312c6268c39175a311c5aa8f99186e1c0662283210afa137c54f40838106036430e861f17fe1c04600826903f208cc5fd47778c36170a380c08301c2186c30e885f01062ffc152866b182644141a88bf3011a06d40338701181a137c2be8bf701de033c34987750d6a1cac0ccc429002e06640be470186a22fcc04681b501c20364033861d1f5610cc605839d07ba1c8c3b78695019e03bc5fb466b8106074c5ff8237180631cc1a88bf303aa30241198bfb14063004190866b011a0aac5fb80ef036a019c30d861f148a1c043bb8aaa948b30542f585e30c3a187c12d8aa90daa15dc3ba8fab0d26303423580ce8eef074c0418c730b5a3052380c5eb0bc6187460a85770afa3eac606466b81b2187430f81ef03ea09a46004083810619ac3808a450eed29ce30e846b08de4432532d111019d29161a88c17046608dc17382ab036a019c61c910f03ea0c84867835c8eef020c3bb8c3e946f15f46424777810619ac06a8237187a2db461c476d83aa30fa2ecc7770eda1762380c37b0cd6020c380496783ea0c844a5c26b04a91c0606a8237059630e2353c3f9094519ae0418c348837186c30f911306920d5455143e98c36187c5228ac706b229d2111c50114e5020e20d83e90446020c33582e50dfa31ba335c08308360fa411181d518fa259c852866b06a2306c0b080ef036a0384033861b0c3a24bc49486ad032e1d8c5d8869716aa033c63382a91625020e1f4841b044604f4070861b0c3a31ac83a85c301051a361d283ce844707540778351036a038406c80670c3a1a3435387010d861b143b787630cd21aac34b894b046e088c1108c1f194a023408780cf003611a41ce90269297058407781b501c2019c0018005007e052411b8223194a033c25c846308d2428c64e47018d4e1a340b080ef036a07b438086ad0ec61a5c0ea80ef06a206d403382370446307c652808d0a4a033c650906121ca32a2380c1b501de05840f6861b0d4e07541a88067046e307c652810f029213dc89646cd80c204c2353c68d05ca075437e8cb50d4e08cc62c46a786a23084046816101de06d407080d900ce280c5038c8303ca405c15286c5019e1d8c231846908da1a2c8618cae8d1b0d4411b868d183e30841c48a368d1b06d411b816100ce043c49789290d5a064c0cb8763146e1b34119868d07122edc1078c5887d3106c0b080ef06a206d403383e9129608dc3808c231932043c49789290d4e064c0cb8773177219ec03d820f0086316a380c94b07d208cc11b813d0bda178c187841b06a203842f5861b0c3a1c0427c8c1f1832280c2e18c2f1fee3eac2bb89638b5a29ba380c1b502c203bc155823301c2019c312861b0c421874046810f125e24a435686ab0ec61dbc51b86970e020e5c067835d0b860c840ba86d70b5e29924a5c3e9027a0d440eb841b02c206d40338c1b18e2043c497894b12521aac5d88193032a1dbc5ea87011fda258c63382a70e130c841ae43e9827a0d440eb85ed0bc60c3c20d816101de019c1f48c1b18e2252c5d88bcd032606545ea8fed12c61c241a88c1b18e2319c19086250c36188430f8397159229e463985ad18fd31ce07090dc92c72d5413f8962979b252c5d883511836058407781b501b2187430f867f0642319c1348b5503f2258e8718c6a92970d4460d808d0836058407781b501b2187430f819703ca19fc36283210ec6319c345826504d600fc0524709811a06d4070861b0c3a2d541078c67189e0a9c19081f30cfe06545ea8fed04d609542e186d518fe1dd48588a5e8cff043c0468b3302f50fa61a8816101de06d403386250c420b9c1f48193035e252c0f283970d861dbc33f807b01aa010c8128c5a87d30b9c5ee813d07d1106e09e861b0c3e0dec20d82e506e6258c173894b17ba0fa65e683e9007e010c5dc8c5b041e1c221f4c3511846043c046813d03ae058407780e101ba0364033861b0c42187403d867b0ee6198400d839d0866143c65e853d07420e8c65c8cbb07ea0fa25e6c3511846043c046813d03ae058407780e101b2019c30d861d18e601ec33d87730cc2006c1ce84330a1e32f428d8bcc98e7035406c803d007e01145dc8b9f19712f361a88c23011a03bc0da806700f619ec33f87730ede1984361801b03ce0e845e68cb897bb036430e861f03de07d487b4bcd81aa03640ca819717be2ee402d8b9f889a02ea4a5c16101de06d40c98b9f03ce1b0c3b7867f12952e7e1a8861f0c360b941b9813d11fa075a4a5c62506a206bc0c9861f0c360b941b982e7184604f40eb84f502c203bc033807b008608dc4a5903a9667186c35a87750d82295647e81e692c70dec30f861b08360b941b9816118e20d241aa892c88370dec0b080ef06a206d406a8067083628dc60d808d125e1a9c35687730ec61a1434b8b33019e29546278043047a31ac63782c3173e09ac4b18bb094ab0d4460d808d06f603bc06a82b518d6083c1618bb104d6291e01f8962946f0d4406a8237146e0b2c60f4a37836a08dc0b08067125e1ab43b186cd107e08cc3464963832e029236bcc9314063192346cc5503ea0a94112441b86f60d4431281af08361b5c046862506a206bc0338161036a) (ReplayFast.packedGroup 6 0x1a443b987330d7e038406c861d191a30dc33f8c9109be1494645848f229310d42174be386a2020c5059045225206d40338c73203e033c34987750daa1ad406a80d90326139c8a48bd122a60c848a38181002a043412a8be304d6017c05c5153986e06545eb514989ce0d440418a0b208a44a40da806718e6407c06786930eea1ad48a983210302005c8a4515383262e7c1a880831416411489481b500ce31cc80f80cf0d221dcc399867b0dea035406c8c8d186e065c5d9820f00b602ec62884350086123c0ed807aa2a3057403d514d886a123a89bc15d0291252e0f9894aa0d3019c0b08148973f0d440418a0b208a44a40da806718e6407c06786970ec61d2c34a876f0d561a443b986bf226e45048a68c93191630dc89c8b9f0cfe41a46484b9f87461a443b987150dea020c50580d501b2064c0ca820f17ae314402d8043173e02ec643914f886a0eea8a6cc73226e45041a880831416411489481b500ce407c06786930eea1b54190914f04aa09ac8a6514f98e644dc8a0832106a2020c5059045225206d4033901f019e1a5c3b187030dea035406e81ef1416407c11482e521720d728a6c6f522970354163514986a2020c5059045225206d40338c73203e41fa8a3c067019e1a543b78723073e0f728a2c37b05852a5e30d861f15462a5c26f9143897230328a0c08314160d4489fc4f9227b3fdc617513b8afa10a25cfc0d501b22e7a33fc3510106282c60e81b500ce19fa89cc083141630dc1a88c1d036a019c3128bb3035e065c4de8c910cff074c6008161125e19fc1a481e4937b186c31b84df1379407e153901ea26f44a463983510106282c82281b501c20364033861d086644e464982af226d44e689483510106282c82281b500ce0a9c89bc0cf226b1a543b78723225f0e7480e512d82662f42895c2e5045144a663983d90106282c1a881b508de11b42309071185e324c3798cdf19ba3e6466181d317860c846268c15032e44860b0867ea23b10cc64551198eda312a88bd0371969444e81b8c06a22342ac39b502780ce058481346f581060d440da80e100ce090c60f86f5193207440ea800d1872300c652910702c2043c64d846d204f12e40a48f9f07c11bd612180e10c36187481390610de9409e0418a0b048632041a88c1f0642038430e861f204e326c7d58c9d220e32a4886c57d21cd441e30d861d223144161538321002e00640c0842104b5409e1a88083141641141218c81054e06d403380cf0d2a1dbc39180e101b218741ee839d0746409a87fc4b90c6e2a5a87dc4e702f543de7d58cd6a1cf137454f50cf897242b2861c083141632141a8904501c20364033861d008607cc00d8257073a15f487d50a582c224a2842c161125d41c68428cd108ce33627f5ccc103a63022663c691019d273e1be8321139d217e89982a11909020e070861b0c3a170c041419986422a62041c08303a20664335c66b055a0abc638466b98fe0aac661419990be020c0e8866b01b2187430f819918fe31346618cdf198e324c13481f904663192663c351185e02340da80671fd6033c34987750daa1ad407080d501b2187419081f504aa09ac7f7817b02fe005c00284df19b23eac2178cd1086a42445e18f99205633720ccc85f0106074433583510c3a066463e8cc1185a331c648832120e211ac23786678cce335a838ccc7192207d41a88c2d011a06d407080d900ce187406786930d2a1dd43b786d50e46096c2be8cd71f5610cc8838cce998f036430e861f04d2291e0fc823318c5066642f808303a206d403386250c3618842388a47072e0664838808d019e1a543b78723198e430c61a8c7118ee31ac31b90a4a18708dc62ac23318a942961be84df158d41c61a883568333291c1a8819906ad291e238885f06a206d407080d900ce187452384f9183641c48228ff7019e3eac2198695184e0e743b790758e460f72838c35120b3280c1198c18948f06645238c350466443a523c47110be06d4033808d019e1a543b787230332331c34b87630e961a443b98685010607441a880d90c3a187c82c9071214a18dc83a84df191609945aa826b148e2ef2852c08d01b2187430f8c8504ca2d541358a47177141d60da80e101aa141c28d85230a4a41d46448c8f0d4e323283ac3510c4a186c5aa8a03035e26f40cb8233175d41c6312861b18e231dc633863709be2d540d78bb1032e26f282cc47110be06d4033808d019e1a543b787230332331c34b87630e96020c0e885eb0bc60f642bb905918e231dc834c63709be147c283505988e206d4033808d019e1a443b9868501b2187430f901704ca2d54501826b0466291c5d750178c363214645863709be2d7a663c0e101b2019c30e861f082610cc01c839d04d20f74862419988e2217c0da8067011a033c34a876f0e461a4c3ba872b0d6a1a443b986850106074407080d90bd6178c30e81991f5610cc2bb839d198e12247cc9017203a2eec0cb90c2a03b019c1ee501780ce405a663c0d901c2187404181d108e206d4033808d019e1a4c3ba86b50e560664219839d1f561a543b78723198e405e1ee8c42998f020c30e80d901c2074423881b500ce023406786930eea1ad43958199085e10d434887730e66186c30f8cc70c6e0c845554cc7997e14942474199811a11c40da8701179a32f426f857d0331)) (q (ReplayFast.packedGroup 6 0x282c641511f8d2e1d8c3a586930eea1cac36a86b5208a06d407080d50c3a447c0bf817d002e449c1908cbb19863eac89d8cbca24f1a5c3b1874b0d261dd43958c851912431461b8c911926108c31b84350a0e146c2928523191a323c1fc849ca23f06d406a80d90c3a064c8898fef223e32ec61f8fab032a065c65e8bdf177215f402d8427086a02ea88fc61b0c3a187c190894b15462a7c7d5911b8c6e3f6a7f7cc4d19863fbc190826b0302005412a51138c36321461b8c91192618dc28381db12b1411e34d80ce94e7304c26f8c0c94ab337c26f8c96925b05c404181b501c2187449681d503a6139c80c8a55208e27347d5910721e60c84599912114e52cce60a846b181927360e981d502e20d440418a0b208a06d46218c0b139a05845995047941632248838feca033406415382a91976441c6615019941632146449107203d2956273892d03a607540b883510106282c82281b501c2019c30e80cf0d261dd435a86d5139a3eac883867f14aa05ec00a810f04b6411c60a4a55925a139c33f86910ee61afc0ea84f5036a186c1908a548cff1a543b786ab0d221dcc35f81d50106282c642867f186d27366058c891976043c4e64a7394e631327ffc76f0cd13fb6862846b19253fa680f915c9297064c6218195032e2f945dd820f1fda252c62e4c6386a2020c5059045036a019c06786950ede1aac34887730d7e05c437a8c85218a324c89c820f223524b60b883510106282c82281b500ce186c30f875f218624b40eb91130de60aa406786910d2a1dcc3b786bf0d56318c7f48c131ffe312a7f4cc630106282c0b8875f06a224b40eb91130de60aa48619045036a187426f90191f5631147f48c0ca03305c41a88083141641140da8c4318163fa60b0901898c70d440418a0b208a05c486181b500ce1d7c49681d722261bcc15480cf0d261dd436a861d032605d46318fe9199d318e0ba819306a2020c50590450dea05c486181b500ce1d7c49681d722261bcc15480cf0d2a1dbc35587230d261dd436a861d09be447c7d58c45181a06540cb8be7177a083c7f6826b18c5447e26f817302ea06d4070861b0c42187c6218c0b199641a40cb90a309ee1404244853b1549444e37a808306a2075c81b817101c2441c656492d810605c48618a0b0ebe0d4482281b500ce18740e88b9f06420a9c067892d0d261dd435a86d518e605ec00a825504b609ac8898ccf19be3eac7ed511386a2020c5059045036a019c06786970ec61c0c0b886f501aa137c64b8637228a0d7a861c0e10c3a437488a8ccf224e43da496c1930106282c0b8875f03a22e7c153832106a241140da80670c3a033c34986970eea1d8c36a870318e624b46678cdf1fd3312c7d58195032e335c5f78bc10afa3fb41358258925b2e7c15383210c3a137c64b863706be24b46218fab0e0124b630d861f03b224b264bc61d1fd12e7e30e8cbb19823eac26f8cbc8ebf431426f8c9082e30d440418a0b208a06d40338c73225205c46178c1d226a0aa406741718ebe31cc0418a0b0c3a187c0b88b9f153e325c0ea8c85198645542be8cbc992f05c430e861f173e2a7c30d8aa3192e31cc1a881d70b5a1bca5cfc171192e1d7c0da8b9f218607543b691211811430e64b912918e60d440418a0b208a06d403381d70de6430c06782a922b6043c60050c3a2ae2e7e64b912918e605cc5cf81d522b6430a0b8c171192e1d7c8948c7306a2020c5059045036a019c8ac9113019e457c30d861d03ae447c3795113992e1d7c37a83510106282c82281b50d261dd435a817d021e444c604515982e2325c3af912918e60d440418a0b208a06d4033817922b2033c8ad915f83aa457664282a91985456e0418a0b06a206d407080d900ce18740eb86f3055230dc6008c910972137c8348c8b0d5a10cc3b1839d0e4a0f6a8acc75f036a186c34887730d7e455c27a81d514ab1db47f5816114a9455e34a876f0d561a443b986bf192e1bd40418351036a019c30d861f03ae40dc61e91571fff05840f28fff125d455e64b912901c2036430e8c1309be2f8c6064c978ebe44a463983510106282c82281b500ce04f40e88feb190a330c15480cf0d261dd43959155192e32f28aac3510106282c8229129036a019c3af8c731986321415480cf01c2036430e8be282e305d40b88b9f03aa31cc5cf86f303a2020c505861b0c3a430c88fc2a91802324425c8b390b662cf2861cb9f03a21bd4041903722520d445059045036a019c06786950ede1aac61e8c0720d212e465a4b9f83261d7c8948c730dea0d440418a0b208a06d40338c85198630fc1548195032e033c5ef8bb90d26083c7f6877518b609ac33286d521851d7e8948c7306a2020c5059045036a019c80f80cf173e44d2284d0450c36187c2848aa30302043c3af4509a07e0c846008c910c6e12e42844c6386a2020c505904504aa09640f98c6518c615f488f5135a25231cc07080d90c3a45045f1d13508652e7e5cf83510106282c8229129036a019c639901f019e1a5c3b1874b0d2a1dbc35586910ee61afc5f191571926323461b91550cfe324431b85250a0d455e5f183510106282c8229129036a019c639901f019e1a4c3ba86d50d6a1bd406a832102f6005412a826b058d45565f18b9f06a2020c5059045225206d40338c73203e033c34a876f0d56) (q (ReplayFast.packedGroup 6 0x1a140ab8ca50b9a336c7cc847322922f020abc61d1f56337c667846f0552019c06786950ede1c8c36581570d2e1d8c38186930eea1b5480e82a9013218741ce80190866096c06b85ad06bd055e66f82a90106019c2f585e30c3e31f42bb81f5044a217417282e702ae304a8b5c4db22ca45ac648516d846e32928b5c099148d45a62f585e30c3a187c8b3c5771551459626d84dd19ad445e63e9117001940ae041861b0c3e40ac1ba4419a242029420c817382e6006a8a4c26f2291453604c80670c3a40741f0839d09ee45342185149a29244828b1c9cd188d2d0e5a18c6ea2c332ec1ba838919594566041861b0c3e31c48ac8374a2bf0b941bc49cd813218744e6515d874e456e07e845a939b11cc08289cd086545661c48c6ea2af18742d6908b02ea2712661c6f31985451630d89c6a2833f6463f435f9416407c85c835ea27317346405121807e02a288ec0ef188919a634b87630e0611d466580df19b20aa40e183210c6e0d8c33482e502ad43fe06b82ca955717ac2f1861b0c3e15dc55550c38b9a3272552ccd30c36188430f853b188a149455243518c3a187c1a850a3846e32bc1c48c9c882f105c81ec47f21b9105e8728416a04f329411b8c7c882f186c30e84170b853fb622f80670cc70e8c1ee4417882e335c66d80db0906333c7f68cc1148e3244813866320a5409e30f80830c360de420b8cd70746117c033902707b940ae1c48cb4a04f0b9466b845f01e6023403387230e4a1dbc3b186950d5a033c1528c7d05fe312c8428a729fdb105c2418ccf0746036c22f80f3011a019c0e08a4719220a9c83f4a478c3a187c5234c6381e2039c5da4a97990208dc6334a89846e3282543cc9d0eef08dc63b44178c36187486d861b0c3a170c3bb841709be188430f848308fe332c5438a73152e12e427d853b1525105e30d861d21b6186c30e8c41082e0a9c63184df03861ddc04680670c3618745398cd3021e03cc23180cf0d221a4c34a87730eea1dbc39986b50daa1c8c0bd85c319a6118c07980db01ae120c6658c331512095220bc4df0c3a24b420b809908fe00b42194c638c36187486d8c629fcb09bc4e74c6380e21ddc30d861d082e0a9c620861b0c3a170c04684df19a603cc0e1806708c6033c34a876f0e461a4c3ba86d50d6a1a443b9873300e2020c06d80d70906332c6198255151205ec08481529867019c00c83dc9513064c311826b151202e405f805f08a52a2666984630c36188c30f8457177a028c54484fb091d105e26f892d1666105c862477782ea05e461987771826020c30d861f18c633041bc837505ca0dec8528c4a939b00b407147778c3a1ddc4e64fbf986e4314600846d204d27364e684df186605e40ba80830c36187c5398cbd06f20dd4172837b214a31124e6c4df0c3a187c19089cd0056009c01680df04d24472619cc3318c63304331c6631969318e30e861f0642324404b8a47996e09a45238c7c988311fc2e14c3380e2273430e84df150e1dde23f8776950f32f43318cae939b137c30e861f064227343af8097196e09a40fc8a871667187c04b861d04d200e423f8432950f05c463b49cd8642186c30e90db082f137c04186230c3a187c496809908fe10bc219843500720e741d3845b013627345438269082d2a1e04680f32055273630e861f0542038c13480fd190124b630e861f19160d4604b8cb704d231dc0fc81718466317a041c61b0c3a03841a8817101ce03cc0418bab18563e642e191408e03337c25c8c148deb186c6428c011922324c25c8637167919fe5e08f9919b519c630d861f21fd19a666c8cd70c6e2a5a20bcc911766323426f8f991915020e0b880f101de020c61c8417206e30f220bc17101de039c5d680f3188e3e646228083141630dc6398c4d0afa187430f8c3f082e0c841d08a9f188210642268a86882f05c407780e7175a03cc6238f99188a020c5058c3718e631342be80f11872030c1a89045187e1c041908c4b03a62fdc0878417186607dc1438fbe882f019c02181f30ce2096a0b8c08306a2038430e8171082e309c7d591072281105e496817106a2020c5059045036a0384033861b0c3a187c86181d503a640646398417139a3eac334867f0d6a1dd434980cf166643cc1908aa3153e44842d88c4c8cff05f40bf810f06423022334c0e1010605c40ea901906a2282c82281b500ce3fb433f80ce882f31cc86181d303aa24b40b883510106282c82281b501c2019c30d861d0c3e064c63186f512963eac59990f3021e0c845518a9f030216c435b8c4d192e1dbc0cb816108be105c33486ab178624bc66e8a83207a3f924a5ccd1188641c4232819721451bd60c98c6318e6038404181712186075480c81d3125a1bd41a88a0b208a06d406a80670c3a033c34886930ee61dd433d86b50daa1cac7f7894b1f5644e40878181064230fc65e8161228a44ea89ccc09181a44d6882913a929732ec190894a98c731cc070808302e2430c0ea901914163fb463150c38106282c8618c7301c205c480c86f305521bd488fd0371905430e63980830dea05c4861892d06a2282c82281b500ce033c88f903703a21bcc89c9135187a18747d583510106282c82281b500ce033c34987750e561a443b9867b125a301c0b09155227632ba8aac067228b002403d513982e232b289ac0832253) (ReplayFast.packedGroup 6 0x250623083d921ba1a543b787230d261dd435a86910ee619ec0e085e30bd615dc30e8941013244bc21949418912188429d8461128240720ccc4890c4214ec0b9861f19be313436b8525033125060b9808d00ce002400b83a300f605f462281db169914261ec81730bd6178c30d861d0a12330463881c3128244866618bfb8aee27565af85ad16b525062308173011a019c23f8cbd07463fb4496c7210e461dd43b7872b0d2a108c067843b054a1c9e5dc8b5519091426230808d00ce0704393866b019e1a4c3ba86b5125a142406f817301062752284c08d0382019c06786970ec61d2c34987750d6a036c0b9816f0a12291c50184b917f608cc5ff492d8d2a1dbc391846100ce0f82393c1c101be036c230808d0106019c30e861f0e4e460406782a7055631f463384b904d22ffc01a81528e4f11fc0e080db08c20234033861d0c3e460c06782a7055624b463383a316aa09941ed8bb104d61c9c21d89412241460e03386930d2a1dd43b786b50e4605e41ed518188fe118434986950eea1dbc35a872302f240728a9c0df13ab054c20bc1c101b6023430e861f006a04240888269030205f4190915282f307040b9808d002e0e8c0c08321125905ce041861b0c3e105c4ea817301ca03bc07880e701e630fc61c8bad06ea024c623838908ee05e28bfd0dd198545c60679063029105ce20b861b010605cc28c5161819e1a4434a87730ede19ec391807b00120f6a8afc16f0c36187c0db909f187e456617f8378a187187420cc099086505e680780e282e7275420b8481090a330c0b9917902f2173464d41798106186c30f89d5082e12048b0817393aa105c242847702e632fc0bc8ca1001a08dc63c41798106186c30f89d5082e11dc0b98cbf06ea0e24659417393aa105c2428cc302f205cc00685cd193105ce20b848502f227546618173055211f4240845d011a019c2f585e30aee2a1c12c90c3019d096634a876f0e463fb20bcc9d5082e11f420c8179197a40dc657417982f2275420b8485198605cc15480d7011a15f47f68721058e1dd413586d504b105e620c841708fa2754041861b0c3e05d40bc84dd197a0de41ba82e505fe0dec88fcc45214a303220cc9d5082e05cc23e80830c36187c20c911f197a0dd41c48caea23f105c24285e3090217ac2bb89d51986187430f91768833275420b8485198605cc154847d08ba023404180670c36187c0bb80cf0d2a1dbc39186cb22b207d47f6822522be32f20b9c417090a27540b98419141600346424419882e121423b817313aa330c23e848108ba17ac2f1857722721064861c17721151066542841921852a1615182ad18d505ce4ea81731416447c642417393aa105c2428cc3090217ac2f1857702e6422a343c623013610ec22b861f150905ce4ea841708ba0234041861b0c3e05dc0ba91710d0e05cc5aa8c8506ea0e24641417393aa105c2428cc308fa11745d98173176145c64ea8417090a330c23e845d191631dc0b9c2ad02e51a1e01f843b014e1a1c3ba87351fb1275620b808313aa03bc8b89093188545f6173857d148145e623b8481199945c64ea80ef01ce03cc5d6809301e230e48ba832101ca020c8b8917b22f23e64623517b80e6038a8b8c41708fa45c28bcc3d90bd6178c30e861f21ba15dc6228c4d22ef15f4554516b99a633742be916aa2eb30dc5aa8baca2e72efc5aa8c8ca2e32754079841708ee1374669516b87b245a24eac4170c36020c81689d4a2b7026430e8433074e00b42178623139a456c07149d5882e020c30d89d508ba14625d7c37d14ed275620b80830c3627545d750fb8a3230ce240848519a1275620b80830c36275428c4a898d6a023400b90fa93ab2a24153808d0382019c06786930eea1b544ea84dd0d2a1dbc3918321082e11dc6698c3304aa09ac86180d7058d275620b861b0c3a275454482a7011a070403380cf0d2a1dbc39184171fda45aa4eac9d519b145ae041861b0a32452623b848519b93f6630d88fd091d2a2620b8a890c36020c8164a89882e020c33f91491fb20abc0e08417011a020c033861b019e1a543b787231512282c645916b22db45b48b75139a27232328b7c08320dd45b650584771fda3232544cfd9055e070420b80830c3645940b98a89175f13747e48cca95130abc0e08a870833023403380cf0746106404b86930eea199404680670c3a187c1348023006a07bc0fc8c4f0086006c086813717a9106603380cf0d2a1dbc39180830c363fb428c8477151105ce04b808d00ce033c20b80830c3a187c5018b5504ca09a413581ef02e6424c66586930eea199434887730d0a02340338c5d1776010c20c4173811a019c06786930eea199434887730d0a2ebc021823318ee2ec41d18172975f1a4c3ba86650d221dcc342808d00ce317c5d783a3007e05ce0b980a4a2cb0abc04681c100ce033c34a876f0e46020c30d8c8b22ca45ae7e48c88a2cb020c30d8fed191a11dc28c4fd9882e19fc7ec5149a12641c27eccc93012e32dc63f8fd90daf324c04b8cb718fe08cc36b5117a22e332c22f90e51999445e233846121ca334a42ec2a1055631aa33fc61b0106136e2428518882f105c26d916522d6055c660835fa22e40ac8b6415786be02340e0832102ad0d7e07380f30cfd055e66f82a90c3a3eac667846f0132019c06786910ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x9441ad8c8482ab1a543b787230d261dd435a8fed203a05e465e40bf810602fc0aa845d02e24374379911508de11ac84c89cd20e2424c66b417188ba11848378c8e82ab02fc0b9815502e24374379861f0106186c1ba8389201e18744658cad19663eac0828caf01c6025c467857d1905232e0b88155017e187c041861b06ea0e2480781730bd6178c1ec90dd0aee32cc465810501c505c60aa80bf010641bc30d83470c3a05c451bc5c3198505c650384890c4214ec0b8902a940f020c30d861f06ea0e2461e417182e6186c30e85251989055605f80830c36187c1ba838902aa06dc61e415582e202fc379861f0106186c1ba838918de020c30d80bf0c3e0dd41c4837b011a019c15680cf0d2208cc3b98c3d18b21afc0aa8a0703c905c6041861b017e187c1ba838908f232cc05f848511aa120c30f80830c360dd41c48171195923560e181b7189505c605f861f0106186c1ba838918de02fc23f861f0106186c1ba8389011a05c41528caf07463fb430f80830c360dd41c48173011a1c843ba872b084610ec6418b55176d05c6041861b0c3e0de41728067019e1a543b787230d96407400c8224817f05c405f8cbf020a05cc041861d11aa4374661899d197601d47d589d5997a038c30e8097146e233a4ceccc30bd6178c30d861d07b22fea46ac171017e32fc0b985eb0bc6186c30e847508f2448205fc1730106186c05f845d0a3223524a5c45d0c36020c28a817302de189430e9071199a02642178f99092a06bc4a5899c91ab1874284911519be11bc23590f72311142622e90dc817f02fc0b8916f02e617ac2f1861b0c3a12042428bfb229102fe0b881730106186c28490dd017e31f463c8c7f0c6e041446a835191ae038a05fc1c1011a019c0b8850921ba19ac06781730c36187430f89d507b23eac05f835106422a7c88d8aa286a318747d583d900ea020c8c8907706a243128c8ccdb192246360828c5ca0ef01d40b980830c3618dc46b80e302de189408280fd22e6311c0d789bd832e26f27f7c56f07e102fe0e0808d00ce033c34987750e561b5435a81730c3e337436b8c97020a0c840fa91050846215c0bf8255086a028c0c9826b017e2f0a4eac66b02e205cc2f585e30c3618742bb89d50d261dd436a86b5038205cc0468cdd0dae041419089419fde05fa284c17102e6186c30f85090cd641dc4a0847519b631e466e863715460c846468a030466318283bc1730bd6178c30d83d90aee41dc63e912f18fd41de0e0808d00ce033c34a876f0d96036c0b9861b0c3a187c8c68a9d16be0c841ac8637192241dc112518d8382023403380cf0d261dd439586d50d6a05cc0418cdf19ba1b5c23986690642462e882918782fe460e27984228a1307040b88173011a020c033847f08f2120c6698cdb18f2333415580cf0d261a543ba876f0d6a1c8c8399153181d05c6284817108ba45ba0b8c1710a12020c30d851902e60234240848508fa32ec6618cbd07463fb45dd91658e423f663ba872a82e305c422e846108ca117c86e8c9682e31424041861b02e2146262ec09701c5259e04c842e82e307042848173011a019c240848508fa19ac06786910d261dcc3ba87330e5605c463a8c7718fe0e8c8c18fd882e302340e08067019e1a4c3ba872b0daa1ad42f184850bd612042bb847d02e605c4665896718ba108a0b8c1730c3e05c4523c321153905c604681c100ce033c34a876f0e461b5c8b28a031fda05c2284c509191e291c887c23b18e1323e30e846308be199a523c1c1148e14240b9808d00ce437433580cf0d2e1d8c3a59189230e02340e08067019e18747d586930eea1cac0b9808d0c36187c8878c8f06422a8c0cc913b2319323e30e8fab0d2e1d8c3a586930eea1cac0e08173011a186c36b918b0c6e141c5788521191e0d442468422991f4314647842307ea10dc64351898bd6178c30d8ccf19a215dc8974a478a1205cc04680670c3a036c22e8a47198232ec0e18fab090632f43358cc3019e1a4434987730eea1a143958bbb00124624642918f8afa10e421351898c3a187c5aa8265177209ac21d80a8977744ec2118c8508762d545dc4a4788ba14240b9808d00ce07045dd866b019e1a5c3b1874b1282291c8c4518d8c6e335a8c5ccd71922108c5aa843b1781461634987750daa1ad40e0808d192e1b5c8829184a313070422e918798fa31fc31b85070a4a30d2523c61d1f561a4c3ba872b02e6186c8879185148e18dc57883e716bd291e22e80db02e6023452351858d261dd439586b50382117406b80db02e6023464b86d708460c8421a8437087605fc6648bc30326017c05d4a47948e335c89d8c90a21f1a4c3ba86b50d221dcc33d81c102e602340338009002e01ec0c0817d04660c8436b84890c36188430e853b221e076c662cb530b5a2d3a4a0c1730c36187c6678c7519a218dc551832112812eee0e0845d01b6023430e861f08fe120c6658c750556033c34886930ee61dd434286b50daa1cac4b38423001244146448b5504ca2eec13580a892cf0aac06b80db011a10d421b843b198a2eec5aa805f1912259c05e4c5d838202348828941991208cc5018c5c8a1305cc2f585e30c3618741ec850921ba15dc4a089d51985250628490dd0cd611840468067038225040675183a27610ec8c0cc6716aa2ec2897c63716bd) (ReplayFast.packedGroup 6 0x44cc0aac155019d02fe0b980830c36187405f80731416055c22e81790cd243744978cc308d60d4408280e311ae16c4467492fa22a05cc0418b131253424c4a5466982f211741ec846706a2273486e907086a3456c669417988ba1184232845f192e441c8ad8cca82af02fc041892f02f202fc505807302e602340b7808300ce189430d861d0c3e055c1a8837506f20dec17282ff13aa437437989290552033c34a876f0d5619a408289cd01c6024c46781af0afa1f7c6228197177924a60418c8d186e30040828161021e038c4948093032e2eca4eac08d00ce16cc36b82a9019e1a543b786ab0cd211d4603466980ce311c8428c0e86a3055c0bc80bf141601cc0b9808306be43744ea8b350cd20d424eaccbf198604144e689d48cd3187c1908bbb10ae19a21a8c61b192632146468637020a0d421afd17906be16cc36b8be317762c4a5f1ccbf08ea32ea5ddc61b0c3e0c8431b8aa28daf0d7c66e847519a116ce646847519110d7e23c84831999055e0b980830c36187c0ab837905ca1b5c86e86f317c616cc28c835e8daf055c05f80830c36187c1bc82ff05ca05e45058173011a019c36b86f317c616cc1af847708fa323466982a917752f8e0ab80bf0106186c30f837905fe05e45058173011a019c6078c01139a0aa46068bbb819e419c7ec86928b67023430d861d021e12e459c8b3d0b6642b236bc08d0c4218742428479146e14ec6468c0f18b2043c25c8b3904a242b20abc179017e282c0b9808d0106019c0ab90dd1fd2033c34987750e562eec5f1808d00ce02fc505817902ae43747f480cf00e605cc041861b0c3e1b5c1908aa310ae18dc334c0e3020a33720abc179017e282c04680670cd228dc7f480cf02ae32fc23b8cc082af1a4c3ba872b02f228dc05f8a0b02e60234655815708ee11f48a4906719a528de242847919b519a60bc80bf141605cc046808300ce28dc7f480cf0d261dd439586691777321465f8cc3139a419c65e4669811a019c06786930eea1cac35a84f502f205cc041861b0c3e1b5c1908aa3228e06040bf86371992005c66e8513230619a236bc6970ec61d2c34987750e5605e405f8a0b02e6023404186d7191a18dc4e6850719160e8c2758422946f023423f847919a632fc64683a3054e0c8406786930eea1ad4395918682f302fc0418179125f07048af41998a32232a0bcc199017e020c30d861f06f20bfc1729037068e05e4505861d125e28da0ccc179017e020c5dd819921ba2cd4660909319752cd650581730106186c28c8b138c3a187c6678c9119be3eac1908b1319ad0666046806702f202fc5dd9019019e1a4c3ba872b141605cc30e8b35033233125ddc179017e282c0b9808d0106019c5dd90dd1fd2033c34987750e562f8c6428cc320ce456c65e4be38d261dd439580bf1416020c30d851902af05cc0468cdf1922055c8338cd6977705e405f8a0b02e60234033861d166a3fa406786930eea1cac0cc8c851986419c65e809917c5066634b87630e9613d405f8a0b02e6186c30f8bbb03312cd60bc90dc912b10ec44a4179817e282c041861b0c3e05e41a38379206e457c17282ff166a2edc49786f2980f302c8428c42925f02340338c830552033c34a876f0d56301c497816118792ede2418cac96c7247c0f64b3582f202fc041861b0c3e0de417f837506f60d1c8af9037141605cc046806716c61bcc59a835f08fa2edc15480cf0d221a4c3b987750d7e1cac287851b20ce3114606816103d9419e1d1913aa0570f6c00b83a3029a30325dbc0bf206e44a259ac173011a019c27a8b350552033c34a876f0e46419c1f04b6382f202fc81b8485196a05e405f80830c36187c1bc82ff090a1224310853b068e457c5058173011a019c30e8b35176e033c62c825116c62d3c27e8b3898b3186c30f8aa3153213f45484bb788fe05e405f80830c36187c1bc82ff068e457c03386950ede1aac12c8c45181a058408784b902912cd624486210a7630dc600852509722cd20bccbb702f207044658481197505e65db80bf141605e47f48173011a019c30e80cf0d261dd43958c59198b321465d8cc31f56463c65e4c59817e282c0bc8fe9011a019c06786970ec61d2c5db81730c36187430f918518b232bc1908cb3953e16b45514caf992212046444c599416186c30f8bbb8c6e2a8c28383210a4a30da5dbc0bf01062eec0e081bf176e30225ddc0bf141605e47f48173011a019c0678c590d261dd43958caf1982330c23e8cbd07462eea657c0bf141605e47f4808d00ce033c34a876f0e461a4c3ba86b518b205cc65583210302005c80e4cab9416324423e86950ede1c8c505916d191531660bc80bf011a020c03380cf0d2a1dbc3918c59195e2ede5db8caa995f302425c83e098b3023403380cf0d261dd435a81730c36187c62c83211546451c0bf81810c6e33240c98109021a2fc4031813298b31a5c3b1874b02e61b5c31b851d8a3a141a5dbc07305e608a401a815882f302fc5058173011a019c242847f0906232c0bc8cbb1912332c19082a7019e1a4c3ba86b50daa1cac8c548cb8382070c660417189121884292853b02e105e623f8485017e282c046806702f205540678c3f054e30da0bcc489017e282c0b9808d00ce188429d8155019e05c42928cc1054e32420b8c61b0c3a187c54c8b53169e)) (q (ReplayFast.packedGroup 6 0x36c0bc82a7011e439404180670c3e033c34a876f0d5609645518421185628dc10e8191181e04240898b39897244dc5f54aa380f2020c033861f184e08740c88c0b006a04240898be502ba2a1e8958146884301e404180670c3e02fc6148cd7043a06446068109022612e489b8be684b305e404782a700f212140aa845d00ce033c34987750cca120c23f80db21ca1084543825919a51086047807909f2020c033861f184e31d4665819103ea10840848113003601045f24a8780f212140aa847f08ba036c041861f017e30a466b8c7706a308740c88c0d0212066617390ce82f3439403c80830c4a187c1a881991416323460e8179012a406c0c88113150e45ec54bc0fd03652a1e03c8c1d043a300430f8095010606440898bd702ba010427c806708fe1214241817319220724503c421129712e403d83db12531c7c33d415780f2020c30e861f1846321404a8156833343741a8807901b611fc2428483033207240b98155055609621a8c0e701e645ca12cc09108ba01e403380cf0d2a1dbc39180bf185628dc10e9073181d072603c80830c3a187c61381571911066603c80830c3a187c60d815718cd05ce03c80830c3a187c6148c8b02af41ac0c84155838a0724609821d185902fe033809104b101e605f80ef01e230e403c80bf01de281a03cc0bf01e203bc61c8173017e06640ab8155198603cc04180f101ce0d444e68cbd0afa187403c895482ab020c0b980bf01e2039c079815706a205544e6819901ca187430f8321153e215c8bd847712522eec7ed4929810605cc05f80f101ce03cc0ab835101ca055430f885722f611dc66f81730c3e29fc2498c5882ab055488748c78bd6178c30e857716b505560aa8199817e03c44638c631902024c0cc48c7817e039c07791748cd317ac2f1861b07b215dc4638b5f0c6e46421a8c61d0c3e328465f8cdd22e60c845dd8a9f19b615f4669847d06a1055e87281568b6340e43904157817e03cc07380f1194232fc8b98155864202fc0b9861f00f2248a05fc0bf02ae055433486f3001a19fc11b90b082ab055c05f81730c4a186c310861d0c3e24a4334867f02aa0c8454f8aa30b620e5c626841b86fa29d20aac1570cd244540aa861d21e6330c6608fab08de252a1f4c41b07d124a60ab8155017e020c33491150cfe2754237846b1252199e30e866693ab324c04b8cb7202119fe8308ca88cd314240abc243017e19a40ab8669068e055405f8ca10b5611e48bf466982aa02fc6508173011a019c64c81c10cfe32a415780cf0d261dd435a86d50e5619a464d89e113aa282c89a8c8093ab11d464c8ca902e645bc65286370c3617ac2f1856f16bd19a605f8c99038219fc0aa817313aa282c33449d59942275423b916e8cff02fc0aa90e5194119a63348c8082ab0554230846508be323c33f8c96950b0c841738a3a93c3187482f4155817e05544f0800d2026173405f815513c2055e006815693c327842e68155152e282c7f4808d00ce278454381c1019e1a4c3ba86d50d6a05bc5424a9793c2055454b4a85992640fc54249e1817e05540b989e1017e025c0ccccb718d6091c62a415582aa020c30d861f03320de459c90dd05de2eda59cc0bf16862ce486e4b439936120c86e419982aa02fc0b9808d00ce06645a18a0b21ba217c242847f0906232c6658cbb1912033c34987750d6a1b543959105087310e42114b438c3605540cc90d11673120c429c23718e9066605f8c9b0906441c0abc23b18d5055605f81730bd6178c30d861d07b2214c0aa800d17f6404a0aac1550106186c0cc88531672282c0b980bf02ad2ce605f885302aa05cc041861b0a32275454bc5cd202127561ec85e30bd615dc30d8c99195244bc652485382aa4372334c08d00ce02fc89980cf0d261dd435a824702e6020c30f8a0f10a60604084810f13a9055605f81730cd2282c0aa800d13c22a5c0e08a86952f05cc05f866914160554006815793c23fa40468067019e1a4c3ba86b50daa055c5428321150f17346614a8582e602340c08015057209524f0c61b0c3a187c5078cb31951055e64085cd1925055633480830c36187c242815511964564829415588fe12143348a0b017e05cc04180670c36187430f815506f20b9417782ff02ae278414e88d71672094454849e1811a019c06786950ede1c8c355902b196a2a5c8a148d7994a12e4601415787b232446458c010746278425c86b117920f6a0aac47f017e0234033815708fe19a450580bf011a019c6428c8105420552334c3d9017e05cc2f585e30c3a19a42bb8a850382070c66185cd194a235c23e8b5b0afa2a1a542c0bf0cd22a14046808300ce186c30f80cf17c61a543b786cb180e0de417290c11685301e05f866917c6091c1ec85e30bd615dc0b98c07046e31c463f83212115301e1ec85e30bd615dc30f8a0f15392a163358a8520252f8e05f866911ae17348a0492fa272324a334c0bf090a19a40e190268cd302fc49782470cd22cd682582a518d519a6041861b0c3e19a41ba847f152e428c63b4a97811a019c12cc259019d24be30f80db017e023430e8a9704d207e44978b35053e438a59ac0bf11ad27560a98c02925f11fc03380cf0d2a1dbc39188d7046e3fb463b48d798aa31aa334c47f017e19a463888cf846e3262334c0bf011a019c42e815482af) (q (ReplayFast.packedGroup 6 0x186c28c85e302f217ac1ec85770cd601ec03c808300ce186c30e81550dae02642198037073a3f346178c2d08de18dc1ee88ef0e461dbc34a80cf01ce09647cc8baa8daf05e403d80830dae16cc47649cd81de3132476c5e30bd60f642bb80790106186c6158c2f185a10840828637012e23b407146d782f201e40aa866b00f6020c2d980f307b241c403c80bf185116ce312861f152d108603c913e80f705e403c84f90106187403d851d02aa1084505901f139a1b5c2d9857d168a332c23a8cd2939b037c0bc8a0b166e087430f80db0106064401a81092036064c28e845d04520b945f789cd04b2336c6078c8d0972023c8564bef81ae01e427c82cb06f62cf45f7857d223d2fbe60a90a518992cf660090a5186d2cde03c84f9010630ac61789cd1fed108603c807b0a3a055406d817909f2020c30e861f0cd6108436b8b37043a064401a8109022609a42d9857d167a2d167d589cd19992cf60b9825908ea332a59bcc2b08ea309a28ec0db00f213e4041861d0c3e11dc8a4847d1856334c0c8857d006a09a464644218bc605e42f583d90aee01ec03c80830c3610844e68cdd1856336c10e8637181e12e45a2442180f205540bc866b01b613e404185ed0bc6187430f81c9043a064418780350212044c134817301de1084626857d188910862f185eb07b215dc28e8c90839301e427c8c2f183641647fb407b81b605e403c80830c3e01ec0e48155166e282c80f8421043a06440898a0b203e01e40aa80f308ba019c59e808f019e1a443b9867b0b9203cc0338c1517d72fc45f1c04122a12cf62e48c92966f01e403d81c902aa05e43358b368393036c03c84f9010630cc849847d039215f46654b3781e6117406d808300ce187430f8421043a064401a8109022609a40b984131f56431463a8c0b17ca023c173815d20b905ce22e807909f2019c0b9808f019e1a543b786ab154615f463b8c0d140e2f9a551c067182a2fc45038c7e82e7117406d806700ee05cc6338c0101220b9c0679063217d1086079845d01b601e427c80670c3a187c6138c2f1f563fdc6148a0316aa09940488c19175609ac06780430876423c054407b81b605e403c84f90106187430f8421043a064401a811304d2407c03d847d1522252e079845d01b6019c05f81730deb30345f38487811e01040ae8ff080f705e4210821d06b6037c30f80db0106064401a822905ca1874134901f01e6117403c806702aa121c37a808f019e1a4434a87730ede19ec39183dd0012246403d448789120f64243807902aa187c30e80db010610840c8803504d2407c0898109043a03cc22e80671296023c06786910d2a1dcc3b787330e461aac8a68c13217a2fba4a5c61f0c3a036c0418421032200d4134901f01e6117403c8155017e08740848fbf19210d6e30f861d01b6020c0c8803504d2044c084821d00f213e41ad847d12962a460e28c15181a29be2be8c009297407c4a54a0785ce42f24a5c0f308ba036c03380bf18ee05cc606894b17cd0d6e10e85ed0bc60c3c1ec85eb0aee187c30e80db0106064401a8269203e044c084803701e6122422e807900ce05542438431086a281c1ad86f5011e033c34887730e66123c30d8b5f09fa2cda503c07902aa407c0338c9118fa304c5f7894b83ea0b9c0ae905a86b70f642f185eb0aee407c07980670a3a023c1ad451d8c36324c6338c010c6e0b9c537442181e6117403c84f900ce30bc1578421141641147fb847d02aa30b406786370d221a5434b87730ede1d8c39987230e96453428e442180f230bc1ec84f90bd6178c30d85771836252c7fb847d185a1084897494b80f24162210c079185e0f642f185eb0aee0abc079848908ba019c30d8155090e30b431b88ef06b7033c34886950ee61dbc3998723229905e603c80830c4a187c872825902f2308c04a901b032200a4089842100f24404611861f012a020c0c8811317be0574876806708ba11fc2428483197a330465d83a3129505e630e861b02f2170a1a8c623012a024c04c8bab08ae2254614417982f2439412c80790106186c30f80db08ba11fc242815515460d446158a3719a608740c88091181e042425c8b3d15220d6c5034aa380f212140aa848308ba037c06d90e504b2020c033861f0392309c04782a7043a06440678c0b0212044c34a8be50ede0574355814715460b9c63a435180f212140aa847f08ba036c0bc90e504b2020c30d861f06a205cc6148cd7011e0a9c10e8191181a042425c8b3d1522281e1ac90ac86a30d445058079090a055422e80db21ca096404180670c3e281c10e81910212044c7f680bf0e4a0a9c3b18c9118022f5c3568b43897244da503c351141601e4242815508ba439412c8c1d054e02fa1a8c079090a055423f845d01b6439412c80830c3e281c63b81731852335c155808f06a1281e03c848502aa117406d80830c3a187c5038191006a09a45a182a7176f0aac6334b43a1ca096405f4a0780f212140aa845d21ca096460d82ab017d05e6872825900f2020c312861f02f2308c04a901b032200a4089842100f24404611861f012a020c0c8811317be057487684f900ce117423f8485090632f46608a0719752a5e04a901b032200a40898421952e038a0bcc61d0c36439412c81790b85096607780f3188d05e603c848502aa120c23f845d01be) (ReplayFast.packedGroup 6 0x24448728485016e14ec49089f31249142630d807909f218742108c1d04a243942e18c2b182e2fcc310861f090a120c616853b2262309a243c07b06b6020c30d861f06f20bbc1ba86250c420f6c1cd81798c3e02540418191021200d480d819300f6186c1bc82ff05ca0dd41bd8a0b00e6019c2d98919167a035c22e808f2042033c0bc8bf687b701ec1ad80830c36187c1bc82ef00f230821adc07b0bda178c05f8157043a217c0b9c841205e0e24185415781de01e460b40bf80f6020c2f685e30c36187430f80bf06ea0de41bd82e502ae025410e901b03220c2c0c9803502120e241348b351679055e30f807b0106186c1ba807918360a7c87c8c1e817f02fc03d807909f2055c2d786f282af142405fc7bd0c3e02540418191021200d480d8193043a01ec033861b0c3a0dd41bc826906f60b9448c8b3d011e033c34886950ee61dbc35f86ab03ca051c5fb407b80f2020c033861d0c3e01ec05f8c231932440404a821d0322217c01a80370212044c0b98cbd1f5610cc65d845d08fe11cc23e815704d23fa46618cc1011e071c24380ce82e701e405f91011846187c04a80830322044c5ef815d021200a401a807b10be13e4048817318e2282c642842f0afa330c0e48357038e276c660435780ce05e406741c988ba119c8838cba82f3019c34a876f0d562a1a0b9c07b119e02fe03d80790106186c05f817300e6282c217903d02f218747d58099082601e4041861f0392325c4f08c27032200dc21984730b9a33320e4c61d0132020c033861f06ae072480d819110be00dc0848113086610c422e847308fa0d6c1ed8487019e023c60087bb1921121e03386950ede1aac2e68c0f1672336a1edc067192630542438bf086b7064c03c84f90c36329460188d717b2320465486370ce201040ae808f049e27044fa80b71769072603c808300ce186c60f8bf3208a30bc078846f019e1a543b787230392430c1ce83db097214646164357810608740e490c3006e054a0e4c079185e307c239905682f340b40aa417380f6187405f8fab082605cc42989e082e701ec05f81730c3a026404185ed0bc6186c30f81c9043a0644187803708660d6c239847d181e31e466e8cdb05ce18dc25c8a6082e701e4041847f218600dc7e68356817f01e427c80bf02e6282c210821d152202fc0b98a0b0842187c04a80830322044c03d885f043a407c033861b02f230345f38c8b00820574047851d019e117488a86ad8a32335a28ec0671fcd05e605f81731416108430f809501060644089807b10be087480f80670c3602440bc80cf08ba11a42358fe282f301e427c8a0b11de019c34887730cf605e42be8be317ad05e634887730cf6019c5f5417382f201ec03c80830c36072410e8173038a05547e48c0a82e701ec0bc81730eee27820b9c0bf0cd601ec0e48095043a217c30f8083032200d4084811302e6147412386ad0cfe11ac4ea46ada1e209ac048861f012a020c0c881130212406c0c9885f043a019c06786910d2a1dcc3b786850d561ab411b9125014a2ec413f90e28d5b019c6018bd9140e31aa28ec6ad22de23b20bcc0bf00f601e427c851d1416108410e885f0dae2a44210861f012a020c0c88113043a407c1ec907100ce1c040bc86f5191505e6041861b0a32407c0338091019e1a443b986bf0cf601e427c821d11de187c04a80830322044c80d819308ee05e42be90e9189a22f61be81e48e03108430f8095010606440898109043a0f64838807909f2019c45e8091019e1a543b786ab11de252c2be8701226e2fc24a5c06717ae2d0c64848ef94de305245ec067191630345f38cd7011e057425c91708daf3274640857d1951147605f807b00f2072436b815511de0d6c28e46d780f602fc33581c90c3e025404181910226042401a821d10be186c0b98519017e19ac03d81c9012a087442f861f0106064401a8109022605cc1ec907100ce22f406786950ede1aac36b80bf00f619ac0e4821d0c3e025404181910212217c1ec9071046e252a45ec5e307b217ac2bb8091181a335c25c88bc9297327481d8c0311ae024485641738c3a187c1348172817f02fc86e47bd80f21ef2477c0790106186c28c815490bf03bc0788c388daf2ffc5ea90a9226d072603c8356817f01ec03c808300ce187430f80db01be117423c8485090609640aa80bf043a064401a8109022609a421781c91936332c6058be50122057406786950ede1aac11b8147225631d20e4c07b0c3e187406d8083017e064401a8269085e044c10e8079090a055423c81c8885f44cc42f8c808393252c1218ca082f309640338bd717c6300205fc079090a055423c82590906117460f8c291856309c15080be80f701e427c808300ce187430f817900f6308c8808cc3012a0644876803702262f7c0ae81c9011e0aa42be8cbd08661174239847d04b233040e38ff08393055c03dc1790106188c30e807b0392282c2d98b370842122404c842f086645748bd41c980f601e4041861d0c3e1b5c0e480991f5610cc6138037032107260bc807b010616cc0e446ad8c3e025404181910226042410e807909f2019c048846b0afa319c5eb8c0102ba0b9c0a386ad0ec61a5c06780ef186d23b603c81550c3e025404181910226042410e80671926337c551808f222a1ab43b18697139a033a36bc07b0106)))) (q (q (ReplayFast.packedGroup 6 0xb9c4778aa8882f0c8430e861f09ba2a7c51d857d18fe41e40fa82e717ee303c47780f714890f6e006861d0c3e2e0c5bb917d17450d4603d851d0bda178c03c830f0c3632146458c671802324c173819907b23f241a8435b80a602021a8c61b19221d7c31b8a66833317ac2f1857709ba298a03dc5ed0bc601e4187800d0c46439403d820b184630a45bc8c1b17e630ac037810105ce066424180e301260d6c1a8419998362fcc17389db184e30b425c84d914b901ee03c807b033201d41ec8483212643942f685e3061e188c1ed810101c6024c22b8417197a2e7c65f88951771105e30e861f064220ac42b8861109629cc20e82e718ed066687285ed0bc60c3c041904520f243744ed845d033232f46388cbb1982302465f83a30972137c1f18259125906664ed90dd21ca0c8422e90790c4214ec2438a730866043c63b8ccb19ae105c0cc44878c3e28ec62c8c7d05ce304a219c45d0c3e137c5398c7d189628dc08782e701ee28f406786930d2a1dd43b786b50d5605ec0ed814687b717b42f1830f001a187c5c18b77171e3df4542407ba1ca17b42f1830f001a188c30e8b85190a322c6338c0100de0404173807b0906038c0498845106e0d6e22b841d106101ee60089db1912324425c84df14b901e603c807b0a3a10cc243909307b20f6c080861d0cc632f461f8b9f198615f433383fb21120d6c4dc81971771199e6608c3f0c42187429d8cbf0a4a2d3a331d09307b214743318669179a199a334c3210c3a187c88646638642424c1ec81010c3e313452a84f907f642241ad898d0b67065c5e144f999be188427c44878bc617ac2bb83db020201c430e861f090e32f465d8cc3133a15f42d7caa902ea2714843807c890f186c190848719b22aac31b86ac890f186c28c84218642121c2f185eb0aee337c26f842089f314ec27c8cdc8a3b44f4105443380f201ec22e8083208a17ac2f1861f06be424c23b90790aee10cc65e8ccb082e0c840678a9d0d261a543ba876f151241d2219c07b208a01e41af909320f211dc27a845d010610cc65d82590a130e8c83f4433a0f2117406b861d0c3e0c8421984dd153e15f462680f7019e1a4c3ba86b50daa2502219d16b21310d7e21983d908ea0d7c65e8cd719b20c8431b8aa486bf188429d835f19821374589435f8c3a137c1af84f9187e330c292857d169d13e630f832117762a642928c4c886710cc65e8cd719b20c8431b8aaa886710cc6608cdf0642121e2be91688867178c2f5857709be1084463857d1985108630f8a4687b700342f585e30c3a187c5c78b9717460c842be8a9f1efa424c8b3407ba1ca020c1ed8c2b182e03dc03d90dc87b7437487280790106121403d8259082e0f6c62580f7146d105e66980f718890f6e19086210a76137c62c4259997e03dc61f4179801a2df407b8b9a82a3324c2f585e302f101e66458151192611ac633806b001a2e140808c1d00e2020c8228c3700f2096406780e91fe62eca1adc053020201c404042598c36146434b87630e961a4c3ba86b5186e324c235800d170a04046428c910c6e137c28391130a4a05f43348017224d01e661b8c8b192611ac633806b010617ac2f18079019e03dc646847708ea32440bcc577202d01e6649846b18ce01ac34a876f0e4601e43318cae810f016404340798d261dd435a8079190905460068b85020201c40a880e3005e054a0a8cc8b21ca323422f8c6700d600345c28083208a12142418151019e03b45d9815780a640320a8cc8b19120e8c60e8c9109be117c0068b85208a1a4c3ba872b084610dc21d8c8717660164806408381060a9c1528c7081072edc642407b890641e4242845d208a033c34986950d2e1dd43b787630d6a1b2c381807b010643fa05fc4df1969020e24280d700e2003404182e5017e05445bc40bf81ae01c400680bf171e054603e802102a102fe06b8071001a0544010841700fa3df2041c37b090641e404187092182306a041c48320f24304638407b8d261dd435a8c8519163074648807989be454a006c61b0c3e020c03d80bf02f20dd41bc837b05ca0bfc03c800d213e055c23e85b2801b01e40bc800d00f501e603d81790106186c30f837905de0dd431286210736096403d81790106186c30f837905fe0b941ba837b141616cc03c8157090a1bca12cc07b02f2020c30d861f06f20bfc50580bf20aa276c210417980f6020c30d861d0c3e05e404c87bd032200dc219847d06ea0de41bd82e502ad05e6041861d0c3e1ef404a8191006a09a43de821d00f605e403c86f284971d8c3514079817e01e427c90cd0afa435a0bcc07b0106186c30f837506f20dec17284db02af187c04a80830322042480d8193043a02fc0ab90a5038e312a0abcbf7037a304a05fc07b02ae092c05f8179001b40f4006417980f6055c12580bf0106186c30f837905fe0b941ba837b141602641ed901b032205e42d98193021211fc59e82a90de5092e04180ef01e6458c42f415780f601e427c80830c36187c1ad8a0b06ea0de41bd82e505fe092c12c911d02ae025480d8191032604248728b3d0afa1bca125c07b06b6020c30d861f06f20bfc17783751416189431084870736187c284809501060644084901b032601ec865861b06f20b941ba837b00f213e431286210b66246459e81b30552094412586f31246) (ReplayFast.packedGroup 6 0x544638807b190a280c11a8c5a80f7054421990f3198619ac03c8c7117ba32f40068b8f00f606d406a80dd0afa05540eb876d07b20fec1ad806b001a2e3c0468bb901d2033c34987750daa020412b805704e2316a1ecc07902a201ec6388cbd0866330c2be81550bc6075c3b690f30cd62f74035800d171e02340da80e101aa037406c85eb0c46096406786930eea1b5412b826b07b2014c05e84530ade0e941fb83ea87b332fc65e86250c4618745dc8457035e10ec0cb89a682ab03540e985ae82a301ec03c80d9001a17b42f585e30c3a187c2198151172e31dc66c8155061e303417383d9191609a401c856f1f021bd21ecccd90c36187430f8321148616b452041558866054466c800d172e01ec03c80d90c3a187c0e98cd70c6e055419086631915055666b800d172e2a9424490c682a310cc335807b00f2036431285ed0bd6178c30e861f07b20c3c0a88a0316aa09a40d7803902aa16cc046800d0c3a2e0c5bb8ba316fa2e045b7806b05ce11ac024819701d2261c848841d1305055630f80790c3a03640a88269006a008c3128b55035e091c2f685e307b20c3c21985eb0c46115c2b7867102aa121c1738c790d0e46020aac625035e0d64896914482a301e42f685e307b20c3c219807b01aa03740a8815507f60d6c2f685e3061e0544312861d0c3e06bc1ed8321082e15f44c78aaf17a1105e30f8c7f189a2f0c60a82e7032e25ea1edcc671766300461b82e7032e13744c141558bd6178c0aa856f07b60c8484585eb0bc615bc30f8c7f082e30522d9c56f1f010f66219807b07b201e406a80d90c3a187c0e986690d460fec84487010046014c13485b28e03035406e80808b67187c38083210e122c4c5dd898d0b663132384c61d0c3e137c52a8c4b178215f40cb898e8e03324c5d98c37137a3242351c00d0c4a2e8c7be8ba116fa2eec5c28b55035e26f45b7466980f2074c219807b0cd21a8a27cc4df177613e2334c0e101aa037433446a38c4214ec006861b17463df45d08b9b16fa18dc2928b528cd317ac2f1807d004a3fba219cc7300f10f6e06a80dd001a3fcc5c241558c4a188c30f8457035e10cc1908155090e0b9c63c8c3507b62ec2243c61f17ee303c1ed8ba88867323461b8c671766300421d819705ce2602210c61f1782312c66d83db832e10ec4c541998c4214ec006861f1efa2e845cd8b7d0a4a2a620aac61d0c3e290451d841d147101ee0468079036a038483c90dd20e219ac03d8cbd18e2330c65d8bdd07460554604810f033215f464287271406316c024801b0cca1dd43498721019e41cc07491188333178c07090dd001a2e3c2f585770c4a187430f88c7155205d44e28aaf0359055607090dd1986178c2f585770c4a04f47f58c3f09be231c2be8c850e4e2d540cb81af136d01ee2f1807901c243742f585770bda186c30e807b18ee33641ed80e121ba33642f185eb0aee189430d81d319ae18dc5558b5f064205d464589c716aa06ba03dc07901c243742f185eb0aee41e404680d90c4a17b430e861f00f60c3c2108155048e280c5aa826504d206bc13581ef033210cc63a8bff186a460462783a3021e065c02480e90036121c052443385ce2a3a0ccc61f147e298c0ba898482ab178c2f585770c3a187c0cc815518ce0c848bb44218bc617ac2bb86250c3e31fc60a82e7147e298c81f817516aa06bc4c243db861e3034173896314d90d7e190910c82ab0b9c2198321180105460068b8506420f6a03dc07901c2437406c861d0c3e074c1af84210cc60544648407980f200343518b7880f301e400686a3171d01e6046807b0c3e01e430e809704d200ac132826b16aa280c0e086690d5a1a8c0aa46f58b92334a0aac00d02aa2e5a356c10508ea038a351c079012e187c30e86638cc609a20aac00d174611ac5c1806b02a919c630e8a6314da107452946698c3e01e430e809704d200ac5018b5504ca09ac03d808d038219a408081768cd341c483c800d172e05541af8667820a11dc071466382020d421afc5e30bd615dc006861b17463df48978ba080f7187c03c861d012e09a400690dd01ae01ec1a88b7880f701e486e848301ae187c30e809704d2003403d8351171d01ee046807b21ca187403c80970c3e09941358b55140641e488b835f21ba035c30f861d012e0d4413444879ffe1a221afc00d02aa2e5a1a8c02b02ef008c03e4155801a2e0c5cd8b8116de0aac024843b01da020e53580a880f317ac2f1861d0c3e01e403d851d0382232c65e8c851986424c2be8577118e05dc554407b80f6308c4ed815480f7276c4654079801a186c03c807b0a3a0d440418487171e32f466181010afa0d7c28c85af801a2e3c1ec80750c3a2e7c33383fb01020154029908717a226e2243c5ed0bc60c3c30d861f0642121c63b8c0d19b20b9c52186371f92335a243c32107b217b42f1830f0c3a187c243835f0b5e2a7c477857d05ce31fa2d7c3d9090e186c28c85ae86bf12041af45af89be29cc1738c7c890f0c8430d861d0c3e28ec52084df0afa43ec66f408386a201ec28e85e3001a17ac30e861f0aee020c5c78cbd198601bc080857d0b5e231a041c5e300f617ac2bb83510a3a17b403c830f0c3e0c840418c77181a105e1738a3e81070d4403d851d0bda178c03c830f01064114210906f08ee105a219c61d0c3e)) (q (ReplayFast.packedGroup 6 0x188c14b83210bba17ac2f18f7f0ada15541ad908b0c4a188c14b861f1952313484e89ce86b707dc10c407f820618843128397141610bc0398c81192630dc1be807f07f60d6c61b8625035e16cc5d9407f9416320461b837d06be324407a846b0382411430d8c8900da033c34887730d7e0f64049807f0a1d0f666408c3700da0df41af8c910c4a186c0d788fd08350d7e30d84df0cd1055603c807b0c4218941cb81d71416077c497832104aa0554827861b04b3035406b851882ab055427c8321194a312c1be83ea83bf186c30e90db03bd0956311861d0c3e0154029908700b22f4422c898d131e10744c541df80f20f6c03d86210c4a0e5c0e08a0b085e411403990dd01b60384242825502aa10cc21083d90d261a543ba876f0d6a1b54391910514160f6c219825907ba173c66641d7941600345c481d713b6121a03dc07b00f200340ef8b8e80f701ec0068b9703be01e203dc07b00f2077c505800d0c3a187c5d1835f170901ee4ed807a89bb137462380ed1759137607b80e9177d0966233845f199905c60068b8502f22e6c5ca82a708be01b4284407b80f2282c8228073001a1874465807b171e32f46428c3f1982040423484df02e2330c7f4857d119a16bc65d90670e561dd434980cf01d23fcc5dc4171998211a40068b8f020230fc505807321ca0f6c65f8259197605c403683a3019e1a4c3ba872b084610dc65c805900f901ee03c8a0b00f6335c64583210cd6336431b80791416322c622800d172e189430d862309ba06645de81af0532317c0cb827112dd19ae66b8c450c42187c872853b19a62a942928a990a022a4a03dc07900f6077c35144dd8202414203dc079141643940ef807a8867188429d861f00da32246678ccd18860c84292885887b7120c88341df8c4a06640808a0b00e6188c1638ff30531066602b8fae80f700345c28321033101e603c807b183608e460f407b80f601e40ef41e19986172c64c41df98e208e464c407b80f601e442e86250bda178c30d8621072e077c0f08c77193a3364622806b06fa03d43388cd703a60c3c6068ac905ce16b452441e183be01e40f081d30bda178c18786210c4a0e5c26e83e883c318843128079072e01ec1ed866b18d630e433f8ca9194a01ac0f043eb8c3a187c53a8a7709be09962be8cde83bf18843128079072e01ec42e861b03be31dc64e8cd9188a01ac1be80f507d619c466b8265086519c60068b9700de311466c81c1011a189430d861f222a18dc0678ac714f21a440ba8773132e1afc84381af03d603ec292852319a63e5466a43eb993a31141be8cd90c4218941cb861b0c3a187c645832114ee16b453c41df80f201ec1f581df0cd610cc30d86710a3231fc23b8c7a8ce3186c33882658a32025c30e861f08ee099413f85cd0462318203fc51b01f6014c03781eb032602ec24a807e8ce3025c30e861f04ca09fc1188c648cd718843128079072e01ec2198151001a186c5d18b7d1efa2e841be86698c6e2b1a331cfcf17a116ce0cb84dd1325077e3108625072e21740e0808d0c3631ac61c867f195201ac0f08ca50a3201ac23b84811942326c0ef83a320f910ce04b86250c46187430f903104c9078642e81c1011a186c26f8637158e25640f181e10a0e033c608874a87d718843128079072e01ec21983db090e01bc1f5809301f6038c23b84810b660c842e786628b67420464943eb80f201ec3108625072e10cc0d785b30642188c14b84dd07d5198e8b58ccc8b6721746338c37176601ac1be8197083613844c94487801a187430f8ba3170a2df42be8321175d10ce30e861f0dae283c873407b8c46189403c861d00f6025c30f826504d207e414d802b0046121c806861f0c3a025c13481f90865121e006900d171110ce00690bb17051086006861b0c42187c5c48c39194a03ec26f80e308f214ec650852515862a641a78b5280f7187430d90d900f5107e1fd808080f701e403d8c8b06423274312861b0c420e5c622837d09b6088e30f8a750c3629e41118cd680f701ec23c861b0a320f6a20dc1c1011a18746408bb3186e065c075837d03d626544c986c5083e1a6220bc697019d0f6e310862500f20e5c0eb815104ab1894311861f052e06bc12a832107b60fac26f8c4b1fca2f021f5c61f14ea27441be826f17590f6e30f8c39176a32940cb84df131909566408bb3186e32440cb837d09be264a0ebc00d0c3e2e145c48b7d1efa0c8420d407b80f6319c190807918d6189430d86210c3e0e5c61a837d14ea137c26d8c7c82a3014c037900c80f701e403d885d0c4a186c310839702a2136c07d806b038202340aa832103ea0f6434987750d6a1b5412a826b211a075c0c9817f02f6043c53943d983be32846238cdb01ea43ba0efc45f019e03e407b8c3883af03ec0378625211a06b4088815282ab188429d8c81186e3244646837d09be149456141518c42189403c83970c36188c22b81af09b6189431182970c42187c29d81510642108426f898d15062a6453a89d10146077c5d641518c4214ec6408bb3186e3244646843b06fa149455c407b801a2e14190861b09b6066203cc61d0c3e01e406c81b500f6308c6148c1b012201ac1558c730a3a30bc5018b5504ca09a42358c19175609ac011804902a2020c0748c1682a300345bc843d087630947bf8c2a80f7) (q (ReplayFast.packedGroup 6 0x25c1304263812e098a2cdc0971ee9099e04b82668b33186c32845958c361932199c61f0665157630d864a8ab7186c32745598bee18422aac61d0b3505660388158810b01bc04240bb812602ea05cc0930171054e03881528a3b17e42aa45098bf2157227fc5f90ab113e62fc855a89bb18742cc44878c3a167221cc61d0b2902060378080886717dc309442f8bee185219cc61f06710cd630f83348663187c1984421812a3dc20c5c0950315062604a8188831f02540c743ed80ea0fb21f7c07507dd01f6209807c83af025c0eb441f875a3e6a20dc0571f090fc60068ba287d300345d043db801a2e6a1ecc00d172d0e660068b94872700345c44361801a2e121afc00d16ed09960068b6e84ab195431942238b4a18ca105c16d03cd07a6135821483c301c480441df811a04340ca817a83231b9c0bcc76b0db905de32e817386823dca0b8c50109fe29941b1415780b604c20aac07507e1033e3a68704817f0e64315839280fb01342f685e300fa08740b9407d809a189430d861d0c3e01f41bc80e1017e2d540d785c30de605c406781790415033e026807d0c36187c1bc80e10c3a170c0b886f30322013430d861f00fa0de40ea86fd019d02fe03e8155017e18740ab8b5b02e317ac2f1856e817f0554105804d0c36187c03e80be82af25a4026415580fa013437e861b0c3e0de4070861d190615f42e19012817f0de40ea86fd017d01f60268155201e05c4080807d012e05dc0eb40cf817e308203ec171009a178c2f681550616074480785eb019e01f40ab909313b615dc0ef86f282f318745ad908b0c3618740ba817883bf082c31281af0202186c30e8fcf17a226e40bcd1571391055e1058625035e0404807861d1f9e2f4405f89b8819f0134807815680fb01342f185ed02aa0c2c0e8900f0c4a17ac31181af00fa424c4ed85770de614742be8c371766065c3f289b70cce107422b89a480fb189402681af02e204040aa900f0c42188c03e8c17185a14745d590e508ae30ac29d85250876198c4d0407d809a05c40aa900f00fa18940d78101019e137c33187de819f036c30d861d0b8605e203ec04d11aa05c408085e30bda055418581d1201e0244071845d00fa30d46258c37175a01ac15284df0afa404c872848309ba311c62180cf08760e8c34d8423031b1c1c398407d809a05c42f185ed02aa0c2c0e8900f00fa06320c8c5ad16bd06360268155201e05c40808625035e188c30f8c831f9e2f444c6824f12d6066414c407d8202038c22e809109be107463e8c91178201ac15280e9212200f403e417183920556026861f0c360e2441f837480ff1dcc3594079805200d4114404d80f2013403f81c8809b01e4006818d00f200340b8804d02aa282c21786210c4a0e5c03c807f012208740068b8921422ddc5be8069038a0df40c88b730216056c0ef81cf174211a406786910d2a1dcc3b786bf0d5607b40a3814905ca13dc1f441df801a08745bb80690122186c80d819303ca1b143b18697019e11742348519174106460068b851712189431190eb02262dbc14b8fcd04de275c0e784d91741063603f8b8e82e301fc5cb415580f208742f685e3061e1884312804d072e0c4a03fc17102aa01bc312807d201a035403f417182262abc7e6407b8216056c0a3404d80f601e4026800d171e05540398fac809b01e403d8073009a08a401a8fcd02de07a40b8802301aa01f20b8c07b141600345cb8b8502e215f45d1404d80f601cc03c804d0202055403e417984ca3242026c07b141601cc03c800d172e2e140b88ba302f204140c68ba10c6e0b2c2be846b054e003410e8b7700d22df40dd80910c3618740268965019e056c0748b7321d62dba0c6c095039e199a0bcc00d14162e142be846b054e08745bb806916fa06ec0488b9b02f2033c34987750daa1cac026818d04d6095c00c81f3084a2e0421d82df16dd013634b87630e061a4c3ba8665054e003410e8b7700d22df40dd809105ca025430f837b06c218dc5d081cf212606448858b950212044c5c083a316e607cc026801a82e300345be81bb0122282c1ed90e502e1075e30e861f04d107260068b8c80f701e403d800d03922e3a03dc079043a17b42f1830f00f607267d7815580aa0254312861f189101fe0d9901a80f705bc0f4821d012a003430d861d0c3e2e0c5cb8b7d16ee01ac155809103760b9c03d8ba308d615f45c290f114062d54134826b17022dbc01a80e90092020c7e6841d039e299c31b8ba080f70244035800d0c3a187c8728b9b02f2117c06786950ede1b2c11281ef03ea09a45c2407980f630a403c8a0b0a3a0f6c61383a308ce308c60e82a7208a43946158c1700da06ec07b907e80f701e4505904500f601fc65e81e10c36187486d81c9187e06dc64c80f5141610bc1ed8cbb00da033c34987750e560e8c65f90dd090a330426f843880ff1884312807b072e01e4505861b0c3a187c03f8c9d188a322c1be832114f229dc11189db0b5a336203fc6210c4a01ec1cb807900e6075c0ef8155020601fc1908255083e01e403d86210c4a0e5c0eb81df02aa01fc190825506be024c0eb832104aa040c50580730c4a17742f5861b0c463dfc04084050aaa0f641f58293017a125428743eb83ee086a1ecc5e30c421774308832107d62ab436b857d06fa31321afc6251416) (ReplayFast.packedGroup 6 0x49c4074aaf9c86391425b8e08955b187c19d86329557181c2ae4aa98cba3e8a383c40d0e0e1042552c0551fa12a0e304836915052a8e2a0851c87930f041e4803a8ee7026404b8772953f180c3d8c65b08651eae3d584e90f612a760188228952f125429e47db89d21f6a549c5ab0c752a467178e1f032e36da547c5f91137169c31948518126025c14b82910b4e299241ac093012a06c2409ce29032e36ba3e5c7cb0fbf0d0c049802f003e025409b81b08f971e2c3ef87cb09e220d23c5c78b10261e4c09687aa902704a409388128f171e2c3e4812b0fb51f7e42884f109c61f7a428c02f003e04c45428097012a1eac428881305a60b8437086ed113617fc0a182eb1c1a0c847024a898bfe3ef239ec7e909e222ba33fc67f0e792a1e049802f003e025409b81aa950b036401781589507195c2ad4a798682024c00f809700623e9453bc94b0531299e06882ca94cb007c018821a8eff299c5328e310336378a33bc6770efd299e5338ecc94eb024c04a8ecb1ba6067470f4a738946115a537c19d032a3762536c0d1058d299e710819d1ba929960ca81971b71298e0cd8de894c307fc1154a5da246296e802814694ab017c05e4a53840a081c2fa4a4983ee08aa523c9b7068a02ea522c46707460f8c8b28428948704142504a41821e274251fc09108d21a4a51ec0eb01ea339251dc0fd04f602f251cc279146f07e41304a0f887610dc6dd492992520f8a503c03f0876029a501c4df084527d613780a510861b1a4f9c6b90d16029a393c04f0e4d27862d0859693b7144c6df49d7895a131a34fc4ad0d3e22da4eac10b021e36aa34fc69f025d27460349170939f019401d49cd8a96272630585f4938f11bc1ee49c5839604640ac49c1839a0cb41b845818b0226f61a3824706611c3607e80bc8dcb1b9438649b986ca0b5419843d7816e06ca09dc65b0c6504d609d802102690f361e6802507ad26de07f80bc9363017c22489a7874e0f3a4d2c5590bca155a4d0c65d0a690ea62f785570a3a01941d483ce8df31be437290fc933b16b42c149978a8e00ea111c5f90445265619e863291930aec13b48a99192138c4544993892e14ea4c7c25d0b2d0c9e1688326931b024423586929317008410a49879f720d0c0718093035d26161d283f51f411d7e0f2875f0149260e02f80ba93030c841b1497b80c2086a4b7d09b0e4125ae03484b90d8a3e7c0a64969808e01a4074896300f62596821868492c70674052435d85420df41ae494b8bf2086a21cc54908712506150837d2206033c1ae492f808a24b61ee8929925222da492c0530175248e23c85c0924315242e14919814a1d7c0f347558b3e1d52488c05b026d23f6202808491ef041416345658a5a14422afc55f0aca17d2477c6350a3123b61d883af0be9235e04782a714b51c161458704859b083c14381ad06860b3246ac3fd0101233e08282ca919b09ac16248cb88c61a4a463c03f116d22561c7863290bf0b94836485d807e110445b88599362029a42bc1d302b1214e33c82ea909700847c54845a086408a420c5430a391eee1ba8377067e1eea41bc3fb010120c615490829057010c45b46d386420a9c03f86d30f7a005412d47bd864207040bd47bb85aa3ea23bdc1d50ccd1dde0ea8f928eeb17142e187738a9215523b7c529091d1db61cf83e28d5b01bc356476b83a201c4857476582a600dc7d0476383ce029c3afd09b0d811d6624083ee8eab150c2aa47538d2a1a223a7d0b503cd1d361d284811f411d2e01a81368e8f1104053474588ea3e8239dc52903cd0a36147828d0c651cc61c586328e5712e40a647298d26408a393c4ad025d1c8e1d281548e3b00ac10a4717863e0dc2389c6490a311c4602b8f8a8e130e7c1ee470788ea0552382c44f01790a5624180e285230a5431882908e0719241bb44a5878a1694252851c8e03074483646fd81fe113405e43ab87560ea42fa46f583861a4a379c0551f151bae08881528c2b058430a430d80b62d1a182c3050bd20c321abc07306ad1b9e0128f8c8107022c04146df81d2424236ec08f11ed1b5e079848e8dab13d43dd46cb8122419a362c46920e51ad604589c08d6717dc7cb407b837201ea356c1011fe51aae03a86ac8d4706e483446a188c24072006c00d1ef91a6e2fb8f8882f702340bd40a9811602a212bc08f04ad05f6046817c830302340c043df80da0f7a1eec06d07b9029604580a4884b024421243e380da0f8a1f0c06d07c105fe046817e844b01ac112414d80d205320a4c0690291052e034814a828f01a40a344238122108a213c091084d029e04580a68157022c055425b811e096a214c09108511a660388fce8d2f1dbc3a246958ede1a82349c773198d185e3b986168d231dcc39446878e261c4233fc7130dd519c638986de8cdb1d543a9466b8ef61d62334c7070e9d1996383873a8cc71c1c38e46618e9a1d92328c7630e95193e3b187468c9b1d8c36246198eea1862325c7750e2d006e336801a8c33199400d46178cc2006a30ac10f00d240a20efc1b703bd184e04b8fba8c2317dc7db45dd8bee18622d9c5f70c2d16be2fb8f8e8b3b01d47bd442b813210aa05ec0930179155e2fc8556845301cc114442d813210b2218c0990861165e30e8596845b01cc116422b80e608aa117c073045d09a604b826884c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c20f1c19d03c51f5e3eb8ecf033637923ebc19d032a375a3a9c5a9016e116a336c1bf14810b7e0cb8cf683c7029c3a9812e82e7078c3a8817302ba0584014801d026e2e7a0f1c1730ea201cc03881e304763a120f1c07300e200a400e8167026e08ec705417382e6034c3a8807300e201bc014801d03c6344c09b8cf5047208d45638d171a220b0c14282df0365078e06e81730ea201d4039806f10020b940a1886d116a19b40f18d370fae0b9c5c0886b1a79200606e81730ea2037c03788011a8a1f5c28b806f00ea01cc0698071103215cc2ba85f10c920b2c187882d1a712066014801d114e04dc40e812b173d20060b980d30ea201cc0378029003a056c09b8cfd04720b2c680417382e61d42307c045116e0eec325867c828301c40378818827f050409f866e871f25bc05341738052007409b8173071e01cc038860f1c16059c742460f82c205745cf438f80e601bc014801d026e01c467e8d1302b634da0b9c42f02e6196c41c860f0bee08ec11c82350052007409b806f00560e3c4008d0119f60e2410d8d0516fa0b9c41d4801871e037c06e806f003a00ac0ad88991002352c28b82150436169c7d2489981be0374037801d0056351469a8517171e08521c7c029003a04dc038806f005633d468b8d11158e0e3c88448398866180c5c0442f8c0a0c443d8440b9136086a0b9c173091201d4038806f1072102c32d8fc3081e15643d0882f0fae22140a18ec48817102c41c8313085d102e41c8173091201d40378605081e1564205865311323c1a217c42f1ec120e60b9848900ea01bc207883892431b8c38582bf070522c625b8e9691470e7c497484d9e1e08f4795482d857e20b23d7c231046636120b9c7af0fae05cc426889981be037428b486b8e0615d241cc7a1110a130c44347d781be037441c47af82e601cc3eb88530f5e08ec7a047af82e61f5c03887af1d8621ac429807100e63a8411b88cf1d5d21ae0b987d70cb621ac437c6030ab121ae3db84c311b51ebe0b987d710a605943d784bf0f4d214e03a807100de369469284b71b3d078e03781e31a891f5e429807501be01cc3eb88ba90a718040b9884d8ca61562217c0df01ba10bc3298516885f037c06e842f1073180428b4819902a2064681807100de20ce0ad8d18903301c440a806f1a75205640a816102ce384240ace2f02ba3a2a407c225200e0532401c029003a04da400c06f0472361a0b9c17301ba037c28b8751100201bc038880304763492401c17301ba037c28b87511006037406f851700de00a400e8d4502b604dc685480384762006039807100de00a400e8d691d42057409b8e4e8fe313a445847d78c061d5e2b989210ae91d463d784e10f591cfe30f89948dd30dfc343c6870f010f5e1a283d68cdb22d40f1886c82e705cc30080df01a6128c00e802b172a086c5be888c881721943d081e3110d05ce30884bd08160ffc0b9452b9a6e08e469c44bb81a60b2a0edc23b04863ba20b9c40b0ca618043a8831102e6076c336852a83b712ec32981db0cdb0d9c19d8396897700a400e813700e201bc45a889f107220643d7812b0286383c1218cf483b7194c3368029003a04dc10486e903b621ac3c841db83b612ec09587f08dd30824039823510dd12ee4008815101e200c3e2814305a617fc253834309760e5c39f834710a519b632986e9072e0d1c33688010f222054407880302860b4c2ff84a71f8e0baa336c4e90cd91ba6014801d026e01bc0158341068608545cd8ac7159119b632987a7113220cc42681db0bfe050c16990f50fae1b841a186ed05d60d1c0b983968a5700a400e8137173e1d5c5d0880f113e1fc487a86e90cda14aa3f8c209041a1fc45c188a2973738f41218cfa8ff308343fc486f9c7608fc723486b841a1e345c187b28ea300a400e81370626290c5cd8b9f0eae1d4443784e910d51d5e426880302561e5a3a8c029003a04dc5cf8ba1101e227c29587510eae1b8c34390f5047e0e0a5d0cba109d21eba5d0c12b09d220625cfc07300de38ac11d8cf8973700a400e813701a601cc0378b9f09d221bc40c87af02560b2c15f8b979a0208ec7234a4380e601c41b682d5061d102e03a806f005200742058a43062204dc5cb8b9b173f1e9c44f81e310d52e6e038806f09d220643d7812b1c2e05846834b9780e601bc6a0823b1ddd290e5ca8a430aa618045be807100de2e5c69088bb0f6e050c41d4b978bee034c039824304763cb41658fa5058d290e5218b9580e601bc5ca8f110476354a5cac07300de08d41208d648c2318043084b8f85123e925c6c23704663c625c4c8b5170b13a444c4b838b4e14225c0c8db09d2229a5bec07500e62de62a0857294870074015821a82e7186c32d85f701be034c163817314852dde37886010712184253bc62f14ed2dce011822896df1a04392915507c52d7e2c885930ad90d760dd835c96b709a413182d516ab0cf41994b478396054a59ac05316692d1602c8ff896871c6439649f588921b661d3842a8d7718242ca417b840208a2003c32104de001c0bd8005002a27d2003c6bb0d721b6434586dd000e029259ec33f0c65060626f818093eb0a744fa43b5876a17d259cc2a504492cde03183d4966b03ec0404b1382a60c3a4dcc33b13712b263c387a7025a1e42563cab90f8a04ac3eb4ab98252) (ReplayFast.packedGroup 6 0xb6a306c0930132034406d8a7287172204274888685b70cfc16e8c0b066219043744141805a050416d83cb071600a409b438b8716025406c80db130d0e2e1e583c30e96302a18bc4e316a10b6e2d2802d07960cfc18b860d02822fdc3d3838b066217c416d82150aad1e9e19f81ad138a0f14267865f067e0f140d98b35173624d2374c03509521ba232fcaf31416250c5208b168c1b16940a089b9062f081c13141418cbe2fda016cbf70b4a00b432b88b5177a18340598029100204dc18b81408c1b2fdc2d2833f180617a43208aab066100b65fb85a5005a2dbc32f88b5177a02cc55589b90c1a300c0148137063205060a087ad09c61e9a601c5a5177a300c04980b30dd2302a4abc95709c6250a016c5a5116a16945de8093016602c40168c0f181500b606f802d0946114a607c5470a39300e19f85ef0be612a427c81871f6122d601c80250a8a22d23b8c60106ce300c37884850a2203643b84c0d86660cd404b82dc98170cfc16e803b030e2f9216ec2db05ba00ea5decbbd08b1302615d837e8ee3073c3b846138662184c2fa4c07825e400c0f34c038cae0d9c2ad46e98bf2187c16d85470be918ee374863a96270d9416a8b1297ff15cc2b78bf389063e823b8c1d50ee12fc65f98bff09c23eac5f88b1c97ff2fcc5fdc4e116412dbe2d28b6e97ef17e42d28b3c97e72cac7d58bf1164d2bf658c84e515f92fc66208ae697d7181416a833f17d515fe2d6857f0ba618ea5f7c2d506da0cc25f5c333066206140c3884d16252f9e5f38b1f89d2138458f4be7969e2ca25e8c65317a12c3e5f384e509c22c3a5f3cb5109d62c2a4dfc50109f62cfa276c4ed16a2139c4df44ed89c213b44dd4be584c63ea2581cb2309ca2c0a5f1c5f70c3e0b5430285f495572aac1314bdf8bd215ca52cca5709c229624d5c9eb09c227b24d4c9a909c2139c4d549a9963213b44d44bdd85aa0ce24dac4f113692c2627184ef16112aae2a38aaa969f138c2748b4e936b138c27489b497b308a42b94b3d8c3e2cf2586c4e309de2c32583c4e309de13a45834b5389c613a45a94bd78bb6177c2b649978a12155c1e5899697ab1ba45d84901825624025e8c6010ab90ed61d983b4979b0cec16a836506652f0e239842c97830db4304855a977f101c02c840e977b1064239845a97770d0409d4a3d8ca628f25dcc03504d12dde0708b76976f00dc0128136975f138455e402d805a2eba5dac5f70cb218ca5d8c5fd06aa18ea0d8c12502de06c25d7c0df08312ea623f8b768aef181c2bb4207840e07e42ab4b7784d200e420c4b6f878a2a8a599c1cb0232062a573c5410c0615b2564ca0d06aa28121c1c6e507050c9e012821a827717dc09d4203864e080c87a4aab83f213e253bc495099a14d233fc67f05c5291e0ff8268947b18042ad4139822604e2505c4bf15cd12ee00684ba800f0a84003491981d2246246bc1c111ad0b3607e82cc908b03bc422476381d21d8a4c0c62d14ed25ae0798b6e841703bc1054963838e25aa445c2a7130121762f88ba8905b024c5644181838606023a3c0ed0e8d20a60238962904703b442e46dd854e1b72365c4670d951b1603686c48d6b00fc35a4515839e145240fc1cf0315206e023882c903307448ac480d82322d1a403c0f114791fb61aa8fc08e070754381470581fe291a35dc0ff0e0901ee034807a8d37196434d43e9811a18740488c291f56023c60e8a0b166617ac2f186ba8733187c0c780370c3a40540708419039a0132006c0dd00de01d41cc80df0c36003428c83e88b07195c2c1475d8ca62062387c1cf0841184e2c786128de3194c37846db811a023c19346bb8aee22a2338c481130919ae21985590ade15b41778481130a3f7427f4587899a222a13bc66b0b0e09da335c80d09de20422c3c5a905721fb213bc2770b0e207a13bc8230c5222a43018baf0fda09dc21945878b3e206a13bc277104516161b385948b070da435d427784d6022c04785870622160c3ae867104ed160e2bc8629011a02440478583133a16142d588a9105214fc3018aab16ee16542b781d506ce21341148edb006a3f2a2c3c6290122022c0478807062609dc2c386db02f219ac387899d06fe20a41a386ba8b0f0244045808f0b562ebc3f682770db619ac2c1881f0b12161c1628f48975f169c40d4bad806a008410d4baba2c2000c009892897530ccc19c833d0c252e8e0fb822c974317c42b94b9f8a86167c2ab4b3980ae42da1efc39f07bd298e0fa8b38913322645318ed2973720546c84b9595f216b457b4b8f8c1615042b64b8182020b2a5becfa904f23ec2564c06f01f63e4a563c4051669249607d892494870de41bb833b1f5121360ff82629073213411b8838908b06fc0b088450c2925ce02883ba8a2b11f428a496d92da08344b94a418982130c5954995804a3e823b1c0470ec524be0cf81e6916b085427c48b3894614ce29986328ebf03a43af489b895217d244cc19d032a376a44ac5e70be60c3a436c445093d21ae0e384b9029120ee22283ce907308cc78e471d803a1c72416c19d01d2029a40ec6950d6d1d8e0ce876283c7011c07481e2801b13d406f80dd00e201bc016802906be430c7e684b9001a22ca25dc4bb07230e4444a48198c02156203ec07d07b120063048a428dbf15042ab4575811a1b7a2b8c5750bca)) (q (ReplayFast.packedGroup 6 0x37840ca8dd2987f066c7654c3d841a28c261cca9d01c50806117822b05ea080261bc03f0149294e5298260986b11f436c4c3389be364a617cd9f09be36725fbc1b902c22fda616c163185712dc4834c2988e6127a5e3c2a1178d309e0dd8e7e92170fcc4854c258746119c1ee4c2383a641b25c6c4c3171a34025b1c1b918422d8c0a34c2182b636da60fcfd30a7923f608188fc983b015c10d82150b4e147260dc3450b462ed260cc6590a791cee07b873a982f07fc1144c1580aa04da609c47b075a05524f4c24119f905ce2cf817293cf11c42da49e393d2278c4ee89350c06279a4f2c2270429278e4f284e913c51d2623e842a8a0b14140be90390e91304630e85a10275303e2818416981701dc5054c0989be3b6233bc5fd0cee3f020bac3a308ce01b404881bf208e297c0c690952136108c36381750155006e1d0805100352d4e020810d032a03bc0be8b53116d25ce21b89729713071c25a8b00970b11b43b6496588ce0e8c1f148d987e61d32429c10d036e05f2413c523037a082a40fc119103d1a7e020869e8e57071c39547f1873e1d4625683b88a3f206c4b2807a8a2f03fc2398447017613f6012842a8987059c0b08e0e82e7150c2cb4075971201d427a851680eb05cc46c851f02e61d4403a806f0052007427e8173098601c4037823b1a1d13f625c8d3f02ba04dc71944c380ea01cc0388e8509723bb20b9c1730f7e236403884c309fa214c76281611e0d13f60b984d281bf23645c288d901be208441384fd02e5037e06f88d90fe205ca601c2e50631145e0b98516864b0b4419247f189fa1fc25fbc0ef03ca23ee85a88b68a2f22ac27488d881bf236447d80df01ba145c45f8bf7115600a400e87bf026e134c0958e7691f723ec27e88be91bf003406e8029155a18cc1a1818891b7382c038806f047633d2351c4b90d45236646f88db11b2287e2a0807500e6287a4c7c5a3131d2fde45584bf11bd2fc65298b5a97d715a4115488b8382222a494c15b125126d632e853a935326d44d44ba98b222ea2416c1d5105920a6074882895b7187c56d413f80d204fa4b5c06920b925060dd89408b03180c2c0492983722c02351c16112d63e743518017000a24a25f2c05703f90e0e1c190fc97ab0b040714bbf80aa02025dec0591fa12eae049809908b1179e2f385e902452e6e07d80bc971b059c0ad8d1696a740e433e4b518ace17d25a5c34303652cee3058572965b10c40264b23836606bc08988f896330b647e548338076061c6064275849e09d240ac4f50a710af640a8d3b1066340a132c393057a099255ec20d15792c4e04a80971f512c361a78abc960f02645834b0b81a20b0a2aac5430aae1554032851c857b3ff415e826f06c11d1e025874684cf07e4133498b806a262a031c00d035e06cc04a8adb0226432c031804d160f0e9c01d4afd95fa38e468481611c312c0e00786929603042c0a44afd95f6348c0b38e9295f7056c0ae8d4284af15f412b4adb807200d47e5900b01c22b0e861804c94e30ecc21549bf937e2cec27e8b508f7b04343de8a711115060e0c181ac8cdb12e43364abd98121b9487a4aab8c1625442fa4a97808222da4a3c9471a9a2e347864801841a43d226cc4d9100129ce1858959823a17d22aac5430aaa29a42ab495185ae254237ec05f0df9251e4a38a7292a30b6401d4947847a08c46ae4323869e0c8a27dc4fb12a214044a3494f92b213dc4a74a739e4e2e346bd4a5980da2eaa528c063026d28a608a81170be928961898432943f180c2b94a1d85b20c1a505ca0b1e4e08ec6bd49ed93da1552505c23913ef090c6ae49ed88fe17124e4cb0d160526f6240840e933b103c5df8f8a930f138c2778a508c7717f41aa85ad057618ea4a2c603126b19642668558918719642668a96916b22d427188c189ca2c0245acb2109de2c2a248c4970922038a450c60b16251da64b0848e8d231a44342402d8ed200b45928769005a227e2718b4a910f0d542d68bd490032d4c59647ad89c627da3b8c3130c211da6016875a8ecf138427489ea89f713ec27e89448eb713a42708b1a8cd713a4512463f88fa144214ac075052918e647681548c2706b448881ae8ba3187c30945818a8219aa2bfc47d12cd151e239896689134004390438b871613a42708a1c8717287c2718a28862f13447c3402d89d60c5c2d2802d09120f141c544d989c213a4591448989c213a456c4331909a0b6e1778330805b00b419f82db0ee20b6c016861106260db45f542db89d6122426c84e311860c5c46082da89b3122444f88a1062e0b6a244c02d0912196c5fb84ea891313ac24484e3012a0c5c46085470b4a14741e28ae889130cfc4f68b29157a2cb45f882bb0b5a12243b387791762296416a84d90afd12262d284888aff1da43b3875b0ef218e431f85d30b01136616a8b29067e169459685ad163213642bf84898ba2122422983c515b515fe3b487670eb61de44ce89bd0afd00b60168b0e8f4f18a4284474b8a8213fa275cb0709d51ba60118039079d13ae57e84eb09c22bea320c5f90a8227222a3c5470a8a302a16dc33f05b6169428e855707863ecc605438b8a3a14242a38214862f169401280b307962ef216dc5f10a8e2f92103c4e9062d050627484e3158500b65fb85a5005a0f0c1e283cb028218341c58c0b040e) (q (ReplayFast.packedGroup 6 0x17e404fc5a7155102763aa88e4800f001c075809f013a23ac302813f126a223a09fc13f085e09442d2824484a3036c06884a110ea237444b82bf091a360a122c60d078a2eaa075c00701d6027a10fc097012a0b5419b40eb81a20b2c21788ea800f027c04e80d1012a15045c78b3b043e001c15882c70596169c2178bcd0dbe20944318209048a1b4487a4007827e1d5406d85c3000e007c01882150dbe03ac2d287f509de278a003c093005e025c04a85a705220a5c53c834504a2184417786cd100e1e2c6828d0119c233fc67c800719ed0946049809510f21fa415f8250813f027426e809f14da027c04b809504da1f2c6178337071217a43d888ea84db299c04f417585be33e204fc13f013d02863eb8c44813f0274050848704a6027c1b3817484a7024c04b85a7067905d600f8031042a03ac3b887fe813f05d404e875501b6024c04a85c7190a027c54382390fca09466768d2b032e34e20bac0a1013a00c411480d9012e02545bc83d10c0e290a075c093012e2e4c0758ce704da33b2075c26f04e2352a050c09d0eaa02640498089012e0254321813f0b5a1e1442388f310f223ac1788a8510c61dd41a48d2f1ae233c46cc8d7d1a360944127825301d6119c1d181bf021e05d420b866f083a1ae4050817c85e31d5404b8095066a0bc431887568b5b027432185ad10ea00c42a0860317b116b604e80310b5a18042e0854117b11706378875501b617022d6c09d027e1d543fe80db0b8e23c441e88e90b5a0d546cd47fd8eaa036c2e18ae68eeb025c04a8d73191e34c23abcfdd0dbd190e3fd87ca89bb034401380d901b630e43aa85410ae215cc30385c2867b0cf414b448781b21f2c1b843d18bd22e82178c097012a0ce442e8bde813b027409fc0d1003e3e2a051c097012a0db45ee409d813a238204fc0db0b8a00c411680991ac6119c0498ce9012a349c04b8d5900da036409f88e909ba121c2d185a10be21ff444b8a4305e2028c04f88d71abd0bc604a8d2701b200bc08781591a2504fe6ac857d1ad5027606c8097012a0bc409f809d0bd2182c521409d90b60f4409f82f10c86036404c8097012a1d5c2b685f10a92290c17288e3013a368c25c88b8813b024c04480950eea15f46798da7013a34ca3bac097012a31e4694475785e21d5c09f803118ee1dd23abc0db0ead1dd664680db0132025c3ba8629086623921e8c3d110b70bc4649472d832e079a1e8c3d1027e0bc406d80d9005e056430582ff0ead0f463218099012a34346928d1f09be11b41d183d108461cb4362d07b07b90f4669280991a3e025468684df0126338c21d8d2111a6026468f809319c6036c0688033003e10d421e8d1d07a22514250413f85e2239442d860301b62a743ab409d837e043c1d184670972137c4b186c5148a1c8439290391fb23e740c0817d084605241288253013a028409f485b812a025c5ee842f181a239c42d834f10e1303600f80310436353c068823f059635f23fdc097012a3032178c2f10ff62392617c097012a0cf419a47fb812e025430887fb06221f2c606c33b06691fee3088b0b0ff5001e0e08197000d1fee068801f012e00c404a821b05960c4c5ee87fb1a9208fc6b642f196160bc430888f30132025c6b78d8d181a15f46ca4c0d85e202646c680951a5a18443248c3311a50bc632188e505e20c441b387ca8b631b142d88180900f024c606880719d9303607580e91a710bc604b8c0d185e0254694831305ca0bbc17885711a2a192463cc10f12c635da617c6531616034400f8031185e15c432482cb06262f0410d87fb8126025c14888e30ff6093c42d4c2f80624102606c031208202640688d6304722db46c04b9399d635241398d6c9617181c2a48c788c87322458580951a62025c6b98b9301a230bc64b8607190e190c3248d97181a0c843188863155a1cfc43c82c90ffe0aec6bf4c97985e324e06d80d90a31323e1908d96991b036404b809505de290a617c0951a6202646174c0d812a34c404b8d73004e00cc00f8d97181a0c844314c87812e35cc04c8d9d1b4215b42be854911e52c2e04980d1003e025c0188c87085e086c6a88b0b05960a42585cb0b047e35fa643c0310452358400f8c86985f30bc4694c89803e00c41158d61190f08d410d8d50990b1d5404b8d73013236746d0857d11e62b9c47449978b4a265a641c5a50a39095630d82548eab025c04c8754990309ec8704c7f83320e6a3a0c71f0e8130a622380ff1851097612e89b898fb1c7c38a4979889a260a1c7c0ed12ca10ec1c7495d81e6448a4a7c9b3025625e23f8c04f0fe113ee27d894f12b931ee305830e8433097412f82188ba30cbc38785d087670ecc20c4c798b6e15b263bc2f9045131d62db858298e7169c2ab45818ca61bc42c08bd098e3181c2db856e98d706fc0db81c31d29319e29281ea98cb019c078829d082d318e31881ae980f07dc4bd4b43821606e46034425874210945a183ba9737014c5cd4c4180ba26da561cac3074e013261fcc63187e3102631c19d188131860ce81951ba1317e0fb82ff0451316e25b892898b306ec07b904698ab16fc2e084850ab5313e23a83ee989b313411f82351e4d313678c82391e1931166228dbc9887310c6d84c4b8e8a00940404c499b86389c0cb8e38988b38cc0cb8e22988738740cb8e2a9883) (ReplayFast.packedGroup 6 0xff420f483582c6370a3efc0f71b59089e1138db1106a1f7a41ec2371b6120d61138825847636c2409c0f51b5911c63068db886a30ff44ca8080844f089c6d480d506a233847c580230c8608a21a8c2270fd236a2113c351044e33844048470901f1ac45e483e086a30354114802303ee3e2c3f78ce0844f0d44113813d0f2636d411f8daf00ae086c2a08c1d1fa616b21a8c0d506a208aa238cce1048236bc6db8fdd05e60bbc6d484711b591f7e67080d51f16015c3ef480982c236b2403c4b907c1004e00983e288e333840778db9036a11c46e382411b5e3f7440482e51b7a201c6e281cf1b56275430a8a5d0d623e746dd8bc90d0222dc00486a107ba370423389da900b33843fec2431b6911c667080ef100a36ac0e78dc508e21ff46dc81b501ba03640338ba7174a09046d78db703ee3f744038a4905ca0bd41768dbd0ac617d409087851b76448c52e8b030cf520262b48a48900f03bc0da80d5097211b452c82a1054e36d46d9827984f20b1a402c7fd19c2201c6de846f10122012403cce1100e20260fb87ee900f043c3fe8ce1100a11942358dc11b7e1fbc1d681b501c233847ee82e514ba36ec1f98fa0900b043c04681b506ad1ff667082a9055e0a8c6d98db91b6a1ff43f747ff85ca08a23fecfdd06d628e23fdcdc1020a08f46da47f58ad20c520acc1d102b11fbe1208dae83ff07fc60b86430f251f5e15082af1b6a371c082847922f51e4e080822b1f16182c6d48dad0fae009401e80591b6e0bbc6dc87ef1b7637046d680f700d2040404287f507fa36f4230839f07ba1c8483d864b0f260eec6d98435083a10c65af84308feb370420385690cdd1fbe02c8dbb1b5a040417288fd1b86058c04283fb1b7a12dc0a58f9f07bd1fa61208daf1b6e1f961798fdc8fc3172c6da451f8b96147c6da47df846a36ba3edc3a112e500460078011101d1f5e0dc81bb1b520bfc6dc46cd81ae0354068824119c2040c3d586cd1b811f4e08d89588fa336fc6098dbc8e070e2438147cf848633823e5c1d50e251f266db89d31b5d1eee0818dc102021b323d5c06f0202038a3d1c27905891e7e18f819303111e6e0dd82a10d251e4e04782a721051e2e14f82a51b6a46346d9459d875a16723c2c3ab139d1dd66db82f31b511dce85c81ec8ee317346da4755871236da39ec4651b8d1bc66d7823f1b691b467d080d701011b362e78db48cdf17246e3464385e636da1d9c47d076518361778db68b830fdc04345ad8b9e3702295c33f0365147e11a81991b5d137614386fc898730fc548416582ca05ac0b68e06890f03bc859441d883a39bc21e8dc0883b110421b8dbe87a30e7c4e3434b89060d2a1a6c5f907d50d2e5f58569007205520a5c1b9096e052a19ec06507a90cde31b8ad4866b17dc18e8bda862b120c0aa42f18bee0c745c542df802e0f8a148c291047608d46a642919e1a09046ae4285921226bc095897484db09b4676823919d109b611d82431bdd076e0ed852a84a308d411d8d56849b0934771823b1a69093612082351a6d02265cb8089047233f2122c251048a093412882451a95094e0818bbe84a308fc12082351ab5093611c8d46843f10d428f413f8202021a06dc899189100ce019802f0951022611d82431c8d001e0038093005e007c04a8137035626a2003c00701b600cc0448fa1128a0552051c33b162502762d48f788113234c27188ae804f17a42f8856c800f001c068809d0146087c01382cb10a1009e01380a301a20b0c120824300ce02640498089003e025c0188095042a04fc78c8f1f1dae3c746f58f1705e60bbc23383a301ce3a6478d83dd037e0a9c33a421f8482090c01386050146034400f8097006202543158433043e09341618215027e3b5c78b82ef06423c6a126c6050c5610cc121823b012600bc00f8095068a04c4126828504da09443c987c903b238b46ef819b1d9109461218253003e00bc098825103b2049c716426d803e00bc0988093012a20243e8879f024e310c71682f30985093600f802f026209040498095049a20243e8879f024e204c70d424d803e00bc09882410126025412687930f9207646ee8ec7033638a2126c241049a094e3e989350fb61f82126c01f005e04c412682518f4624d43d5424d83b2049c714421f8c620904121802f003e093410f8345109220143cd81310f9e07640938e2d050a38a2126c2410486019c06880990126022400f8097006202541618215027e3b5c78e8deb1e2e3c7c11582f305de119c1d180e7007e1dcc74c8bdd1e3621840df810f0fde0a9c126866e804f009c0518312827f034400f803105860942013c02701b2036c0688c390146034409f40a3885e1f2c01380d901b603442178c39003e025c01880950ff60d9c52185e90f620e240518251842a091611d824304823c2a051c093003e025c018829104a6086a04ec73d0fbe001c04e802701b2036c0688244813b21e439e809d11e6001c121806701a202640498089012e02540518bdd10c6094416187ff049e3d247a38df31e8a119c1d180e7069a0d2c83f425181a20b2c1a2826c81471cf404e88f3000e090c11d80d90126025c01880950f76028c4318251068a299c1488297106a169c4bd426d8126025c14b85a711c90946068809705861ffc1278f2305de3d0a122cc39062a04fe1658c0a81d7)))) (q (q (ReplayFast.packedGroup 6 0x183411441dd8c920962013cdb9030236f4014802f044e009c22e846105fe038a013c06b030205bc01381f51b5206fc0468dbd00d2032c08482272206411c20b80cf17923e7403c872b1b8a12141ee83a31b7e23bc44583631b660c7c2c88a46804f179c013856d0bde048a0c0c1811b620774424418180f206020eec21903ba00a4017822707ce1eec0714219806e008436841dd806e05540c082e500d636a40658109006e00d422e848108f611d41168dc51b7e37046d881c701221f7c0ee89d107da36a410c884883bb11d46e087df00d636a4034845d090237140e380cb08f636fc04886930cf6060401b8143096a0fb46e183f507fa36ec8918ce08303060423a8dc1090619ba0c0c0371f42096c67083011b621ff401a822703020772180c84904b70fec6e085cf1b6a0774438873c84330ff441a8dac83bb01ac6d480cb021200a4017822701c61eac0728ce11b5a05840dc814712d63e740018681116d060644b8beb1b8d01e601a87fe80d700bc0358079018b096c6d8406b81ae01ac6dc80791b6208e46da8755059501ae03c8db100d604646d5808d0236032c0848035068e070406281f504321ae4180845d0906121423f90471b7a37146df818d09be06041d1832103ba10a2180c07905ef36c4017825b844e08e411d8db50f56338210cc0c503ea04646d581c100f236c4035808d023a046c0658ba7174a105c10c846108be36f46df855f1825086606281191b56070404680cb00f236c403581f5082e00bc014822708ba038c10c8dc51b82199c0818db5046e338210cc46305fd07d6014802f044e03943ef81f181c611e46e040c5823236ac0e083470236032c0848029005e00d41138dc703e203943ef80e31b8211d423b84731b7a37146df863709be03143b0872f13ce1b2c0eec579060236ca062c7df1b8211dc6e284731b7e137c06286b90ca205f428381dd1b5907c66e381f5023236ac04680cb038201e46d8806b04b6440c330867303e2371431b834700f236c408d8119019600d411389e70af20c046d9885f14c507c612d8db7184601e46d8806b023236ac04680cb0382440c3398347023a046c0108035174e2e9417282f714c608942fa8db303e208e45ad8daf1b6a150c10c8a3884b711bc23587d083eb089c0fa860b20d907d66e381191b5607041a380791b6201ac08e811b019600dc01a8ba7174a17d42a48541060236cc19c81f506420c0c12d857d1b7e1b3c6e285990c6e2a9a181c08d0196425452f846f08d636f47d58dbe860309a45aa826280f3190c03c40cd8ac615ac2fa40cb806a032c066822885ff37040828103100903361818dc7060236f417f80cb019a04241138ba7174a0b9416c84270b6e16e4194811d1b5214646e2872b0d622f24403442781960de601a822a8607032c01a8229055e0c0c6dc430181960c0423880cb006e0abc3fa8dc686071834065430180f2032a17fc0cb006a08a406582ff1b8e0abc238414d8606053217fc0cb021200d41808483090a11fc6de8dc51b7e0de411682e505fe0dd2181cf9f12c90bfe01a80cb06f208b45d38ba50232047418182ff1b722fc443c43798602120c6de847f1b7e0e8c2428dc5019603340848037004200a40178ba7174a0f74390903906f20c7c16e8181065204846d54379860216f423f8dbf090a37142418dbd0196042401a822704d236cc1538db906f22064172837592c636a2180c0cb005200bc01a822701c60c041348db3054e36e436687c8860300bc01480cb006e008401a8ba7174a0b74180832d84560ca62b08b50860300dc017802900420b7418f80cb021200d4113811d024236a420c8dab1b7e0c042b48dbd062a16c43898dc4862b2d544268338860308b42e3836d16b62f72065c037004200a401782271b620aac14f82a51b7236d46d980cb0f56338418082dd065a0ca418a8b7d046636ba18acdb1055636e406582ad1b8e0c543e58dc4862b36c41528db3055a371c2c88dbf0af20aac6dc8301065a36ac18f829f1b6a089c01780cb0f5633840148dad0f163704066810909be060435b86bd21560634214842700120e8c5078dbd130a216c6e143019b620a7c6da8227005e032c3d58ce1055636e40148dad01c61e2c6e082a51b660ab46e380cd018600dc01a8ba7174a09a413082c106e20dd416c86490c8e16dc6e2811d062a36a43518dbc819700a46d8878b1b820a946d9829f1b6a0aac6dc82ad1b8e030c0848035044e2e9c5d284851b8a032c334837906ea09a417282d91b5a0dec1c4858f0a4a29cc1808b631b5119a61568dc708fe36fc2418dbd074612146e282a51b660aac6dc80cd02120c7c1968dab03021b1435b40cb855a371c23f8dbf090a3714014878b1b820a946d982ab1b7203340658109006a18d42dd8269063e0cb46d584df03021af433485070a4a36b23c5c2ad1b8e089c23c878a8c8f191c2c785f4912f1194237846b1b8236f46df80990d5521e61538db28697071403487df02c2225c457867b21561c7c8218147001e005c43c8dc706961a846de48af8fbe22da44bc1c500d21f7c0018009000a010c0a38daf0d6241945248bc90d4236f42b48dc710f31194157908290eb089c0a948718906218e11380070f5521860808b6c90bb08e46da485b81de05b445b42578552095a428c1030109212611d8ce0908f) (ReplayFast.packedGroup 6 0xe5a062c05511a902ce23180ed0876137c0be86bd0d72063434584230012029a03cc0f7119501ae02f8b06803327b42df401181260cfc008401381fa09ec1634011816620ca002c01103e233840028db1053e0aac15282331b6a36e46d98daf1b6e0e243d140059b5a004400280d103e23384113806b1b721f5c6e080cb00250046008800501ae0344062800503e2338403c8daf0ff600646de846308ca37146e3856903e900660f8846108da370400c8dc480f307dc0f88ce104561ff40028227020a225c6e08dc708c215a46de4011802207fc6d8806b8c1a004a008c1f119c22094008801383e233847ee87ee802336e40ff8db10022003c00182e500d636a40e2800501ca07c46708dad02c2296c45b401185ca01ac6d481c5000a03940f88ce100ce1a4c84186bf20ca004c0358da9038a001407281f119c2019c00882271b8204146d68db50c2a0df44a08dab0f3e121a021c1f70f09004e0f8801319c1001600281f10f9d00160028db48027032c6d6400583e23384009800703e233840088227174e2e94002823b0482010c6d88daf1b6e45ec7ee81f705ea274c22e82ed00f21e146dd82251b7a228c0c08dac844b36ec6dc8dc7090211ec23a83e71b8a166422a841d066d0016003822701c60014021c1f119c208ec1208db1149236ba002c227000e009c6e081f119c211fc6df84831b7a3fb45e48683090a37143ef81ff1b62159c00287e9116e20246d4400583e233840088ba7174a001402280431b7636bc7ee81f70f0a0b9417e837483ff21240f8c7bb03e208946da41f18f7607fc6e3800700de089c2e781f0844b08946de81ff1b8e001c6d6806f044e009c1108dc101c636fc3ef8461090a0e8c6e283dd0a4a41ec39b848f141e0b9e02c8f8a844b07fc6e388711b6a089408185ac844b07fc6e38483000e01bc11380e283ff07fc28f8db083ff07fc5308a4905cd07fe11285ab000e01bc008857103fe015c0fb803b0a9615b43058fdc83ff16ac112857105ce07fc3f042f78546420a173c5c91b823f4c6d782251b7a11bc6dd839f07ba1c8484a8103000e089c6d986f103e645ec2398dbf058e09ac12b4225844a11d42e48dc0844b001c037801110c636d411c823f1b6236bc02b81f700760e941d88c1c844311fc3d5421988c21c220fac48102aa00e4115418182c21dd2065cdb705ca0bcc1778da9069636e203cc0ef1b5901ae0088874805f06f451f4027820a42ba00ccce10032004e0098db500e636c46db80d3174a08cc6d782c7051212ea00cc007044e199c402401380e620f2008c227174e2e940178029006e06046de80191b56047c090801108ba11bc236846708c2371c6e28dbf1b821064215858d0bea19142488514802300446e2801300d636a401381b91b59009e03c802703ea371a03cc06b1b5201e46d882191b6e0b941128db9003236ac03480cb044e297c84a8221047236d41c489c106e236cc18f88cd0d8d086600882191b8908960358da900f236c40088dc505ce086610c8dc7090a01e417b421980f236c40c08dbd00d636a403480cb044a07d60c080790b5600446e28037005200bc113808f012222a46d98dbf08fa106407182590b2615da03cc07900d636a40fa82ff1b8e08644048ce085ff00646d58121023e00d45d38ba5065907d603c80111b8a004c00c8dab0242047c0358da90196042401a8ba7174a07d46708dad037208646e38329004e08b4172896a843301ac01a82290f261dc20fac06b1b5201e40088dc50026032c084803503ea0d5c0e28db9006a08620fac0111b8a00dc1138091000636fc45b847d08561a0c28884350cca146c24740798022371400981811b7a01ac6d48029005e089c6e084771b5a038c0dc810319c2058403c84b70aca370a03cc1811b7a032c52c4013805200bc11380e50fbe038c23b8dc0802306046de810900d636a4008872b0d622f240e384b901960bfc00990ac8023004403c8db0802301ac6d4801105ce07d46dc4011830236f40358da9038e12e4065810905fe004485641f5847236d40fa84f5044e0b946db838906ee2f4418d41f5804e07d46d64027806e023c0488db3004e36fa0fac2391b6a07d40358da9038e06046de84b9019604244e890ad02c230841738ce110c236e2180c59104d1009e23f8591083100660138db110ba00646e380271b6201ac6d481bf011a06046de80cb021200a4017822703ea0c0407187ab020a33846d68dc102c211846db866d12d6371417282e70e0636e2180c0191b8e01ac6d481bf011a06046de80690196117423f8485208e36fc6e28bc9074612e41f14019830236f40138db100d636a40848029005e089c180801901ca1f7c40982ff01c637046da82e708ee11cc6dc8db71b8a36fc1c487170b6100660138db110ba01ac6d480271b6200646db82e71b7206046de846f037e032c0468069208e2f248818661060200dc113838906ee18d42da85791702338416588cf01ae370420c8fed1b7d00660c08dbd08de01ac6d481bf0196023403490471792440c3398027003236c2180c1811b7a11bc0138db100d636a40df808d00d2032c17282ff044b440c823867317920066112801907b90bfe0c08dbd00d636a40848029005e089c07287df01c6370423b84731b8a258c6df4027804e0de212dc4770ac9009e01a80270433)) (q (ReplayFast.packedGroup 6 0x13ec2e78f5882bf056c0af8efc86b700147118e67016639aa17cc1c506b60c7c2cd826b05f2033c44c835d1c02258c701435d92d23b4c78180b31e0d0d6e0e2813d05f2033c2e783c885f307140a685cf1cad053617c84b702c6053203dc06905ca001c1a68aab065219042a6835b063e09ac237807b01160d744b485d30b9239621aec1c506ba12dc067814d829a38d21aecf090b9a3bd203dc1c5000a01ec6f480cf82be0be203dc1c502b601ec17c86af1bf6033c1ae446f80d211bc6f28df71bfa02442e9446f838a01a42378ef31c663be415080470cd911be04580690ba625a472a443196be106210fc0571f16292409182ab069a3f74305806f03ee001c0a380d7068e2b0c1d581c505ca054420183f708ca118416c872b08623bfc6ff821f1cd90b6622f84611cce37f47b58ef9033a12ec48f807a85573f7402b83471492182c003806f03ee051c201819902a204f418487030aa62ce414b862b06820aaa0a3c2d90e2503e6368806d08c2051c07c907b184a3a0470a8ebb0b8e3a9207cc6c301f203dc39d81e51d5a0df475f4147828e0be43588bc9184a3d347b38ee10b8e39c207cce891d0e03e435143c99d5a3b7c7ab8f5b0b623d7a031c72300c60e6217cc6f5028d07a62e78e7b0b9e3abc7078e891b963aa40ca80b2837f07dc5c7821a829701a40368ea68247052c003840307ee3f4c02b81991fba3e2c0a882e501ca06ac1e482fd03d2048c36881bf00f6056c53790650d86079448382f91ed20df47ae42f98ace12dc1be8f54837f3b447828efb1bce066c0af8c2a82470fdc201814b0792015c7e9819902a2001c17e81e9021606ac7c58fdd0c160b941a6806f13a60be47eb85b30086048c2f7856d0e5611bc7688f051df63c040df870888df056c537890c83d307dc7418ec11d56373c74881b702d207a41be8ebd13a63aca17ec0571f16035c7ee860b069a07dc0378c5f05fa2b0c021811d0e2d0f260a881ab1fa6389471b8005032e0f2470b87e51cc10f267348c2d1ce5052e20183f71fa61cbc1e48e171ce639a425b8fdd1c6e0b940a586b1179225941f08e6f08de1cac73a43c9800e3f4c02b834d03ee01bc2a5821b0aa20f041e481211fba311c5558a488acf3af425b8f628a970fdc02b834d03ee01bc7ee854b068e3e2c06b8a491586159c2b087230435159e5c787028a973f74172872f000e100c1fb8fd30a961cac2b38ebd1ec63da47b2810b03721c222b3c1f7045615842b38057069a01bc17c90df0bea0484021473d83ee1c0c5c7822a8e5f001c0fb805700de046438941e9832a011c0f4875e8e5b07dc39582290a9707dc2a5822a8e5719d41e287028e470f0404a83c902422aaa37ac4b7101d152e30583f700ae2e3c37a856d06b616a42a583d48e2f190410d47138792086a37ac6f50e051c2625b814c8e07015c1f546f5971e0fdc55146f180ba086a368c6d1037e06e40e28ecc8da31b440db81c11d191b466138e788863305c530860b08611b3e04b8f928d9b023437a46cba12e0c3a363c4f309de266a362c05907a91ade27989368d47023c14e90828d3f073c23e8fcd006e430a343c4e3137519d623f86d88ce70f1430a466f82c633d2336c43b08be020a335c66b129e04a40938a268cd7250c486812d12350aae2ac831c854f0aac1538f248cd308243dc4159823605622d6c9bf16c916ae0db85ac8a3f147c2d54487836e121a0a5c1630295199e0478c6480c7187c03144a3820a128a330c4610ed9088604c8220858704141614265a06a0992328c54918e1192630e8c1a8c8f039c463464382be2e2231fc4b3170918f60ca88528c6f196453b44718caa11c2129c40504a518562cf88408c1b072c7fa45c38c3a186c2f185eb0b7e15cc241c4830b85179e07f89788bb301bc5f245d381ea25022e3c1c10f79018e31280628b7b057c57d45b58cba264a0fec06103f916b6074872c8b1b09bc61b438d88e621b20e6c1cd18b90e1e1c3838d0c65114e2d28495078a114a1a4c3490b1916ae01685a916791666301875716f1164e2088723081d163e2c7866b145d163e51a8a33128a28622c6c2d3151115f62fd834f0baa1a1c31e45778b521cfa2b5cef71d6e05846ca44a388f2128a2a6c5490a9a09a22b2c5f70cb62ab229fceeb1d3e05846ae451f8b422cf2235c36708d5145616985d88a2314fc2e98a930b2d0d2e036834a89b7075432484da8a0f116c21544f58372079a25dc1690e7512d60b48726890f059c5a944718c0e142c2de855c88d7195c1ca44559cae342411b8e4c885300d401c86e9132e0f4a213c46111ad0a161428427025204b448b4427927e049c511441d8cba2ab220bc46d0a4612cc1f18741098d0fb6239842a876305a439d90030e4d0e0e086869e86f311a45014377835e016c0d643758226062a1b8c9bf16d105de2ed85e302ed0d8e01c826086af0d5c1b18d3904663ba21b1c23d046234da1abcee51a6a08dc771434b87a211bc33a417d809603a40cb89f302f90cde02b8fd084a309446b582411e290cb60ec812707050c6e1a281ac860711cc223896685ef290417b8b3e85ff125422d42f79482131458b42f592b6250c25f894c853f073c31f422785aa2c62112c605101a0c22103c5a9093d07fe039804283eb081c5fd8b2a83e303d417b41819cfa065c6e640cb8686) (q (ReplayFast.packedGroup 6 0x12a4066436b86d6038a205c3a517e50a4e14986f1052d0fae27184e915310f4e0ea80e2879f2a0c242858286731214071430f8caa0b541b68bc1061e14344068153067200d45ad43c9a1ea1b942ea43bd901a0c3a185c111061501be03786c715950d9e0ad8b4286bb25fc2788a4a86b702dc0d743578286140433b434d8cba032a197ca7d09e22622196ca4b09c6293217ec4e515950be62dc80e285ef0d9c19d86091506160c2e889b885eb31542ca42dd857e0cb2165c1291201003600686ce83fb00340fe41cd801a073215ec00d085100460068010851700344fd406b801a01aa013c00d004d09c60068bd48437003424841c7801a25420e2c00d05b906fe00689968313003462e4175801a1dda096c00d0ef5038e00680e28077003401d4129825a04a448a40df89c613bc566406f89e201ba06ec3431821034e2d48bba813f2b742718aea80eb138c53f407381fe127a038c4df15c901be27789988057168c3194029809209c40f980a510861b7200ec7d302a50036006801d00ea1e844a287b6803b01bc0df800d0cb6156430188a7117601bc014801d098204dc015406f81be06fc006831100e601c4014801d038e1e84440880b110a20bc09b812b0286236a015c07100de2bf2006c075037e197428d80d300e601c4037801d00560af404f80dd001a0b1c10a81750f1a1e443c382b9041a032c74c8d4b06ae0d1c1b2884521a61e5a0bac09f001a05d4410812b115505d6015801d042a034c163802902ea04dc165807300de06fc1ab83430cba034c00e8b4b05ea06b410d80bd0ff2169446f41758056007410a80290f8204c43e2820d05e9003606e81bf02ea1974006807300e201bc0c481c5155217842ed830f0712091210dc07300e201bc5c681e917fa08dc5ba41e982c2056c5b841c5837e027c014801d038a0a2c3f38137169507160df865d031201cc0378244831306fc1a0800d003a00ac4a5840a82eb03740df865d001a01cc037801d005606240f483410c66169c0ba81c483d3034c039806f003a00ac1638215128d062603980710bc2176c185417580e601bc144829081bb0af418c81e90f29027e10d831905ee0be43d982f70436027c00e8029032604c4038806f157203747048cfb02c238a206ec01d037e00a40c98131001a034c039806f01ba02ec2d48aa916e208cc5e940dd837e00a40c980dd00e601bc17e8175031226e413e824482eb0074014819302620014039806f02e90bf60df8341001a01cc0388aa9053617842ed8a0085f306fc00680ea82eb310c119817484370be404fc2f7005600744a581bf001a027c10d42f980de01cc14842f780e601bc06982c70e3a091217ac07300de38ec67d82371c790b2e06982c700e601c4037801d00561e4410a82cb171a0d5a165c2b90fd50af6601807300e201bc3df88bf02863a7c11d8d1884db08cc74e41db83b6067413641bf80e601bc06982cb057a06fc03882bf03b6200c5c642bd8f660af450f87b685b311841f142bd863a037a155c345016e16a414d421f868a169c5da4219837a079a06fc0df0f7e07a6038806f0052007409b82bc838f133403a40df81be222450f888c838b086c4a340df8d36184406f41c1899a1d720dfc87310ca21dc4a28074830308f46b3417b8bea0cbc529415f867611aa0a6c5f10bd217b42f9817b0ae5052e1e28c82828f1e9c2ac85e509fd04f61e983cf0b4a1b7a021c043066d048e220804b073e086463e83ba81f311f453840a988be10ec24789610151036e047808b012237d2067c2f705e902ce25684168143070444583210dfe40e40bf407b895a013c1de40439492010c0fb807b0ac2307203dc07b0e7a3f7203dca49008607dc2b18c1c80c716a417f404380ae0d340fb806f07ee001c7ee8a490c16051c1558043038a01ec7ee80571f1629243058007069a01bc0fb814707ee0aac021810902a2048c17e80a107d60c242a88b8f00c61cac0ee8e8b1cfa3ac46e68eb5030206dc05940a1800e015c7c58a4905fa048c03d8fdd0c160d3403781f7028e0fdc0cc82ab0086042407280d701aa0b940a8840313a61cb405081bf0652048428c863516162d6c06780db1b92381c7478e791d0e01b4230819b11ad036e2e78dcb02963a9c73d8e0f1d46067421340cf9c263a3475c8ebf0efe05a407c40a193a604241a681bf0652048436881e880f7015c52481f702be015c7c58a4907ee100c03781f7000e3f740a3860b0556087c091813d069a010c08482e502a215b42fa872b024201ec18481dd019e0b6405040cf827a06e463581c71da902867e9840300ae3e2c0ee85370b6605440d5819907ee02842e780cf1eae3d6c4b18f5e819f0bdc48640a181b6033c050407b880606647ee815100ae01bc0fb8007028e2924305834d07ee0aac021807b043e15b439585f50242048c09e810905ca274c36882d90b9e0be2067c0cf02990be67a98f51019e394a155c5eb21be15b210fcfdd00ae29243058007069a07dc0378043038b28a40afc541043501ee037805703ee001c7ee81471f16292430580d7069a0d1c561804300f628a42a08c0680f701bc02b81f7069a0fdc0038f8b01ae29247ee860b028e0d1c56183ab055610c402181090806071407282e502a206647e98123043e01ec2f781210ada2d6c2db82590a6e0be4050835b02be) (ReplayFast.packedGroup 6 0x4a61f585b880fb04a4498899b024e284a026c5eb0362169c14c8c730a3a0f14026820f089a2cd41c985cf07b50136312804d027e40ca026c5eb0bc6186c30e804d1f56106423f856d172a0fc2026c04d00fa274c0e441b187ae0d141ad8113012a06fc1eb834506b6044c04a82990421061e30f8b771f9905be1a780b702de1c2c37186f721fa06c4192416f8baa0ac41ad82ab02de19a20c2cb5d09c62cc20c0cac91435045e0e38180819b0e8421e83790d22029a056c47707a5028e2668637092a164a030c08f106100f6008802c8077137c2824013804e121429d40118022089400985f916d5004e19d89b904be0044115825d044a1874009803b083a0e4401e8b6b173e114c10a403d96d62e7c10a806100ae134c067866b08a900ee00882250b3e2daa009c36506760b543194011844a00442a4860b05aa2f3430e80130c52189c32e85f50076045c09a81a308b22c3a01dc0130cba08942768bcd05aa18742a4860b0c4e17d409080110c5210e432e8c751372097c051833b044a061417c81b302a202c405680ff007623b41d584d308120dc2009c0110a92182c4dc82d504ba2f341b2833b044a187426b855515ea004c2fa8aad0242162445080cd0ad9004e112825d0022155424d821706760d945e684d713720dec62b8013022604d460a81371142064c5bf8c31007a0bcc5fb8bf880272f3c33580cb002606ca008c25d06ca0cec00882c7072e2f3416a861d0a92182c31385f502420ed42544011937231d42c585490c16097c16a8bcd06ca0cec30e80d501ae061c31385f5076a29c421080111f2206ca0c3c9b9179a0d940c382590b69061e06b833b030e032c009810503662edc52885068b6b035c06a818b006e10ac2da89a88a23126c5e744d7a2960e5a24dcc3d13fd10ce0128433007217ac2f1861b0c3a08a42e183f10ade2e52219c61b0c3e2cd404080d702063f7c2f743cb8c0610ca199c5410c063f745ff4251972a094216dc2d505b60cca13ac2b90321084e1098ad6827b182c2a0829919060f2c5ff89e50279084e2718ae48323083413a8191100107fe0ff86de8423084c108803a891b0c4c302831c865317b445b42018402090c11d8f28840335f411c8d5e829b080419482ed02990f26036809108ce420a185c1b3035e044c60a42df93de08345104267805a099a147c2bf0791091e2eb82470a2109b632e822280bb01743828c41051e14c211ec45f086e1b5a11bd0430e3e12e423682df10d508c602288b712ba03bc7774021a14e41b401080d51f15071e0e38237047a08c436384b71a2508f66a884b71a2108de41c823d046e22c20b2cafd02ca09b42de81691a1d09b60b2866f19f1071e0e384b71d3209b468b41c78d8e3c72098c6e70262071c18543099e6a11b479e4035806a0b5c184422585aa0d941128bcc88b718a4318839a86e3143c1b8849b091a197c26b8f6c8283050431043c78206116a015c61d005502d605a83c700c5157605b834507ae15740d74621975e2aea2cdcfa10e8a12044da455d82262942193c039064d142e2db859a864719541b786090b76157428580e2848f091c19145518aa21adc482446b8c42186c287853d0c3a12542a3804d092643221dec0d108d505ee878817a85ef0bdc5e6417d836e05f2199c2d5077a0cca054c0ed0151171e2e3853c860b287484b830485b7298416d42339c9634141198e4088af115c55241738b6e05ca14bc15103320a5a367c4d313391b1e41c8d61046235fa33bc2bf0ced16ee2dd80e28ac701742b146778572276222bc6771f15086e10d84568d5f008c05c4593937a164a184c6090612425c2ad44c5965e13145b346878756226a319c6330665166e303859a884f109c5a684e3164d166e2a489e10b3615ba33bc4990a7916c62d88b2109ce26ca2d6c5a108b50dc64df83710b5a13dc5a445ef8c4618740268ac30bdd19b629e8539020a11dc24f464186b2243a0edc1db011115ae5ca856a891b2b4c2468af28c67203418245978032165a0c0c1810f5e355411b8f2083033cbc0c08f12854b0a941568d788bdf116c4b345ed808200fc00245d381de07b22e3c4770a7116c6278868689f7261c27d4353966a3572175c5b10eb6227a0a2c353028a0baa165cb35154a06ca094c129059625c22a8c4f10aa1060e853818320d91636073858c857b00c415e459581ee171a2a2c0f70b2906fe14c81be8787197429e436f8caa0dba14cc5450785056617d815883af189431181d70531089618882248a0b070c28242bd80460af21c1c16b0705174607a879a80f306f403c45c788c21dba2cac1bd18cd006e048801a8aab167c2aa424f88de16545a7824f07d516562ca824f0b732a2c2708a8c8b631d6c5924595963e2ca22b3c2391e9d158e143870c8ac31c041ca455189de240a0a6c5e1029915365848aff09ca2c6a132c54d04ca26b22a6c4f109de268a2a5c2590a75146627889708a1b04d400244fb94ae139452744bb868a2a3a248c11318c511be3b387ad13550f0e1e18c8288d709c41a0839688a7017403081b2886315045bc83a517fd0bd630482f4885319747bb4407878a125422986151f56101a08bc11714a10e161c28730861f18245f7884d061d0dbe304836f0a1a156a213c4e109d22c72132c4f315fd01f603e826487cb03bc45140cd87ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce4292846301f217c42f485f301ca31b4102826102f60cac76c8f31011a0df45e34049800201ac6f84001803a3cf477581031e72149423180e5011602fc24787350e661ce484d864d021e15140538001009200fc03c8f0d1aba066479382b30155043e0878e491dd603540fa40bf82063ce422080bf1e65043e0818f39003a3cf4775852508c60394023819d01063ccc05f8769014d02fe0818f3901ae10d421d86d91e6d020e22087690e8d01ae0818f39003a3cf423180f901ca03ec07e8d5d1e4e3bac033806b02b23cc41be82a10a8a096435f406b82063ce400e8f3d1dd6149407d80e51d3e14fc27a86c321560baa00ec0f902060394775826700d63ccc00e8d5d03f608c4340864d021e046c6f88eeb017e3b640ca8e4901f204540418156817f020c07c80d5017d046e0418eeb01f203540cb8ed9017f047c0c5401d81063bac07c80fb1be200740cb819d1db2392408f8132803b040c79c81011e4e173479f81dd02063ce407d8df100d63ccc3a3868b0c9a0404793808301f23bac13385f10bd2039406a8c6d18de3cc405f837d1322079400e83051d3e050c4be408380d63ccc07c8eeb04ce040c79c80e50326020c76c811b020203ec7938df118c6012c22087471f8a1a2c32685cd1e7e136c79880bf06fa0a8443481eb156215d429484611e760ff479a411b832601ac79980f91dd6099c08180e51aba07ec11886810c9a043e15581e6815f043c74f4083832601ac79980f91dd6099c2f885e90be6040c79c80e518da020c6ae81fb00ce08c441190ab1be203f40f080af01623c9c0bd8f831e4a3cdc22f86a28107064c0358f3301f23bac13385f10bd2040c79c80e501aa31b4637810101f63c9c6f8804b08821d1c17c868b0c9a173479f84db1e620df415081eb09160074112808280d703e4775826702063ce4072806b1aba040407d80591e4e37c4045811b1e7619c42018f3500da118409c81c503e239240d5804705f20294342825f0d263cc4151836483e3100c55241c59dd601ac6ae805901f637c408d8f3b0272100c33880f90be217a42b9899e8273064c0cb819d1db204e4724411b80d6357407d8df11dd603540f8811b00d6357407d8df101f23bac13381031e721cec3648665038a08541d283a71e6a3cdc21d8594838b040c79c811b1dd603e4133873b0d82426c294806b1aba03ec6f881011e4e039448c80a7038a10ec1d38f3684cf06ec0dc8f3102b23a7a10ac0fb1be203e42f485f301a231b46378049008e3c3472481150bb1046e77580f90be217a406a8c6d18de058c00e8e9e80d73bac0818f3901aa01dc0fd811b1d3e06e40358f3b0a520bac340864d0416099c0f8c19d042906862438ed880d73bac08d8e9f037201dc0fd806701f2040c79c80e50ce23cd423081a101fa3c9c1ad90ab0d463c9410281f10122023479b8ed9023e01aa0f8c0771dd619c479a81a101fa3c9c033811b1d3e06e40818f3908c207ec1ad90ab064a3cc40f8836589b63cfa1adc07705d50c9603b8eeb0ce23cd40d080fd1e4e040c79c846103f6019c2e8867b05d5046e07c811b212d07ee07c85f10bd203546368c6f003a14fa0e2c0f901a209ac139826f1e1a3c940fd8065038a098217cc0f90be217a42f98c6d04d609bc0bd8f2485d7357432382679be203f450540f981f20c920dfc45f1e6d03e677582eb1aba00fc07c8f3b06b6040c79c885b0cfa426c0df8f3306ca039406a881b042a029a0dfc2eb1aba03e479d803f10b619f484d81031e72035422087471036085207cc2eb01f104ce02a813281f30d6c17c80f91e6a3bac0d0cdf11aba040c79c846101ca06fc09d873703423ccc133848f06cb10d421d8347986a3cda133c1030a4e3ce20d0c1a11045097e1a3837d0ba202fc43341e181f635740818f391e6a118407288a282773bac0f08d5c81f3040c79c826718de31b406b835b0ce23ccc0818f390882097c79381011aba04ec2e48f3f01f218e432285c481f33ccc0818f390882026c1ad80e518da31bc2af80f91e6e117c24782ab8a363e9a09dceeb0e6e1cd4855909b055604ea07cc0f90b5a0eca1adc1031e723cf41ad85251dd50d6e79e82f91be23bac1ad8d5d05d70404175435b82063ce423180e5037e1cdc221848e837f01dc06a81be869f294479941bfa15606fa192cdf105f303f4175c25f1e4d0ac63a78646855701dc06a86470dd614fa133cdf101fa173c793400380ce1cdc39990ab00f2000c45b425f820609762e78f3884b31b34127c80d1db108960348e9e842b39240fac193032e0dd476c41e18a7e059c86a8e48837f191c082c53f02ce06fa081c1051e4e040c4fb41bf8dd639220a0ced9027f203474f413b90363922094ceeb1aba14fc0b381e11c9102de15f81ec80c702dc2ae8062805b07d426c802d027604a4175813f135213ac19f826b0ce618542aa8b9f13622c8a09dc13b028204fc1a78abd071500b609f826b135200b45f38129037e0e2a108c20d161907d6213838b09d604fc13589a903ea17dc329851f0a1604a40df8be6838f18243658a3c837f09d409f413b838e07d409f826b0422085c27589a90686037409d81bf005a099c127833706c108461c5813f041a13ac4d4834304d607d406e813b005a093c7fd8c50838f13ac2d282ea837f196c252413f935213ac23781b105d5) (ReplayFast.packedGroup 6 0x79c361828b20ca072c74f84b9160103660248e49008e022c236806d0a3600740e1819b1dd603a42d589190e521b04135903903be0c7c12483ed06c63c92068c0491c92043400e85131e66031631f84890e4d02ae25c813e80bb000402e85c100ba0e9479c80ab1e72357407980491c92010400e83f5116e1a0432680c5000e00042e482951e7d031628d853700e30124724801d03a6073c74f8eeb1db2065427a405d8a363ce40248e49003a3ccc02e8071036a03146ae895d01e61a0432680d108c63cf40e78eeb1db206540f340d1803a3ce46ae895d0d06199428d80771e6e1b5c21a8f82818b0384000835080e33ccc0248e49095e3ce4775805d00923924799851b003a01c479e81bd018a35741fe841f1e6e10dc3b18b351be1031628d801d018901c602e8f330a363ce400e848100e23a7c0578d5d018b01dc79b841f099a250a057c3fd0ec901de4ae9111047901c62408f391dd603dc0248e491e66013c0008367032a29d4071405d9e663cec0248e49095a00742ee894280b710440684045808a216a028c3f701b2282a025c52f0519012609a802d0a3600740c9804b1be2016c0d18eeb1db206dc03b8f3300a23ce407b81e70d8642ac4ae80491ab9014603b8f33009637c477581a31db206dc01681930a3600740288d5d008a03bc47d81e680a3012c6f8805b000220dc1298f3b009637c40d18ed9035200b46368c6f1e6a01442238495089e3cdc2988f3d096601c2028c0771e660e7c1298f3b00da012c6f88eeb03463b640db808d0352016c0c9802d000231b463780bd00ba1aec1438a3b0a623c347928f3d00a207cc31f87210c321a64057405d8a3600746368c6f1e4e03d40f386c320f618fc79e805d189901de0258df11dd6068c76c81b7032600b403b890b018a03ee7e98d5c818b146c00e80ef03ce1b0c32690ab018a20ac78640c58dfa11346368c6f09ba09fc02e8f271e4a0c243334077809637c477581a31db206dc0468193005a146c00e8f3901ee079c36186c92156199403b8f3500da118439480c51aba20ac04182b71e1a158c79340c59e7201dc79a84611dd600b428d801d032603dc00081f102063cea03bc00100ee17046ae4077809637c477581a31db206dc016851b003a064c79c80f703ce1b2433286c3215601dc4158f0d0106158c5054083886a11240df848e809700b40c9851b00963ccc0418d5d1dd6031479c803f81ce0074323803f0d023cf43268218818b031476c81a51dd6020c6ae804b1e6600b46368c6f01f63cec1ff853308960f342a9829081f7025407381930a36007400086470cfa1a0484d864d03ce209c0dd8f3d1e6211dc0e6812d1e4a163479340c59dd6020c6ae802d0a36007407d85aa81073bac0628f39005a012c7998083000207c479d81930a36007429b80fd1e6a1184081c0e50d323a7a072c1b909ea12dc07286be81fb0fdc3a640c580963f4c799408381da3f4c79c404b809603a4775404b832600b428d800100963cec07e8e9f0206094c0628f391e6a118404141038326146c00e8d5d1dd603ec27a40fd805a064c28d801d0002044484b8f3d0d32357477581bd056103ee36190ab0c8d012e00080fb1d3e012c07e8ed9005a146c00e86470d0219342d58eea809703ec74f81930002072c0258441087a3ce41458f368097012c00e800101f203f634c8d5c81f7012c0c9802d0a36007407d84b71e6a3bac27a86c1213603f405340fb8096064c07d87250d160f7c0538f3501fb10d421e8f831e6d03ee0c9802d0a36007432684f51dd503e632380e710b1039638f904307c6005c0a4403f81ee007401f86470cfa426c0538a07086a0d1a001c1bd01ee007439b8739000642ac32686471056174c6f882b51e1a083c79340099aba007483d90ab116e002435040d992ee0a42068c01d12ba1a0c332823d083e3cda066c7410991007600e8eea817f242c79a40b78ac60a42055cbf30153172479f40a184d602a2014c001058d0076000801d1aba00a474f815b0de63922024c0011f1500a6406801d1aba00040148e4902d2012479d4079800201264258b451e663b647248195212e3cf4024840507fa3ce418480f70a4a020c0a88df0809300040424029803a35740008698803b007403b816d1e7604ec0b38e490a7e00a4024813503a2064c0708ed91e7a04440778a511e66011485383070c0a2edc48884d309aa37c463182ff019a10ac79b404980ee0412014c077101a14fa00ec07702763cf40b38e490a7e044407785f30bd217c40248df1007e028417282fb05aa0b5c7988a511e6600a479a8309049e00fc79e81bd01de065c0668f371e6200fc79e806700f202ac79282a7003902ae0458261060209ac79f80a5055e29aa014c11118da31bc0a9880d01b23b640cb80cd1e6e0eb460981fd0ade3c3418080291e49028603b81671c922a5429f4079869e3cc401f808b00ce00043b6872120f6426c84180a5054209ac035c2c71e4d012603b81671c920c3429f401d864202340b88321011a05fc05086b9181d000606880d501f217a477580011be203ec6ae8049032600740b381291c92016c098401d800237c407d8d5d01fa3c9c00e8f3d1dd6040c79c80e500f23c94035827f128d01e60de852508c6199c32680b680d700046f880fb1aba019c07e8f27003a3cf477581bd0206)) (q (ReplayFast.packedGroup 6 0x3ce407b802b08ba11ec23e8f351e7a026c0de852503ce064c49288a31ab900ae053802918da02dc6ae892517360d1405d852f005615fa05dc0b71aba2e6c49280a700920a7c18d40b781023ce47758527003a020479c80591e662574340864d014e3bac07b8099000201c407140a79dd6020479c80f70092392400e8f3d037a1494497809b80b23ccc014801d0d8642ac4ae8d5d0136211c79a409b8d7e007402c8f330d8642ac4ae8d5d20f63cf4775802900921984055823700f301e474f40819dd604a4014407f90d612e43588bc90ed901660248e4900fe37c40408059002d02060a4802880ff27d401489b107fe3ce423f80a88053026c6f8802900a601fc0408f3308920fdc4d34081814e064c03f83ad08f6020476c80bd1e7a070c0248e49021a026c6f88f3b0856111c79c83b11dd5029e04d8df10052014c05e8f3d01023b6479d80491c92007400080bb088e112479c8f330a4212b426580491c92043400e874320020334393407f813637c40148053017a3cf479d80491c92000479a84b300fe02ec21a844708923ce4799866118fa1fc203fc0bd1e7a3cec79a84b3009239240408ed9021a026c6f8801d0326031479984490cea15c44a44029817a3cf40408ed9013637c479d8413005202dc79c807f1e6a029c0c980d0814f12cc0248e49003a179c79984ad014d02f605e809b1be201247248f3b08923ccc256804f086a020476c810d003a036439386a50cc60efa06cc0491c9203360ca8eea817b11f404d8df10002033427e80bc819b11f427e8081013637c400080bb00920c6a040c0990002020479e847d0143073c071408181423ce479d84130092392400e8521019a3bac0de80f703ce1b0c83286970c863a7c0e580810132000407140cd813637c420980a11e7202dc79d852108c601247248193124a10d42248f33009e12b4066848f0e6e1c641df40cd81423ce407b8eea816f35740798028814331bc6368001013637c40508f3d088e11cc79d80491c9200744fa8f8308563ccc79a839d01663baa050c4470132073c3a483030a2e00dc012854f034e3f2c05e85a3131e14c42dd904881373cec0248e490136011c77580e9033a028400b8f3d016e3b642898f33095a033474f83670a360a7a066c13b103d02de77580a11e7a0124724819d002e3cec08781d30229029e066863e8143104c05080491c923cec00e80e9037a0674291801703ce04443618f3320f618fc08240a19aba039c014407f888e107c1fd8d5d01e202dc793405b89020eb420c85791f0610d404c80491c9200040718071039e075436086bf0d923b647758f312072426c332819503be046c369831f1e723c945d4848f08ca3cfa014cf3b1e6e01247248d5d008200740148f390a4222dc33d86810e3e193c040807f1e6618fc02d8f348103148479b80491c92007423d8f35096612ac263407f9e7600a479c85211aba118c00e80491c92010445b86830cca123c21a86d880d7012472481cb03423baa014cd5d000211cc01484a100923924020801d086a111c6f880f900b3067477540299e760124724801d005212542228f33007f12b449840299aba0004014838d14160a441f985631e6a37c407080d91db100a628d8f3b00923924020801d1e6612b445b86810c9e132a00bc0171aba05040248e491e72011c00e80f9086a10ec79b83a70e923cf409f8eea802f050400b806500923924014810b1d3e043476c81cb1e72011c000808108063bac79d85290b92173c79f8f2704423cdc05082c6802f0004786801704d609cc03540179e7203b40248e49008e0294344907b028200fc02c8029002e000404083f71e6a11841ee403f80fe357400e86b4805300740a0803f1aba1ad4135807f00ca00a4793826f14d23c9203fc26b00020b1c4a3403f828200042e08f3900fe05041d3803f086a1b142e485cf1e7e3c9c23f842d03322e7a01fcf391e6a118401f8f3b01da01247248047003a029c344868f20f61a54332812f091e12fc1f0407f807e3ce407680491c92011c00e8f370876029c3448695025e050400e80491c92011c79c8f3b1e6e10ec07c8d5d01da029c347866508be000424784bf071e170479a403f9e7201247248047003a054c6ae803f1e6e10ec07c403f82a6357479c80ed00923924023809b003a0ca433d867d00fe40040978eeb1e7201247248141027e00fc79e851b053e138c31e8ed882a72d140a0cf3900923924023801d1e661d1c3448695028212bc097414180923924085810d028104c60988eea829311140948eea827f0124724819d0a4a00fa09dc52b0c1904e60248e4912521aa484d843f103504ce21a8445088e046c7998df10d121a2c832864d02723b642ce813282730124724801d021a16ac270817c826704cc0e7825a82673cd40248e49003a000479e81bd01562c0409c412988e600040948d5d080a127a094c0491c9203bc09486810c9a04cc0c9819d0a2e37c209cce9f03960a2a099c47300021284098c01d0a3614b40f381bd1e7904a607780491c92010408fc01d116d046e0248e49086a111c40d8df0822b00041454111874e0164200883a821f0124724810f1aba03bc1c185131e65043e0248e9f1c92043400e8fd31e661c9c34e904318b604162ce8f34820703d445e40e18a363bac0248e49003a00040de80e9033a) (q (ReplayFast.packedGroup 6 0x2e0018f371e7a002c233845f1e6a3ce401488d91e6500a679e802900063cdc0058f3b009239240158d5d0082216c33e864b08ba000425683a1077210f420a8df1090e024c043402b9e7a00a40018f370016119c79a845f1e723cec0248e4907f61d3479984ad0eb216cc57040158092392479d84ad00063cdc00e8e9f02162cd402e8df08017005479f802b1e6206ec0148f3b1e7a000c79b809100923924000800b1aba0104077885b013219f434082a1054e426c3268f27001a011c03881cf1be214a476c827b1e7206541c186fd1e65002e00a8f3f00563cc40148f3b1e7a000c79b80491c920004029800b00b20a9c00681cf1db204340ca80691fa63ccc1d084b500f6198c35240698092392479e80151e7e00040158f3100a6002c02c82a7001a073c76c8195021a074c74f81bb00523cec00e8f390a520ec40728f3301fa3cd2005c0291e763cf40018f3700923924034800b00da3a7c79a809b1e7203f479984ad086e020204dc06d1e6a3cec0248e4911b20fec79984ad10fd014e79e80291e760124724801d01ee03a407a8f391be23c9c0498053004e1aec0e782cd1fa6142479984ad1279016679e80151e7e12140158f31037600a479d80031e6e02440248e490002297c349909b0d7e011c6f8809300b20654043c0a11db101660dd80031e6e024434986bf21061c6400e872902061cec28d8f271e72128c20080591e65011e0dd80491c9200740ce80171052040c0f2826b1e4e0dec161401580563cc40dd80291e76000c79b80910092392415780151e66021c6f8804701d2005c07d809980ce0262043c02b1e620abc0dd80291e76000c79b8091009239240438d5d00ce01040778099a09a216a043c0151e6600ac79882af00523cec79e800118da31bc07e8f3500da021c79c84770dfa179c2268401068a081c298849c810f06ec0018f370122007400080f70a52316439486650107064c0418982802b00ac79882af037600a479d80031e6e02440248e49095a01146ae801500d2002c0368e9f1e6a020421b8f3907f621fa040c0031e6e0e840248e49009e00741dc871b049604bc030c193032a2ccc76c405d887a078a00ac0031e6e02440148f3b00563cc40dd82af008a35740248e49095a0edc00a80f701d203d479c8df11e4e014c35d80590e2a1c7c1e88f3507f6106c2848adc80b3000c79b83a1009201ec724401580063cdc04881bb055e01146ae83a100923924256804f003a420c52f898d0d2a1c6484a86bf077210d421e8df100a624945cd819304d6040c3938f27002a28ec12b8f24808b019c077904d008900ae0148f3b1e7a000c79b80491c9200040ea802b08ee062479280591e66013c25683a100ba357403380ef008a19f4855864b077210f46f8809302ea3cfc03081b703723b6474f860d02320dac42b405d809239240148f3b00b23ccc2568f3d00063cdc00e800100ba3cfc41681751be2025421e81e3021a3b6202ec0491c920164799804f1e7a0754000802b08ee062479280031e6e0aa402e812d012a024c76c81ab098637c43c1843d0ae901762e58f2680b300ac07d80ef009239240208f3d03aa0004015847703123c940148f3b10b619f484d80591be20674052858d04d623dc79340598002024c056402b9e72000479e80171be2024c0ba80a880533cf40148f3500063cdc23383a3003a0124724802b1aba0104077892c805701640158001010d005e0248e49033a005a02dc0e901de0d4c6f8405980063cdc0148f3508ce0e8c79983dd0056000c79b80291e6a0e8c233872120f61cdc02c851b0a5a3ce407b8437091d016632580491c92013c0018f370002016479c8477229e127202cc64b086e0eea015c02b00063cdc0148f350746119c0248e49003a0ffc2018f391aba03dc020892c8057000c79b80291e6a119c00e8f33005610141f28d5c805700a47998f391e6a00ac76c81cf000e00042e483391e7d00ae00380031e6e3ce421b80f70092392402783a308ce01b40488001021a065400b8df10b9e17240158f271e7e3c340ba87db1e621c5421288d70c2e15e479281ef04f6098a015c0010b9e4094793402980063cdc00e80010ce23ccc1d080291e7203dc21b802b07fa183c6ae402b800200a402e8759099e143c32983ca8053120429686a68007000c6f88eeb009239240ce801700b23ccc0278029003a04a421a813301f23572001ceeb00b63cf40de802b088e3ce402d8099032600ac2238f391dd6016c79e852508c6020479a80f7086a00a420f848f07fa000c6ae405b81023cd4775802b088e3ce407b8c131f56016c28d86510a1d026677580f7003a3cf404d852503cd0206775802b088e3ce40248e49003a02dc76c808d036e065405d80bd014e020404c800101c6075479882af054e0a8479f8f270b2209ec3578262817b01247248eeb016e3b640ca81b7011a029c040802b088e3ce402c8099003a00043a981ad067e02ec07181d51e620abc1538f3f0b223fea05dc46100da03dc2938728816f020400080990142029e01584471e72016479984611dd603dc21a80491c92007479e809b037a14940f3848f032a1cdc76c907b01561982040c02b088e3ce42308eeb01ee10d40248e49003a11f479e809b037a14940f3848f032606543998ed9046e2ccc74f402b9dd60164799801d0102) (ReplayFast.packedGroup 6 0x1aca03fc13502a20c2a026c13511f2262c5d6804d013901ee611853880ef3f0c1a1801d169605440b2405980b2196c437405980ee084c32d8b4100b2156203cc64111fd01de58284ef162901c65db8707166e2944248855680db0c9c19e870680d72eb447c4069899a19642ac848d1f0d019e495805b0066249a030c541085e002427f800b057a08a202ec311039100fe00486de804f18ac19f8bc106da2f8c01f870f004d016e49884e3126501662f2814a80a72514051404b8cba012a028c05508ad013e2ff8144809703541de404986e618742198b2c80130ccc14c80091fa9002e301843109fd000e2db86070006002a023cb35010a2ef41e340458cfe12c2020cad114f6277413a8a10807f2f8c1b682d5112a04740e3403b899a00b2019c945005900be2388601126a18442fb861b0a821604017813d00661d2c2188fb505da1a1a019c98b1faa12a47d0814d17fd00be2c085b70a8211c430089350c2219542ac836f0bee186c63985a71546261421882ef029a28f401983a90766012c10d402b8caa0db417a4027845e29845ee401d952a060a00dc66b0a19005e0d7837701fe010200ac5410a3a26142cc400b8a82167c0b98a370aad00262d38aa30dbe1664032868c800f19dc10b849b058a0c7478c40038cae1612000ceeb000e005c6f880090002019c1a940018016001c79c852501ee000c79b8469037a02440248e49003a00040cf872880030054799800900023a7c00d802708163cfc151802b1e4d009e79a80031e6e0e8c855907b000e3ce407b80491c92007416c803b152e357200dc00700163ce429280f7037a0124724801d0d8601840f34001800e002c79c852501ee06f400e800100363c9c0158f3f004e41943618772804f0124724810b002a3ccc004800b003a009a015c007002e37c400a8f3300be00046368c6f055e0aa47988f25147609ec22883870591009e435840b1e69006e003825c802b002400380171be2002c79c852500063cdc00e807706a5002600580071e72149407b80031e6e11a40248e49003a002479a80151e66013c1d0843700ee123c6ae873707fa1c643a88f3a802b002479a8007002e01446f84009800e005c6f8800b1e72149407b81bd00063cdc00e80010746005479980091e7612cc16c872520f6193439b80830e7500560018f370746002c0038f390a4a03dc234801d086e01dc2478d5d0e6e00ec83d82d88013001c00b8df100163ce429280f7037a0074000840300121b0c39b808303cd001e00581bd00063cdc0248e49003a00ac799804f000e005400d840507f2357479a80ef116e42ac1e4401b802a001c0158f33001606f40018f370092392400e8027008e01146f880e9087a206c00d86890d0a426c27b9065005e00fc49480671e6a3a7c6ae8475039602ba022c04500a63cd2022c027008a0052029c007009239240158f33009e002c0de80031e6e00740294047804e005400380031e6e00ac79980491c92013c0058469037a00740238df1008a3cd4029c05b079241ec85588b712ca00ec6ae4045800231b46378044808f0e8421e881b0d22108a022c745004a00dc23a8041116618ac0d3818f0e7e02e2020c44f040e26da01fc00700063cdc0058469037a0244036805b14bd009e0018f3700563ccc1d0800b0092392476c84df0c7a1af40c68379087a37c42438352803710f43b140159e7600ac79980031e6e0124724800b00363b6401f809108d206f400380451aba00540138212807f000c79b809100563ccc0058469037a001c0228d5d0092392425683a1003a0fec20b8f34804f072c6368c6f0966271479a84750e8a0fbc1d782271399006e086819509be12d440e863c800f002c000801b000e3574013803b18963cd201dc00b009212cc05584b900f23cea013c3fb080a3cd42598f3a800f030c0158f3300063cdc0058469003a010401d800711463cd2003c0491c9200041fc84751e76190c0038e9f004e038a01dc02b0076030c0248e491e66013c00e88b70d0219342688131032601f2013c0031e6e072c604806a8037030c00d8d5d004e084a01dcf330092392400e803f1e75009e0248e4900563ccc02780031e6e002c234801d116e19ec340871f0c9e1db479a83f91e76148c4eb401b80063cdc0158f330742002c0248e49003a006c1fd84051e6a02cc79d401b808e3a7c0248e49003604240868b471db1006e0238e9f00a63c9c20d8f0d0192030c0158f33001606f40018f370092392400e8001004e3c9415382a903e63cc479f801b0ed6128c32680950126146c63081e6804f011c74f80531e4e00ac799800b00063cdc0248e49003a025c0138f3f055e3cc40e886ab1e6a00ec0628f3b158e37c421e881b12de0f4201dc0491c92064c0ce8c811be1009e0018f37001611a40248e49004e128c0e5851b1db2065401d405380020a8414e82a31e623c9479f80970ed5011e0018f3700563ccc0248e49001624a40208d5d027237c459a80491c92042c0018f3708d200741fd807f1e6901067ce868101860124724802b1e66013c08f402b80563b6404a8047039603ec0018f370092392400e8001008203bc45b867b0e3e038c23a8c251e69011e00580491c92007474f8fd31aba010407788b70cf608dc05f402b8016000c79b80491c92137c24380fa8053010442d90b50415)))) (q (q (ReplayFast.packedGroup 6 0x841e5400b813e169400180df05f90026004800b0b4a027a005cacf09de2b7a004c0350066027c2d285410012002c11486e90e9500d6217803395c2138c5774023957e00cc55940218a82182c0108b3b090615ba010c54117c60b5430f85f90c160bbc18a8331024218c40ff8aa280332acc560802d128a2afa008c337177a13e2007ca1b06b22822006c00f0e51001e00689ba80070064008800316ae169c2fc85b1068a09540d88b0e80070064008800315de001c0c28b6f1169001e00880068007006401080110032000c5ab400d89e22c82001c5f913fa008c0068aa104ea2d840018184801b003401e82f6804727f415c818500062d840c88aa10632057a010ca2d00230084329860100460dec0088a24805300ec00b4023804200b44a284cd006e2b12010c02306f600a4189802080532b642748ae9013e00bc57640278a86009a012c6530c02156c01a822b0609008e04f8ab500c22bb2010c65307962bb200cc01915e22d640168407139100665b2803b15e1001619f8bb4800300641a0800518fe0664021865d0002134c0678566800b054400c834100520b0401082e71f16008c0128055009616a42d181b30cd6006c72d800517862c4421e8e5e8097054401482c11f16015401181d70042006402688fd00a2012c00c8bdb1cc62aa426240518032255a026c15100520b047c5805500460b9c00c8005009a255a002ce3f1cb6001473082350002048c72e8beb0b923992026c1510052008400c804b946204ac59740298682116c14d4021858206641738b8280330d0432d87b1153e10bc2f2839b045e0b040008019004206647c58c7300aa08d44af8ee71d36056c71f40198682196c1cd82c1153e10bc11787b10bca005c30885610032133414882790512165c0264019801e184454f842f0f6217941a0865b07360b042b0822f0002005c148823b04f20a241438d3b19de346400c82a5037203a46ca83170b92363c1fc83ff1b160d2c6c44011805a181449a400d86de160c1b48a83079e0cec4dc8011001a012c187400f801e00a427384f1113900a63ee84e30fb1003e02c802d0bee064c060800f018e0234048808f0a3619640288649068a017c04e8bb500e20a0c0398edd03463944778806f00da3d3429e81690052079c6ba86c308021a5425a8f4a80e7192402f85f70cb202742bf86590a7214ec2668c2880e317dc32c864900be027410f807101b619642bf85470b0e14d2038c08b012201c41a2864900be2ed41408ded04fa08fc6fc406f8cb2192402f806e80e3192402f85f70cb202742bf85470a6a01be266807680bf0fa456d861f04d20fa410e8091011e300464586d50d3e3242028c6590122022c047805107d243c45d98c8b1f321a7c29d405180be0142036c6591832171c039405180da0cfc028806f1021014602884e3102d0146038812b09c6014442a40718116023c3ce878f0f321b6c37d8179119101be046808f0fe6213c106820280db1964036806f1122139444e406d89de138c44982231189017e016865d00b2005c266805f00e20d0c16580790fe6138c277806c80f30244047864900ee187c1f4836107b22ee40c340778bee027444184ef10f501c6016805900e201e402f807b01a613bc03b407b89e21f0a03cc39907d101de27887d480e300b402c805f10221ea43f987d9024e0144427861f09e6034c448405f802e133402f888280df088c452405f84d6005c26685f709e201bc13b87c708520d0c165805e80df005c26684f104d61974037878906860b2c02f84ef0f4a088c3da406f89e209ac09584e300a213bc03687cd0fc61f5430f833b04d901b600b84cd06860b2c02f88c506861974111889280bf023c1f490f106c1016646884e31159014637c86da809b16fc2b5805a80733f8414d4017805a00dc02d80390cb6171c7e1805900f60d0c01b82cb078601342fb807711ea2edc214866d0b36005c08988f9026e2dcc08b4039809a01bc01bc945009a01c4028806d00a201c401c8037128a1c1c32d8fc300b201ec02683d5166e008c02f8b4b045a0202028c0710cb601340a8805116960992038c65b0a7a12640388c1f0e22051a038c65b0a7211ac07581c1007214f424c8fc30b5e01ec4a2804d0bee1c1c52a8071131623e45d1855302ca2d2c2b283850722019c10081db00f101c6026865b0a7a126429c846b01d600e44a2870714aa15642f28fc300f6020c0388134810701340b28b4b0aa100e601b865b0a7a12640128f8b00720f0420640398cb614f424c85af004a3e2c7e18945007208b401b853900b211ac03d85f7064e045c1c886bb176e2d2c040c285155e08d44f440378cb614f429c846b1f8616bc03d89450a3617dc1bd8081045e0fec01b8025026e05940418327048a09341c483910d762d2c1428005046603a40dd81ed0d8642ac1948cfd046a33ea041c65b0a7a242c040853908d603ac7ea81468103251432d808102aa124c4d0404d8cb600b402681770ab1013601688c30112021c041802d009a3f0c32d805900f604d404a807d155d02564b684f105bd0226016865b0a7a196c4378c4e810f196c016804d01ba230c1e18343059621bc7e1822f0eba248c1284083805a01342d2865b1349013610b85af11860cdc2d2865b10de3f0c5d185f70ab2178c0268429072201f404440818902) (q (ReplayFast.packedGroup 5 0x41218c94801f17e42fb8af480030024000801f012e00c4049898114d90006009883f0bee255c008862f0c4e0b1c00a8001072a074400740158bf217dc4ab8b6b107e178431783190712006463d801b00fe04d400a801d04822dea00ec01d04822dd200ec5f712ae058c0b08b9d09a6018c45a401b8bf217dc5978957146204ac3178bcb178a058c0f48bed0d5a3e2c17388fd0616134c00d80b517c22fa4220801c803317dc18c862f0396053c30985b0802717dc00885f901c62dac00886270bee0f9c5eb847900261b3a008c5f70bf2035406b8101004a0b0400c8957093630c45bf801102ce1bac5e74025820203542fb89570bee0c7461d82f102ce003c3758334804715cc5b540218bf217dc4e1401d8bf217dc58840198bf229941388216802b17e400a8b7516f62dfc60381e8802b17e40088bf5186205746038bca802317e40b38161178a01ac5fc400f980a2e2c0b08c3a801717dc5b54009806600b400485f70022016c109800b08520d0c165805d003a0d7c0a1832c80170044019805b001e005403e90fd0016084c16886e10dda0064217835c803317ec1ac8fbc802b00b40198011001217dc20e832f005a00cc0048193000a01d4011401180b6084c010801900461304253800f025600540048011008a0edc551809e804700b400480331336001453e4021802a0084005800f00220a3a010cab309c62ad200cc019006613c40114019801e005402d812703b2004449082e28023002410486df013d00361aa82cf05c21b8c385838109e20032005c01500160024019803f013d002e0058011002b2b7c2718aec802300b401986590795002e0198311005a016c0078659001200544478ab715f2186c04f800b15da2a0416e899f0976277c162827515ee13942a18323159e004424b80b1020d0056109809f006600b402d800f0cb2002436f8aa310de08241db84bd005e2b8c09584a70089003e019802d0cb2002450b800f1436027c238886f005e0052007c2131426003c2538019140a17f431a802d001200cc0c08a0d0a320014504805b06921bbc33c86f70a2a1e047b78247176215ec2c7400f8032281431a8033001215940078a0900b60b4c1ab8a148033284c00c8a0d006600b400485f709de13c45088971008e01742144019857e284c28c8033005a084c0048005141215f42808a14801b0d54377870b0efa0ba4544804f06fe1fb45d882ad01ea140c006400b8c020db40158025004e0b6a002c61f0009002604f85a50012002c55884ef0031002e00584ef09ca2b62005c00b0c6a18c43148623013e2a3c01985a50b3e2b444ee887d0576221c1968041159e) (ReplayFast.packedGroup 4 0x4645a8b5700220f14004401196ae00442a081848023320c5ab400b8dc21de440a87ec800f001c005802d00d20022007c0010aed002e00380290011000600585f90c5e18b40008057042e252c0fc829680030004092800f0bee19ac00585f702a22d2c18e4001801618bc03f862d000218bc008829b0bf217dc288401182a2002a007c001192a003c2e78cb0801f002c2fc85df0bb617dc00783fb0046002c0008c95008608fc62b400b80160004009801518d1002e2fc85f716d60004009800b193e00242e48ca70ad2103c00885f70bf2000418c831d09a60bbc1a680188027090c00585cf1731002e009800b0002090c1208c52802700045c3800b047e2dfa005c0130015006659784f100410056000823b04722e1a005c0110bf2177c2ed8015003e006c0058573180e00645e2401b8022005400f85f90bbe176c00e801b16e1007e00085f90bbe176c31385f716d619ac2b989d301960c72005c5f9001500762fb895702ba05845e585f90bbe176c00dc5f7180e15cc0c24015802a002400083f9173a090c65140158bf217dc00d8b91002a2dc42568b2e803717e4035801b02da05ac5e5401b8bee255a00cc0010bf218bc31681f705e6305c1498216802b17e4035401380ca00042fc862f0c5a085c193894b07aa113401c40119716))) (q (ReplayFast.packedGroup 3 0xb42668017000225145624001801200b40008011128a28aa000c011005a00044a28008800300b458e8001041a001409582e30012004432c801300061334005801500a613ea000c02d001e0004001863506f600440038013005a196400684bb0362169c034873f00910036016851b000a004c00187f7139627ac095800d13e1001600180050032244c009863b1239001600d89550032244c00880070b4200b4002821100cd00660038019127206c44a9401b92720066277893a802b00b41bd80110cb20c4c00186350d3621442a58084801f27e4001854d000e0d14008865902de003c54d4013805a004430289350011) (q (ReplayFast.packedGroup 1 0x16002848c800324d400040078bba0002001c003000100160048029000300042718185001200044608b6f0002138c5974003899a0022000c0090022) (ReplayFast.packedGroup 0 0x2d000600140008008800700b400180070059)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36593 : (runProg 6 (evenMask 217) (s36593,get4 s36593 0) p36593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h76 h80 h84 h87 h90 h106 h107 h109 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u51 := (R u56 (R u52 (R u20 Z2673 20) 52) 56)
  have u50 := (R u56 (R u52 (R u20 Z2679 20) 52) 56)
  have u60 := (R u56 (R u52 (R u20 Z2684 20) 52) 56)
  have u36 := (R u56 (R u52 (R u20 Z2685 20) 52) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s36593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4254 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z5308 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1857,Z6188,Z1857,Z1857⟩,⟨(R u121 Z3045 121),Z7023,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4474 u36 36) u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1109,(R (R Z5527 u36 36) u51 51),Z1109,Z1109⟩,⟨(R u71 Z2021 71),Z6452,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3355,Z7182,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4739 u36 36) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R (R Z5715 u60 60) u106 106),Z1386,Z1386⟩,⟨Z2413,Z6737,Z2413,Z2413⟩,⟨Z3609,(R Z7474 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z625,Z4955,Z625,Z625⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5976,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6833,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z4306 u60 60) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z919 20),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1888,(R Z6256 u28 28),Z1888,Z1888⟩,⟨(R u126 Z3195 126),Z7059,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z265,(R Z4564 u106 106),Z265,Z265⟩,⟨(R u7 Z1137 7),(R (R Z5564 u60 60) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u120 120),Z6516,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3415,Z7224,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z431 65),(R Z4815 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R (R (R Z5766 u60 60) u106 106) u109 109),Z1461,Z1461⟩,⟨Z2459,Z6759,Z2459,Z2459⟩,⟨Z3644,Z7518,Z3644,Z3644⟩⟩,⟨⟨(R u46 Z667 46),Z5005,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u1 Z1666 1),Z6020,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2806 126),Z6868,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4002 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4354,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5427,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1937,(R Z6320 u80 80),Z1937,Z1937⟩,⟨Z3244,Z7086,Z3244,Z3244⟩⟩,⟨⟨(R u7 Z302 7),(R Z4622 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R (R Z5615 u60 60) u106 106),Z1222,Z1222⟩,⟨Z2246,Z6592,Z2246,Z2246⟩,⟨Z3470,Z7283,Z3470,Z3470⟩⟩,⟨⟨Z499,(R (R Z4864 u76 76) u106 106),Z499,Z499⟩,⟨(R u126 Z1541 126),(R (R (R Z5802 u50 50) u51 51) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2535 121),(R Z6788 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3725,Z7627,Z3725,Z3725⟩⟩,⟨⟨(R u7 Z719 7),(R Z5043 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,Z6092,Z1741,Z1741⟩,⟨(R (R Z2874 u87 87) u120 120),Z6896,(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4408,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u87 87),(R Z5480 u107 107),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u7 Z1984 7),Z6384,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3317,(R Z7132 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4676 u50 50) u51 51),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5670 u36 36) u60 60) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6713,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3563,Z7384,Z3563,Z3563⟩⟩,⟨⟨Z551,(R (R Z4890 u50 50) u76 76),Z551,Z551⟩,⟨Z1578,(R (R Z5833 u60 60) u109 109),Z1578,Z1578⟩,⟨Z2652,Z6811,Z2652,Z2652⟩,⟨Z3822,(R Z7763 u28 28),Z3822,Z3822⟩⟩,⟨⟨Z775,(R (R Z5256 u36 36) u60 60),Z775,Z775⟩,⟨(R (R Z1790 u36 36) u51 51),Z6138,(R (R Z1790 u36 36) u51 51),(R (R Z1790 u36 36) u51 51)⟩,⟨(R u121 Z2953 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4264 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R Z5328 u36 36) u90 90),Z864,Z864⟩,⟨Z1866,Z6200,Z1866,Z1866⟩,⟨(R u121 Z3057 121),Z7039,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z194,(R (R Z4490 u36 36) u50 50),Z194,Z194⟩,⟨Z1115,Z5541,Z1115,Z1115⟩,⟨Z2030,Z6468,Z2030,Z2030⟩,⟨Z3375,(R Z7191 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z387,(R (R Z4746 u51 51) u76 76),Z387,Z387⟩,⟨Z1390,(R (R Z5726 u50 50) u109 109),Z1390,Z1390⟩,⟨Z2427,Z6744,Z2427,Z2427⟩,⟨Z3614,(R Z7485 u80 80),Z3614,Z3614⟩⟩,⟨⟨Z646,(R Z4967 u36 36),Z646,Z646⟩,⟨Z1637,Z5988,Z1637,Z1637⟩,⟨Z2749,(R Z6840 u28 28),Z2749,Z2749⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4311 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5390 u90 90) u109 109),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1897,Z6272,Z1897,Z1897⟩,⟨(R u126 Z3201 126),(R Z7068 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z270,(R (R Z4571 u51 51) u106 106),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5577 u51 51),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),Z6532,(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3424,Z7242,Z3424,Z3424⟩⟩,⟨⟨Z453,(R Z4822 u76 76),Z453,Z453⟩,⟨Z1475,(R Z5770 u106 106),Z1475,Z1475⟩,⟨Z2472,Z6767,Z2472,Z2472⟩,⟨Z3661,Z7579,Z3661,Z3661⟩⟩,⟨⟨Z695,(R (R Z5013 u106 106) u109 109),Z695,Z695⟩,⟨(R u65 Z1694 65),Z6036,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2818 126),Z6884,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4011 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4372,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5442,Z1025,Z1025⟩,⟨Z1957,(R Z6336 u80 80),Z1957,Z1957⟩,⟨Z3257,(R Z7097 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4631 u51 51) u109 109),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5649,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6628,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3475,(R Z7296 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z515,(R (R (R Z4871 u51 51) u76 76) u107 107),Z515,Z515⟩,⟨Z1554,(R (R Z5816 u60 60) u107 107),Z1554,Z1554⟩,⟨(R u121 Z2544 121),Z6794,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3752,Z7637,Z3752,Z3752⟩⟩,⟨⟨(R u7 Z725 7),Z5053,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,Z6108,Z1754,Z1754⟩,⟨(R u56 (R u52 Z2884 52) 56),(R Z6902 u80 80),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4425,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u87 87),Z5490,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u7 Z1992 7),Z6406,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3321,Z7153,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z336 7),(R Z4696 u51 51),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),(R (R Z5680 u36 36) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6718,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3569,(R Z7412 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z559,(R Z4928 u107 107),Z559,Z559⟩,⟨Z1586,(R Z5852 u60 60),Z1586,Z1586⟩,⟨Z2658,Z6815,Z2658,Z2658⟩,⟨Z3827,Z7787,Z3827,Z3827⟩⟩,⟨⟨Z781,(R Z5266 u60 60),Z781,Z781⟩,⟨(R Z1813 u107 107),Z6150,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2957 121),(R Z6942 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4275 u90 90) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R (R Z5352 u36 36) u90 90),Z897,Z897⟩,⟨(R Z1870 u116 116),Z6220,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z3118 u116 116),(R Z7043 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4515 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R (R Z5551 u107 107) u109 109),Z1123,Z1123⟩,⟨Z2058,Z6484,Z2058,Z2058⟩,⟨Z3382,(R Z7197 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z415 65),(R Z4770 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1427,(R (R Z5741 u50 50) u60 60),Z1427,Z1427⟩,⟨(R (R Z2449 u107 107) u109 109),Z6750,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3619,Z7496,Z3619,Z3619⟩⟩,⟨⟨(R Z651 u109 109),(R Z4982 u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1650,Z5998,Z1650,Z1650⟩,⟨Z2761,(R Z6844 u28 28),Z2761,Z2761⟩,(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z971 20),(R (R (R Z5406 u50 50) u60 60) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1922 u109 109),(R Z6294 u80 80),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u126 Z3208 126),(R Z7073 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z288,(R Z4586 u106 106),Z288,Z288⟩,⟨Z1182,(R Z5587 u36 36),Z1182,Z1182⟩,⟨(R Z2160 u58 58),(R Z6550 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3430,(R Z7251 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4839 u36 36) u76 76) u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1495,(R (R (R Z5781 u51 51) u60 60) u106 106),Z1495,Z1495⟩,⟨Z2488,Z6772,Z2488,Z2488⟩,⟨Z3670,(R Z7588 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z703 u110 110),(R Z5017 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),Z6052,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2839,Z6888,Z2839,Z2839⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4384 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,(R Z5456 u109 109),Z1038,Z1038⟩,⟨Z1969,Z6356,Z1969,Z1969⟩,⟨Z3263,Z7112,Z3263,Z3263⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4643 u60 60) u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5659 u36 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6652,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3512,(R Z7302 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4876 u76 76) u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1558,(R (R Z5821 u60 60) u109 109),Z1558,Z1558⟩,⟨Z2596,Z6799,Z2596,Z2596⟩,⟨Z3759,Z7698,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z748 71),(R Z5227 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1761,Z6116,Z1761,Z1761⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6919,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z4072⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4448 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,Z5505,Z1082,Z1082⟩,⟨(R u7 Z1997 7),Z6416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3325,Z7159,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z340 7),(R Z4708 u51 51),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,(R (R Z5686 u36 36) u109 109),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6722,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3575,(R Z7428 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z605,(R (R Z4940 u36 36) u90 90),Z605,Z605⟩,⟨(R Z1600 u87 87),Z5958,(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2662 u116 116),Z6820,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3861⟩,⟨⟨(R u1 Z814 1),(R (R Z5277 u107 107) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z6168,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),(R Z6961 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4286 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R Z5359 u36 36) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,Z6240,Z1876,Z1876⟩,⟨(R Z3123 u116 116),Z7049,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4554 u106 106) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R Z5559 u109 109),Z1127,Z1127⟩,⟨Z2074,Z6500,Z2074,Z2074⟩,⟨Z3388,Z7204,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4795 u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5761 u106 106) u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6754 u28 28),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3635,(R Z7512 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u46 Z656 46),(R Z4991 u36 36),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1657 u80 80),Z6010,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2769,Z6850,Z2769,Z2769⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4342,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 (R u20 Z977 20) 52),Z5420,(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨(R u46 Z1926 46),(R Z6308 u80 80),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7078 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4600 u50 50) u107 107),Z294,Z294⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5601,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2207,Z6572,Z2207,Z2207⟩,⟨Z3446,Z7258,Z3446,Z3446⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4851 u76 76) u109 109),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1499,(R (R Z5792 u107 107) u109 109),Z1499,Z1499⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6782 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3692,(R Z7592 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z710 7),(R Z5032 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1734 u36 36),Z6068,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2863,Z6892,Z2863,Z2863⟩,(R Z4033 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4393,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,(R Z5466 u106 106),Z1047,Z1047⟩,⟨(R Z1975 u110 110),(R Z6364 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3302 126),Z7127,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4650 u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5664 u36 36) u106 106) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2297 46),Z6672,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3524,(R Z7322 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4882 u76 76) u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1566,(R (R Z5827 u50 50) u109 109),Z1566,Z1566⟩,⟨(R Z2610 u116 116),Z6806,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3801,Z7715,Z3801,Z3801⟩⟩,⟨⟨Z770,(R Z5245 u60 60),Z770,Z770⟩,⟨Z1765,Z6128,Z1765,Z1765⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6927,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4464 u60 60),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1103,Z5520,Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z6432,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3339,(R Z7173 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),Z4720,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,(R (R Z5701 u36 36) u51 51),Z1378,Z1378⟩,⟨Z2403,(R Z6733 u80 80),Z2403,Z2403⟩,⟨Z3593,(R Z7468 u80 80),Z3593,Z3593⟩⟩,⟨⟨Z618,(R (R Z4950 u60 60) u90 90),Z618,Z618⟩,⟨(R Z1605 u87 87),Z5968,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2719,Z6828,Z2719,Z2719⟩,Z3880⟩,⟨⟨(R u65 Z843 65),(R (R Z5286 u50 50) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,Z6178,Z1849,Z1849⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6986,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4230 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4258 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5309,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1859,Z6192,Z1859,Z1859⟩,⟨(R u121 Z3046 121),Z7031,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4475 u36 36) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1112,(R Z5534 u109 109),Z1112,Z1112⟩,⟨(R u71 Z2022 71),(R Z6456 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3359,Z7183,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z367 71),(R Z4740 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1387,(R Z5716 u106 106),Z1387,Z1387⟩,⟨Z2418,(R Z6738 u28 28),Z2418,Z2418⟩,⟨Z3610,(R Z7475 u80 80),Z3610,Z3610⟩⟩,⟨⟨Z626,(R Z4958 u109 109),Z626,Z626⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5980,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6834,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4307 u60 60) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R (R (R Z5377 u51 51) u90 90) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1893,Z6260,Z1893,Z1893⟩,⟨(R u126 Z3197 126),Z7061,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z267,(R (R Z4566 u50 50) u106 106),Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z5565 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2081 u120 120),Z6518,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3417,Z7227,Z3417,Z3417⟩⟩,⟨⟨Z436,(R (R Z4818 u76 76) u109 109),Z436,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5767 u106 106) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2461,Z6760,Z2461,Z2461⟩,⟨Z3645,Z7567,Z3645,Z3645⟩⟩,⟨⟨Z683,(R Z5006 u50 50),Z683,Z683⟩,⟨(R u1 Z1672 1),Z6028,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2807 126),Z6871,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4004 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4355,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 (R u20 Z989 20) 52),Z5430,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨(R u46 Z1939 46),(R Z6324 u80 80),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3245,Z7088,Z3245,Z3245⟩⟩,⟨⟨(R u7 Z305 7),(R Z4624 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5625 u109 109),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2249,Z6600,Z2249,Z2249⟩,⟨Z3471,Z7284,Z3471,Z3471⟩⟩,⟨⟨Z503,(R (R (R Z4866 u60 60) u76 76) u106 106),Z503,Z503⟩,⟨(R u126 Z1542 126),(R (R Z5803 u50 50) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2538 121),(R Z6789 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3726,(R Z7633 u28 28),Z3726,Z3726⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5045 u50 50) u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z6100,Z1744,Z1744⟩,⟨(R (R Z2875 u87 87) u120 120),Z6897,(R (R Z2875 u87 87) u120 120),(R (R Z2875 u87 87) u120 120)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4416 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1072 u87 87),(R (R Z5483 u51 51) u109 109),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u7 Z1986 7),Z6392,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3318,(R Z7133 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4680 u50 50),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5671 u36 36) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6714,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3564,(R Z7398 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z553,(R (R Z4899 u60 60) u76 76),Z553,Z553⟩,⟨Z1579,(R Z5834 u109 109),Z1579,Z1579⟩,⟨Z2655,Z6812,Z2655,Z2655⟩,⟨Z3823,Z7777,Z3823,Z3823⟩⟩,⟨⟨Z777,(R Z5258 u106 106),Z777,Z777⟩,⟨(R Z1791 u51 51),Z6140,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u121 Z2954 121),(R Z6937 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4099 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4266 u36 36) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z866 20),(R Z5336 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1867 u116 116),Z6208,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z3059 121),Z7040,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4491 u36 36) u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R (R Z5543 u106 106) u109 109),Z1118,Z1118⟩,⟨(R u56 Z2038 56),Z6472,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3376,(R (R Z7192 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z389 1),(R Z4747 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R (R Z5730 u60 60) u109 109),Z1391,Z1391⟩,⟨Z2435,Z6745,Z2435,Z2435⟩,⟨Z3615,Z7490,Z3615,Z3615⟩⟩,⟨⟨(R Z647 u109 109),Z4968,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1639,(R Z5990 u28 28),Z1639,Z1639⟩,⟨Z2755,(R Z6841 u28 28),Z2755,Z2755⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4316,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5392 u51 51) u90 90) u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1919 u109 109),Z6276,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 Z3203 126),(R Z7069 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z271,(R (R Z4582 u60 60) u106 106),Z271,Z271⟩,⟨(R u7 Z1146 7),(R Z5580 u51 51),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2149 46),(R Z6536 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3425,Z7243,Z3425,Z3425⟩⟩,⟨⟨Z456,(R (R Z4824 u60 60) u76 76),Z456,Z456⟩,⟨Z1484,(R (R Z5772 u60 60) u106 106),Z1484,Z1484⟩,⟨(R Z2479 u64 64),Z6768,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3663,Z7581,Z3663,Z3663⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5014 u106 106),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1695 65),Z6040,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z6885,Z2825,Z2825⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4380,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,(R (R Z5444 u36 36) u106 106),Z1027,Z1027⟩,⟨Z1962,(R Z6340 u80 80),Z1962,Z1962⟩,⟨Z3258,Z7098,Z3258,Z3258⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4632 u51 51) u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5653 u36 36) u106 106),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2268 u36 36) u60 60),Z6632,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3501,(R (R Z7297 u28 28) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z518,(R (R Z4872 u76 76) u107 107),Z518,Z518⟩,⟨Z1555,(R (R Z5817 u50 50) u109 109),Z1555,Z1555⟩,⟨(R u121 Z2547 121),Z6795,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3754,Z7661,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z742 71),(R Z5214 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,(R Z6110 u80 80),Z1757,Z1757⟩,⟨(R u56 (R u52 Z2885 52) 56),Z6906,(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4430 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5495 u50 50),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6408,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3322,Z7155,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4704 u51 51) u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5681 u36 36) u50 50) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6719,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3570,(R (R Z7413 u28 28) u80 80),Z3570,Z3570⟩⟩,⟨⟨Z561,(R Z4929 u109 109),Z561,Z561⟩,⟨Z1591,(R (R (R Z5855 u50 50) u51 51) u60 60),Z1591,Z1591⟩,⟨Z2659,Z6817,Z2659,Z2659⟩,⟨Z3830,Z7819,Z3830,Z3830⟩⟩,⟨⟨Z782,(R (R Z5269 u106 106) u109 109),Z782,Z782⟩,⟨Z1814,Z6152,Z1814,Z1814⟩,⟨(R u121 Z2958 121),Z6948,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4276 u90 90) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z909,(R (R (R Z5353 u36 36) u90 90) u106 106),Z909,Z909⟩,⟨Z1871,Z6224,Z1871,Z1871⟩,⟨(R Z3119 u116 116),Z7044,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4523 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R Z5552 u107 107),Z1124,Z1124⟩,⟨Z2061,Z6492,Z2061,Z2061⟩,⟨Z3384,(R Z7198 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4776 u76 76) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5749,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6751,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3620,Z7497,Z3620,Z3620⟩⟩,⟨⟨Z652,(R Z4983 u109 109),Z652,Z652⟩,⟨(R Z1653 u80 80),Z6002,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2764,(R Z6845 u28 28),Z2764,Z2764⟩,(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4330 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z973 20),(R (R Z5408 u51 51) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1923 u109 109),(R Z6296 u80 80),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7075 u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z291,(R (R Z4590 u107 107) u109 109),Z291,Z291⟩,⟨Z1184,(R (R Z5588 u36 36) u106 106),Z1184,Z1184⟩,⟨Z2194,(R Z6552 u28 28),Z2194,Z2194⟩,⟨Z3441,(R Z7252 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4841 u36 36) u76 76) u109 109),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1496,(R Z5785 u106 106),Z1496,Z1496⟩,⟨Z2497,Z6778,Z2497,Z2497⟩,⟨Z3689,(R Z7589 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5019 u60 60) u106 106),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),Z6056,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2840,Z6889,Z2840,Z2840⟩,(R (R Z4026 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4390 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1041,(R Z5459 u51 51),Z1041,Z1041⟩,⟨(R Z1971 u110 110),Z6358,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3291 126),Z7119,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4644 u60 60) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R (R Z5661 u36 36) u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6656,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3517,(R Z7303 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4877 u50 50) u76 76) u109 109),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1559,(R Z5822 u109 109),Z1559,Z1559⟩,⟨Z2605,Z6801,Z2605,Z2605⟩,⟨Z3762,Z7701,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z749 71),Z5231,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u106 106),Z6118,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z2939 57),(R Z6922 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4076 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4450 u51 51),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z5512 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z6420,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3326,Z7163,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z341 7),(R Z4716 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R (R Z5691 u36 36) u60 60),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6730,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3579,(R Z7437 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z606,(R (R Z4946 u50 50) u90 90),Z606,Z606⟩,⟨(R Z1601 u87 87),Z5960,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R Z2663 u116 116),Z6822,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3866⟩,⟨⟨(R u1 Z817 1),(R (R Z5283 u60 60) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,Z6172,Z1845,Z1845⟩,⟨(R u121 Z2963 121),Z6971,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4291 u50 50) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5362 u36 36) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1877,Z6244,Z1877,Z1877⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7054,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z247,(R (R Z4556 u106 106) u107 107),Z247,Z247⟩,⟨Z1128,(R (R Z5560 u50 50) u109 109),Z1128,Z1128⟩,⟨(R Z2077 u120 120),Z6508,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3390,(R Z7205 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4797 u60 60) u76 76) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5762 u50 50) u106 106) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2454,Z6755,Z2454,Z2454⟩,⟨Z3637,Z7513,Z3637,Z3637⟩⟩,⟨⟨Z657,(R (R Z4992 u36 36) u106 106),Z657,Z657⟩,⟨(R Z1658 u80 80),Z6012,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2770,Z6855,Z2770,Z2770⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4350 u51 51),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z5423 u109 109),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1928,(R (R Z6310 u28 28) u80 80),Z1928,Z1928⟩,⟨(R (R Z3233 u61 61) u64 64),Z7082,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4602 u51 51) u107 107),Z295,Z295⟩,⟨(R u56 Z1197 56),(R (R Z5609 u106 106) u109 109),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2212,Z6576,Z2212,Z2212⟩,⟨Z3447,Z7259,Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4860 u76 76) u106 106) u109 109),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R (R Z5794 u60 60) u107 107) u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6783 u28 28) u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3696,(R Z7593 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5034 u60 60) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6076,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2865,Z6893,Z2865,Z2865⟩,(R Z4035 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4400 u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R Z5469 u106 106),Z1049,Z1049⟩,⟨(R Z1976 u110 110),Z6368,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z3303 126),(R Z7129 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4654 u51 51),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),(R (R Z5665 u36 36) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2299 46),Z6680,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3527,Z7332,Z3527,Z3527⟩⟩,⟨⟨Z547,(R (R Z4887 u60 60) u76 76),Z547,Z547⟩,⟨Z1568,(R (R Z5828 u51 51) u109 109),Z1568,Z1568⟩,⟨Z2611,Z6807,Z2611,Z2611⟩,⟨Z3803,Z7719,Z3803,Z3803⟩⟩,⟨⟨Z771,Z5246,Z771,Z771⟩,⟨(R Z1787 u36 36),(R Z6130 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2949 121),Z6928,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4471 u36 36),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1105,(R Z5521 u36 36),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6436,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,Z7177,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z361 71),(R Z4730 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,(R (R Z5709 u106 106) u109 109),Z1379,Z1379⟩,⟨Z2404,Z6734,Z2404,Z2404⟩,⟨Z3594,(R Z7469 u80 80),Z3594,Z3594⟩⟩,⟨⟨Z620,Z4952,Z620,Z620⟩,⟨Z1606,(R Z5970 u80 80),Z1606,Z1606⟩,⟨Z2732,(R Z6829 u28 28),Z2732,Z2732⟩,Z3881⟩,⟨⟨(R u65 Z845 65),(R Z5288 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1851,Z6180,Z1851,Z1851⟩,⟨(R u57 Z3030 57),Z6988,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4232 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4260 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R (R Z5315 u36 36) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1862,(R Z6194 u28 28),Z1862,Z1862⟩,⟨(R u121 Z3048 121),Z7037,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4478 u36 36) u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1113,(R Z5537 u51 51),Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6460,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3372,(R Z7189 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4741 u76 76) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1388,(R (R Z5720 u51 51) u107 107),Z1388,Z1388⟩,⟨Z2423,Z6739,Z2423,Z2423⟩,⟨Z3611,(R Z7479 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z628,(R Z4961 u51 51),Z628,Z628⟩,⟨Z1633,Z5984,Z1633,Z1633⟩,⟨(R (R Z2744 u54 54) u61 61),Z6835,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3966 u60 60)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4308 u60 60) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z943 u51 51),(R (R Z5378 u90 90) u106 106),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1894,Z6264,Z1894,Z1894⟩,⟨(R u126 Z3199 126),Z7063,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z268,(R (R Z4567 u50 50) u106 106),Z268,Z268⟩,⟨(R u7 Z1141 7),Z5571,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u120 120),Z6524,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3420,Z7232,Z3420,Z3420⟩⟩,⟨⟨Z440,(R Z4819 u76 76),Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5768 u50 50) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,Z6761,Z2463,Z2463⟩,⟨Z3647,(R Z7568 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z684,(R Z5007 u51 51),Z684,Z684⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2815 126),Z6878,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4356,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z5435 u109 109),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨Z1951,(R Z6328 u80 80),Z1951,Z1951⟩,⟨Z3254,Z7091,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4627 u50 50) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5627 u51 51) u109 109),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2255,Z6604,Z2255,Z2255⟩,⟨Z3472,Z7287,Z3472,Z3472⟩⟩,⟨⟨Z512,(R (R (R Z4868 u76 76) u107 107) u109 109),Z512,Z512⟩,⟨(R u126 Z1546 126),(R (R Z5810 u51 51) u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),(R Z6790 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3727,Z7634,Z3727,Z3727⟩⟩,⟨⟨(R u7 Z722 7),(R Z5047 u51 51),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,Z6102,Z1750,Z1750⟩,⟨(R (R Z2876 u87 87) u120 120),Z6898,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4422 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1073 u87 87),(R Z5484 u109 109),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u7 Z1987 7),Z6400,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3319,(R Z7136 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z334,(R (R Z4688 u50 50) u60 60),Z334,Z334⟩,⟨Z1341,(R (R (R Z5672 u36 36) u107 107) u109 109),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6716 u80 80),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3566,(R Z7400 u80 80),Z3566,Z3566⟩⟩,⟨⟨Z555,(R Z4900 u76 76),Z555,Z555⟩,⟨Z1580,(R (R Z5837 u60 60) u109 109),Z1580,Z1580⟩,⟨Z2656,Z6813,Z2656,Z2656⟩,⟨Z3824,Z7782,Z3824,Z3824⟩⟩,⟨⟨Z779,Z5261,Z779,Z779⟩,⟨Z1794,Z6144,Z1794,Z1794⟩,⟨(R u121 Z2955 121),(R Z6939 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4104 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4271 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z875 20),(R (R Z5340 u36 36) u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1868 u116 116),Z6212,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z3069 u107 107),Z7041,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4494 u36 36) u51 51),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R Z5544 u106 106),Z1119,Z1119⟩,⟨(R u56 Z2044 56),Z6476,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3378,(R Z7193 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4749 u60 60) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5731 u109 109),Z1392,Z1392⟩,⟨Z2437,Z6748,Z2437,Z2437⟩,⟨Z3616,(R Z7491 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z649 u109 109),(R Z4971 u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1641,(R Z5992 u28 28),Z1641,Z1641⟩,⟨Z2757,(R Z6842 u28 28),Z2757,Z2757⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5395 u60 60) u90 90) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1920,Z6284,Z1920,Z1920⟩,⟨(R u126 Z3204 126),(R Z7071 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z284,(R (R Z4583 u60 60) u106 106),Z284,Z284⟩,⟨(R u7 Z1148 7),(R Z5582 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z6544 u28 28),Z2151,Z2151⟩,⟨Z3427,Z7244,Z3427,Z3427⟩⟩,⟨⟨Z459,(R Z4825 u76 76),Z459,Z459⟩,⟨Z1487,(R Z5773 u106 106),Z1487,Z1487⟩,⟨Z2485,(R Z6769 u28 28),Z2485,Z2485⟩,⟨Z3665,Z7583,Z3665,Z3665⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5015 u50 50) u106 106),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1698 65),(R Z6044 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2827 56),(R Z6886 u80 80),(R u56 Z2827 56),(R u56 Z2827 56)⟩,(R (R Z4018 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4382 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,(R (R Z5446 u36 36) u109 109),Z1030,Z1030⟩,⟨Z1963,(R Z6348 u80 80),Z1963,Z1963⟩,⟨Z3259,Z7103,Z3259,Z3259⟩⟩,⟨⟨(R u7 Z316 7),(R Z4633 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5655 u36 36) u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2285,Z6636,Z2285,Z2285⟩,⟨Z3503,(R Z7298 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z519,(R (R (R Z4874 u60 60) u76 76) u107 107),Z519,Z519⟩,⟨Z1556,(R (R Z5818 u51 51) u109 109),Z1556,Z1556⟩,⟨(R u121 Z2548 121),(R Z6796 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,Z7674,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z745 71),Z5218,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u106 106),(R Z6112 u80 80),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2888 56),(R Z6907 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4067⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z5499 u51 51),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z6410 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3323,Z7157,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z338 7),(R Z4706 u51 51),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1369,(R (R (R Z5682 u36 36) u51 51) u109 109),Z1369,Z1369⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6720,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3572,(R Z7416 u80 80),Z3572,Z3572⟩⟩,⟨⟨Z564,(R Z4931 u50 50),Z564,Z564⟩,⟨Z1592,(R Z5859 u50 50),Z1592,Z1592⟩,⟨(R Z2660 u116 116),Z6818,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3835,Z7843,Z3835,Z3835⟩⟩,⟨⟨Z783,(R Z5270 u106 106),Z783,Z783⟩,⟨(R Z1815 u107 107),Z6154,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2960 121),Z6953,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4278 u90 90) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5355 u36 36) u90 90) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,Z6232,Z1873,Z1873⟩,⟨Z3120,Z7047,Z3120,Z3120⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4524 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R Z5555 u107 107),Z1125,Z1125⟩,⟨Z2067,(R Z6494 u28 28),Z2067,Z2067⟩,⟨Z3385,(R Z7199 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4787 u36 36) u76 76) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5756 u51 51) u106 106) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2451 u109 109),Z6752,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3632,Z7500,Z3632,Z3632⟩⟩,⟨⟨Z653,Z4987,Z653,Z653⟩,⟨(R Z1655 u80 80),Z6004,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2766,(R Z6847 u28 28),Z2766,Z2766⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4332 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 (R u20 Z974 20) 52),(R (R Z5413 u60 60) u90 90),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1924,(R Z6300 u80 80),Z1924,Z1924⟩,⟨Z3211,(R Z7076 u80 80),Z3211,Z3211⟩⟩,⟨⟨Z292,(R Z4594 u107 107),Z292,Z292⟩,⟨(R u20 Z1187 20),(R (R Z5590 u36 36) u109 109),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2196,(R Z6560 u28 28),Z2196,Z2196⟩,⟨Z3443,(R Z7254 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z4847 u36 36) u60 60) u76 76),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1497,(R (R Z5789 u107 107) u109 109),Z1497,Z1497⟩,⟨(R Z2501 u110 110),(R Z6779 u80 80),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3690,(R Z7590 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z705,(R Z5029 u109 109),Z705,Z705⟩,⟨(R u65 Z1704 65),Z6060,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2851 u51 51),Z6890,(R Z2851 u51 51),(R Z2851 u51 51)⟩,(R (R Z4027 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4391 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,Z5460,Z1044,Z1044⟩,⟨(R Z1972 u110 110),Z6360,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3293 126),Z7121,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4646 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R Z5662 u36 36),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6660,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3519,(R Z7304 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4879 u76 76) u109 109),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1560,(R (R Z5824 u50 50) u109 109),Z1560,Z1560⟩,⟨(R Z2607 u116 116),Z6802,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3763,Z7713,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z751 71),(R Z5238 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1763 u106 106),Z6120,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z2941 57),Z6923,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4452 u51 51),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5513 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z6424,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3328,Z7166,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z342 7),Z4718,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,(R (R (R Z5696 u36 36) u50 50) u60 60),Z1376,Z1376⟩,⟨Z2401,Z6731,Z2401,Z2401⟩,⟨Z3589,(R Z7440 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z609,(R (R Z4947 u51 51) u90 90),Z609,Z609⟩,⟨(R Z1603 u87 87),Z5962,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R Z2664 u116 116),Z6823,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3868⟩,⟨⟨(R u1 Z823 1),(R Z5284 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,(R Z6174 u80 80),Z1846,Z1846⟩,⟨(R u121 Z2964 121),Z6976,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4216 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4294 u51 51) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5374 u90 90) u106 106) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,Z6248,Z1879,Z1879⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7055,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z262,(R (R Z4559 u106 106) u109 109),Z262,Z262⟩,⟨(R u7 Z1132 7),(R (R Z5561 u51 51) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2078,Z6512,Z2078,Z2078⟩,⟨Z3412,Z7216,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4805 u76 76) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5763 u51 51) u106 106) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u46 Z2456 46),Z6756,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3641,Z7515,Z3641,Z3641⟩⟩,⟨⟨Z663,(R (R Z4994 u36 36) u109 109),Z663,Z663⟩,⟨Z1659,Z6014,Z1659,Z1659⟩,⟨Z2771,Z6863,Z2771,Z2771⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4352 u51 51),Z35,Z35⟩,⟨(R u20 Z982 20),Z5424,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1931,(R (R Z6312 u28 28) u80 80),Z1931,Z1931⟩,⟨(R (R Z3234 u61 61) u64 64),Z7084,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z296,(R (R Z4603 u51 51) u107 107),Z296,Z296⟩,⟨(R u20 Z1199 20),(R Z5610 u106 106),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2242,Z6580,Z2242,Z2242⟩,⟨Z3449,Z7260,Z3449,Z3449⟩⟩,⟨⟨Z493,(R (R (R Z4862 u50 50) u76 76) u106 106),Z493,Z493⟩,⟨(R u126 Z1535 126),(R (R Z5795 u107 107) u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6784 u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3715,(R Z7594 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z714 7),(R Z5035 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1736 u36 36) u50 50),Z6080,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨Z2868,Z6894,Z2868,Z2868⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4402 u51 51),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,(R (R Z5473 u107 107) u109 109),Z1058,Z1058⟩,⟨Z1977,Z6376,Z1977,Z1977⟩,⟨(R u126 Z3306 126),(R Z7130 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4656 u51 51),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5666 u36 36) u50 50) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2304 46),Z6688,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3531,Z7337,Z3531,Z3531⟩⟩,⟨⟨Z548,(R Z4888 u76 76),Z548,Z548⟩,⟨Z1574,(R (R (R Z5830 u51 51) u60 60) u109 109),Z1574,Z1574⟩,⟨(R Z2612 u116 116),(R Z6808 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3809,Z7723,Z3809,Z3809⟩⟩,⟨⟨Z773,(R Z5247 u36 36),Z773,Z773⟩,⟨(R (R Z1788 u36 36) u51 51),(R Z6132 u28 28),(R (R Z1788 u36 36) u51 51),(R (R Z1788 u36 36) u51 51)⟩,⟨(R u121 Z2950 121),(R Z6932 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4472 u36 36),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1106,(R (R Z5522 u36 36) u106 106),Z1106,Z1106⟩,⟨(R u71 Z2018 71),Z6440,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,(R Z7178 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z363 71),(R Z4734 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,(R Z5710 u106 106),Z1381,Z1381⟩,⟨Z2407,Z6735,Z2407,Z2407⟩,⟨Z3596,(R Z7470 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z621,Z4953,Z621,Z621⟩,⟨Z1614,(R Z5972 u80 80),Z1614,Z1614⟩,⟨Z2735,Z6830,Z2735,Z2735⟩,Z3882⟩,⟨⟨(R u65 Z847 65),(R (R Z5290 u60 60) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,Z6182,Z1853,Z1853⟩,⟨(R u57 Z3031 57),Z7016,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4236 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4263 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5323 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1865 u116 116),(R Z6196 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z3055 121),(R Z7038 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4486 u36 36),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1114,Z5538,Z1114,Z1114⟩,⟨Z2024,Z6464,Z2024,Z2024⟩,⟨Z3373,(R Z7190 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4742 u76 76) u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1389,(R Z5725 u109 109),Z1389,Z1389⟩,⟨Z2425,Z6743,Z2425,Z2425⟩,⟨Z3613,(R Z7483 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z631,Z4962,Z631,Z631⟩,⟨Z1634,Z5986,Z1634,Z1634⟩,⟨Z2748,Z6836,Z2748,Z2748⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4310 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,(R (R (R Z5380 u60 60) u90 90) u106 106),Z958,Z958⟩,⟨Z1895,Z6268,Z1895,Z1895⟩,⟨(R u126 Z3200 126),Z7064,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z269,(R (R Z4570 u51 51) u106 106),Z269,Z269⟩,⟨(R u7 Z1143 7),(R Z5576 u50 50),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z6530,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,Z7241,Z3422,Z3422⟩⟩,⟨⟨Z452,(R (R Z4821 u51 51) u76 76),Z452,Z452⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5769 u51 51) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),Z6766,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3651,(R Z7578 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z686,Z5008,Z686,Z686⟩,⟨(R u65 Z1692 65),Z6032,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),Z6882,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4364 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5439,Z1023,Z1023⟩,⟨Z1954,(R Z6332 u80 80),Z1954,Z1954⟩,⟨Z3255,Z7096,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4630 u51 51) u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5631 u109 109),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R Z2264 u36 36),Z6612,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3473,(R Z7293 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z514,(R (R Z4869 u76 76) u107 107),Z514,Z514⟩,⟨Z1553,(R Z5813 u107 107),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6793,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,Z7636,Z3729,Z3729⟩⟩,⟨⟨(R u7 Z723 7),(R Z5050 u51 51),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1751,Z6104,Z1751,Z1751⟩,⟨(R Z2877 u87 87),Z6900,(R Z2877 u87 87),(R Z2877 u87 87)⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4423 u36 36),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1074,(R Z5487 u109 109),Z1074,Z1074⟩,⟨(R u7 Z1990 7),Z6404,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3320,Z7152,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z335 7),(R Z4692 u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R (R (R Z5678 u36 36) u60 60) u107 107),Z1358,Z1358⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6717,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3568,(R (R Z7401 u28 28) u80 80),Z3568,Z3568⟩⟩,⟨⟨Z557,Z4922,Z557,Z557⟩,⟨Z1583,(R (R Z5841 u50 50) u60 60),Z1583,Z1583⟩,⟨Z2657,Z6814,Z2657,Z2657⟩,⟨Z3826,Z7783,Z3826,Z3826⟩⟩,⟨⟨Z780,(R Z5263 u51 51),Z780,Z780⟩,⟨Z1797,Z6148,Z1797,Z1797⟩,⟨(R u121 Z2956 121),(R Z6941 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4114 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4274 u90 90) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z878 20),(R Z5348 u90 90),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1869 u116 116),Z6216,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z3107,Z7042,Z3107,Z3107⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4496 u36 36) u51 51),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5547 u106 106),Z1121,Z1121⟩,⟨(R Z2052 u36 36),Z6480,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3380,(R Z7195 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z398 1),(R Z4750 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5736 u60 60),Z1393,Z1393⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6749 u80 80),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3617,Z7494,Z3617,Z3617⟩⟩,⟨⟨(R Z650 u109 109),Z4975,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1643,Z5996,Z1643,Z1643⟩,⟨Z2758,(R Z6843 u28 28),Z2758,Z2758⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4322 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5399 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1921 u109 109),Z6292,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u126 Z3206 126),(R (R Z7072 u28 28) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z287,(R (R Z4584 u60 60) u106 106),Z287,Z287⟩,⟨(R u7 Z1149 7),Z5583,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2154 46),(R Z6548 u28 28),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3428,Z7245,Z3428,Z3428⟩⟩,⟨⟨Z462,(R Z4834 u76 76),Z462,Z462⟩,⟨Z1490,(R (R (R Z5777 u50 50) u60 60) u106 106),Z1490,Z1490⟩,⟨Z2486,Z6770,Z2486,Z2486⟩,⟨Z3666,Z7584,Z3666,Z3666⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5016 u51 51) u106 106),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1700 65),Z6048,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2828 56),Z6887,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4383 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z5454 u106 106),Z1032,Z1032⟩,⟨Z1966,Z6352,Z1966,Z1966⟩,⟨Z3260,Z7104,Z3260,Z3260⟩⟩,⟨⟨(R u7 Z317 7),(R Z4636 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R Z5658 u36 36) u51 51),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6644,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3505,(R Z7300 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z531,(R (R Z4875 u76 76) u107 107),Z531,Z531⟩,⟨Z1557,(R Z5819 u109 109),Z1557,Z1557⟩,⟨(R u121 Z2550 121),Z6797,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3757,(R Z7693 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z746 71),Z5222,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u106 106),Z6114,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6912,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,Z4068⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4442,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R Z5502 u51 51),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z6412 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3324,Z7158,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z339 7),(R Z4707 u51 51),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,(R (R (R Z5685 u36 36) u60 60) u109 109),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6721 u28 28),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3574,(R Z7418 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z599,Z4936,Z599,Z599⟩,⟨Z1598,Z5956,Z1598,Z1598⟩,⟨(R Z2661 u116 116),(R Z6819 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3854⟩,⟨⟨Z811,(R (R Z5271 u50 50) u106 106),Z811,Z811⟩,⟨(R Z1816 u107 107),Z6160,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2961 121),Z6960,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4283 u90 90) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5358 u36 36) u51 51) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1874,(R Z6236 u80 80),Z1874,Z1874⟩,⟨(R Z3121 u116 116),Z7048,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4536 u51 51),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R Z5558 u107 107),Z1126,Z1126⟩,⟨Z2071,(R Z6496 u28 28),Z2071,Z2071⟩,⟨Z3386,Z7202,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4794 u51 51) u76 76) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5759 u60 60) u106 106) u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2452 u107 107),Z6753,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3633,Z7501,Z3633,Z3633⟩⟩,⟨⟨Z654,Z4990,Z654,Z654⟩,⟨(R Z1656 u80 80),Z6008,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2767,Z6849,Z2767,Z2767⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4340 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z976 20),(R Z5414 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1925,(R Z6304 u80 80),Z1925,Z1925⟩,⟨Z3231,(R Z7077 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z293,(R Z4595 u107 107),Z293,Z293⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5593 u36 36) u51 51),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2198,(R Z6568 u28 28),Z2198,Z2198⟩,⟨Z3445,(R Z7256 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4849 u76 76) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1498,(R (R (R Z5791 u51 51) u107 107) u109 109),Z1498,Z1498⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6780 u80 80),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3691,(R Z7591 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5031 u51 51) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z6064 u28 28),Z1712,Z1712⟩,⟨Z2862,(R Z6891 u28 28),Z2862,Z2862⟩,(R (R Z4030 u51 51) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4392 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5465 u106 106) u109 109),Z1046,Z1046⟩,⟨(R Z1974 u110 110),(R Z6362 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3294 126),Z7124,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4648 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5663 u36 36) u106 106) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6664,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3522,Z7309,Z3522,Z3522⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4881 u60 60) u76 76) u109 109),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1564,(R (R (R Z5826 u50 50) u60 60) u109 109),Z1564,Z1564⟩,⟨(R Z2608 u116 116),Z6805,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3764,Z7714,Z3764,Z3764⟩⟩,⟨⟨(R Z754 u80 80),(R Z5239 u109 109),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1764 u106 106),Z6124,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z2946 57),Z6925,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4462 u60 60),Z141,Z141⟩,⟨(R (R Z1100 u30 30) u54 54),Z5517,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),Z6428,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3333,Z7167,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z343 7),Z4719,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1377,(R (R Z5698 u36 36) u51 51),Z1377,Z1377⟩,⟨Z2402,Z6732,Z2402,Z2402⟩,⟨Z3591,(R (R Z7452 u28 28) u80 80),Z3591,Z3591⟩⟩,⟨⟨Z615,(R Z4948 u90 90),Z615,Z615⟩,⟨(R Z1604 u87 87),Z5964,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2665,Z6826,Z2665,Z2665⟩,Z3875⟩,⟨⟨(R u65 Z840 65),(R Z5285 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,(R Z6176 u80 80),Z1848,Z1848⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6985,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4299 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5375 u90 90) u106 106),Z917,Z917⟩,⟨Z1885,Z6252,Z1885,Z1885⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7058 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z263,(R Z4562 u106 106),Z263,Z263⟩,⟨(R u7 Z1135 7),(R Z5562 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u120 120),Z6514,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3413,(R Z7217 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z430 65),(R Z4809 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5764 u106 106) u109 109),Z1447,Z1447⟩,⟨(R u46 Z2458 46),Z6758,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3642,Z7516,Z3642,Z3642⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4997 u36 36) u51 51),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u1 Z1663 1),Z6016,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2803 126),Z6866,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4353,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 (R u20 Z983 20) 52),(R Z5426 u51 51),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨(R u46 Z1933 46),(R Z6316 u80 80),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7085 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z297,(R (R Z4614 u60 60) u107 107),Z297,Z297⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5612 u51 51) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2243,Z6584,Z2243,Z2243⟩,⟨Z3469,Z7261,Z3469,Z3469⟩⟩,⟨⟨Z496,(R (R (R Z4863 u51 51) u76 76) u106 106),Z496,Z496⟩,⟨(R u126 Z1536 126),(R (R Z5800 u60 60) u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2507,(R Z6786 u80 80),Z2507,Z2507⟩,⟨Z3724,(R Z7596 u28 28),Z3724,Z3724⟩⟩,⟨⟨(R u7 Z716 7),(R Z5040 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1738 u36 36) u50 50),Z6084,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,⟨(R (R Z2873 u87 87) u120 120),Z6895,(R (R Z2873 u87 87) u120 120),(R (R Z2873 u87 87) u120 120)⟩,(R (R Z4042 u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4406,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,(R Z5477 u107 107),Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z6380,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3315 u120 120),(R Z7131 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4666 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5667 u36 36) u51 51) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,Z6708,Z2310,Z2310⟩,⟨Z3534,Z7349,Z3534,Z3534⟩⟩,⟨⟨Z550,(R (R (R Z4889 u50 50) u51 51) u76 76),Z550,Z550⟩,⟨Z1577,(R (R Z5831 u51 51) u109 109),Z1577,Z1577⟩,⟨Z2651,Z6809,Z2651,Z2651⟩,⟨Z3820,Z7727,Z3820,Z3820⟩⟩,⟨⟨Z774,(R (R Z5253 u36 36) u51 51),Z774,Z774⟩,⟨(R (R Z1789 u36 36) u51 51),Z6136,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R u121 Z2951 121),(R Z6935 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4473 u36 36) u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1108,(R (R Z5524 u36 36) u109 109),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6448,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,Z7179,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z364 71),(R Z4736 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,(R (R Z5711 u50 50) u106 106),Z1384,Z1384⟩,⟨Z2412,Z6736,Z2412,Z2412⟩,⟨Z3608,(R Z7473 u80 80),Z3608,Z3608⟩⟩,⟨⟨Z623,(R Z4954 u36 36),Z623,Z623⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5974,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6832,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3883⟩,⟨⟨(R u65 Z849 65),(R (R Z5301 u50 50) u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1855,Z6184,Z1855,Z1855⟩,⟨(R u57 Z3034 57),Z7021,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4248 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36593 ok36593)
