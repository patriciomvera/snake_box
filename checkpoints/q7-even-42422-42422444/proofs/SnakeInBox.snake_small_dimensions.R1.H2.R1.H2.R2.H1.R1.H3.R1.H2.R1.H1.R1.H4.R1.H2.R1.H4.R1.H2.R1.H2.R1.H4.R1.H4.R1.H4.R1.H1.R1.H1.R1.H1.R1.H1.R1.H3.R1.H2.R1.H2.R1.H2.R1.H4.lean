import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s18462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864785693166534700) (lf 57349) (lf 57349)) (node (lf 59926403964941) (lf 134703329247300) (lf 59926403964941) (lf 59926403964941)) (lf 14832803997) (lf 3391859)) (node (node (lf 9887580933094851559428) (lf 139650191573046) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7010591510958326464662) (lf 6272640667264605274138) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 17114718415) (lf 116557292929076)) (node (node (lf 954848892909928580) (lf 14630551642) (lf 954848892909928580) (lf 954848892909928580)) (lf 1630279) (lf 140204310388959) (lf 1008922873824018516)) (node (node (lf 15101075615) (lf 1103496267310956556) (lf 15101075615) (lf 15101075615)) (lf 14295916691) (lf 3473717) (lf 85768752775196))) (node (node (node (lf 1335431) (lf 1144008871808630828) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 1103500669115629636) (lf 3288719399) (lf 3288719399)) (lf 140202699612367) (lf 3473789)) (node (node (lf 1695889) (lf 15033172026) (lf 1695889) (lf 1695889)) (node (lf 1564735) (lf 828759099599880230) (lf 1564735) (lf 1564735)) (lf 2023669) (lf 981884783653765174)) (node (node (lf 1515669) (lf 981901275053113428) (lf 1515669) (lf 1515669)) (lf 14027366537) (lf 3449251) (lf 119855827943514)) (node (node (lf 3422871587) (lf 1103478675795738646) (lf 3422871587) (lf 3422871587)) (lf 9003002018649834291348) (lf 3440961) (lf 105557411659816))) (node (node (node (lf 4630814725) (lf 819252) (lf 4630814725) (lf 4630814725)) (node (lf 12819226791) (lf 7969732104954111623176) (lf 12819226791) (lf 12819226791)) (lf 15101321433) (lf 819740903148535836)) (node (node (lf 5436219409) (lf 139646433263674) (lf 5436219409) (lf 5436219409)) (node (lf 864796144030826654) (lf 999917876880851032) (lf 864796144030826654) (lf 864796144030826654)) (lf 8523817079) (lf 119856096297018)) (node (node (lf 981871590588432522) (lf 139646433427542) (lf 981871590588432522) (lf 981871590588432522)) (lf 6376005711) (lf 3293455) (lf 85768618180636)) (node (node (lf 94569074278532) (lf 1103475378200330276) (lf 94569074278532) (lf 94569074278532)) (lf 66526963769431) (lf 3178833) (lf 704552))) (node (node (node (lf 1368199) (lf 123152148201524) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 8191029990041315360788) (lf 3959857203) (lf 3959857203)) (lf 56631493189671) (lf 5771689995)) (node (node (lf 14161207443) (lf 105559962075200) (lf 14161207443) (lf 14161207443)) (lf 5033746499) (lf 1007707) (lf 1106006)) (node (node (lf 6375596055) (lf 1103473177297993736) (lf 6375596055) (lf 6375596055)) (lf 184724396580942) (lf 3227943) (lf 105563585773596)) (node (node (lf 26940786663461) (lf 1103492970520854566) (lf 26940786663461) (lf 26940786663461)) (lf 999920078253867210) (lf 3318163) (lf 139646433263656)))) (node (node (node (node (lf 548869) (lf 123156845821996) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 134704671424600) (lf 97318390292645) (lf 97318390292645)) (lf 69825498701915) (lf 3408249)) (node (node (lf 6346382602072256233604) (lf 100062403936310) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651826838) (lf 7010528444612839030810) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1958065) (lf 9060532276)) (node (node (lf 10256777044238822162438) (lf 15033221216) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 113263053914246) (lf 140204243271902) (lf 1144030862645379156)) (node (node (lf 12953297041) (lf 1103472078591655956) (lf 12953297041) (lf 12953297041)) (lf 48933972369429) (lf 3408183) (lf 1144000075715608604))) (node (node (node (lf 1597579) (lf 100062269456436) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 1103503967784779846) (lf 4228243499) (lf 4228243499)) (lf 1144037465621479582) (lf 3383707)) (node (node (lf 1302663) (lf 17046683706) (lf 1302663) (lf 1302663)) (node (lf 69823350956091) (lf 891813892429758502) (lf 69823350956091) (lf 69823350956091)) (lf 2023651) (lf 100064618659894)) (node (node (lf 1777801) (lf 1144030862041186388) (lf 1777801) (lf 1777801)) (lf 1712265) (lf 3211529) (lf 1144034161448697946)) (node (node (lf 12013838499) (lf 1103489670912180246) (lf 12013838499) (lf 12013838499)) (lf 65426915254343) (lf 3195205) (lf 123151745187880))) (node (node (node (lf 11074117765) (lf 116554004594740) (lf 11074117765) (lf 11074117765)) (node (lf 35737416605737) (lf 7969786148149640167432) (lf 35737416605737) (lf 35737416605737)) (lf 1859683) (lf 954848891969896476)) (node (node (lf 14026940557) (lf 119859653066816) (lf 14026940557) (lf 14026940557)) (lf 175926223028272) (lf 8523800663) (lf 9060679738)) (node (node (lf 10537361549) (lf 1144034160576069722) (lf 10537361549) (lf 10537361549)) (lf 7449731143) (lf 3227925) (lf 85767678754844)) (node (node (lf 94569074278532) (lf 1103489671851704356) (lf 94569074278532) (lf 94569074278532)) (lf 1549304248956297302) (lf 3342673) (lf 983080))) (node (node (node (lf 1188959098322862084) (lf 139646433427508) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 29140480991253) (lf 6272586621870053474326) (lf 29140480991253) (lf 29140480991253)) (lf 16040681643) (lf 9060679720)) (node (node (lf 46731190509587) (lf 119860995244116) (lf 46731190509587) (lf 46731190509587)) (lf 14161584323) (lf 958573) (lf 15033491552)) (node (node (lf 1564831) (lf 1103490769484300296) (lf 1564831) (lf 1564831)) (lf 1712335) (lf 3162411) (lf 10469687324)) (node (node (lf 1333091880732508196) (lf 1103512761730449446) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1810525) (lf 3490145) (lf 864785690750517292)))) (node (node (node (node (lf 548883) (lf 139649520484396) (lf 548883) (lf 548883)) (node (lf 103915728511141) (lf 134706147819630) (lf 103915728511141) (lf 103915728511141)) (lf 69825498701855) (lf 3506553)) (node (node (lf 253969) (lf 1008906380142968886) (lf 253969) (lf 253969)) (node (lf 34638576050203) (lf 7969741127546529169444) (lf 34638576050203) (lf 34638576050203)) (lf 974947) (lf 864791193073483830)) (node (node (lf 819742003734659206) (lf 17046683748) (lf 819742003734659206) (lf 819742003734659206)) (lf 13356277897) (lf 3162371) (lf 9060515926)) (node (node (lf 1843345) (lf 1103486372243030036) (lf 1843345) (lf 1843345)) (lf 102762974726248130400632900) (lf 3440955) (lf 864785690750451752))) (node (node (node (lf 7158066364012550996100) (lf 12885426228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 1103500669920936016) (lf 7449600047) (lf 7449600047)) (lf 1843297) (lf 3539327)) (node (node (lf 1695903) (lf 119852807929914) (lf 1695903) (lf 1695903)) (node (lf 96114251527134608856891422) (lf 999900283486847014) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1728691) (lf 475143)) (node (node (lf 50031738724379) (lf 119854821228630) (lf 50031738724379) (lf 50031738724379)) (lf 1486230763019452426) (lf 3326217) (lf 9060679780)) (node (node (lf 12013887651) (lf 1103500666028621846) (lf 12013887651) (lf 12013887651)) (lf 47834326425623) (lf 3211591) (lf 100061329932328))) (node (node (node (lf 13221798021) (lf 116556286296116) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 828744804203675660) (lf 106114751783085) (lf 106114751783085)) (lf 1859747) (lf 94567060045864)) (node (node (lf 1204243) (lf 12885884992) (lf 1204243) (lf 1204243)) (lf 106115691421881) (lf 7986667575) (lf 954868683179196480)) (node (node (lf 103914386137229) (lf 1144037459110953056) (lf 103914386137229) (lf 103914386137229)) (lf 16040730831) (lf 3277079) (lf 864776894657544220)) (node (node (lf 56628540203047) (lf 1103500666968145956) (lf 56628540203047) (lf 56628540203047)) (lf 1843417) (lf 3359063) (lf 116556286296104))) (node (node (node (lf 221195) (lf 864791189785149494) (lf 221195) (lf 221195)) (node (lf 1499191) (lf 7305658333195195957270) (lf 1499191) (lf 1499191)) (lf 15168258218) (lf 94567060504620)) (node (node (lf 10182836931262867980292) (lf 139652204838996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1613893) (lf 2007229) (lf 1106040)) (node (node (lf 14966579355) (lf 1103503963624030216) (lf 14966579355) (lf 14966579355)) (lf 15101206673) (lf 3178801) (lf 10469818396)) (node (node (lf 96218878664867) (lf 1103486374122078256) (lf 96218878664867) (lf 96218878664867)) (lf 6510321749) (lf 3424613) (lf 1008900880973856812)))) (node (node (node (node (lf 1204357) (lf 94566053756972) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 1103500668712976446) (lf 846771849111306380) (lf 846771849111306380)) (lf 140202833862875) (lf 3375485)) (node (node (lf 1187979) (lf 105559827677242) (lf 1187979) (lf 1187979)) (node (lf 12953559213) (lf 7010555471708161441828) (lf 12953559213) (lf 12953559213)) (lf 1007667) (lf 954863185889493046)) (node (node (lf 1237129) (lf 116554944135252) (lf 1237129) (lf 1237129)) (lf 1777863) (lf 3260675) (lf 9060679766)) (node (node (lf 1335331) (lf 1103472078725873686) (lf 1335331) (lf 1335331)) (lf 121510330671253) (lf 3309887) (lf 94566053412904))) (node (node (node (lf 4630585349) (lf 14227767348) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 6493929528659879837704) (lf 16040468655) (lf 16040468655)) (lf 1585320401457348688) (lf 85770966990876)) (node (node (lf 1140957193) (lf 1008926169741606970) (lf 1140957193) (lf 1140957193)) (node (lf 140200686117039) (lf 8191327237512327004198) (lf 140200686117039) (lf 140200686117039)) (lf 958549) (lf 116557292929082)) (node (node (lf 120407060603027) (lf 6845923414) (lf 120407060603027) (lf 120407060603027)) (lf 981897982089117834) (lf 3162383) (lf 139647037456504)) (node (node (lf 29140078370853) (lf 1103486372645683226) (lf 29140078370853) (lf 29140078370853)) (lf 103367511405016791359471638) (lf 3342663) (lf 8053538856))) (node (node (node (lf 319495) (lf 8053768244) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 7010501415318493364236) (lf 11879686289) (lf 11879686289)) (lf 59930162274341) (lf 1105960)) (node (node (lf 10134659219) (lf 8265096213702441074752) (lf 10134659219) (lf 10134659219)) (lf 12953526449) (lf 206716307161204) (lf 105562176946240)) (node (node (lf 2080595991) (lf 1103464381204840456) (lf 2080595991) (lf 2080595991)) (lf 14966972615) (lf 3244315) (lf 1008892084880883740)) (node (node (lf 95668720124038) (lf 134702523793446) (lf 95668720124038) (lf 95668720124038)) (lf 104576584816600607743361050) (lf 3342681) (lf 119854821228584))) (node (node (node (lf 1269899) (lf 119858981978166) (lf 1269899) (lf 1269899)) (node (lf 11437512780695877238806) (lf 999900282413105174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 13503584176538181550126) (lf 105562176487476)) (node (node (lf 117108525670547) (lf 835670) (lf 117108525670547) (lf 117108525670547)) (lf 1459221259480481796) (lf 69826438225983) (lf 17046757502)) (node (node (lf 12953313437) (lf 1103472078054785036) (lf 12953313437) (lf 12953313437)) (lf 6107619411) (lf 3326257) (lf 8265096193911231774748)) (node (node (lf 1417261) (lf 1103496269726875696) (lf 1417261) (lf 1417261)) (lf 14832853205) (lf 3285391) (lf 819749696892747820))))) (node (node (node (node (node (lf 90117) (lf 116559775957036) (lf 90117) (lf 90117)) (node (lf 26941055082509) (lf 134703463465030) (lf 26941055082509) (lf 26941055082509)) (lf 1008927827197329564) (lf 3424627)) (node (node (lf 9887652990688889487364) (lf 954863183272247350) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076653869361651925158) (lf 828753601236353050) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 17114718383) (lf 9060401204)) (node (node (lf 1237015) (lf 14630715482) (lf 1237015) (lf 1237015)) (lf 12027664488512300269574) (lf 140204310388927) (lf 116557293060180)) (node (node (lf 1286289) (lf 1103500665357533196) (lf 1286289) (lf 1286289)) (lf 14698569923) (lf 3506485) (lf 85769960734748))) (node (node (node (lf 1597575) (lf 1144008871808794668) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 1103492972668338246) (lf 4228259887) (lf 4228259887)) (lf 140202699612319) (lf 3506557)) (node (node (lf 1302667) (lf 819258) (lf 1302667) (lf 1302667)) (node (lf 35738356244535) (lf 7969786164642314584102) (lf 35738356244535) (lf 35738356244535)) (lf 2007267) (lf 1008906381418037302)) (node (node (lf 1777813) (lf 1008922871475208276) (lf 1777813) (lf 1777813)) (lf 1777861) (lf 3547567) (lf 119855827959898)) (node (node (lf 6644097059) (lf 134702523662358) (lf 6644097059) (lf 6644097059)) (lf 48934106587207) (lf 3522881) (lf 426024))) (node (node (node (lf 9463472261) (lf 835636) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 828753600028393480) (lf 16040452263) (lf 16040452263)) (lf 15101321425) (lf 819740903416971292)) (node (node (lf 9731940489) (lf 139646433427514) (lf 9731940489) (lf 9731940489)) (node (lf 1144019871287591070) (lf 8191327255104513048646) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 8121147495) (lf 123154362794042)) (node (node (lf 1286173) (lf 1008926170010091610) (lf 1286173) (lf 1286173)) (lf 7449747535) (lf 3326223) (lf 85768752398364)) (node (node (lf 11544076450) (lf 1103478676735262756) (lf 11544076450) (lf 11544076450)) (lf 66526963769429) (lf 3211601) (lf 14630469672))) (node (node (node (lf 1630343) (lf 123153356161076) (lf 1630343) (lf 1630343)) (node (lf 3557187619) (lf 828753600833699860) (lf 3557187619) (lf 3557187619)) (lf 61029808136231) (lf 119855827861544)) (node (node (lf 12013756563) (lf 105561170034752) (lf 12013756563) (lf 12013756563)) (lf 6644359235) (lf 1007675) (lf 1138774)) (node (node (lf 6375858207) (lf 1103478674856214536) (lf 6375858207) (lf 6375858207)) (lf 1513262256791076880) (lf 3260711) (lf 864776896133988380)) (node (node (lf 22542605918217) (lf 1103496269055787046) (lf 22542605918217) (lf 22542605918217)) (lf 999920078253867162) (lf 3375457) (lf 139646433427496)))) (node (node (node (node (lf 155659) (lf 11543543852) (lf 155659) (lf 155659)) (node (lf 103915728511147) (lf 118759604838488) (lf 103915728511147) (lf 103915728511147)) (lf 53332690001999) (lf 3424633)) (node (node (lf 702640716170477700) (lf 981884781036519478) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653868811560468630) (lf 8191327230915257237530) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1712305) (lf 9060679732)) (node (node (lf 10256777044239291965446) (lf 15033368672) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 14027382981) (lf 140204243271870) (lf 119855827861590)) (node (node (lf 15100780689) (lf 1103473178103300116) (lf 15100780689) (lf 15100780689)) (lf 51132995624981) (lf 3522871) (lf 1144000075715772444))) (node (node (node (lf 1335443) (lf 475188) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1103512763877933126) (lf 7449468971) (lf 7449468971)) (lf 9371954918371161129118) (lf 3408255)) (node (node (lf 1433735) (lf 116554004594746) (lf 1433735) (lf 1433735)) (node (lf 69823350956087) (lf 909828290939273254) (lf 69823350956087) (lf 69823350956087)) (lf 2023635) (lf 100064618807350)) (node (node (lf 1777849) (lf 1144030862041350228) (lf 1777849) (lf 1777849)) (lf 1777801) (lf 3227913) (lf 123154362990688)) (node (node (lf 15235063971) (lf 1103490770423824406) (lf 15235063971) (lf 15235063971)) (lf 48934106488855) (lf 3227973) (lf 8053489704))) (node (node (node (lf 13221601413) (lf 1008922871206674484) (lf 13221601413) (lf 13221601413)) (node (lf 91880723694654925561987088) (lf 891813890416492552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6913040483) (lf 85770967367708)) (node (node (lf 1187977) (lf 123158187999296) (lf 1187977) (lf 1187977)) (lf 21475369022) (lf 8523800631) (lf 139647037456442)) (node (node (lf 10537312397) (lf 1144034160576233562) (lf 10537312397) (lf 10537312397)) (lf 7449862223) (lf 3162391) (lf 85768752496668)) (node (node (lf 11544076420) (lf 1103490771363348516) (lf 11544076420) (lf 11544076420)) (lf 15101272277) (lf 3391829) (lf 17046683688))) (node (node (node (lf 1188972292462395396) (lf 12214288438) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1387172460461703204) (lf 828747003898052630) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15973761226) (lf 139647037456424)) (node (node (lf 46732801122323) (lf 123159530176596) (lf 46732801122323) (lf 46732801122323)) (lf 13624729795) (lf 893021) (lf 15033524320)) (node (node (lf 1826975) (lf 1103492968507588616) (lf 1826975) (lf 1826975)) (lf 15101206735) (lf 3195179) (lf 119857237147676)) (node (node (lf 1400875) (lf 134702523826218) (lf 1400875) (lf 1400875)) (lf 6510321755) (lf 3514795) (lf 11543150636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684774584364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 1103489673596534846) (lf 97318390243469) (lf 97318390243469)) (lf 69825364451415) (lf 3539321)) (node (node (lf 647185) (lf 100062404050998) (lf 647185) (lf 647185)) (node (lf 11585104751532957909034) (lf 6494019616045590200356) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 974931) (lf 12214919222)) (node (node (lf 1237141) (lf 983142) (lf 1237141) (lf 1237141)) (lf 14564335815) (lf 3187075) (lf 6711590923)) (node (node (lf 1843393) (lf 1103496267847827476) (lf 1843393) (lf 1843393)) (lf 102762974726248130400632852) (lf 3522875) (lf 11543085096))) (node (node (node (lf 872488965) (lf 105558888153140) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 1103503968455868496) (lf 11879702699) (lf 11879702699)) (lf 53332690018385) (lf 100064618266635)) (node (node (lf 1695919) (lf 6711590970) (lf 1695919) (lf 1695919)) (node (lf 96114251527134608856825886) (lf 1071957877524906022) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1108019663920054450) (lf 1105978)) (node (node (lf 85231410240267290920763402) (lf 123152013983830) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12175256455500754599946) (lf 3195149) (lf 139647037456484)) (node (node (lf 15235113123) (lf 1103503964563554326) (lf 15235113123) (lf 15235113123)) (lf 52232641372183) (lf 3227975) (lf 100062269456424))) (node (node (node (lf 1105927) (lf 123151745466420) (lf 1105927) (lf 1105927)) (node (lf 11879702701) (lf 6051225687487578062860) (lf 11879702701) (lf 11879702701)) (lf 59930162520133) (lf 9060122664)) (node (node (lf 1543675923) (lf 139650862661696) (lf 1543675923) (lf 1543675923)) (lf 12953575609) (lf 17114783927) (lf 105562176667712)) (node (node (lf 121506572181645) (lf 1144037459111116896) (lf 121506572181645) (lf 121506572181645)) (lf 13893198023) (lf 3293463) (lf 10469457948)) (node (node (lf 88858040197222780681601030) (lf 1103503965503078436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1794139) (lf 3424599) (lf 123151745466408))) (node (node (node (lf 352267) (lf 864791190724673590) (lf 352267) (lf 352267)) (node (lf 34638307581975) (lf 855785094336987158) (lf 34638307581975) (lf 34638307581975)) (lf 7315693613) (lf 94567060521004)) (node (node (lf 10182981046450943836164) (lf 14630469718) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 55531042021443) (lf 1810621) (lf 983051)) (node (node (lf 14966579351) (lf 1103463281961631756) (lf 14966579351) (lf 14966579351)) (lf 1728595) (lf 3211569) (lf 10469965852)) (node (node (lf 11745468587) (lf 1103489672657010736) (lf 11745468587) (lf 11745468587)) (lf 6510321693) (lf 3457381) (lf 94566053478444)))) (node (node (node (node (lf 1335429) (lf 1008900881242652716) (lf 1335429) (lf 1335429)) (node (lf 846773498580074636) (lf 1103503967247908926) (lf 846773498580074636) (lf 846773498580074636)) (lf 123710025195679) (lf 3391869)) (node (node (lf 1187975) (lf 14227767354) (lf 1187975) (lf 1187975)) (node (lf 12953559197) (lf 7674638258362913259556) (lf 12953559197) (lf 12953559197)) (lf 811059) (lf 100064618528822)) (node (node (lf 1515671) (lf 116556286312532) (lf 1515671) (lf 1515671)) (lf 1630345) (lf 3285391) (lf 9329115222)) (node (node (lf 2617548835) (lf 1103473178237517846) (lf 2617548835) (lf 2617548835)) (lf 9003002018649834406084) (lf 3350935) (lf 1144008871808172072))) (node (node (node (lf 1409392645) (lf 704564) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 828744803935240200) (lf 11745452199) (lf 11745452199)) (lf 1585320401457315920) (lf 85771235426332)) (node (node (lf 5435957261) (lf 119853479051322) (lf 5435957261) (lf 5435957261)) (node (lf 140200686117023) (lf 891817192172601406) (lf 140200686117023) (lf 140200686117023)) (lf 958517) (lf 9060401210)) (node (node (lf 711654513434574986) (lf 8053882966) (lf 711654513434574986) (lf 711654513434574986)) (lf 1695823) (lf 3211535) (lf 864776894657396764)) (node (node (lf 55528357437477) (lf 1103496268250480666) (lf 55528357437477) (lf 55528357437477)) (lf 1777753) (lf 3162443) (lf 12885426216))) (node (node (node (lf 581639) (lf 119853479051316) (lf 581639) (lf 581639)) (node (lf 12953460881) (lf 828753600296828940) (lf 12953460881) (lf 12953460881)) (lf 13134604257418382426180) (lf 1138728)) (node (node (lf 10403094675) (lf 981890277923536960) (lf 10403094675) (lf 10403094675)) (lf 869299194305118384) (lf 1693419988264583256) (lf 1144019867529101376)) (node (node (lf 4228112411) (lf 675614719150833672) (lf 4228112411) (lf 4228112411)) (lf 16040714439) (lf 3277083) (lf 85768618328092)) (node (node (lf 100066766635142) (lf 101166210834470) (lf 100066766635142) (lf 100066766635142)) (lf 122610379350219) (lf 3359067) (lf 123152013983784))) (node (node (node (lf 1400971) (lf 12214632502) (lf 1400971) (lf 1400971)) (node (lf 105015777091751) (lf 8191327228716233981974) (lf 105015777091751) (lf 105015777091751)) (lf 2089199) (lf 1105972)) (node (node (lf 14295474325) (lf 983126) (lf 14295474325) (lf 14295474325)) (lf 14295802051) (lf 14093884496544902529118) (lf 17046683659)) (node (node (lf 15100797085) (lf 134702523580428) (lf 15100797085) (lf 15100797085)) (lf 5839151123) (lf 3375413) (lf 954848890963263516)) (node (node (lf 26941055131685) (lf 1103500667773452336) (lf 26941055131685) (lf 26941055131685)) (lf 14832853149) (lf 3309935) (lf 11543199788))))) (node (node (node (node (node (lf 155653) (lf 11543429164) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 134703731900490) (lf 59926672416781) (lf 59926672416781)) (lf 1826911) (lf 3252619)) (node (node (lf 95118293082253) (lf 954863184614424630) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925142) (lf 6494019610548032061466) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 17114718415) (lf 5771788299)) (node (node (lf 10256632915856606773254) (lf 139652607492186) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12027736546106338197510) (lf 140204310257855) (lf 116557293076564)) (node (node (lf 1581213) (lf 1103464382010146836) (lf 1581213) (lf 1581213)) (lf 14698569875) (lf 3522869) (lf 1008892086491807772))) (node (node (node (lf 1204363) (lf 12214255668) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1103496271203270726) (lf 7449485359) (lf 7449485359)) (lf 1144037465621479630) (lf 3539325)) (node (node (lf 1433739) (lf 835642) (lf 1433739) (lf 1433739)) (node (lf 35738356244527) (lf 855785095410728998) (lf 35738356244527) (lf 35738356244527)) (lf 2007251) (lf 100064618643510)) (node (node (lf 14564139157) (lf 116555078467668) (lf 14564139157) (lf 14564139157)) (lf 1613961) (lf 3383707) (lf 119855828107354)) (node (node (lf 11208532131) (lf 1103486372377247766) (lf 11208532131) (lf 11208532131)) (lf 52232775721031) (lf 3547567) (lf 5771788328))) (node (node (node (lf 11074084997) (lf 983092) (lf 11074084997) (lf 11074084997)) (node (lf 16040583343) (lf 7969741112153366380552) (lf 16040583343) (lf 16040583343)) (lf 15101272273) (lf 10470088732)) (node (node (lf 1187981) (lf 116561118134336) (lf 1187981) (lf 1187981)) (node (lf 9371810785588483047582) (lf 8191327257303536304202) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 8121147479) (lf 9060515898)) (node (node (lf 15944730714125) (lf 1008926171352268890) (lf 15944730714125) (lf 15944730714125)) (lf 5302214727) (lf 3178773) (lf 94568469331996)) (node (node (lf 94569074278532) (lf 134702523777060) (lf 94569074278532) (lf 94569074278532)) (lf 1549291054346977364) (lf 3244369) (lf 15033172008))) (node (node (node (lf 1122313) (lf 8053882932) (lf 1122313) (lf 1122313)) (node (lf 3557187603) (lf 8191246162823429537812) (lf 3557187603) (lf 3557187603)) (lf 13208400242012121219110) (lf 9060515880)) (node (node (lf 7748434236364146507923) (lf 981890278594658368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13356277955) (lf 1007725) (lf 14630838362)) (node (node (lf 1302683) (lf 134702523547656) (lf 1302683) (lf 1302683)) (lf 184723389923344) (lf 3309863) (lf 864776897073512476)) (node (node (lf 26940786663433) (lf 1103500667102363686) (lf 26940786663433) (lf 26940786663433)) (lf 999920078253801626) (lf 3408225) (lf 819749693805723692)))) (node (node (node (node (lf 548875) (lf 11543560236) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 134705074077790) (lf 97318390292621) (lf 97318390292621)) (lf 69825498701911) (lf 3449251)) (node (node (lf 774698310208405636) (lf 981884782378696758) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953526455) (lf 6272640672762163413028) (lf 12953526455) (lf 12953526455)) (lf 15973613744) (lf 139647037456436)) (node (node (lf 10671546515) (lf 139653010145376) (lf 10671546515) (lf 10671546515)) (lf 14564253893) (lf 140204243140798) (lf 119856096297046)) (node (node (lf 15101075613) (lf 1103475377126588436) (lf 15101075613) (lf 15101075613)) (lf 48933972254741) (lf 3359035) (lf 819749693805658152))) (node (node (node (lf 1597587) (lf 5771837492) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 1103496271471706186) (lf 4228243495) (lf 4228243495)) (lf 1144037465621381278) (lf 3441023)) (node (node (lf 1695879) (lf 116554944118842) (lf 1695879) (lf 1695879)) (node (lf 69823350956063) (lf 936849888703545382) (lf 69823350956063) (lf 69823350956063)) (lf 2023603) (lf 1144014369970962486)) (node (node (lf 972878684649324680) (lf 119853479051350) (lf 972878684649324680) (lf 972878684649324680)) (lf 972891882010476680) (lf 3260681) (lf 1144037459715145824)) (node (node (lf 11476983971) (lf 1103492969447112726) (lf 11476983971) (lf 11476983971)) (lf 52232641470535) (lf 3342661) (lf 139646432870440))) (node (node (node (lf 11074183301) (lf 116554944118836) (lf 11074183301) (lf 11074183301)) (node (lf 11215841098488869093392) (lf 972878683709308936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6913024035) (lf 85770967646236)) (node (node (lf 1450129) (lf 12885721152) (lf 1450129) (lf 1450129)) (lf 175926223028272) (lf 7986798679) (lf 12886007872)) (node (node (lf 12684861581) (lf 123152148234336) (lf 12684861581) (lf 12684861581)) (lf 14027448523) (lf 3211543) (lf 100066027552796)) (node (node (lf 56628540153895) (lf 1103492970386636836) (lf 56628540153895) (lf 56628540153895)) (lf 15101272277) (lf 3490133) (lf 116554004594728))) (node (node (node (lf 1122437) (lf 100062269489206) (lf 1122437) (lf 1122437)) (node (lf 1387172460461703188) (lf 6272631657866327261206) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 15973761194) (lf 11543863340)) (node (node (lf 46731190509573) (lf 14227898452) (lf 46731190509573) (lf 46731190509573)) (lf 14161633475) (lf 1711434936395595868) (lf 1138788)) (node (node (lf 10671579287) (lf 1103496267042521096) (lf 10671579287) (lf 10671579287)) (lf 1843409) (lf 3244331) (lf 123155772080156)) (node (node (lf 90067113590792198824411146) (lf 1103500667370799146) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 6241869909) (lf 3539297) (lf 94563771777068)))) (node (node (node (node (lf 1106053) (lf 954857687056285740) (lf 1106053) (lf 1106053)) (node (lf 846773498580123812) (lf 1103490773108179006) (lf 846773498580123812) (lf 846773498580123812)) (lf 105784551419033653416149022) (lf 3187075)) (node (node (lf 385055) (lf 1144014369366769718) (lf 385055) (lf 385055)) (node (lf 11585104751532957909018) (lf 7010528450110397169700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 974899) (lf 12214951990)) (node (node (lf 10134659209) (lf 17046683768) (lf 10134659209) (lf 10134659209)) (lf 1712327) (lf 3195139) (lf 9328951382)) (node (node (lf 15101075601) (lf 1103500665894404116) (lf 15101075601) (lf 15101075601)) (lf 102762974726246480931749908) (lf 3244351) (lf 981879282806915112))) (node (node (node (lf 1409359877) (lf 105559827677236) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 1103503968992739416) (lf 11879702695) (lf 11879702695)) (lf 12986944728738600517712) (lf 9060171787)) (node (node (lf 7600842271574581133446) (lf 6845808698) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96114251527134608588390430) (lf 8191210143922015158310) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 991349) (lf 475147)) (node (node (lf 85232590831888008332066826) (lf 123152148201558) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14698537163) (lf 3244301) (lf 139647305891940)) (node (node (lf 1351717) (lf 1071939182941552662) (lf 1351717) (lf 1351717)) (lf 103367511432038939215151174) (lf 3260743) (lf 475176))) (node (node (node (lf 73735) (lf 6711590964) (lf 73735) (lf 73735)) (node (lf 12953460911) (lf 6493947545257412608012) (lf 12953460911) (lf 12953460911)) (lf 59930162520101) (lf 100064886702120)) (node (node (lf 1812111379) (lf 954868679890862144) (lf 1812111379) (lf 1812111379)) (lf 12953575601) (lf 17047675062) (lf 981890280943468608)) (node (node (lf 8117414155484147122316) (lf 1103458883646619656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14966972619) (lf 3326231) (lf 85767678803996)) (node (node (lf 88859811084653856798556166) (lf 1103478676869480486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 104576584825608357357961290) (lf 3178841) (lf 6845808680))) (node (node (node (lf 614411) (lf 116560447045686) (lf 614411) (lf 614411)) (node (lf 11437512784544503578662) (lf 891813891356016662) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1957999) (lf 1144008872412823596)) (node (node (lf 10537312403) (lf 15033172054) (lf 10537312403) (lf 10537312403)) (lf 55531042021381) (lf 16376365244) (lf 1138808)) (node (node (lf 14966841503) (lf 1103464381473275916) (lf 14966841503) (lf 14966841503)) (lf 5839167571) (lf 3244337) (lf 139648446742556)) (node (node (lf 11611234467) (lf 1103490772168654896) (lf 11611234467) (lf 11611234467)) (lf 6241820701) (lf 3539301) (lf 1144008871808237612)))) (node (node (node (node (lf 1597573) (lf 1008900882584829996) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1103492972534120516) (lf 1433647) (lf 1433647)) (lf 140202833862863) (lf 3416479)) (node (node (lf 1302673) (lf 704570) (lf 1302673) (lf 1302673)) (node (lf 12684992669) (lf 7969786163542802956324) (lf 12684992669) (lf 12684992669)) (lf 679987) (lf 100064886964278)) (node (node (lf 1777815) (lf 1144030862041071700) (lf 1777815) (lf 1777815)) (lf 14564335813) (lf 3318163) (lf 139647037456470)) (node (node (lf 2885984291) (lf 747680009770287126) (lf 2885984291) (lf 2885984291)) (lf 9003002018649834406036) (lf 3375425) (lf 100059182432296))) (node (node (node (lf 4630618117) (lf 14630469684) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 6272586614173472079880) (lf 12819226795) (lf 12819226795)) (lf 1585320401323098192) (lf 774704906874748956)) (node (node (lf 3288473609) (lf 123152013983802) (lf 3288473609) (lf 3288473609)) (node (lf 140200551833775) (lf 972886383511928902) (lf 140200551833775) (lf 140200551833775)) (lf 2007253) (lf 5771837451)) (node (node (lf 8043492070650799079562) (lf 139646433263702) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 5436465227) (lf 3244303) (lf 10469310492)) (node (node (lf 55528894308389) (lf 1103500666297057306) (lf 55528894308389) (lf 55528894308389)) (lf 53332287348821) (lf 3195211) (lf 105559827677224))) (node (node (node (lf 1122439) (lf 119854821228596) (lf 1122439) (lf 1122439)) (node (lf 864788446912544912) (lf 972878683977744396) (lf 864788446912544912) (lf 864788446912544912)) (lf 13134604257418382426148) (lf 116557292929064)) (node (node (lf 14161191059) (lf 1008911876090413120) (lf 14161191059) (lf 14161191059)) (lf 4765294659) (lf 206716307144792) (lf 14228185172)) (node (node (lf 6375596059) (lf 1103466580228128776) (lf 6375596059) (lf 6375596059)) (lf 16040845519) (lf 3162407) (lf 85768752545820)) (node (node (lf 100067236438150) (lf 1103486373450989606) (lf 100067236438150) (lf 100067236438150)) (lf 122610245066955) (lf 3391835) (lf 123153356161064))) (node (node (node (lf 1663115) (lf 12214648886) (lf 1663115) (lf 1663115)) (node (lf 105015777091735) (lf 6272631660065350516762) (lf 105015777091735) (lf 105015777091735)) (lf 1958095) (lf 425995)) (node (node (lf 14295408773) (lf 17046683734) (lf 14295408773) (lf 14295408773)) (lf 14295801989) (lf 14093884496544902529086) (lf 116557292945492)) (node (node (lf 1581215) (lf 1103490769752735756) (lf 1581215) (lf 1581215)) (lf 14698586323) (lf 3391797) (lf 1008892084881113116)) (node (node (lf 26941055131661) (lf 1103503966308384816) (lf 26941055131661) (lf 26941055131661)) (lf 15101305045) (lf 3482023) (lf 94564711350316))))) (node (node (node (node (node (lf 286725) (lf 119858310889516) (lf 286725) (lf 286725)) (node (lf 59926403915789) (lf 134704134553680) (lf 59926403915789) (lf 59926403915789)) (lf 53332690034775) (lf 3375481)) (node (node (lf 95118293049477) (lf 100062269718582) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076626847213796245654) (lf 828755800259641370) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1958097) (lf 9060515892)) (node (node (lf 10256777031044682629126) (lf 15033204832) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12027736550504854511622) (lf 140203773386943) (lf 116557293224020)) (node (node (lf 1843357) (lf 1103466581033435156) (lf 1843357) (lf 1843357)) (lf 1744981) (lf 3359031) (lf 85768752889884))) (node (node (node (lf 1335435) (lf 100061329932340) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 1103500669249847366) (lf 3154468903) (lf 3154468903)) (lf 1008928926708908190) (lf 3359103)) (node (node (lf 1695883) (lf 983098) (lf 1695883) (lf 1695883)) (node (lf 35738356244511) (lf 882806693175001126) (lf 35738356244511) (lf 35738356244511)) (lf 2007219) (lf 100064887078966)) (node (node (lf 1515657) (lf 116556286427220) (lf 1515657) (lf 1515657)) (lf 1777873) (lf 3178761) (lf 1144034161180262490)) (node (node (lf 11476967587) (lf 855766400827375638) (lf 11476967587) (lf 11476967587)) (lf 52232775720983) (lf 3178821) (lf 119852807651368))) (node (node (node (lf 10000375941) (lf 17046683700) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 828759097586614280) (lf 1450033) (lf 1450033)) (lf 1013431976714764496) (lf 10470121500)) (node (node (lf 11879456909) (lf 12885606464) (lf 11879456909) (lf 11879456909)) (lf 1581121) (lf 8121147447) (lf 9060532282)) (node (node (lf 10537361557) (lf 119854821310554) (lf 10537361557) (lf 10537361557)) (lf 6375989319) (lf 3195157) (lf 10469408796)) (node (node (lf 11074289796) (lf 1103486373316771876) (lf 11074289796) (lf 11074289796)) (lf 1549304248486510676) (lf 3293521) (lf 819240))) (node (node (node (lf 9740061023700435124228) (lf 139646433263668) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959873587) (lf 8191327227616722354196) (lf 3959873587) (lf 3959873587)) (lf 16040878283) (lf 9060532264)) (node (node (lf 1220629) (lf 14227783764) (lf 1220629) (lf 1220629)) (lf 13624713411) (lf 1007709) (lf 14630871130)) (node (node (lf 1302679) (lf 1103489669972656136) (lf 1302679) (lf 1302679)) (lf 1513262256791076880) (lf 3457321) (lf 116558702215196)) (node (node (lf 26940786647049) (lf 1103503965637296166) (lf 26940786647049) (lf 26940786647049)) (lf 990912328639266970) (lf 3440993) (lf 94561892728876)))) (node (node (node (node (lf 286739) (lf 11543707692) (lf 286739) (lf 286739)) (node (lf 103915460059301) (lf 122058139721822) (lf 103915460059301) (lf 103915460059301)) (lf 53332690001951) (lf 3473785)) (node (node (lf 774704907479523466) (lf 1008906378800791606) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12886417590) (lf 828753601907441700) (lf 12886417590) (lf 12886417590)) (lf 1007735) (lf 100064618299446)) (node (node (lf 12282159251) (lf 983140) (lf 12282159251) (lf 12282159251)) (lf 1630405) (lf 140203706269886) (lf 123154362794070)) (node (node (lf 1581201) (lf 134702523645972) (lf 1581201) (lf 1581201)) (lf 51132995510293) (lf 3391803) (lf 94561892663336))) (node (node (node (lf 1597603) (lf 6711361588) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 1103500669518282826) (lf 7449468967) (lf 7449468967)) (lf 1144036915530023070) (lf 3506559)) (node (node (lf 1433759) (lf 116556286296122) (lf 1433759) (lf 1433759)) (node (lf 69823216705591) (lf 972878685722574886) (lf 69823216705591) (lf 69823216705591)) (lf 1859795) (lf 105562176487482)) (node (node (lf 1269787) (lf 119853613269078) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 3293449) (lf 9060532324)) (node (node (lf 15235080355) (lf 1103496267982045206) (lf 15235080355) (lf 15235080355)) (lf 52232641470487) (lf 3162439) (lf 12214255656))) (node (node (node (lf 13221666949) (lf 116555078336564) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681310224) (lf 8191327221019652587528) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1859779) (lf 1144000076319801372)) (node (node (lf 1712273) (lf 12885737536) (lf 1712273) (lf 1712273)) (lf 21475369008) (lf 7986798647) (lf 12886040640)) (node (node (lf 14832345229) (lf 123153356193888) (lf 14832345229) (lf 14832345229)) (lf 14966989007) (lf 3227927) (lf 819740900799725596)) (node (node (lf 56628540137507) (lf 1103496268921569316) (lf 56628540137507) (lf 56628540137507)) (lf 1777877) (lf 3539285) (lf 1008922871206674472))) (node (node (node (lf 106507) (lf 105565330604086) (lf 106507) (lf 106507)) (node (lf 1387172460461588500) (lf 828753600967917590) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 15973564586) (lf 954857688062918700)) (node (node (lf 46732801187861) (lf 14228062292) (lf 46732801187861) (lf 46732801187861)) (lf 8338874188302428700867) (lf 2007261) (lf 1138790)) (node (node (lf 12819095707) (lf 1103500665089097736) (lf 12819095707) (lf 12819095707)) (lf 1712273) (lf 3260715) (lf 10469802012)) (node (node (lf 10994466657705893576714) (lf 134702523875376) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 6241869853) (lf 3391845) (lf 981879282806980652)))) (node (node (node (node (lf 1138821) (lf 94564711579692) (lf 1138821) (lf 1138821)) (node (lf 846773498580123788) (lf 1103492972131467326) (lf 846773498580123788) (lf 846773498580123788)) (lf 123710025195727) (lf 3219847)) (node (node (lf 81605370723245044590002182) (lf 12885426234) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11585104749883086422042) (lf 828759099465662500) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1007715) (lf 954863185621057590)) (node (node (lf 12416376981) (lf 1008922871206690900) (lf 12416376981) (lf 12416376981)) (lf 14027382921) (lf 3227907) (lf 9060532310)) (node (node (lf 1008911880251736208) (lf 1103466581167652886) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 117112149942421) (lf 3277119) (lf 1008900880973791272))) (node (node (node (lf 2483101701) (lf 105559961894964) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 1103512765085892696) (lf 12819243183) (lf 12819243183)) (lf 1585320401457348696) (lf 9060679691)) (node (node (lf 1187857) (lf 8053768250) (lf 1187857) (lf 1187857)) (node (lf 140200686117047) (lf 7969885243834116915238) (lf 140200686117047) (lf 140200686117047)) (lf 958565) (lf 1138746)) (node (node (lf 120407194837147) (lf 123153356161110) (lf 120407194837147) (lf 120407194837147)) (lf 14698504387) (lf 3326221) (lf 9060679782)) (node (node (lf 55528894275619) (lf 134702523695130) (lf 55528894275619) (lf 55528894275619)) (lf 103367511432038939215151126) (lf 3293511) (lf 6711361576))) (node (node (node (lf 188423) (lf 6845808692) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 828747003226963980) (lf 12953460909) (lf 12953460909)) (lf 55531981545509) (lf 9060171816)) (node (node (lf 1812127763) (lf 8043735284817523802176) (lf 1812127763) (lf 1812127763)) (lf 12953559217) (lf 1693419988264583256) (lf 105562176782400)) (node (node (lf 1302559) (lf 1103463281693196296) (lf 1302559) (lf 1302559)) (lf 16040714443) (lf 3162395) (lf 981870486714007580)) (node (node (lf 88859811120685952352403462) (lf 101166210785318) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 104576584825608357357961242) (lf 3277145) (lf 8053768232))) (node (node (node (lf 1155211) (lf 12214517814) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578646) (lf 972878684648833046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1648386740299874350) (lf 100064886702132)) (node (node (lf 14295408787) (lf 819286) (lf 14295408787) (lf 14295408787)) (lf 1459212463387459588) (lf 2089087) (lf 17046683655)) (node (node (lf 1302685) (lf 1103466580496564236) (lf 1302685) (lf 1302685)) (lf 6107603027) (lf 3309873) (lf 954848888681562140)) (node (node (lf 783720904639398026) (lf 1103492971191943216) (lf 783720904639398026) (lf 783720904639398026)) (lf 15101305051) (lf 3457383) (lf 100067101294636)))) (node (node (node (node (lf 1204359) (lf 94566053871660) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 1103496271069052996) (lf 3288719403) (lf 3288719403)) (lf 140202833862815) (lf 3441021)) (node (node (lf 1433745) (lf 14630469690) (lf 1433745) (lf 1433745)) (node (lf 105565801250972) (lf 828755801064947750) (lf 105565801250972) (lf 105565801250972)) (lf 111830139851395718072385586) (lf 981884783385329718)) (node (node (lf 1220745) (lf 981901273710936148) (lf 1220745) (lf 1220745)) (lf 1712325) (lf 3326211) (lf 1008926172627337306)) (node (node (lf 2886000675) (lf 1103475377260806166) (lf 2886000675) (lf 2886000675)) (lf 9003002017000365523092) (lf 3408193) (lf 3892740136))) (node (node (node (lf 4630683653) (lf 15033172020) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 828752500516749320) (lf 16040452267) (lf 16040452267)) (lf 15101321437) (lf 85771235524636)) (node (node (lf 5435957257) (lf 123153356161082) (lf 5435957257) (lf 5435957257)) (node (lf 140200551833759) (lf 999907981276201030) (lf 140200551833759) (lf 140200551833759)) (lf 2023543) (lf 119855827861562)) (node (node (lf 981870491076804746) (lf 139646433280086) (lf 981870491076804746) (lf 981870491076804746)) (lf 5436465223) (lf 3260687) (lf 1008892084880736284)) (node (node (lf 55528894341157) (lf 1103473179177041956) (lf 55528894341157) (lf 55528894341157)) (lf 66526426882133) (lf 3244363) (lf 14227767336))) (node (node (node (lf 1237127) (lf 123152013983796) (lf 1237127) (lf 1237127)) (node (lf 3691421747) (lf 8191327223218675843084) (lf 3691421747) (lf 3691421747)) (lf 13134604253569890156580) (lf 9060401192)) (node (node (lf 10403111059) (lf 105559827857472) (lf 10403111059) (lf 10403111059)) (lf 5033730115) (lf 1040507) (lf 14228217940)) (node (node (lf 4228112407) (lf 1103472077786349576) (lf 4228112407) (lf 4228112407)) (lf 1712209) (lf 3211559) (lf 85769960505372)) (node (node (lf 819750800901554310) (lf 1103490771497566246) (lf 819750800901554310) (lf 819750800901554310)) (lf 122610245001371) (lf 3244383) (lf 8053882920))) (node (node (node (lf 80999653353768227677749252) (lf 12214796342) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107859607) (lf 6493992588950267789338) (lf 101717107859607) (lf 101717107859607)) (lf 1958063) (lf 1138740)) (node (node (lf 117108525670533) (lf 123159932829786) (lf 117108525670533) (lf 117108525670533)) (lf 116561454579844) (lf 14093884496544902398014) (lf 116557561380948)) (node (node (lf 1843359) (lf 1103492968776024076) (lf 1843359) (lf 1843359)) (lf 14295916739) (lf 3424565) (lf 85768618557468)) (node (node (lf 24741897609229) (lf 134702926594110) (lf 24741897609229) (lf 24741897609229)) (lf 15101304989) (lf 3359091) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p18462 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7b603981ec8c0b02fc1b1460380ea2c3a300c06f168d162e26f858a8bfb01bc5a6455f844e157a2fdc4df161517e626f8b0080cf0154033406b80aa01aa034c05500d10f5627083d488bf12dc22f413380e204ca0e9c05903a5020e037808283df01cc0f7413580e204d2182c05b060901fe037807e866301d4198430380b60c0a183c05b060d075e02c81d683ab01640ea410780ae041a084c0570211042e02b810a820b015c082408180de0202136c4bb04d909be25d826e872b12e41ca439389720e4a135c4bb04d50cce03a833289b312d426c44fb89be13ea149c4e305250f6627083d887af13841eb429789c60a5a14ac4e30529137625a84dc872312e41c844fd89be13f222dc4b708b5117625b845c8bef183430145d38c1a174a2f5c61d0c35145e30285168a9318142a445bb8c2a1802288c6150a21169630a85ba8b4716942d145938b4a164a2c2c5a50b0917a62f585e88b9b17ac2e645f38bfa17da2ecc5fd0be5127e314849e8b37166c2ec45c98b3617222d6c59b0b5917862f085fa8baf17e42eb45158c2e14522d4c6170b5113b631284ec8c3f188c276461b8c3613b22ffc62109d9147e30f84ec893f17fc24f40138a3e004a28cc5190025145e28b80128a2b145400945118a22004a2e0c0590b812c8606b80571641189e25d8626968313845a044ff89be13fa576c07b15d90ce603e833883bf01840ef41db80c2076a0eec06103b907de03d81f6873b12f41ce411180be0442044c0770111023e03b808e874312f41d0439b897a0e6a1cfc4bd073d04f603c813c827701e409d413f80f204fa5b6c44f00612b5605e8ad496d70a6410a4b4382b601641398b4294cb110c532408b80ee0314045430980c60c225b4c16b085d2d9e2208b6582d610b22b7c47b0a1d156e2b7855a8b3317842cc45618ac218142ca45578c2a155a0e5c1cb03ad2d8e01682fe96c306945afc24303b301840ec4b5d82ce02d25adc02f05fd2d6604e80a1085d2d5e1a7848c96ab0d3c05a4b538b5e149a587c2e1066517061138b0e8b7b17041b345b38b6214fe30b85bc8a7b01ec11980b48a73096405a4097812e14fc0834009812e14e429e86150c0a149c2d9806900120c0a5a8c061046a02d25a5c055169500161398004969f0d742174b4d8066020a2a0c28b02360a0a23cc0970a8217842fd84788a27025c28985389697002403445438a86025a58cc52b0b89180629c80968aeb1874300849e8acb0884127400f80aa078c01b8066800f14ac2ba400580aa00142f0856503a6003c0038b18800b015429785530009165e2fc85968ab3153c2ac45ab8c0a16aa2dcc59b0b712d2659c82ce968f015405c807f00d22d1629585349687035c08241ed852207b25a0c3eb06f2101c1eb4b3f880e2542598c4b516612cf615482c88b1f18742c7456f8bf215ba59dc5c90b3614da59cc60b0b412cde26c8b3589da182430e861a8acf17f42b3414180f20502599cae9086d2cc626084d895ff18ac2eec61d0bb9163657f858c8c17183430545cb8c3a172a597c4bb04c209b22cec2c90b3a163227fc4c9081a13fa313c26104d505060b280db028115ae31486271611151e2a386170a5114ee04b853b0ad515a630a8568965b18142b0452b8c0a14aa56ac05903ca2b52595c4bb04d62c1c26c408d80ee02322b9c56b0ae6093256ac03500cd14ce30b85328ae315c41264577893e13b456a85fe8a4b149427f455f80e601640cf857703de157c594c6170ad52c9e29e8096964b18142d94b238aca17842db4577833e0752002c067000a04122b9c6170ae5146e28d80968a9f18142a7453f8a9e181429e451b8a3614fa28ec51d0aed152e30a854a961b019c04b8b0d0a4d15460de89328a37146c2a88104962b01dc045455d962a1572590c15902092c7e30a855c8b5f18542d7453b8c2e14ea58ec2d505852c6e04e825c8ac715442fc8562963304140338b178a962c5630a85269627185c2a34b118a3a15920e5c565012e14742a041c38386006c0e54b0f833e074a2b8c0970ae22c3630a85389617130427e8acf959e135a292c6270a4a186630c84ec95a301e40a0458b89822b42291c5230b152be657c858c9613130457d4af395e61632583c6090afb18742be45218c1614842d082c8960b091c16445138a2617041b24b0386be12322cec5250b392c0626584fe95ff14942ce82ca95fb16742c3c6290b0d2bee26f84fe8aff15fc16585210b412be6314857a95ef09b40d5c4ed035615fa301c603093d176e31485da95eb176c579c6290c0d2bc6066825c8ba318a42e8425b8c1a15fa12ac25b04aa02d2577c29b09e92bb611e81f695d7135c21a8ae98c1618342f34ae786b22b7256cc2eb15b12b9604e80a1084d2b8e14c84f4800300240028001067e0eac18181070b6a2b862fc85508be313b42f881ab8c1a187a0d4c1a9035612ca56fc35d016929961a78adc94c3299c53083ab14c92b760b5842695b7026c054819695b301f41a98338885301f41738ad8884b10a405884248857110c1a7842a95b30d3419c4ad789da0b2430d861d0b3d2b56314861895a712d426c845d0c1217be30e85ee95a3136427e8acf8c0e2b36314862689b712d426384da95970dfc1c080309593138c13382a305252b1e1f584e1080e0de41ea41e9839a07a226bc4b509ad) (ReplayFast.packedGroup 6 0x29260f081e314912ad632d826a952f001c1264a898e0a073434b4a878b520bda542c2ab15692a0638b869b039a197a53fc5a30c6129a6213850c8ce306e40de867094af0fec27a473583ca078c54b472980c2017c15b82808e3f14b42da8b4b060508be11781d48c530d8c2dfc6290b8916ae2d585be85cf0b9c19c471589a6142a044c0c502920222386c3df15b1038607081108dd7062c26e46a18d4219940dc86868d4306fc0dd8652804f01840ec802701691a7630485ef08b5124e249849514fd1a6626982b70a191a5624a84d88c3f05a42ac461987d610241ea45db80322d8a2bbc2ab05950f961e68bbc835712ec0d542018a3e096c13540a38d6e028c37a41fb80fa01e41fd83e48383187c21b40a38d2a300c0e0866d014606140fd8c050c8e08040c9871e840312d4052807700f6009c03c83ef0262099c2718a8714ae29ac10084ed0b260a5413981df150507ee36f866d030a15dc32383f504ce131c25a84e300fa01ec03c8471095e11241f381fa8aef19b405186eb07ee0fa413384c709c612d403e807b08e211240fdca8d0dbe15dc1bb86e681470614323866d096a138c1f981fb01462fcc34c8619180a176c350813116821a72051c1fb07e619b425a84e30e2a11cc2f586090146136c1e086fe814719b425a83f309c61c5423985eb0c1213b42c98267180a028c14a813109b60f0438640a3980a0a84394813101451ca61508c050e6a028e3948431014e028c213856e8e6b19b41f984b509c61c5423986190bb62d043714715898e0fcc25a84e3151a17ac30484d707821c520fdc3f30cda12d4271807d00f60f0c53484c709ae182430385eb159a11cc5fb846f0e6a07ec536c47509f929a61e183f3096a2fcc2f5860909ae131434e4a5987ee301a353c6090afa2cba0e0c1c10d4d29560778a5384da28f62c2861309ad1a9e32a866c8d4701dc00b807b004e071c10c467788ba196e2ec85808cab0a6403b807b04ae085a31dc25f04d907060e086b683f71a9c15787348383300c37a8017004e0b641698127038218ec0fd81c714a518ee052802703be01ec03c8a6915022a145448a3d04e618ea0e0c1850326070231dc1e50ca9070616982d9014a009c0ef81f900ee005c0e0863b0cee2954148865b14b119de27184b50caa1a8c5f9867707e606e40d5c1ab0c4d29560fc8017004e070403d865b14d9190e304863f8afa189a0fdc07700f207fc0fd8a548c7707e400b8027038202940ef807700f6190c31d863f0372294c536829114b329640fe8a988cb7196c0dc867e980f01f403c841907c92a3623986ec94db2a5453682731519301603e807907f2301253fc39304da29f62c285ce94a701dc03d807914a629f40fe8a7e980b0df41f34c03814600940884c018bfe176422d47298e520abc3504bff84322ff600b8027038d09de13b8bfb8a4613625fcc4e30bd52fde03e807b16fd2fd62638bf497d716145f54bf584ee135c291c5230c252fce23986a695ef098457b4b45806601a45a285fc97e31bac1e186de97df17dc3164bed88f612325f5c61309b12fa611d81ad03b1081e25d857d0bd6081c13741b1836206cc2594be7834a07622d9c5b30665016602c819b0a212f9606b8096953702f405f8a9a97c705bc09d4be1819a2f7e0b480b497bb03345edc16b01692f660d381f68ad715ac3034b9397260c0a57fcaff07ad2f5e11b82c096332c641b2461f8bd2187a5eac0bf067a025a585c03f1615156603d823d0169151e1c680690a8e03ca21fc43f029e065a28ac5150a51025e02b8096826705640998559020d05b60b680df02212f4e0b7823d05812f4612d85a0979f112c22e4bcd86ea0ef41c94bcb886e2f262f4862e978f0ff427a4bc581b604ea5e1c37d07352f0614e84f4977f0fac21b4bbd87f20df41ce4bbb86fa0e7a5dcc40d078210da5dbc59104b62cba5dac3bf07262ece2e6861109ad2ec626084d6975f0df41f0453984a614e25d6c48301692eae26284d703172ce4165417b831605ec05a4ba9879a111a5d3c0fb07392e961df8b9a974713b424784d69743095c2464b9f85422e7623d850a852f098414b4b9b966a135a1b8c34f06e202d25ccc077018a02d25cbc04b16292e5629985b096ab05ac0678b5497272d4c0344b9182be09cc0824b8f81b605940a3813a971b02ec01e80829717149c0334b89809602325b6c45116d92e1e1a7842c970b00b418445c183c617025a1c40109e9158e26985088abb09cc5a1856303a50b5e16b84f4801f066c007855d03a52df60198b7c970701a429885c906cd2e060a28080890b12142844b7f88f611ba5aec05f16b92df65a3806896f705d41604b75808e2c52063c0c700922dd25bcc29102b604ca5bbc29d04312dd6109808c95bf05d456f4b7385ba0c0a5b8c47d01692dbe1ac830895bf091456f4b4d8aae04d25a3c5290a660202591c2610525075e2b181d68a332b8428c415182a213d20a9c0c902a62c52587c0c105112c2e1c680f29603178423b41c980922c520d4c1a9039118a629580668c2f02f430b4625893e15ea311c04316291886283842c8513087c144461d8092032458a461b8b460b2a0a6c14d029e13d230bc34306c915ce10f81fb033a0a262b981ee8117011c0a5808a85030a0425682888c2b2c8c182452589be1492306c0c106c9)) (q (ReplayFast.packedGroup 6 0x291c45442ed85da0ce2498ccd5126210344a2457f8afe09aa631c4bb18c5330e15482ca9243331c6618920826f04dc1f14d1d966218242be8d1b8c4e225a523c627108d28fe01a80688e6b291c51f8735151d34660dc86269a2f027c04e82c29a1b01840558d0c948f291c0f381e114851cb63968727080e1c7268ac15502ee2b42141c4b10505291e5508735148d000e02d80029903060c6404d1387f60f82361c6c3081a1aea688c6431661343e13083c318f1343602f80a905860a02685c4c511f9302e154858a8c5b18b46054d09802a008c02e806305fe0cb266fc1bf19bd341e08f832c90f30fb443c4d05846e0b12681c2ab0591236e1bb837511b5340652081e5152133fe241850a998f0ddc6634cfd88020e7267dc3f111d9312625a8c48990716143098c8299f30a845fa4ab5956a117267bc3c1107515ae260856a9833131c60c4cf58c1233ba57fc4c906f2104c57f8afa997b06fc65e4795837a1e522fbc25f09a217da65eccbd0fe92f465e8826c88cb07342324cb5996a200a651cb130b612e961f888389747328c4854b9b898a2e9224acba30b0a09ac24c849517351a5634a826a99e709241644827898e13144134c4f896a313a678c3eb10792f5603a8bd499df135c438c4c7098a21c2676c2a10a192e8e3098ba299d7100407d83cf074112761dd83a0873f0dcc24e839e99d306e41354c89881a0f04567439f99120e7a673c1b5165533960dc8cb299c7167c1674ce1840609ba66fcb3119bb2b4c304849b180d2ad624a8ab499b7196c5e74cd988e61a72649c40919251e5e0df81bd0f2d335e0df81bd0f3133562098409126d310e2008c4299a7232c1f588c8966f12d459b4795837e1e523edc1b90fb533461e7839c999f241c1f9876e999b20fc1f9874699970fe41be8051009a0e7a290c52109b1332623a82470919331e1bc891a998b11cc2f54cc386ea24c23c8c1bf037a1e4247ac3c311e933061f68900997f0fb441e4c1984be3062499c4131265080625d8200997b06f43cd4cbb8896130c5694cb984be133c24f486187862182642cc851245173e2e78bcc98f731ec31d4bc9881a2f22604cc0909b532de6508842996b06fc659c25f04d5309661284ec9607091c5814cb1878632be0778492995b32b43b383f311d532b61f883f50ed91dde1e0877699570f044734ca9848e0852653c3c30925314e1a684468927124c62948f5877e23d2652c3bf10a5328e1de88fa98ef0aac63b4ca18986136264fc4c318353276077849315e931ae1a68c6a9937134c2864c5181de0e56628839499330f0c4834b499692253a0e0c40d038124b61bb83751259325e1df877c8be317c422e4c0984be302264ac4870a112bd657a84d695d310dc57484d6992710344964c918546319a647c2ab18cd323625a84bb0d150a5e0988296989313146244c8b87861372644c0e704d9321e12382ce990b0f0448c4b49877a24ea27ecb4909ad132e26582ab09f9320e26384d8990305dc05a4c7f8a72123263ec0ef160d2bde27184bb15ed31961548b3115e62c8a583cb2f160e2cc2316cc650c59314e26b86090afa172c6294c7b94fa0e4a63ccc0909b931de2bf863a98bf137c62f41a38bd6147c304825b0346136263ac0ef04dd31ce2bd826a95eb303c304461986ee18642608af498e30a8460e4c6f8182144a59cc2cf167213625dac375176931b600e81c695eb2bd426c4c6b86ae123257cc29715f2189a2b5c56b09ad31a62068436979313fc5e48bf2976b03bc2628bb48b9f173c2c2863a98cf062c26d4c658c162cc2631c4b509722142630c1650169317e2f5860916613176146828098b70f0c1de871898b3036c0804c5782ca065a62ac0c10ae1314e1c98c51893a09b2627cb3509b931361e183bd10b1312e1478a0898930f045cd4629817e18a238fc0bf0e3d1576116855c970b0d6c5c2460d8686183261ec0cd1879311e05d8080887f05ac21f4be1846e2f82099c0d702652df605d8b7c83db08a40f64603868a180a300c0330c01162e25a858a985f05c461745f9855617e25e6c3f1179917f605c85fc82a7011c0a94c4580e201cc14b423f86ba08fc05a4c4381f60e7a620c2b70e2930fe0dd8473179d2e4e11a81dc801300ac00c81c680070024001800d172530f616c8196987712c41434b17962e01a261cc04d020130de1f683f50ed530d61fe839c83a7066c11681d28c47030c31141c5834e0712619c37d07c52b3e2608ace8ac70b0c2b182c08e1f0ffc5e042b189be138c158469d8986112c34e84d88e031c3c38083c10df91c3e1e183bf0e1d30c622584d90c1217bc2ba84e508b508be231822e959f2b3c27d4c2f87be04f231cc65d0c7203bc3294c2d80be04b2615c1610766041a166c2cd16721372002c15f000930a60cd81d2984f052458a4c258b0a09ba611c4c509ad308626c8b0704d9307e0908ac0801f078c0074c1d8ad62cc2596cb2d03a9306e5f5863a8347125413641a18346068424f4c1989ae305e24f8606801716d45928ae1164e002c0834c15839a19a2609c44b08b5001611680049823078c3344c0f8afa09ba606c0331619302e26084fa97cb05645f24b95972a1842604c609180f15f41354c03837a189a353c6a709b92fce1f88436972b0fc42f4843695132a2432e4b63972a02025a5c3750721) (ReplayFast.packedGroup 6 0x18c02f8abd076629da0e8c02303a219e420786e9097e0acc369840d0db6134c34884d70c12172c12f8c0914a6039c28981d50da1144e1f88b4b0d5e138c62484590dad0ace37486d5080e1b4a0e8c40f0dd2074420386e083a30744207867b056612fc26b86130b4618242be80230d3e32cc0da828f0a2516561f88b4b1a8a10f2289c06100ba0b3c12387350cc50ace269870a83a3103c374867b097e135c30985a30596144c1f982b30b2a1a6c0e882a90d751656374840f0cf6103425f84d70c1215f434984d30c9e165c33542b3881e1ba433d851307e212fc26b86130b460b2c1598023095608ba289c4bf0dd2135c30985a3059e18442f4843d0182014c165822302c60d04304858f0b2a144a2dbc06300be29cc1d98aba8b2f12841fd86cb1a322f0433a443b8c26168c30885e90876135606082ce86f7034c1bd83b6881f1ba425f84d70c2217a45f984ab004608bc36e42b385461ae214dc7350cb908be1e7863d15b50746269871c80d70d240cd822e80470ebc26a829b00d619ec37486f1097e008c15981d109ae165c2b582af172a1ae2159c023097e103c150856b0e3a2ecc15941d18b6e1a5a011c0ad015210b4255809b00c6018402f805d00a6008c00f8015079e2ae453d8a4f158618f419c8b15027a2b1452f8a8b00ea0b841a280330172056403485270b5e152c2dd830503a22c821d7c3af0de118f62008ba68c6b018402f8ab904e629ea2e8c58f0771135626a80a9003e061409d45b7897e2e5426b45979a721c2226ac6f100d602b4054829b085a12ac1f183f90e020fa433d86e909aa0a8421b85e50bc6172c5668b0905661c7226ac4d5081f018402f8c5c853701ac33d86f10dd202b405483af0536109c280840f097e134c26b86110bd2165c21a835f0d2630245d086a10ce219422cbc3f30c89103e250850285371bc4374867b075e01ac25084ab081e165c1fd829a8b2f103c25580a90136007c00a813b07c613cc1fc8b15097e134c2cb868f0c82295434b459784be302452981b50c7206e4523866f01de18f2230c1311681103e20783eb0dc9103e25f8ae8875f1ba41d6c3c10dc101ae33d86e90de201ac1d686e1097e134c1e084d70c12172c2be83af080e101425a840f0d521c8c3638d4309c6189c3828c1907e22d2c22b872e881f12fc26983c109ae18241d783b3080e101425a8461081e350c34b86b904be138c2ba844b0e05103e25f840f09c609842ba844b0e41158620080fb19a111862e583c1179a03bc23085608b2b311431a456189421a7c320850387f62bba230c38700c601842818461039a04ac55b4461870e1182281cd37039a11860c28638881f1aec20386be8773098414a43ad880a19ec378870b075a1c743618261097e12ac1dc8a530562061432543b98152007c1dd870107f22ef469e83e2875b1ba420686f880d701ac1d6828d09a90eb637086f10dd20f0461186090b9601ac206867b00be29dc171c3cf05671ba43848bcd01de061432742b181de039c37e81d5879e2ef2035c67b0de212fc269806b0d36097c5408bfb04f101ae26984f7080a19ec37486f1096a12fc1e0840f080e102c03586a90e46097c6118bf50c12181c2be858704f207541ba8d430e09075616382b1045a174402f805d0772068424f82e3060a16d42db859716220acc0ea86271a32078c0f0867304ae28e2158c22d00be0174271895b04d60acc0f1819b165a1652035c6e9081e1bc41e084f70cf612d416384bf00be01741d684d70c0e161c2e883b90562097c13c8bf508c207340e88c1909c6256c52982b3006a1654295806a856312fc1e084d309ae181c2e883b90c1215f425a82c70d1e158425f805f08c61184158849f0a0626d22b0c06100be267424f844b0d490ac602f805d08c2127c4d3895b04d60ac40f1856103a51a3e26982610d1d0eb6374840709a61014031806100be0dd41d68a711aa2350c5444d5180c6017c0308a7109a61a7c0e686629a8712842558d429a9f099c13a4d4d88c62b3a6a5c05f04e629e26a4c0ef030a19326a3c37507e2018c030805d15722b0c396862b0c5e172c2f48391086a3516178835f06591cb625f84fb08c61cda385c6e90e5a1034204870a9a870fe414dc29b07c535061e78aae9a7f1ce420687189a7b03ec09d429b8152007c27a829b027534ee34d840d0d5934e61f883c315d134de031806115520ecc5584d3589c6098424f439f8afa138c130849f0bd60fa41cf4b8b806e01645c54ce384ce0a8c13a4ce18c1230c62e58b4a8e571c0438383bd0e551c7e19f871e887f031421f4bc387f22f0a30ac4b71861146e02b851a8017015c005422f88c618541174be5807201a2103c07117c9081667084e5040a081c6714ce18bd6147c2cf825b19c20b3a662c4b7198934ce1bc813107ad34c60778b2e986b0f3461a4bad83161362240c4811759107620e8484847308e45ee4d2f85760ae405a4bd197a2330a696c3f3086d34ae03c807d07cd030e061808c8dcf0fb43734ad186fa0e04568423388fe08cc2464d2988fe11b2693cb311a4b0aa40c54cbf997e20e2691cb0701ce0f9268ecd1d106134860f58b229a3f23bc1f8890a99ab0fc421e425d81660972119c233047211b258dc23303ed02be0578b1a84bb028412e4c47807a311a663c0d3020d291e12b821a928b))) (q (q (ReplayFast.packedGroup 6 0xa415646b9894634a2357c4bd10711ab6251846c8b67216425e891b01de1e0a2ccc4c71759153e3808718856b040c09642ad897a005c17f40b381de1dfa001c12d12e20b4c61e8a1b13fa057c05e8002814f12f438d83c30dfd0226250816b032e0224059842d057233fa044c16b032e029c32580d309422d5405a833b06ba0d54044850b084a0f4c156815f020e155457085b916e60b8c50e8a2d0e3e0c944b542ad942e0b842d982e2814b00fc156406d8c96034c514816b014a029c5aa806d198e057c50a82b5032e2b7c04442b582d60284066842d0a0e1232036c54f15c214b403680b7019628fc4b4406d82d6029c069864b014a01b40cb40a789de12940538d2b084d01b60b580b516aa0cec1ae8355144a01b450a808985aa1232036ca2300ea28ac069805709de128425282a102be08c42858b2717aa109405d80c112d20f9c4be89f500da095c04440a582d61284052809f016608740cb842d058e34bc27b8a150a16057c121810713be154c139859905691aa625e877d10a603bc48b464b897a1bf432580ef0d051a9625e88d5106603bc3b146a1897a20b43aa80ef11551a7e1d583a71451133e0de8d1088cb133c232421b85462b2416481eb19510216042821a8d2312f414e8b428d1f06fc2bc4679837a15e211cc35d04710abe15784c70cea148c5984675839a353a339c4c108e6337a338c4bd07f213d22d5c3cd07410be616f83310b560be2061c043018519be3fe87e7037a1e3a335c2af04ce0a4a141c4ab0505198e26781cd19c51946697850c8c9f29fc2bb464189720fd42f546378fbe1eac0df87988c6b06e40dd88648c6718cc41481b90ff118ce0de81bb0fc918be01b806880ff00cc03f40d781ae041a0fbc0d7026906c60d881f68bcf0d5417345e387a604f22e9c1b115d9092e003824a8ba30eac1e2430585c20d1418245b7806601a229bc267052908ee2d68536835b06b411d81de8b2f0d4c17583088b2b0fdc20c83e283bb090c0ee4417882e314c1f045798af2124455a457999ba13622a3c0bd152e019a28cc407177d144e19e836489fb2fbc57d447d86aa0ce221dcc6b08fa11aa1dbc5850c4d0ed60b2813a876305a458e43af80aa2c32126c0c1049a0d942e48578875b05841d38cc686f70d1c5b94307867e0eac5b942e3868a0b8418141b383ee06cc23542c581be30ba159c0350a8d0ac60ac8106855b0b741c682f6845b17442cf41d788f611b20e8c3f91865072e5978a7d1799068605e80668157078c5c540538dd2074405586e100a61a3420684c5079e34e4340405383a202ac370812b07761ba46118607159a18242e580ad015210b402981a103ae0b8a0d0c3bb00a61ba461186090b9602b4054842d05c6308c3038acd00c6018402f840d09fe2afc55882a11a9a0a0435440538dd2308c30384c5096a02b4054842d00c6018402f80531a1a08b469d86330d5a1a445078acf0ad629e455f8ab1087608c41a482ad076235340d081ca845b1ba46118607159a18242be84c500c201740eb86db196606d427e82470e6a19aa0ebc061081a144c27f40ab8e32074409581d1077602b4054842d0dd2323469f868b01560f3c38340ab8e72132431b806100be014c1f88375086e17942f385e30b96174c5668b4b179a0edc1da84ff007e35241bd82a10db20b1414080aa83a3074405680a9085a1ba4031806100be0acc26f86f1096a13041d78bb10c0e2b34158840d09fe2b0c55c8a7b14c218d411683b11a9a034c0af81050342075a158c6f105660ebc37481d1015a02a42168683060e1c2c5de86fd07e22ec430985a309260ac432581850da6330c35d430780c6018402f8ac3157229ec5338acf0ad635341a4830701a6057c2da8ae1020d0b161d884c9081a137c1f884370bca178c2e58acd03422d2c27f82dd0a322e42159c1d10e721c74374806300ba0f042628c230c1218442e585e905661c2c5de85950e110ace21b8d3907d61c245de872683a304840e8871d0dd20acc1e087388567074438e80ad015210b415982c483a302b4054842d0dd207441d6840d0e56307a1d6c1d101ce1a0c1d686fc881f0fc465343ad8dd20fc462d84930e3107460e8870b075a1a0c20787188a27352c558440f881e1a6c26084fb81ce306a207c40f183a1aec154828d0da5103e030805f18e20a021d6c1d10e1602b4054842d02420b16031805f14f22b041d58abe83a302b4054842d06fa0fe41f180a9003e18f409d40238dd207441d68022845f0eec31e87008047008c56d81d109561c641dd863d0e55074601184ab0dd207442078c8d0d16144c16284d30d5608bc38383f117e6165c2f285eb0afa172c65984fb1695165e27186c889f7116439842c58a26074420786e9097e0b142db870707e20dd41da85d30bce10da162c1d1081e144c2cb83cf0a26103c0e880230db202b4054842d09f602ac030805f0b2e1ce4374870717920a84095828081571ce405580a900c21aac1628a8489f7103c0e887390dd216dc38383f1097e1cdc2318bcb09f516de0e8840f0a260f3c2cbc0ad015210b439c86e90956018c0308d4715862ae4383872d0c5e17a4696863d0c99144e0e88718881f074438c81d10dd234fc26980230e6e0a3c35580ab0152018c030805f081e29d45548273058216da207c06100be0ecc60a8a6e8567) (ReplayFast.packedGroup 6 0x37c01589af021a149c2a58319144a30ac5198355145a076403a82e100b2278a086c62f00d5037e05f812b140d025606f806b00ca0024068825713a200dc6258271021e04b44d8800f020a2b842968069017e122c518400f84e20254048815f001e286413d89e481bf01ac00f802504b2094c12b80df06d202d4072c4a7094a04340b280e481bf0eec004801f004a13bc0fc84770862111c5ee835906aa0cec06f811b0a3a26244c980370e11147601a80030e1228941d589ae81bf0eec032800901a200ac096810f01be077c4db8a07138a280c50289d900e202fc17080aa88ef002425384a508ee039408d89c5075a263a23bcc5702860524300897312f20eb6074800280d70024015825308ee122418d832b064a0764093811900d503a625e80e9075a0ef41e08850875b03a41d686d481d303a436a83bf129e06f43ee40e9897a0ef41e080e880d727145008a111412268c50189d905ba0eac231806b10ae06f449c451b86b60c2223bc477091625b223bc4bd0bb6095c129835f07ae043c4ac801f004a00ac25084a703b20a2c1438be102560484196896f12ae0d6400183a712e10f5e1478964824b04944b243ad877e218a1c4c34106c90d8659d8364858f02fc3178be513910ac61158476855b025c005826980220c0a071c0e3027509463d087910f7909261ed85e684870dd41df83928483136c5798ac88467138427186c0845f01dc03d8b7684271b9c36f42078c9e17e20ffc2290a3507c61308bd081670de41eb40a781722d12051c07d00f611c2044c4eb0cf101b603688b907e61d5a036c3ef07d61d62013c4f100f601dc10b80a28007009c1dd80e7014e000c044871a804f02cc252864b045e1c62001c00305b2091c05984bd004e01b448d86af11aa0b3c2cf85a10afa0556305869480db02cc013800305b2091c1c6806d078624ec47187d7037a0b3c2cf81098bde03ae603849b08bd01b6059802700da24da013c4bd004d000e05984bd0006009e38288488007009c001406d87120e3405983c3193209a449a4027894610ea001c0b3094212f4013800302d605a40bb850d0d5216cc35083c30d5e344448e4027824e0c5418f80270aaa2b842dc852d00da259c044c38d06c101b601a8069012602f44fa8b7313e5009e18f80ea8007049c0018035049601a4293854b004e0c3c0754027806a092c03485310b92149c2a585af0ad2029c059815500da26ac19f848d06ce08cc21980270c4226ca036c0b301a60eb4361810904e20a3c0c2818f05a601b40448a1a82ab029c0598a25135e0b8c0698c2b056228b451989bb02730f7c56e40eb814e12f4473838d01d626a408486c304e2084c5094003897a258c4b680c1000604e44b3838d11cd04e64b680a712b202cc278830f055a25a409c85510d52257c64081c300a2071c0f882168273255401d89630166039c27884bd086625c456e8139011216cc0c783c30d4a1f34357824912be204c02881c703ea085a09cc4ef09e2055409c86ca800725b4053895901660eec07380c5173208740ff830f12d20cfc103895d0292315c04486a90866000a0ffc3bb065a259c1c686af12be01240e38183805e0c22013c4a1094e0a2c1218be903b22f9c5cc8027005606640c1813b04821b0c4cf899912ea265c0ff81ec848326944dc80d3056108ce14781dd058e0b4c1208232849702fc05e89f88483149c297854b0a3a1b0c4d7899b134202fc0f28564846727c44ee80bd03ca2b541108007049d084e169828e814f084c0c7811b0232259401a816700be0eec25e8241140e02fc034852d0bae029c178838d078a10cc506832d06b21bfc35780b5138a08cc0e140a7823604644b280350482281c05f80690a62172429385af02ce017c05980a68483046c1b0838d063e2802119c21d058e13c40fc825105b627bc12080bd13b201a40f2824a8427046c08c896502ce02cc11980cf063e065c500838d0d5e1c2c4e280b9017a070c4bd821313dd08ce25e80b3023604644b2803502ce017c50380bf00d2149c29485310b5e14cc2e480a7071a212448d89190d5e1c2c0cb8579018a11cc5c6897a814f281c25186bf14060cfc1718367140a029c2198a0d06aa10b4119847b17ba1232385c143023604644b28035056601a400886d9950e14a2074c927037a1f42059c0e9030e16cc1b0838d071203bc05982690f010d8625e88e681db131c5f58cb281d3064c1dd80e7097a1b64074828f10920e3438d40e984e21b641dd81870322039c25e88490e920e3407680e90e36049c218836112ce26a40848ae10a5a01a405f836d143d0d86187831f06c21c2c4d58a25021202fc58b470b8e1626bc0848ae10a5a01a405c8b9713010d864b4896d12b20cfc08485550b920d8238dc12d064a280236cc1870862046c08c86d90e920e340768a0112ca1afc18f8a03140e1c2e19f8709817e2e0a382cc4d10a51be63d4885f03761fc2372c7970fb6206a2a8c5510fa51b6e24d826a8db312f442446d78b5e1752357c4bd0f7e1abc0de89188dab12f449187cf037a212a369c05116b6071a368cb5305c51a3e59a8ca08c2b11cc34742698896130c26c86150c1209a42f7845e8d97050c4aa86d10d9625aa368c0bb16c60b8a365c4f109de05541ef8d148d87057c66346bf861e280235dc0bf17c902ce0598854855b)) (q (ReplayFast.packedGroup 6 0x67c11381ee847f11440fa846c80f701ec11f416f874e035a071c16f01c51b0e22581bd08bd1b0649989508c87190c26b46bf997a1eb40dd81bd0fe91abe1ae848c8d5b0eac171421f80e6087c59346a9921e11cc40746a5837a336c60146a1853a1dca116c4d308321432097c12f04591a5623d850884eb09d4165465b826214da0d1c4b50345193e28685e9080a34b22b5c4090ad508b611682ca8c9706f439f435786ae0ce231ec26704db320c1364639837a18fa310c02d003a04022ffc015003e0174080812c8bf322841f987528a6f0a8c29b45f791360f0c45045e7921a1dd42b488f08ad70aa42b5413f827e0f9a07ec931129503de07b80fd00610d4606783508bc30cfc5b945b7817216da2edc25716d50dee1d2837a8b830fe45d740c981922e5a2dfc4b91735125625d84948b770fd464e45b3897617da2bcc299148d15a61fa8cb08acb03145cb455d818a309a06bc15901ad01fe0fe807e8aa70a7458d455184c2305a2a6c16f0ab113e62558c3a88f3058c27c84788a932ccc611453f898a34e229ec37d0ac114ee25a8c5e88cb112c232452f8542326a1a8c3510341147625e8bc68353332c0d44209853208221cfc39f0d390e3e1c7869c873f0bc46508609073e181a27fc06f00aa02e460644db8842121224bc34318dd0b6e16d850c84eb2bf413a447f898e2cda115c2a1045511de27182670ae908ee01e82f70476020222dc4bb0bfe13b42ec858508b5117623981bf0bde15f422dc6db08b91116224849114da11b220bc5a319850ec63218bb0873b0f046114365855213fa198c4c316550b6e16d82390a1504fe09d813f02e20f82173c47b1881024e2d885290606024c03442b381aa0aca161c51f092e116a158c2990ce10a46238835705cd0a1e4988952845306f4114826e84e706f41308b2a84b312ec56b425388fe2dc2122c49715a508ae0f582928453196c22f4219898a130c497420d80fa0d545ed420984ae0b6a0ffc41d032202d20f6c54901e5074e0ba842c834309145ef418387820f0c46a402b807200aa09cc355027105de1aa83df067105a60f281a082af0cf41b1400b80160c0a09ec27303a504de19e82df066104ae5db83b882170e7431e8bc4820b02d42408b5709090396239881081bf136c44a409587f604da035c06b1526088c54a406b843e08a454c402b817e16fc289400f801e01ac04a81210256046c4ab896f12b2000c1d583a712d225c4031802a812b003c4b2806b84ae01ac04a81291895025612b806b051e04644d1811f131e017400183ab074e280c506802b82d600aa035c12700d604a4504406b823e263c02e80030232128425389a3050a0eac1d3816914062834015c3590055019619f8364804b0d6c0c18b5e801f095c032828f04e204f4106807700d6009427784a1094e096412981f9024204ac08d8095086205fc0c380df01ca0a2c5a8833b06d6111c1ac851d1362003c50c8a3101a602fc4f6807303fd039621884a1097a09ec1d880e50c7210745f040e5806e078c245848913c627a41a1870881bf26344c280df076a261a06fc19d04e22c842a6855316522c440f680e4812b019412b811b025604841478271027a0834035825903f202544ca898d130a03a40ce80df028605244c38b210266154c1488b1101cb264413d85c11315037e61e8c5702ae05a44c3810b1322153459481ec812b019412b811b02560a3c138813d041a01ac12c81f9075a27b44d8819d01a6003c082854d1652025461e8c5702d226f40f68a18812b08344f684a304a607e40a489bd03da28640eb83b080cb12f4012813d03b2083403b806b04b2094c12b81f913d606744c78065028605240c38177136e0eb406a8a09023a02544ff81ed0ab62de204ac9a3136e27ac25084a705820b0c138828709ee2c840308b510aa6120419d85e105622842032c13d00ee01ac01b825904a6095c0328b5d02ce0cec0724065897a009409e81d9041a27ac03b806b00ca09641298257025a037c222819718ae05a44db809500362c5206fc98f13460194096819d00e601540fc8a0701be08240cb8c5702ae05ac0b489b7141a27fc1a082290a7607b2104c055088228341a082090a4e18ba104ca0d02c2034c039854b0b76331c6158229044e08ac69b8a0313fe28441ad8be083b3052c023413d80d600dc0da802509e2096412b8219041202fc03485270a9607644bd812b024225cc4c1800301d2061c1478271023604f44ba8b2112ed076610480bf08ed04f603d8be302ca315c09e84ef0942129c252828f0256046c145841716a101ae0ec848900d511de0fc8b44841308242458980841307e405341d983b207e4053897883bf0d04219870883b312240ec4047808e04020ecc20d0d59066e28985c301eb14fc198406b89460824236405980a20bfa015c4f104b214e429e807717fd0096012812100b1009602c806b04ae096400489c5006e00ac00f80250a720cec07a80e5832e10c41b58709140d00ae058805901b2036c4db8009138a01ac00f80250056094c5f0809593461284253828513fe077c4ec81e30336157202cc0e5012a0474004806b012a007c012853906d2037c19d8059139e262401a810c80b301ac04a801f004a14e41b480df00b201ac01b833b021b2c64034405980d600dc068809504a6007c012853906d2) (q (ReplayFast.packedGroup 6 0x3c057454989820fac2048aea83530df40d4453f8d320d7462042d787d60b5a29cc40d0a7d0fde2718cc4834306440d0402387ee008a28ac3ef0e090b6e1fa8bb4856f0adc16d41a9897a06a227dc40d0451132e2658cc91a0513e612f8ce6888b07ac22240ad88f602b45ce44d188f615bc5328ba0899b0bc462142d787820b5a1cfc44b098612d41cf40ad815a007a24ec2f101ce127216dc4d3051a0b6a242c41f0a1906560ca842680f7131459b4015802a01ea006c01500190e0e00a838281ef005407b4481802a153216dc01505b5083600a820c83ff00540ff4253802a094a0d0c0150341041600a810488cf0054328442f802a34ba213c015090108e600a8238881f005430f4403802a2f721f0c0150ab10f7600a8be0876f005429c4399802a2e620bdc01502f50dc600a8b5484ab005412a40b5802a02d2018c01500610d4600a8aca85af101c2a442d3876e17d2168c5cd04850b3e11e8b9c804311ec20c802100c615bc25584d303ae2f4c2ca429b837a112c12f8cb918e50a060f581d684db116463c4199802a10741b88c7e815b08f40d980a90ba5007e5bf801f03ad02a625582ed07ba1212031c3f7083212bc25483e108ce0082030c1990a29017e1658d2d00bb0a84202856e80a700545b64023802a106452c835100431064284401f889e11f200ac65904da017c01183f9085e0fa400a801f051a0fec02986ab0d161c1c32680210e31014e36e867b195e1912011c26d00a60054011805f053602b4054806300ba0f3c030842707320a0214dc01f00be09b40c28402802b017c13680150de100861ba80ef18f5005600f80530e52008c37486f90536135c30885e9003e0fa400a8021086e101428682d5038e1c7a14dc01f00a61ca437c86e907760f04372868309f61a6a02fc26d002a008402f81c705ae1c7a02fc05f097a09b400f802300a62e7416884f480c3007c05680a900c10a0664a832c80c32ef41698a6880bf007c02f82d3051a0b3a02fc29b003e018402f871f05aa0a04167c26d059e10bc374802300a61434202840f07e6133438c86f915d10b5e00f82d509120b5c250850b00a5133626687070d561a2c07785ce899b0fcc2a4440f8c9a103c324449383c22582217c72b0a9d0b3e0c2801e8537005401081c684db064c00f422b87ee13d20b4c3f9177503c658f852702d1026e1e98338803f007c1e7826d013603c438b409b879e09b4646809b0d161cc438c87070d92112c1ba84cd09c6300c130862481370f3c1e880530046323465084c30c12181c2c7809b0d0e1c4438186c506ea138c130849f0892075c1158b9c813719ec26183cf013609b664686690ca61994333865d0cbe195c65084c308960dd42718550803f196400f8719003e1c4414d84c3003e09b4341429b8e2e007e078801f0dd2008400a81c700c20174217868b073a0f0430985a3059e0a6c68042cf859e1b3214dc06100ba0a6a217c4cd003e1b34374806100ba09b439886c5073a0f0430986430b460b3c14dc1e703c22912136c6f1013709cc359401f803e018c02e836d065a0bc4078809b0d161cc436185f50d921614601409b80c601741b6832d05e2026c3668ca10c12184c2f785a305960a8413687330d861a32136c4d3173903c639786890e6e131426c86090c721b1a00fc01f09ee014c1b6812101e202b40548bbd085e1c720c5c18b194108a61e08548840b097c13641d9889608a20e5c327091904be048806881e30f441b68d0881370a3c00fc01f0d9a1bc4078809b0d021ba437e839d0c26168c380806100ba0b3c12384d10d2e30240da829a813702a404d83cf0dca03ec0cb40f18dc219ec37884c500be0f4437280e700c204bc14084c501e104be36682a1175903c660d8692803f007c34580f10dd20e1c1e881d881e3017c03080f105020a841e1801f0d9a2eac34140f181e2007c34140f186ea0fc41e18c230c12172c1c98b4b007e18442f48431003e02a404d805f081e10f40e586bb0a522c4c0cb814316fa03c406980d514a20524535401f8d9a017c02e801f01ce08143748023025a0eec0298493080a04bc26886f909ae184c2d18ced05951346030805f050209d615086ea825f1b3400f82050dd2017c02e80e7025a0eec24984050152026c0cb80610e32101c39283fb04ea0a0427c82a107c604bc36442758d9a007c102805d00be039c374812d0776124c38c81cb080a014c01186ab09a2097c28682a104ea30442bf449380c2017c02e8bf30bca17b42be85a305960b3c15082470502103c3558cb3036a1cd4334440f8df234e2102c0e707a21b920e5c06300be017451d83b31495007e1c381cb003e103c37481d980be1c8200fc6cd039612e41c3805f00ba007c38c812d0bfe07640a181870dd21cac1f88a4d14162974102860083970eec0e5849307e20f4437441cb8e320f4437481cb0d911c860c385fe8e3f018402e87348e3b0ff45d4471b87fa111a385c1e714891be626284c70d351b9602e8c2c8ceb0cbc5634523854619d42918ca0855b1b9437c400d80f23182005c2ad001a002a1eec3dd06aa0bb2382c13115fd020e19e83631676020a1c2c37911ad0e0e1c2838300611bfe285842e8dcf0efc1e187d28dbf00ec5c046db97e21bd236ac34306cd0d462868351088d1b2e02481c6844f137c27188c2833f) (ReplayFast.packedGroup 6 0x86e10d87b4816302c40eb42b59062209441f8747098e13642cc86110c260aac2f485a3108e33dc02f429b896a0b0c248848f18010a2641888250e8e20ac32d883c839f073c144427984be18ec13c80e705690a3623987ea8347068c24784991841093e598853b0c121b0c22e8594827f0df409f4231846211e20e5c3f505a106b625d829a831b12ac689408b830a022a0c0c1bd01d9022e0c6808b0af2060434c853f0c3e1aba0c0c08b031a06040d6863908f6060432a8ba106be19ec26c82bb0c22143c2f4840508721f120d6c08b031a15e4311828d083211ec0de808b0caa2e840c085db035a095c0e58583049e0aec26c850f0c1229942be82b10c4e17da20cc08b031a15e4311847b0caa2e840c085db035a095c0e5824f0576195c28782b114c90a36045818d04ae15e431185db035a060441f847b1076072c1e0824e830319540c0836d1741063604582e70326063420c828d0dbe18e4230428d851a19e220cc193199a106436f879f09661e7220cc193199a063414684190376101a20cc7e5098e1062230c6150f1e12cc3c64419966e101c27181bb0cdd0a3637c8c830dc1063604582e70326333c0c686df0f6e12cc3d9418d8cbe210445184d904c218242be8ce91015022e04585390ac60a64146818d0832118425e8b4288c31f2c48688a911e206f46874419831a022c14685390ac6176c0f585e705621f2c3ba88a9120a06f420c418d831a11822ddc6790f95118629c808b0ac61b1414bc6490eea22a447882d111f90a360458910841325bc4fd81e713a1022e0c2808b0ac615e431185db03d6064c59886090b1e15f429c820905620a343da873d052e1f0a146c5390ac6133c339868d051a21aa104cb310c1215f437e82090f6a34c439e4209899e06f42fb85bb0ea5022e0c98b310c1217742c785390ac615e431185db03d60824146808b0ca61b9c380816908c219ac45142098bb607ac104867305422c8c3db47018ca61c042b4875b0cd61d32380c8ad0cd6220a37ec89b099e1efa29cc539108d1b1625e86c48a73158c37e818d0d2220e441f853910751bf638086fd0f451c062ed81eb166218242c788250cd620aa37ec5790c460a34339c5db04ae2fa439a4653911e19ac45e45638dfa194c33985630c2a19e43cd46738ca6211a203c245080e2cda329c6fd0ca619cc3c98673099e1fea329c7eb0ca62cc430485ef187e210a37ec91110161f1c59886090afa210468c88a28ca71f1c3c986730f45193632980890c991be623986e10d1a1faa36fc6df0f8d19b63368906810702ec04146f191f20f04484469791ea1a5a054c0a908d51ba6200801901fe3452357c16b073110b62168b870d5d1b9e2b28578832b182466684b517f220aa0c0c18103291b960bf819104a504b6096816702211b8623987f68dbf11cc3c9429183ea0a422a8c2bf0aa1113e1b6848c8163113c23d80b116fd1416282850703311b7645f88af077a22da13bc4c704ce09da33dc4c50cf51b565a4892689a3134423d82bb85720aec366c369174111863a6846110d9076e23988f6835f076c0d681af03ad15662ac87dd0fae0ef43e846cb8f0a1dec1de8782859f0b3c364c47b0d922e72177c2ef006111be236846f089e0ce204ac42301291b265bd85088707094c23642ef87060bba2b1c0e5122102c623e83390a1e02c42b146c7898a130c49c44078922101a230c88b08c2221a056c47b015a1422336c47310110cde476847310050bbe19b82ee8be32a3433644b791fa21dc15588c6880f12dc2f8413f805a0fe419b813e850f2cfc4a440fd92620a1c07e840712811b161fe8ae2849f093c5248a4103ca2a72127caa30e162a42003c24f000e019a011c4d300451b0e3a283ef100d1b0644f83ef0ea51ace46483ef0ec11aae26184c511c11a6e43c887485871364304860b0bde0b0a259c4e308fd08be07384b2810b08bc1db808501691a5e65588ea8d2702fc03446658cca21241e0884a8d1f0a8c2cc44b385e205a2071c0e309650e1646d83848d1b06f465941dd9726077424643a183ca0e82345c79104a206ec3f4468984c221aa343c4bb1a691a0e05d86de8a47030436a44ad8986148a03fc0b900fd0916247824481c712b4071468189761a3a148c29108d90b0e25b82c289fb137c27e4497844a125a122c4e50489042e568810a8beb12ec65c41ab89c606aa2cac74707de20f2258c5f507861dda071c4b101c616521c2c38511a9174e2e987be8cf7131c3d8466987de1f0a333c74707ea20e2121c0ef048519961e18ca4874308842a3404d85fa01341d045ed992617b232fc4c70986224a32ec627196621b232cccc111d9195e64c8c848b07130c2c1465399f6241a328c861109d19365d2883e8c931dd41fa88f08c8b23141fa87608c731f141f9873c88f30d2c23c4583898a131c44441c983920852286c0c5042d10660988af881c71064071850c85a334c407782d10b0507fe30f84d3090a07fa312c4c50986215a30fc2bd09061c522acc6e70ab103de07b8c348bff0ff41ae8ba88307060c46e83bf11b117d664b87788393072410b448589a60afc24245ed8d82250a0d9c1b308dd1796279813e8ba70fc43e245cf8f2a1e9a2e6c2bf057a0da61b4836f016915663e683c10f9d154615e80b48a9f10b40b883e68a9b08543658216815f))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0a153c0a7054b07f42348a9e852f16dc5214293837e0b4c5e741818302347a148c2470b3a0a4a103c3e1002a1bfa0d3c3fd0b55016625d8bf8808b111c1ff804500461bd437240458912111c1ff84f30e3604fc0e18059040e069c0e380450a360cb204dc09b02690a3631b828d0c6a335c3f9428d8fbe18d440f42898b9615f4320828787ea0e5213ac609036a18fa134c4b10d95099e5d188ee83c308840f08c2880cb172403242518d16094441a81b9100108a611485ed1279093e25d8c248487027c04e82c0845f0cf4302422b8a9616bc1d9834704d230aa114c5ed050d082e55483471561081e28681c8840b0fd412141698f12219c077892881ff137c0e040f98b9e1e540dd87ee80a705a407f80f900a60bba0ffc863189a21420f4c36b0bfe12320e5c4d3015906de2098d32834733ac29e856105fa12bc1488350810f021c374418b84a61b320c0c64d0ba5039625584af01c904fe0178c6c820b061402e40f78386022a072c2cf03ad038e178845e8153112c2fa4089898e13e4011405d80ba008c0da80ed10fa008c0da868906610176044805d0569022602e8831104a131c26c86130b46181c566860f0ace008c0da884306da132c3d1884703d2091c5f6405d80ba333401181b5048a209426384d90c1233143f582990b1e19fc12b8089108e2fb430e8217105607ac0f9826705260a841b8856e8113210c41287a3055e20aa02ec05d104a210c650828d0c1e17cc1b687a3174211d4232405d804606d465d88428047022c01188cd0112241c667884100ba02a448888f7078208a437584050a5d0176011808b119a1dbc044890710f6038c4888ccf11ee0f04114805d18cd038e2b488ed18ee081c64780e708120eec5de89008113022401180a912221bb40ff40898152008c3b7884110f6244447b82db11da08140738c3507ca11ec04440a98116008c4668b311a4a228a044c4af015101ee3bf83650eb5018e1e08c9080bf0f0402f402380c6008c03d80890cf2038c271839f0c721bc462740e38bf204fc14d822f034502264158ccd107e138c624883a80f701ec04580630046060404480e301ca03dc1fc810509a606dc0c584d30c3e2e7405882a103d61634591418b973a2294150818a836f225c4648b9d0262233c15083b915e63282082c1b7121903de01184bd0302022c07b81cb09a6187c5fb847b09ea2e740588509057e082c5728104839706040118c0509a611ec5ce819589b60afc1db85cd091903de045818109d603dc239890d032a06de48282d711f9065645480231a16098437d86f709b2308459c86090c22184c073857d0bd2168c5de8c03059623f41dd82a7054a08a421e840b18a903de46588d309a611ec28484050452231a072c08b0ec21db43ba84d308f62e7428482a1080a1da427584c5078214845818aea81c70a7c07284d30511022604581811062211c23d871505420b2c2d0860b196d01ee031808b1662184c2d184eb00f6330c46584fb118d01ee27588a109f62272031c0230112038c1fe818100f619e439e80f709a6018c09f84e30cd2313c14d849d034504fe360841909c2227a07bc1810046022407185bb00f720ac42384e309a6018c41d859500f5038e0c082c3011603dc09f84d90c12181c2be80e3033222a2071c0e3165d04fe262819911f903de14f851c8113065429d80231662184c2d184bd011606dc0e580890cfe20ac2ca82a906fa04fc2c580f708ea08fa044c08919861ed20e5c29f0456093a0dbc6b31062348c44b419580462cc430985a30116065466186b70dca321c2274195966218242be8607098220c444b8b0701c7189c07384550d0e0dcc61a4023804632b4071829b052e072c41c883f032a322a071c0e3004632b40c0808b036e09d42f384d308f6142420282d111d608a447342d191ea32ba13ac831108e20e441f84d3078609d45ce41b788e632b43b0876d0eea1d4c3a387670786134c130847b173a137463c85090542182430881bd036e1014166858f0bd210d45878b2281c7008c0458b310c26168c0718439045a330c44d8569114108b6661882a839719e40d180ef0f7d008e0c0808b0396199c32282d10c920e2c1f783f511d208b401182a107761baa1c5c4eb0ea61d9c61b802307761dc41c786a685a32cc430985a305a20fd4661889a85a32cc43038acd0982139c25a87530ece098458382d10716127a0e5c181088a072a161c2c30519072e0e5829b052e11640d180ef1136138c59b84c511cd116641c882b09c616fc41d42978ea61d1c3b384e303460e3462741cb88e611640e582c3052e0666269848508f62fdc0cc42c38cfe0b0c42341cb8fd61fec19b81cb1009116632387750e8a0b0e269848505850e56077826f08b20e52222cb310c1214ec04580e30872111469385cb0afa20ac628889a888b2cc4304857d08b2349c4158c75113510e6462883118fa225a071cb310c26168c3b08cc30ea5018e25e837d00c6038a20ccb370d02131445a42d198ca0aa422242c388f6066630f81990a110a2625e867101590606161818105a2131c26c86090afa1a342c7808b0512008415a42d1904a06f4412886b04c20cc443e418185860b444408181108d0b461688b310c26168c2bb82c3104a133c43542d18586022c43784c710622fac34642c38f5e022c3dd868f0f69) (ReplayFast.packedGroup 6 0x290c05f808080770594028800d14b600ec58a8019027500ee006814914b50036557807d0002298c0068a43017216dc01d8a83028a0acc03f801101062a9a01dc00d065e028455883df14ca0cbc00680a115620f7c521803b15520d5405c8aad0022050c1628add01b229ba01dc32f001a02845588a4305d6025a006c03b062e00ec1a98aaf0002298c5568011028a2a0c08c8a6f001a1c34558400d81760d041d3800c807700ec553832101ad00ee5548aaf023229bc1d5800114c60b7401d80d716e60d2415a403b871a00ec54385b081af2aa4557800114c62ab400880bb02860514541811914de036409c8ab10866035a06cc43101ae2ac41ef8c2f005a11f206bc33f045616f2050ca43017202065578aab0002298c52180350102077c55640818002298c521803500d2149c2d7831f155e2a9c1bd8597155101be18a8aa8807b1b440344011955a02ec0008a63007600f4557806f154e0e34623823b0a6a00440f6406f955a0004531803b00de2aac19e808080df01bc01e8aaf155a0004531803b01422ac421983410e12041a050c06f05ca041c04bc07d0b6e2b640bb83d300fe2a0a037caad0002298c01d8aa9067e020201ec1290002298c01d803d14850036037800114c601440698161012e0874006407f8002298c0a280d50a4e14a42ab8533026a0004531814500a205740ad8ab1154a0d5420783dd00fd020e1e98428809f0dec6518b0a80030b0c06b8aa90002011e18a8aac8003047c521800101ae2aa40278aa7028e0d0c5c28ab2800302840008051008e2ac42218aad023e290c04181c4808f2e3c541814b155e000421883a702de1554570859b0a5a0f141c3822f014216dc0238a5a81af013c0a58aaf0142000421880d9070e0ff41cd80dd022629bc1d585d10baa16bc2a5822b05c6035c55882af1555036602880a116ea296c06c8aad060200040898a6f01b6110c10540db8142052c557804f154e000421883ab16e616d457085d701ae0f24541802301b630e206cc14b155e013c553800108620cfc05d814706c6290c2e28115164a0c1c537404f8296054c5568321148602840648a5b02a22aa40278aaf0b6e149c296854b0bae07f41c3810101b2036c5378a830756035a0fec14b155e000421885d10585054e050805102a617142958b7514b616dc117415382a22aa419f811f14860004218860482a3041c0a8830b155905460a88a5b010716dc29885c901720004218836306860cf45598aab00fa0a9c0418aa082a301440508b7482970f440004147800210c40a541078622290a03fca9f00fe2a82050c187000100f62db80b9168d000601e81430002041c52d83290916290c55080a10c01050633281fe820f00f40838000807b01445ba8001007a0ca4521403d94b6000401e8aa70b6e149c2d78327062a2abc554848715660d240fe8b72820f054c4ec8150807b0c7c000c141154e2ab40898a6f00020cfc01e400182822a9c0918aaf00020eac01ec30f155100060a08aa7009e00f40838aa900020564541814718b1041e0a0830f154d00060918aaf155a00040838527023e1a4c52141078b5e152c1818011020d052e35d85310b9218120a0caad02962ac41a08123155e10cc0898a6f074e08e40b08a8302820f4c20a811f0bbe290c29586ba8473052c5588123155e2ab40898a6f02de2b8429686bb045f047c521414b823e00f409182f1155a290c196814b0c422dba0e2cb7514b5052e0a1814b16fa296a065c34f16c900f61e78aaf007a2ab40658aa717860714554832d052e08e20e2c31b14861aec29885c9038a08bc56c8aaa84730f3c0658bc3154e2abc01e8aad070e08e4554831b14861aec29685d7038a0f1211cc0cb079e00f41808d0681970f3c557803d155a0e1c028839705f60c941878a431552032c52d856116e9032e0fe85b70a5a175c293854b014e0f1455584331562044c0bb80cb14dd07162198ae7156103ee35d82df0db100f618f8aa7038a2aac16f838700a20f3c55780fb16ea296c01e82f70b4e16b42d785310b6e290c18b811515521ab453741c59a820d3418f83bb17860bb456c839b155207140fec3ab058507160a98a5b15522a9c194848714862acc2db83490a4e16bc5b941378dae0f1a065c0d71505029e36885b6814307e410181c3151d020605d83610101026608e8a6e81070d0c1a08ab304722ac2028c2c100a22a9c04c80a10106027c2018aa10196290c0678aad0b6e029c293853103fa16942e48a9f0c2e2acc23481371555014604c80a10106027c2018aa10196290c05381f9040607f45478a9f00a2071214bc3ab022a29ba066cbed16cd01960328530813b144c5554083819e2ab4558808308662abc04e80c586322aa204ecab1018a2aac04e809f0142033c556839914b601bc0658a4300aa03345508341052e07f454f84691566089424b860d08222c042e34297813a027c05080cf155a0e6452d80cb14860d0405b83610bf903160678aad06820b840678aad016e066a041cab1018a296c06580cd052e020c55542978196290c0668aa1052e033c5568341016e0d8c2e18533054a17f2161c11314dd0a5e5598297019a2a8214bc0cf155a148c2e2852b01960a5a160c0c514b5020e52180331542033c5568341013e020c31481f903fa1cd45ec8a9e856b121c55942af985e)) (q (ReplayFast.packedGroup 6 0x26435b81a30ff5026665086070b0e182422584c300ba050c00b80990d221fda04cc58f096a0a8c564853719c611dc13b819f06f2156c04c40bb8dc6068c4024059807a017400b880d0dde068a01ec0170d2e137430486070c22184c2c385e90b46016441f882710722094415803d1085016605d869709ba18242e5818110ea21dc4358b4b00b2098413640bb8d2e137430486070b0e18442f486130b4602ec02e829d0b1e15f4659868d036a086a05dc57d002e20243fb88030ff61fac2638241007a338c346855e807b163c1518ce30cc62b2402381cf0591005e30a80dd007a005c0c08cf110860df42668cd8802f11cc00b84dd0c120fdc20381bb0f3d00f62398ccd0079005e06e80db07821d2406e84730cca33ac05d801681bb185441f40db81b606d40a1802281b71854239840707e620fa06cc1c701af00bc22881f501ab11b41ab8470814f029c41f40d18ca21d2c01d88368187263c27a40198186006442a40c3837a030a064cbe908d9031641480ef0e9d030e0dc881681770fac1e0853d11e502e621380b50a1608dc24640a78c4e2282052c44b0d1a06f433b40a1897609640d584ed048e06d42c98d21042902762f781bd01d500f601e8022810f0a74043409b81460e0a04cc15903ed025e20f8504810b0a74042409389920dd415483650a4a13f431584531861024601b80f103c1023e2d08b04811b190c450408382622282040c2bf076d01fe0da80228043064c0104077928e06f43ec40758cea11aa037c41709d901a6313889a80cb2d3c215848c80c3097421d405b8c661e743c681bf0f65014635f87e1104206e4433404f877a137c25c81c0808f135466a403d836a101a01dc6eb09ba0a843278610806b073400040198f4a06ec3f6401785e20a6a008c3ff00450036670839c8003005c521800114c600d40088019154e0c2c55680bf00d214c42e4800d0139006600c8aaf0002298c00b8a43006a00440068aab071a03ec0234019802e290c008800d15560c4c1868aad00762a9a00bc31b0023013c08c8a43002e00440068aab15522764053814d14b5005e008804f15520034555800114c6005c5568119148600d405f803c802f0044027800d15562aa4170800114c60464521811d006a2abc0538a5b012603242d480a5154d004602781671552003400080510022005c55783a5156201840cb805b155a0d3c5328b87177a1b6c134842f0032043c15b82830bc900660b3800114c60144088816d00322a0c0a28b1514b5016e02780110232290c0008a63006a019405f8aa700d214a4299806f02da2a0c341805a80df013c0088119148600045318035017e01a429385290a6616940328aa7021e016c027816715520034555800114c61a0c54185e30c0501865548017155e0e94558804f001a2aac1a2843108862ab4050800114c600d4384405b8aca296a00bc11d009d0046027811d00de290c0a18aa900022abc1d28ab100b600640968187030a0044141807e8023005c02781670022020452d8aad00960194553405b830a01bc55481870286013c0b3800d00020184070811102da33f4068805b07f60f9a02dcaaf074a2ac41d183a9148600045318035001a2aac170805b00ea275c4ed8a65155a050405f80690a4e14a42d7851116260c14226826301e6127c2ba83bd077e15ec2c4827911210186027816700de2aa455783a51562061c521800114c600d40a1800d15560b8402d8075021e01fc141801114b601dc0a48a8301aa0204556832d017e0ba40348061006102065c382bd06e100460068aab15520b841a280110b6e299429383d30b4a0cca03fcaa9155e0e945588143009e059c03f8a5b002229945c383fb1a56187c1b8407f80022aa455783a5156201bc5218a63006a050c0068aab068a052421f8a8307ce03545328aad017e01a429485311626172407983bd06c501be08c804f955229bc027806f075604a4557406f801a2aac55482e3001a2aac170834501ea16c2027ca6f15520034555800114c6290c01a806f009e0b8a037ca4314de2aa41d58aaf0002298c01a800d15562aa41a28327155a02fc0864065801a2aac01dc6bb017e00ea027c5b50b722b84298812f198d010e03286ba807714c42e48512803b153c212400d801a0c9c0068aad018a003404c833f001a010c00e8aa70076290c35d85270a9614ac05f805500a230ac558844102720834541821d00e2056459340438002298c0698098807704a4006401d86460036037804f001a0c44553400d801a050c02782eb06a600ec541801d156205740008a6301aa2abc58585450aae026a006c00d14b601bc02180511629013e0068a5b00de010c0288b15003a2ac45578aa900de0004531803b150603540a1804f064a2a9a037c01d1562003452d8aaf065e2764521808100fe02f45568aa1062a031c554814d074a000453180c900462a9c1c6813706f500761aa800114c600ec54180d5001a296c557805101062a9c037808f011a030c0a1801d14862c2c15983390a8a02441e98b4c80df00045318083154e00fc01d8a8301aa01c40068a5b00a207e404b80430092290c5478055041a08740f98a9f033a07bc2b6852b0a2e1aec16e806f1559025e0068a5b00a22c540a78096814304645214097853a276427a4083801a296c02889d9171209245e08b9680ff) (ReplayFast.packedGroup 6 0x203ac4bd0282156407481bd0cae24ea007c00f15e101ce07e800d0451016e2dc80f080b3003c057828f097a070c4e2828d04a2016c0088d0500a20aac4ff401180e2004403a8059118a24942618b9f17590166038805900ea01cc01f8081010a1d3c3c387650e8212b43ad40858ad203bc4478c9f1299020603a8073007e016404088a10ad21d6a040c08f0c1215f4039803f00c101d6039803f00b2017404786090afa01d447588a1014e34c43254075807e017404786090afa01cc03a808118061efa040c89b00eb00fc02e808f0c1215f4039856900ea1d0c601875c80eb00fc02e807300222e745fb861f00ea0afc1b440758986017404786130b4601c45ce8bed0542091c164873b04e61d42039c071007e0164008883f08f62e745fb85090542101406884c309b2184c2d1807300ba17345f68247059220c2039c83f1a722132030c07f0c4d00fe01f8071002211ec5ce85090d9208f400f807100b200fc006801108f62e74364823d0cbe136430885e90c1215f4284817517ae2fb41af86b9080a06041fd8657178210d4039403f8022018403a8b9d057e0a845fb861f011e184c2d18071007e2314164824706d22fb203acb9d057e2fdc23d861f09b602d40678080807f00445ce82a10c3e023c304858f00b201c405881eb007e0f0c41f8b23114100fe030801108f614242028b9d057e187c04786110bd218242be8059030200fc1af834f086a02140da80a6807f01c4008847b0a1210145ce82a117ee023c30485dd0b9601640c08bed0102091c19d82cd070a1aac3dd80bb07220e4c1ea803f05f2225c139883080c3004423d8509080a023c3048059030212d403085eb09c6123c45085f715d1018602c801108f6142404786110bd2060419b84050cda0f0c21b405980b2004403a808f0c12018430f8011083a0a74351817a80eb1074010807108f62e74284846f083e090c1034061804212d40308213046617c42f540618c3e004420e817b00b3008c0e1802100222e7420e8bf708f6142420f8097003e027c1f04011894212a42698075014a016408380110e1e017403888351052215441783bf05020902008c10700e201d401084a9094211ec0eb846b06da2fb40e180610022008c19c84f5005e154a02cc059014a01d401084d309ee04341df80db09c20fb408781130c2a2012089c3bf102e221c0ed847e821f0164052810d077e01d426984a10e1e01743bf8887116603bc31e410d80b201d426984bf09420434387805d004606d451e865c821b0164269810f021a302443d410d89a601d40108059021e3024370810c821f016403a81b5030e008a086c49518121a6a07cc57b1965029603a802109a603e4489892110a2221449380a50fa103e607c807509a601741ff84a117820cdc01084bf09ee036c26c84e10c122cdc2be8cbf196a1a6a07cc4d300ea008425086591106213448f84e101da11fc0da833700222f040114075812a041c038807509a6231400688830952075c0f58241115901d62698107001a0254086807500e20dd4269892d110e237c07c8c08821b134c03884a903ae07ac4148835048220ba03ac181012a041c269800d00ea12fc08684d70c1215f4480865d01f306d401184d30952075c0f584a114ae0a7408787fd037203e2087c24110f50436269807119ea134c03884a10afa172c1c980ef11ca1d941fd8bc104a2197203ac37700e212fc26b86090b9617741c98907119a12a4086885508f601d2086c37701de134c254847b08d60cbc1ec83d5158e10144438c91026615bc12f8cf8820f211402cc90f00b21f2448980a511f60dd447740a5835a139405240958d2e099a038c18501f6008c0388bfd09a101ce15680a680e302540c28107056201c428081a9004501c604a8107180a01cc03883bb17860c7c5f64071820e3104082865f0562008408682ad00e104366208105030a008466780951882041432f84d70c2217a40838c0500e6101421a835f17d9041e0c28095080a00840c08023036a0b9c082865f0cae2ba403841018c4e302443640958202062408381fb085e119c28784ab012a109a083c335031a136a080c6950952008c051847b0ade075c15c82bb17b1020638a8081091900ee269803a81eb0aac30d40dd837e0372047c08f09b2130c2628b3105ce24fa047c10109b212fc5ce82a117ee130c26285cd0faa1b1c355862517da06f407a808e8203136426184c5166224fa07dc1c3004503e63dc87b7002e1e3a07ac25b02a900f601e823081e700f41d740ab807a02aa009c03d002503c601e854281d700f42b84087810e2822070c35d0a0e074a06ec47308b5036e482890301762404173810481772404464889f107a098405d800d09a6187c5fb8b9d01620a842e681eb05222fb205dc83d04321364304857d0c4e06d4011836d17da03e4007870e81331364304857d0c4e227a046c0ef04de08645f540878006263a039c42108460952038c08d107d0166269887e807b1bcc01e860909b2131403880730d7a19843898685037a2be201ec58f0cfa311435a403187020df41bf80d7010e00c2006c105007a02640c1818100b221c467786090176041425a88c510de0dd4006889708ee115c22981ab106102ee01e810511950266082803d00ba005c34887fe80b30414463803d80ba00f400b80590176))) (q (q (ReplayFast.packedGroup 6 0x38c0d3400b90b6003c04786090afa008c0da86271175002600580091191002e47f89030016003c04786130b4618442f4875700da22c41e0805f18d22412005c00b10ba349c06d400b801606d448186270b0a184c047800e8017008c00a86270afa167c1308cc30afe241415082a300162e7200ac02300ed003e004800700ba222a005c4d31119002641e890300e22414260807f0131001e138805d119a001c00880fb04e2008c00481b500ba03b441f885500c620ba004c47b00421474108820f03d211ba003c00704e2017401181b501da219a003c4c709b203d4309400595d20e2421e4003867a0b7c0cd40018006049c000400381020006250800100060014243850a800b003c0004003800600041b7834f094605d41f0809a800313bc252800700020f9c00a400180060024246835d00fa005400c84830a0e108c05a83990012001c0058005010a063c1eb828f140e27bc4ff89b70002280c4bd822302b6079419f84fe803300640018009091a0d745b240198322000c00a841b0012123403e8252802b000c004848d06ba2da40048bec800f000c00383df02e2002409c806506da2fb2003c019000e000c0b884a1002a0d3c1b7836d090e12042858b86802b00140018009091a0cb41ae80cc800f12f43698009063e123423a801b0016021c0028003080a00544fa89df1396088401b854703f2001a00ac009063e2fb400181710032123400a801b0496009400580870006009c01582e1005100ae019803712f100a61a280670a4e16945ac83d30665009e0058087001227dc4f089cd12fe088401b82030a8d0096025855c8037000c0b88079000a128c4b4896b068a0b842358253016e0dbc0cd896c8033128c238400f86da032c001400b8946032424380050006101400484f1097a12345b0847516be07745f48215003600bc003895f139e270c4e58a9b1382271402a833f04fe09ec4cc89c702be087c29582ff058d001e25e8006800b000c202800909e212f40028315091a11d40058b6117d2257c10a8007851a0044003400b80120c542468003094605ac00585070146094c0c78d1680170214001816b000a0c541ac800909420f5c0138193031e02e42164005862a0012003c62d00a10016004830f0632092c246800b00060d6425e851b004a165c014813f0082021c03385310b92003c2ac80090496010404380670a6217242468431000a001c0ab8a1e800f0024125808700ce14c42e48527163e00ac28989e3139e26bc11083a1027a024400381f90b320a32002c9ad13c200140d08a16801f28c42898a2e8017000c1ac800902e60c54246851b004a00a4016811100160384042400b83420212001c00b064e002c1b684bd012a002c2438a350086289c1a380191432058c00489fb0446000c05e8055001628dc01e804508c600e44f280f317d2016400740198942010c005836d0032000c02a800900ae121c284806b146a27ec5138a37069602f4112807313620ecc0b0805b16e501ce27784a504fa05b41f1807280d712f404a4057897a002c1b68095008b0c7c5104043862a002a00cc00b06da0c9c25e80951411001e05e8006800725c40558959003225bc1d38003012e255a00cc971015625640b0800b06260c744b4896707660d1c5b985b515c2331c0928956801700640058009008a092c02b89af13620c6419189ab008626a202bc11d0016046c50440458032002c4ac811d12dd00ae00489f912c600ac4fb4019801600242468019036a2d8402288fb097a004402b8855127a0ec44594057820611d425e801100ae17ec47e4057897a004425084a705420a2c08284b6808b00242468019027e146c0e181f916c20114519897113fa28a44f38221067e0794126404580ae05841d98009144a27d44b489df015e0d0411081e501d500660058009091a11d427884bd003201140438be9004a0854035828d0022014456783b313ea079c4b4406b93a60ecc4e540458f9212f40088009091a11d402287c519121f2a022c009091a0f4402240198f82002402b800b091a13c40438be9004a085400783230032257c4e789d3138627044e589c9049605841a0821f164a1782007c0090411002e004848d09de12f41dd8447014a156403a800f138a274c4e1808702c20e9c0ee8be904f6009403589cf0682030400589ca801f0eec05284bd09de111c00485590282003c246813f0a360cb434f82f111f2000c0ec40af801202c2052c009015e0294058c24b0182258a057c4ef0776111c004848d135e28cc057899300060e94512835b06120eb409f89ce815f045c50340a5815e02c405285c50a561aec3178a3f0176048408d8984817712f450086d3138902c64d9811b141902be4ac80ab82362592052c43306820d9a04fc0c51105025e0908964810f021c04b895f03ca26fa04bc1e70925021e00489631386078c4ea4059801213c40d28086808301644b3804112bd021e2a681c280b300e401b89c8801f195c36a40098012003c11b823500b2021625084a70a81002616c808100122592040c11906360cac08f89a3140628241d580868013061416c84ef09e212f404089c5018e070c0048c3912f607e41da80c30c0205144db408183260b5416c84ef0942129c278807514120c8c18c8327024604745008a03140e030c4d1828505ba02fc06980ab1726) (ReplayFast.packedGroup 6 0xce0c7829904ae085c10a8049039200cc06c40038006243a01fc003007d00ae001802a80d3000c489406780060a32032c0030db9018e001822680c3000c354405f80061a8202ec003116d016e001885880b3000c4774057800621fa02ac003101d014e001884480a3000c47d404d80062342025c0031215011e0018772808b000c428404380061f7201dc0030fc500e600188148063000c40e402d8006208a013c0031229009600188c28047000c495401d8006229a00dc003115d005e0018868802b000c3af401380061ee2008c0030f15003e00187c8801b000c40c400780061f5a002c7d10007001c007829d0006195412b803901ae15340f9818902f2062a001c003001a0012007c563001b001c008800d001e134c29e8036801f0044038800701ca1582006c0070d220042003c007011e184c2d186110bd218242be800d002601c40078003004606d40538627113222cc02f875a800f004c0068071000e000c43988870e9e224c4478ca10c22184c2f485a300bd004e006801101f600841fe83cb0046013406c400d801e000c009800d0112221a006c00300261b1c007800d004606d400b83bf0029005e01181b50006302404f8af4801b004c006800f01f6000c3628023036a005c1e0801a802f000c00980270c1215f401181b50202003a009c00d001e03ec001808f0c1218442be85e900261b1401181b50c4e029c15888b3078214640044013811e18242be8003001a003c009875b0086189a009c08f0c12172c2be80030026018445640138006081469888b2801b004c00b808f0c12172c0078003001a00743ad820511650076047800d0c1215f40078003165e34c40b480250ec9005e009808f0c1215f4001800f002e00740308898803b023c304857d001e03ec00e8d2511420ff401181b5027e09bc0738029041e075461a84af01a900960018d270eb500763038acd000601ec30885e9000634941f98bb91165005e007800300c22302009c003000e21cc44a80131a4a21b2009c0031942224a007c003108100360018929118a349445640059146000c46680031a4e2442001c00d000a000c00b800f053a10040c286cf11a6231c4678b310c1218442f785e90a3a232c6448475047e004c00e805305e2304c2758bb88027232c66984fa801f017404786090c2217a42ee8003002e0034002800f0562002400987531152227436084130d8a02cc45083c10049004e004805d011e18242ee8031108e20ec3a38595036d003e01181b51a3a234a006c0050006005c03888310d2200c444b4005801a00140018013002d0036002800f0006005c006889d11421a441e0803b0ea5001600780051151003e007802d006301740118275011d00b600b86910005003e002800f0006005c423801383321a4402e400f800a000c00b800d011e184430985e90b46211c41f883b00be1a443a340059662184c2d18cc3166218240018017000a00bc011882b036a003a002c8a1113a229400282f10d3a13ac27d40059142000c00b889d07822cc430885e9081a34b43a986b70062310a001c01700060034017805c8007012c00280030022005c0178013008e211a009c08f0c12011400181b5048a0014009804710560db40164047811e18240da82450afa0a2431387528027005c4188289005e1d82002c08f0c12000c0da80450afa001468d8830800b000c0da808f0c1200442be89450006012c0c084c1011e18240da86130b4618442f4857d014e0f0c02380510c4e09ac08486b104ca098c17a82f3002617240024051811e184c2d1822c8097000c0da808f0c1215f402540038046061c0288011011e18242be80090006211c3e58c031151000e04780450c26168c30885e90c12015444d882b0f6a228444b85f70c320274023800280ab011402a8839107e20c41e1856a80ab011404784cf1a4a1eea028c017004600ce14e8032808b022c04786090afa06d4022804b80d220e2022c1b5002e023c30482990afa17bc008802907d201145e7804b108e064c41f84fb1075012e04786090b9615f43138287030a1d4a022c8a50c4e210a016c08f0c26168c59e8cc91815005e07b801680330744004401781f6005c5fb802c802f011400b87fb008a005c025801900ae023a016c045002e006404786130b4601442c785ef002211ec269861f007a0df438a84db036600b415085510b2e075c05b844908a2014c178845f0ffe1fec3f581bd059215cc59140458032023c0288055008a11743ff87fb00af34944084055804200f2028c609011e0062025c0170ffd0116418882b108e0aa402287a28007000c2a440459662184c2d18cf30fd5010e0da808b121e21140de87c8808303bc095403f8d4200ca000c001178100f600081ca807300042814037800202b2019c00114ad00be000870e805b00040d8402b90d209844614029800213d200ec37d0b2e17041ac801c804f2ec406f40258a32020a00dc0ed111d0056076888280170aa40504009800200244818015120a00fc348800b0036072c445401b907a00544818009120a00fc3488615100d002e004890304e2002c00cc1870019002e481800b098e239445d82a31759005644f89031a4e2324005c1850013240c3b5883d0012008c0da808d11d10026004800b00ba023c3048023036a20f4007c57d0bde303c13580e70936)) (q (ReplayFast.packedGroup 4 0x3401c801101de0aa402f80a0801b003c03180210002005428f825b000609bc0de80128013003c016803700190006030801d0002050c0078035004e014c02481f08003011c0178009000100be019801d001e009c02c803f00a6013402582a9005e0104023403f80a6102427584e904c2000c026803f00a1010609880408093012402c40118022008a00ac01501de006a01cc02115ed004600b80ef0021001602280390372001202ac05300aa009c26f80dc80130fec004404f87f2002201fc3bd012500de1f8804e806b00cc026402989be003c013402180d213ac02b8002801f003c00fc00300d2018400e805305260152007c021028600fc001803509a600740298b9d0d2a007c15081eb1646164412d8c03001d008601a80210c3e134c23d82e70d2a06cc14f802907b600da010c03500d62e745fb847b032a00d4173806b0d2a2e740ba802115ca065a035c4d30069015e00e800f0d4a014a01ec83f11420ab40d5403580d2014c0078057035e00d4147803300aa33942c085d9187e000a010c003007a00cc0cc8069089600bc010800909c2014c028804d008e015c1bc801d04be16cc09882a30b220a5201ec0210012000c0298051007a01541bc8057037e008400484e100d202a407c4033831e00cc0f9817d0caa062a024c0ef008d) (q (ReplayFast.packedGroup 3 0x105c154863100a213241b2851515f6012c0278405079a00640bf810a8007003c010803300aa000a000c00f000a005c006883f008a000401b805a800b0034003800b0066000400881b9000a00240184011801a0604631800f000206ac01288a100ba019407f400d8326002a003c00b0326001c007803b18c600040c080430ab203fa005c04d00b2014c007800d0002004414e81870302018c013800b0039004600680010022061c000818100790046007806307e2019c10081ab005600dc02e400d801a014c033802100920004014824e801b0084631800f0002018c006802300de006a006c00f00c6318c02980210002) (ReplayFast.packedGroup 0 0xc00f86910001000e001804d008e007400780270002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18462 : (runProg 6 (evenMask 217) (s18462,get4 s18462 0) p18462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h38 h64 h76 h80 h84 h90 h93 h100 h102 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s18462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5241 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1086,(R Z6538 u28 28),Z1086,Z1086⟩,(R u126 Z2393 126),Z3835⟩,⟨⟨(R Z269 u38 38),(R (R Z5463 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1388,Z7320,Z1388,Z1388⟩,(R u120 Z2859 120),(R Z4274 u90 90)⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5726 u38 38) u102 102) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1765,Z3254,Z4562⟩,⟨⟨(R u80 Z794 80),Z6082,(R u80 Z794 80),(R u80 Z794 80)⟩,(R u121 Z2119 121),Z3568,(R (R Z5024 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5302 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z6614,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2441,Z3877⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1553,(R Z7578 u28 28),Z1553,Z1553⟩,(R u121 Z2949 121),Z4340⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z5766 u124 124),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,(R u100 Z1857 100),Z3333,(R Z4626 u114 114)⟩,⟨⟨(R u1 Z825 1),Z6190,(R u1 Z825 1),(R u1 Z825 1)⟩,Z2188,Z3616,(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z5367 u38 38) u90 90) u102 102) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1172 71),Z6802,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u80 Z2487 80),Z4062⟩,⟨⟨(R u7 Z344 7),(R (R Z5576 u93 93) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1600 u93 93),(R Z7763 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u57 Z3019 57),(R Z4392 u93 93)⟩,⟨⟨(R Z651 u93 93),(R (R Z5816 u107 107) u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u7 Z1986 7),Z3388,(R (R Z4915 u84 84) u114 114)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6354,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2248,Z3689,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5398 u90 90) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1242 57),Z7050,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2629,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R u65 Z428 65),(R (R Z5620 u107 107) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u1 Z1672 1),(R u62 (R u57 Z3130 57) 62),(R (R (R Z4518 u38 38) u102 102) u107 107)⟩,⟨⟨(R u7 Z723 7),Z5978,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R (R Z2051 u36 36) u38 38) u56 56),Z3501,(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z971,Z6426,Z971,Z971⟩,(R Z2342 u125 125),Z3756,(R (R Z5182 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5261 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R Z6554 u28 28),Z1103,Z1103⟩,Z2404,Z3859⟩,⟨⟨Z294,(R (R Z5476 u107 107) u115 115),Z294,Z294⟩,⟨Z1392,Z7334,Z1392,Z1392⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4294 u90 90) u115 115)⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5733 u38 38) u102 102) u115 115),(R Z517 u12 12),(R Z517 u12 12)⟩,(R (R Z1817 u107 107) u115 115),(R (R Z3258 u125 125) u128 128),Z4586⟩,⟨⟨(R u80 Z798 80),Z6114,(R u80 Z798 80),(R u80 Z798 80)⟩,Z2140,Z3574,(R Z5046 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5321 u90 90) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z6642,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2450 u107 107),Z3881⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5541 u38 38) u93 93) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1557,(R Z7590 u28 28),Z1557,Z1557⟩,(R u121 Z2955 121),(R Z4350 u115 115)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5778 u114 114),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,(R u116 (R u100 Z1863 100) 116),Z3352,Z4648⟩,⟨⟨(R u65 Z845 65),Z6202,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2197,Z3633,(R (R Z5081 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5373 u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,Z6835,Z1193,Z1193⟩,Z2507,Z4082⟩,⟨⟨(R u71 Z364 71),(R (R Z5600 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3030 57),(R (R Z4414 u93 93) u124 124)⟩,⟨⟨(R u80 Z680 80),(R Z5827 u114 114),(R u80 Z680 80),(R u80 Z680 80)⟩,(R u7 Z1996 7),Z3415,(R (R Z4943 u90 90) u107 107)⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z6370,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R (R Z2267 u12 12) u36 36),Z3696,(R (R (R (R Z5146 u38 38) u84 84) u102 102) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5417 u90 90) u124 124),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1296,Z7176,Z1296,Z1296⟩,(R u117 Z2761 117),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z447,(R (R Z5709 u38 38) u102 102),Z447,Z447⟩,(R u65 Z1694 65),(R u62 Z3188 62),(R (R Z4526 u38 38) u102 102)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6002,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u120 (R u100 Z2062 100) 120),Z3517,(R (R (R Z5003 u38 38) u102 102) u107 107)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6446,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2348,Z3762,(R Z5195 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5267 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1113,(R Z6566 u28 28),Z1113,Z1113⟩,Z2411,Z3863⟩,⟨⟨(R u7 Z304 7),(R Z5492 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1461,Z7497,Z1461,Z1461⟩,(R u57 Z2939 57),Z4318⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5742 u38 38) u102 102) u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u100 Z1848 100),Z3317,(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z6134,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,Z2157,Z3593,(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),Z6674,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2454,Z3886⟩,⟨⟨(R u71 Z331 71),(R (R Z5551 u93 93) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1576,(R Z7594 u28 28),Z1576,Z1576⟩,(R u121 Z2963 121),(R (R (R Z4377 u38 38) u93 93) u102 102)⟩,⟨⟨Z609,(R (R Z5794 u107 107) u124 124),Z609,Z609⟩,(R (R Z1894 u38 38) u53 53),Z3359,(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R u65 Z854 65),Z6218,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2204,Z3644,(R (R Z5093 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5380 u90 90) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,(R Z6907 u28 28),Z1210,Z1210⟩,(R u121 (R u117 Z2551 117) 121),(R Z4122 u84 84)⟩,⟨⟨Z387,(R (R (R Z5606 u38 38) u102 102) u124 124),Z387,Z387⟩,Z1633,(R u57 Z3034 57),Z4430⟩,⟨⟨Z695,(R Z5842 u114 114),Z695,Z695⟩,(R u71 Z2013 71),Z3427,(R Z4966 u93 93)⟩,⟨⟨Z935,Z6386,Z935,Z935⟩,(R u100 (R u76 Z2286 76) 100),Z3716,(R (R Z5155 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5434 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,Z7220,Z1341,Z1341⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z4230 u114 114)⟩,⟨⟨(R Z461 u12 12),(R (R Z5716 u38 38) u102 102),(R Z461 u12 12),(R Z461 u12 12)⟩,Z1712,(R u126 Z3206 126),(R (R (R Z4546 u38 38) u102 102) u124 124)⟩,⟨⟨(R u71 Z746 71),Z6018,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u120 Z2076 120),Z3545,(R (R (R Z5007 u38 38) u102 102) u115 115)⟩,⟨⟨Z1050,Z6498,Z1050,Z1050⟩,(R u62 Z2360 62),Z3778,(R Z5201 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5283 u107 107) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u118 118),Z6586,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2430,Z3873⟩,⟨⟨(R u71 Z318 71),(R (R Z5515 u93 93) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1541 126),Z7513,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2944 57),Z4332⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z5755 u107 107) u114 114),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,(R u116 (R u100 Z1852 100) 116),Z3323,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨Z811,Z6178,Z811,Z811⟩,Z2180,Z3611,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5363 u38 38) u90 90) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),Z6753,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2478 u16 16) u64 64),(R Z4050 u84 84)⟩,⟨⟨(R u7 Z335 7),(R Z5559 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1588,Z7627,Z1588,Z1588⟩,(R u62 (R u57 Z2971 57) 62),(R Z4382 u93 93)⟩,⟨⟨Z632,(R (R (R Z5802 u107 107) u114 114) u115 115),Z632,Z632⟩,(R Z1919 u102 102),Z3382,(R Z4730 u124 124)⟩,⟨⟨Z875,Z6258,Z875,Z875⟩,Z2213,Z3651,(R (R (R Z5113 u84 84) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1224 120),Z6950,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2579,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩,⟨⟨(R u65 Z415 65),Z5610,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u80 Z1649 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4462 u124 124)⟩,⟨⟨(R u7 Z716 7),Z5962,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2021 71),Z3445,(R Z4972 u93 93)⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R Z6410 u28 28),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,Z2320,Z3732,(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5456 u38 38) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1365 u28 28),(R Z7254 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2850 u56 56),(R Z4262 u90 90)⟩,⟨⟨Z473,(R (R (R (R Z5720 u38 38) u102 102) u107 107) u115 115),Z473,Z473⟩,(R (R Z1735 u36 36) u38 38),Z3231,(R (R Z4550 u38 38) u102 102)⟩,⟨⟨(R u80 Z787 80),Z6046,(R u80 Z787 80),(R u80 Z787 80)⟩,(R u57 Z2095 57),Z3551,Z5014⟩,⟨⟨Z1076,Z6514,Z1076,Z1076⟩,(R u126 Z2380 126),Z3823,(R Z5216 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5258 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1088,(R Z6542 u28 28),Z1088,Z1088⟩,(R Z2396 u102 102),Z3837⟩,⟨⟨(R Z270 u38 38),(R Z5467 u114 114),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1389,(R Z7322 u28 28),Z1389,Z1389⟩,(R u120 Z2860 120),(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z493,(R (R (R Z5730 u38 38) u102 102) u124 124),Z493,Z493⟩,(R Z1787 u36 36),Z3255,(R Z4566 u114 114)⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z6086,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,(R u121 Z2126 121),Z3569,(R (R Z5027 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5312 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z6630,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2443,Z3878⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5536 u38 38) u93 93) u102 102) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1554,Z7584,Z1554,Z1554⟩,(R u121 Z2951 121),Z4344⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5768 u114 114),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,(R u116 (R u100 Z1858 100) 116),Z3339,(R Z4630 u115 115)⟩,⟨⟨(R u1 Z827 1),(R Z6194 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2191,Z3619,(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5368 u38 38) u90 90) u102 102) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),(R Z6808 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u80 Z2489 80),Z4064⟩,⟨⟨(R u71 Z361 71),(R (R Z5586 u93 93) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1603 u93 93),Z7827,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u57 Z3020 57),(R Z4394 u93 93)⟩,⟨⟨Z652,(R Z5817 u114 114),Z652,Z652⟩,(R u7 Z1987 7),Z3390,(R (R Z4916 u84 84) u115 115)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6358,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,Z2254,Z3690,(R (R (R Z5140 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5401 u90 90) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1244 57),(R Z7097 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2632,(R Z4158 u84 84)⟩,⟨⟨(R u65 Z430 65),(R (R Z5623 u107 107) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u1 Z1675 1),(R u62 (R u57 Z3131 57) 62),(R (R (R Z4520 u38 38) u102 102) u107 107)⟩,⟨⟨(R u7 Z725 7),Z5986,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z2052 u36 36) u38 38),Z3503,(R Z4982 u107 107)⟩,⟨⟨Z973,Z6430,Z973,Z973⟩,(R Z2344 u125 125),Z3758,(R (R Z5192 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5262 u38 38) u102 102) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1104,(R Z6555 u28 28),Z1104,Z1104⟩,Z2406,Z3860⟩,⟨⟨(R Z295 u102 102),(R Z5482 u114 114),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1393,Z7392,Z1393,Z1393⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5736 u38 38) u102 102) u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u100 Z1845 100),(R (R Z3259 u125 125) u128 128),(R Z4590 u107 107)⟩,⟨⟨(R u80 Z799 80),Z6118,(R u80 Z799 80),(R u80 Z799 80)⟩,Z2143,Z3579,(R Z5056 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z6650,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2451,Z3882⟩,⟨⟨(R u71 Z328 71),(R (R Z5542 u93 93) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1560,(R Z7591 u28 28),Z1560,Z1560⟩,(R u121 Z2956 121),(R Z4362 u124 124)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5788 u124 124),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,(R u116 (R u100 Z1864 100) 116),Z3353,(R Z4666 u124 124)⟩,⟨⟨(R u65 Z847 65),Z6206,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2198,Z3635,(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5375 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1203,(R Z6841 u28 28),Z1203,Z1203⟩,(R u57 Z2509 57),(R Z4086 u107 107)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5601 u38 38) u102 102),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u57 Z3031 57),(R Z4418 u93 93)⟩,⟨⟨(R u80 Z689 80),(R Z5837 u124 124),(R u80 Z689 80),(R u80 Z689 80)⟩,(R u7 Z1997 7),Z3422,(R (R Z4947 u90 90) u115 115)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6374,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u100 Z2279 100),Z3708,(R (R (R Z5147 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z5420 u38 38) u93 93) u102 102),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z7178 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4186 u84 84)⟩,⟨⟨Z450,(R (R Z5710 u38 38) u102 102),Z450,Z450⟩,(R u65 Z1698 65),(R u62 Z3191 62),(R (R Z4528 u38 38) u102 102)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6006,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u120 Z2064 120),Z3519,(R (R Z5004 u38 38) u102 102)⟩,⟨⟨Z1023,(R Z6454 u28 28),Z1023,Z1023⟩,(R u62 Z2351 62),Z3763,(R (R (R Z5197 u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5268 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,Z6570,Z1114,Z1114⟩,Z2413,Z3864⟩,⟨⟨(R u7 Z306 7),(R (R Z5494 u114 114) u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1469 u30 30),Z7501,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u57 Z2940 57),(R (R Z4326 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R (R Z5745 u38 38) u102 102) u115 115) u124 124),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,(R u100 Z1849 100),Z3318,(R (R Z4599 u107 107) u114 114)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z6150,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,Z2159,Z3596,(R (R (R Z5062 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5343 u90 90) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z6678,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2459,Z3915⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5553 u93 93) u107 107) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1577,(R Z7596 u28 28),Z1577,Z1577⟩,(R (R u121 Z2964 121) u125 125),(R (R (R Z4378 u38 38) u93 93) u102 102)⟩,⟨⟨Z620,(R (R Z5796 u107 107) u114 114),Z620,Z620⟩,(R Z1897 u53 53),Z3373,(R Z4690 u114 114)⟩,⟨⟨(R u65 Z856 65),Z6222,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2207,Z3645,(R (R Z5096 u84 84) u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z5383 u90 90) u107 107),Z88,Z88⟩,⟨(R u120 Z1212 120),Z6918,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2566,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u1 Z389 1),(R (R Z5607 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u80 Z1638 80),(R u121 Z3057 121),(R Z4434 u107 107)⟩,⟨⟨Z696,(R Z5852 u124 124),Z696,Z696⟩,(R u71 Z2016 71),Z3428,(R (R (R Z4968 u38 38) u93 93) u102 102)⟩,⟨⟨Z938,Z6390,Z938,Z938⟩,Z2295,Z3719,(R (R Z5158 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5437 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1358,(R Z7248 u28 28),Z1358,Z1358⟩,(R u62 Z2790 62),(R Z4234 u115 115)⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5717 u38 38) u102 102) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1720,(R u126 Z3209 126),(R (R (R Z4547 u38 38) u102 102) u124 124)⟩,⟨⟨(R u71 Z749 71),Z6030,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2083,Z3546,(R (R (R Z5010 u38 38) u102 102) u124 124)⟩,⟨⟨(R u117 Z1053 117),Z6502,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u62 Z2364 62),Z3780,(R (R Z5206 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5292 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u118 118),Z6590,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2431,Z3874⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1542 126),Z7517,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2946 57),(R Z4334 u107 107)⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5759 u107 107) u124 124),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,(R u116 (R u100 Z1854 100) 116),Z3324,(R (R Z4616 u107 107) u124 124)⟩,⟨⟨(R u1 Z814 1),Z6182,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2183,Z3613,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),(R Z6754 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2479 u16 16) u64 64),(R Z4052 u84 84)⟩,⟨⟨(R u7 Z338 7),(R (R Z5560 u93 93) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1589,(R Z7734 u28 28),Z1589,Z1589⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4386 u93 93) u107 107)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5805 u107 107) u114 114) u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,Z1977,Z3384,(R Z4908 u84 84)⟩,⟨⟨Z877,Z6274,Z877,Z877⟩,Z2242,Z3661,(R (R (R Z5116 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5391 u90 90) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1228 120),(R Z6961 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2581 u52 52),(R (R (R Z4148 u38 38) u84 84) u102 102)⟩,⟨⟨(R u65 Z418 65),(R Z5617 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1654 u128 128),(R (R Z3094 u28 28) u64 64),Z4466⟩,⟨⟨(R u7 Z719 7),Z5963,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2022 71),Z3446,(R (R Z4973 u93 93) u114 114)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z6411 u28 28),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,Z2323,Z3733,(R (R Z5172 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5458 u38 38) u102 102) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1372,Z7287,Z1372,Z1372⟩,(R u120 (R u117 Z2853 117) 120),(R (R (R Z4270 u38 38) u90 90) u102 102)⟩,⟨⟨(R u76 Z479 76),(R (R (R (R Z5723 u38 38) u102 102) u107 107) u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u100 Z1740 100),(R Z3232 u64 64),(R (R Z4551 u38 38) u102 102)⟩,⟨⟨(R u80 Z788 80),(R Z6062 u28 28),(R u80 Z788 80),(R u80 Z788 80)⟩,(R u57 Z2099 57),Z3563,(R Z5019 u124 124)⟩,⟨⟨Z1077,Z6518,Z1077,Z1077⟩,(R u126 Z2384 126),Z3824,(R (R (R Z5224 u38 38) u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1092,(R Z6546 u28 28),Z1092,Z1092⟩,Z2401,Z3854⟩,⟨⟨Z287,(R Z5471 u124 124),Z287,Z287⟩,⟨Z1390,Z7332,Z1390,Z1390⟩,(R u117 Z2865 117),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R Z514 u12 12),(R (R Z5731 u38 38) u102 102),(R Z514 u12 12),(R Z514 u12 12)⟩,(R Z1788 u36 36),Z3256,(R Z4570 u115 115)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z6102,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,(R u121 Z2128 121),Z3570,(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5316 u38 38) u90 90) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),Z6634,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2448 u107 107),Z3879⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z5537 u38 38) u93 93) u102 102) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1555,(R Z7588 u28 28),Z1555,Z1555⟩,(R u121 Z2952 121),(R Z4346 u114 114)⟩,⟨⟨(R u76 Z588 76),(R (R Z5774 u114 114) u115 115),(R u76 Z588 76),(R u76 Z588 76)⟩,(R u116 (R u100 Z1860 100) 116),Z3341,(R Z4642 u124 124)⟩,⟨⟨(R u65 Z840 65),Z6198,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2194,Z3620,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5371 u38 38) u90 90) u102 102) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1175 71),Z6814,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u80 Z2498 80),(R (R Z4078 u38 38) u102 102)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5598 u38 38) u102 102),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1604,Z7837,Z1604,Z1604⟩,(R u57 Z3021 57),(R (R Z4398 u93 93) u114 114)⟩,⟨⟨Z657,(R Z5821 u124 124),Z657,Z657⟩,(R u7 Z1990 7),Z3412,(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z6362 u28 28),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R (R Z2264 u12 12) u36 36),Z3691,(R (R (R Z5141 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5406 u90 90) u114 114) u124 124),Z141,Z141⟩,⟨(R u57 Z1245 57),Z7155,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2635 u52 52),(R (R Z4166 u84 84) u114 114)⟩,⟨⟨Z436,(R Z5626 u114 114),Z436,Z436⟩,(R u65 Z1689 65),(R u62 Z3181 62),(R (R Z4522 u38 38) u102 102)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5990 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R (R (R Z2053 u36 36) u38 38) u56 56),Z3505,(R Z4985 u114 114)⟩,⟨⟨Z976,Z6434,Z976,Z976⟩,(R Z2345 u125 125),Z3759,(R Z5193 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5263 u38 38) u102 102) u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,(R Z6558 u28 28),Z1105,Z1105⟩,Z2407,Z3861⟩,⟨⟨(R Z296 u102 102),(R Z5486 u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u76 Z1426 76),Z7489,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z4310 u90 90)⟩,⟨⟨(R u76 Z520 76),(R (R Z5737 u38 38) u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,(R u100 Z1846 100),(R (R Z3260 u125 125) u128 128),(R Z4592 u107 107)⟩,⟨⟨(R u80 Z800 80),Z6122,(R u80 Z800 80),(R u80 Z800 80)⟩,Z2151,Z3589,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z6654,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2452 u107 107),Z3883⟩,⟨⟨(R u71 Z329 71),(R (R Z5545 u93 93) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1563,(R Z7592 u28 28),Z1563,Z1563⟩,(R u121 Z2957 121),Z4366⟩,⟨⟨(R u76 Z596 76),(R (R Z5790 u107 107) u114 114),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u100 Z1866 100),Z3355,Z4670⟩,⟨⟨(R u65 Z849 65),Z6210,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2200,Z3641,(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5376 u90 90) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1205 u56 56),(R Z6844 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u57 Z2522 57),(R Z4114 u124 124)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5602 u38 38) u102 102) u114 114),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u57 Z3032 57),(R (R Z4426 u38 38) u102 102)⟩,⟨⟨(R u80 Z692 80),(R (R Z5838 u114 114) u115 115),(R u80 Z692 80),(R u80 Z692 80)⟩,(R u71 Z2007 71),Z3424,(R (R Z4955 u38 38) u102 102)⟩,⟨⟨Z926,Z6378,Z926,Z926⟩,(R u76 Z2281 76),Z3713,(R (R Z5148 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z5425 u93 93) u114 114),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z1311 u28 28) u30 30),Z7203,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4212 u38 38) u102 102)⟩,⟨⟨Z458,(R (R (R Z5711 u38 38) u102 102) u114 114),Z458,Z458⟩,(R u65 Z1703 65),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4532 u38 38) u102 102) u114 114)⟩,⟨⟨(R u71 Z742 71),Z6010,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u120 (R u100 Z2073 100) 120),Z3521,(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z1044,Z6478,Z1044,Z1044⟩,(R u62 Z2354 62),Z3764,(R (R Z5199 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5275 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1124 u118 118),Z6574,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2423,Z3866⟩,⟨⟨(R u7 Z314 7),(R Z5498 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1470 u30 30),Z7503,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u57 Z2941 57),(R (R Z4328 u38 38) u102 102)⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5752 u38 38) u102 102) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u116 (R u100 Z1850 100) 116),Z3319,(R (R Z4600 u107 107) u114 114)⟩,⟨⟨(R u80 Z804 80),Z6154,(R u80 Z804 80),(R u80 Z804 80)⟩,Z2161,Z3609,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5346 u90 90) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z6690,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2475 u64 64),(R Z3919 u93 93)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5554 u93 93) u107 107) u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1578,Z7602,Z1578,Z1578⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4379 u38 38) u93 93) u102 102)⟩,⟨⟨Z621,(R (R Z5797 u107 107) u115 115),Z621,Z621⟩,(R u117 Z1911 117),Z3375,(R Z4692 u114 114)⟩,⟨⟨Z864,Z6231,Z864,Z864⟩,Z2210,Z3647,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1217 120),Z6921,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2567,(R Z4132 u84 84)⟩,⟨⟨(R u1 Z392 1),(R Z5608 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u80 Z1640 80),(R (R (R Z3069 u107 107) u115 115) u124 124),Z4438⟩,⟨⟨Z703,Z5954,Z703,Z703⟩,(R u71 Z2018 71),Z3430,(R (R Z4970 u93 93) u107 107)⟩,⟨⟨Z940,Z6406,Z940,Z940⟩,Z2316,Z3725,(R (R (R Z5160 u84 84) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5454 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1363 u28 28),(R Z7250 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2825,Z4250⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,Z1732,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R (R Z4548 u38 38) u102 102) u124 124)⟩,⟨⟨(R u71 Z751 71),Z6034,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u57 Z2086 57),Z3547,(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u117 Z1056 117),Z6506,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u62 Z2367 62),Z3783,(R Z5207 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5296 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,Z6606,Z1129,Z1129⟩,Z2435,Z3875⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 Z1546 126),Z7518,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2947 57),(R Z4336 u107 107)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5760 u107 107),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,(R u100 Z1855 100),Z3326,(R Z4618 u107 107)⟩,⟨⟨(R u1 Z817 1),Z6183,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2185,Z3614,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5365 u38 38) u90 90) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z6767,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2480 u16 16) u64 64),Z4054⟩,⟨⟨(R u7 Z340 7),(R (R Z5566 u93 93) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1597,(R Z7750 u28 28),Z1597,Z1597⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4387 u93 93) u107 107)⟩,⟨⟨Z647,(R (R Z5806 u107 107) u114 114),Z647,Z647⟩,(R u7 Z1981 7),Z3385,(R (R (R Z4910 u38 38) u84 84) u102 102)⟩,⟨⟨Z879,Z6278,Z879,Z879⟩,Z2243,Z3663,(R (R Z5121 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5395 u90 90) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1229 u84 84),(R Z6997 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2582 u52 52),(R Z4150 u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z5618 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u1 Z1663 1),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4514 u38 38) u102 102)⟩,⟨⟨(R u7 Z720 7),Z5966,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2023 71),Z3498,(R (R Z4974 u93 93) u115 115)⟩,⟨⟨(R (R Z968 u84 84) u115 115),Z6414,(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,Z2332,Z3735,(R (R Z5176 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5459 u38 38) u102 102) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1373,Z7308,Z1373,Z1373⟩,(R u120 (R u117 Z2854 117) 120),(R (R (R Z4271 u38 38) u90 90) u102 102)⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u100 Z1753 100),(R Z3233 u64 64),(R Z4554 u107 107)⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z6074,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,(R u121 Z2115 121),Z3564,(R Z5022 u107 107)⟩,⟨⟨Z1079,Z6522,Z1079,Z1079⟩,(R u126 Z2386 126),Z3830,(R (R Z5229 u93 93) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5260 u38 38) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,(R Z6550 u28 28),Z1095,Z1095⟩,Z2402,Z3858⟩,⟨⟨Z290,(R (R Z5475 u107 107) u114 114),Z290,Z290⟩,⟨Z1391,(R Z7333 u28 28),Z1391,Z1391⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4290 u90 90) u114 114)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5732 u38 38) u102 102) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z1790 u36 36),Z3257,(R Z4582 u124 124)⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z6106,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,Z2136,Z3572,(R (R Z5042 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5318 u90 90) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),Z6638,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2449 u107 107),Z3880⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5540 u38 38) u93 93) u102 102) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1556,(R Z7589 u28 28),Z1556,Z1556⟩,(R u121 Z2953 121),(R Z4348 u114 114)⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5777 u114 114) u124 124),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,(R u116 (R u100 Z1861 100) 116),Z3351,Z4646⟩,⟨⟨(R u65 Z843 65),Z6199,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2196,Z3632,(R (R Z5080 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1182,(R Z6829 u28 28),Z1182,Z1182⟩,(R Z2501 u128 128),(R (R Z4080 u38 38) u102 102)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1606,(R u57 Z3022 57),(R (R Z4402 u93 93) u115 115)⟩,⟨⟨(R u80 Z679 80),(R (R Z5826 u114 114) u124 124),(R u80 Z679 80),(R u80 Z679 80)⟩,(R u7 Z1995 7),Z3413,(R (R (R Z4941 u38 38) u90 90) u102 102)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6366,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R (R Z2266 u12 12) u36 36),Z3694,(R (R (R (R Z5142 u38 38) u84 84) u102 102) u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5407 u90 90) u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1248 57),Z7167,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u117 Z2757 117),(R (R Z4170 u84 84) u115 115)⟩,⟨⟨Z440,(R (R (R Z5708 u38 38) u102 102) u107 107),Z440,Z440⟩,(R u65 Z1692 65),(R u62 Z3182 62),(R (R Z4524 u38 38) u102 102)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5998,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R (R Z2055 u36 36) u56 56),Z3512,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z982,Z6438,Z982,Z982⟩,(R Z2346 u125 125),Z3760,(R (R Z5194 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5266 u38 38) u102 102) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,(R Z6559 u28 28),Z1107,Z1107⟩,Z2408,Z3862⟩,⟨⟨(R Z297 u102 102),(R Z5488 u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z7491 u28 28),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u57 Z2938 57),(R Z4314 u93 93)⟩,⟨⟨(R u76 Z522 76),(R (R (R (R Z5741 u38 38) u102 102) u114 114) u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u116 (R u100 Z1847 100) 116),(R (R Z3261 u125 125) u128 128),(R Z4594 u107 107)⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R Z6130 u28 28),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,Z2154,Z3591,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5334 u90 90) u93 93) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),Z6658,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2453 u107 107),Z3885⟩,⟨⟨(R u71 Z330 71),(R (R Z5549 u93 93) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1566,(R Z7593 u28 28),Z1566,Z1566⟩,(R u121 Z2961 121),(R Z4370 u93 93)⟩,⟨⟨Z599,(R (R Z5791 u107 107) u115 115),Z599,Z599⟩,Z1871,Z3357,(R (R Z4674 u114 114) u115 115)⟩,⟨⟨(R u65 Z853 65),Z6214,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2202,Z3642,(R (R (R Z5091 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5377 u90 90) u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1207 u56 56),Z6878,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u121 (R u117 Z2550 117) 121),Z4118⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z5603 u38 38) u102 102) u115 115),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u57 Z3033 57),(R (R Z4428 u38 38) u102 102)⟩,⟨⟨(R u80 Z693 80),(R (R Z5841 u114 114) u124 124),(R u80 Z693 80),(R u80 Z693 80)⟩,(R u71 Z2012 71),Z3425,(R Z4960 u114 114)⟩,⟨⟨Z932,Z6382,Z932,Z932⟩,(R u100 (R u76 Z2283 76) 100),Z3715,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5432 u38 38) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z7217 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z4214⟩,⟨⟨Z459,(R (R (R Z5715 u38 38) u102 102) u124 124),Z459,Z459⟩,Z1706,(R u126 Z3205 126),(R (R (R Z4536 u38 38) u102 102) u115 115)⟩,⟨⟨(R u71 Z745 71),Z6014,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u120 (R u100 Z2075 100) 120),Z3522,(R (R (R Z5006 u38 38) u102 102) u114 114)⟩,⟨⟨(R Z1046 u53 53),(R Z6494 u28 28),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u62 Z2358 62),Z3776,(R Z5200 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5279 u107 107) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u118 118),Z6578,(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2429,Z3868⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1472 u30 30),(R Z7512 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u57 Z2942 57),Z4330⟩,⟨⟨(R u76 Z575 76),(R Z5754 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,(R u100 Z1851 100),Z3321,(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R u80 Z808 80),Z6170,(R u80 Z808 80),(R u80 Z808 80)⟩,Z2171,Z3610,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5347 u90 90) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),Z6698,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2477 u16 16) u64 64),(R Z3967 u124 124)⟩,⟨⟨Z334,(R (R (R Z5557 u93 93) u107 107) u124 124),Z334,Z334⟩,⟨Z1586,Z7614,Z1586,Z1586⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4380 u38 38) u93 93) u102 102)⟩,⟨⟨Z629,(R (R Z5800 u107 107) u124 124),Z629,Z629⟩,(R u117 Z1914 117),Z3380,(R (R Z4702 u115 115) u124 124)⟩,⟨⟨Z873,(R Z6254 u28 28),Z873,Z873⟩,Z2212,Z3649,(R (R (R Z5109 u84 84) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),(R Z6922 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2570,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨(R u1 Z398 1),Z5609,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u80 Z1646 80),(R (R Z3092 u52 52) u64 64),(R Z4446 u114 114)⟩,⟨⟨Z705,Z5958,Z705,Z705⟩,(R u71 Z2019 71),Z3441,(R Z4971 u93 93)⟩,⟨⟨Z943,(R Z6409 u28 28),Z943,Z943⟩,Z2318,Z3729,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5455 u38 38) u102 102) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1364 u28 28),(R Z7253 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2849 u53 53) u56 56),(R Z4256 u90 90)⟩,⟨⟨(R u76 Z470 76),(R (R (R (R Z5719 u38 38) u102 102) u107 107) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R Z1734 u36 36) u38 38),Z3211,(R (R Z4549 u38 38) u102 102)⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z6038,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,(R u57 Z2089 57),Z3550,(R Z5012 u107 107)⟩,⟨⟨(R Z1070 u93 93),Z6510,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u126 Z2377 126),Z3789,(R (R Z5211 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5301 u114 114) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),Z6610,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2437,Z3876⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5534 u38 38) u93 93) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z7568 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u57 Z2948 57),Z4338⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5762 u114 114),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,(R u116 (R u100 Z1856 100) 116),Z3327,Z4624⟩,⟨⟨(R u1 Z823 1),Z6186,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2187,Z3615,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1171 71),(R Z6796 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u80 Z2484 80),(R Z4060 u90 90)⟩,⟨⟨(R u7 Z341 7),(R (R Z5570 u93 93) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1598,(R Z7751 u28 28),Z1598,Z1598⟩,Z3018,(R Z4390 u93 93)⟩,⟨⟨(R Z650 u93 93),(R (R Z5810 u107 107) u115 115),(R Z650 u93 93),(R Z650 u93 93)⟩,(R u7 Z1984 7),Z3386,(R Z4914 u84 84)⟩,⟨⟨Z882,Z6350,Z882,Z882⟩,Z2245,Z3665,(R (R (R Z5138 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5397 u90 90) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1239 57),Z7031,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2584 u52 52),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u65 Z424 65),(R (R Z5619 u107 107) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u1 Z1666 1),(R u62 (R u57 Z3125 57) 62),(R (R Z4516 u38 38) u102 102)⟩,⟨⟨(R u7 Z722 7),Z5974,(R u7 Z722 7),(R u7 Z722 7)⟩,Z2030,Z3500,(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R Z969 u115 115),Z6422,(R Z969 u115 115),(R Z969 u115 115)⟩,Z2336,Z3753,(R (R (R Z5181 u84 84) u114 114) u124 124)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5462 u38 38) u102 102) u124 124),Z268,Z268⟩,⟨Z1375,Z7309,Z1375,Z1375⟩,(R u120 (R u117 Z2855 117) 120),(R (R (R Z4272 u38 38) u90 90) u102 102)⟩,⟨⟨Z484,(R (R Z5725 u38 38) u102 102),Z484,Z484⟩,(R (R Z1763 u102 102) u114 114),(R Z3234 u64 64),(R Z4556 u107 107)⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z6078,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,(R u121 Z2117 121),Z3566,(R (R Z5023 u107 107) u114 114)⟩,⟨⟨Z1082,(R Z6534 u28 28),Z1082,Z1082⟩,(R u126 Z2390 126),Z3833,(R (R Z5236 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18462 ok18462)
