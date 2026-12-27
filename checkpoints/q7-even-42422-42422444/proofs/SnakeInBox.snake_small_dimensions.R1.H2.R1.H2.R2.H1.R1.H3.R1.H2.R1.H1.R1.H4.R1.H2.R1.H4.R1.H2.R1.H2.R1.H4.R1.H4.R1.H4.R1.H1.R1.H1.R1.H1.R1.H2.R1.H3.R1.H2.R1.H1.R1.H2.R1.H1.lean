import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s15817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008916274136907848) (lf 90117) (lf 90117)) (lf 12953460909) (lf 958549) (lf 1116976278525083672)) (node (node (lf 1433745) (lf 5460866824533992112136) (lf 1433745) (lf 1433745)) (lf 106115691323553) (lf 3293455) (lf 125356808634426)) (node (node (lf 1302559) (lf 7453223277486374420500) (lf 1302559) (lf 1302559)) (lf 53331750412361) (lf 3440987) (lf 102260621656104)) (node (lf 1333091880732508196) (lf 129757741613220) (lf 15301640199) (lf 112157300195380))) (node (node (node (lf 2483134469) (lf 1144024264971468872) (lf 2483134469) (lf 2483134469)) (lf 12752191654) (lf 1711434936395595868) (lf 8486511163792654336024)) (node (node (lf 5436088337) (lf 828752500516749320) (lf 5436088337) (lf 5436088337)) (lf 55531042054213) (lf 3227943) (lf 13422510152)) (node (node (lf 53330676293663) (lf 765696601867108374) (lf 53330676293663) (lf 53330676293663)) (lf 66526426865689) (lf 3408231) (lf 1117018059967332392)) (node (lf 24741897609229) (lf 61030211084387) (lf 1116994971498381370) (lf 864793390150582330))) (node (node (node (lf 40134926082057) (lf 9372062994310682837068) (lf 40134926082057) (lf 40134926082057)) (lf 104466222637210) (lf 17181958334) (lf 16643981352)) (node (node (lf 1245333) (lf 6051198665889813790732) (lf 1245333) (lf 1245333)) (lf 13490495625) (lf 3375413) (lf 15033172052)) (node (node (lf 2885984291) (lf 7453232287984164061210) (lf 2885984291) (lf 2885984291)) (lf 6241820749) (lf 3375481) (lf 918828887621337132)) (node (lf 1433647) (lf 13429720636300764741676) (lf 105563317338136) (lf 102261695660090))) (node (node (node (lf 1269899) (lf 1035953265466703962) (lf 1269899) (lf 1269899)) (lf 12953575583) (lf 3318163) (lf 13422362676)) (node (node (lf 48929945329673) (lf 738667310608580620) (lf 48929945329673) (lf 48929945329673)) (lf 1062970472097464516) (lf 3547567) (lf 139653010145376)) (node (node (lf 125355869642914) (lf 101166210547750) (lf 125355869642914) (lf 125355869642914)) (lf 17181712604) (lf 3359103) (lf 1116987273641803820)) (node (lf 12819226795) (lf 140203773452463) (lf 774702702281457688) (lf 1144019866924826688)))) (node (node (node (node (lf 286731) (lf 1117002666804412488) (lf 286731) (lf 286731)) (lf 3959857203) (lf 8523800679) (lf 864774698452910104)) (node (node (lf 1433759) (lf 666607513118081032) (lf 1433759) (lf 1433759)) (lf 141300197695665) (lf 3162391) (lf 109964048269376)) (node (node (lf 6375612447) (lf 765693306419363860) (lf 6375612447) (lf 6375612447)) (lf 12396644407632502259728) (lf 3342687) (lf 1008916274136809512)) (node (lf 58827831877675) (lf 1958119) (lf 868363) (lf 139646433132596))) (node (node (node (lf 10000343173) (lf 1144026463994544204) (lf 10000343173) (lf 10000343173)) (lf 16711622809) (lf 1941725) (lf 9372062965723380514840)) (node (node (lf 11879456909) (lf 828759097586614280) (lf 11879456909) (lf 11879456909)) (lf 125358017413317) (lf 3457321) (lf 13422641224)) (node (node (lf 123705863954585) (lf 87966836064278) (lf 123705863954585) (lf 123705863954585)) (lf 66526426767385) (lf 3391851) (lf 94563637559340)) (node (lf 103915460059277) (lf 61030076604459) (lf 139646433132555) (lf 8412616119798322495546))) (node (node (node (lf 79791760605869320014209030) (lf 123152416637012) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 12685107373) (lf 17249067233) (lf 109962706092076)) (node (node (lf 1252013892092182534) (lf 828743704692031500) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 99740291179273090748661770) (lf 3506485) (lf 16643981396)) (node (node (lf 11208532131) (lf 855768597904474138) (lf 11208532131) (lf 11208532131)) (lf 69825498701915) (lf 3473785) (lf 9150503889449974857772)) (node (lf 7449485359) (lf 15906676909) (lf 10201284632) (lf 8265042170506912530496))) (node (node (node (lf 95117487743109) (lf 1144040757645852762) (lf 95117487743109) (lf 95117487743109)) (lf 12819325103) (lf 3383707) (lf 15033172020)) (node (node (lf 101715094446217) (lf 882806691430170636) (lf 101715094446217) (lf 101715094446217)) (lf 1062970472097415308) (lf 3359055) (lf 139653278580836)) (node (node (lf 1368103) (lf 909834889216999492) (lf 1368103) (lf 1368103)) (lf 140752589652128) (lf 3506559) (lf 102261695397940)) (node (lf 16040583343) (lf 1958065) (lf 774702704428941336) (lf 1026926275271098432)))) (node (node (node (node (lf 1335429) (lf 109958277054536) (lf 1335429) (lf 1335429)) (lf 1387172460461703204) (lf 206716307144792) (lf 9150485864056349065240)) (node (node (lf 1187857) (lf 7231790284410349322248) (lf 1187857) (lf 1187857)) (lf 9445602264933595480224) (lf 3293463) (lf 123158187999296)) (node (node (lf 4228112407) (lf 101165002522644) (lf 4228112407) (lf 4228112407)) (lf 12544308436063486509076) (lf 3514795) (lf 7114227752)) (node (lf 102815948431523) (lf 1892581) (lf 126453166161960) (lf 136347495645236))) (node (node (node (lf 13221601413) (lf 1008918473831350348) (lf 13221601413) (lf 13221601413)) (lf 34638576115755) (lf 2089087) (lf 12885426216)) (node (node (lf 1543675923) (lf 7453367386077380771848) (lf 1543675923) (lf 1543675923)) (lf 1892553) (lf 3244331) (lf 13690945612)) (node (node (lf 123708011454617) (lf 909820588183601174) (lf 123708011454617) (lf 123708011454617)) (lf 104576584825608357357895706) (lf 3244397) (lf 7527109346167288709164)) (node (lf 103915460010125) (lf 109412288176132714901618730) (lf 123152416636939) (lf 8412634134196832010298))) (node (node (node (lf 109961364447364) (lf 125351439925332) (lf 109961364447364) (lf 109961364447364)) (lf 69823350956091) (lf 17249018049) (lf 123156845821996)) (node (node (lf 18143619768341) (lf 666609716033650700) (lf 18143619768341) (lf 18143619768341)) (lf 1679437) (lf 3440955) (lf 15435874394)) (node (node (lf 1351717) (lf 765702102512386084) (lf 1351717) (lf 1351717)) (lf 12913288357932668928030) (lf 3219847) (lf 1116987273641623596)) (node (lf 4228243495) (lf 69826438291535) (lf 10201415704) (lf 9150503900445091135552))) (node (node (node (lf 918813498284261508) (lf 9150621011627589025888) (lf 918813498284261508) (lf 918813498284261508)) (lf 17114325151) (lf 3293449) (lf 16643981364)) (node (node (lf 101165808427156) (lf 101165002047508) (lf 101165808427156) (lf 101165808427156)) (lf 7449747535) (lf 3342673) (lf 16643981418)) (node (node (lf 10847144907794593103878) (lf 12348801112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1876069) (lf 12482723847) (lf 105559156588596)) (node (lf 35737416605737) (lf 974947) (lf 8486276976612030644248) (lf 1116998268758081600)))) (node (node (node (node (lf 1409359877) (lf 8486529204579442917448) (lf 1409359877) (lf 1409359877)) (lf 12819308711) (lf 1007707) (lf 1035911484024717336)) (node (node (lf 2214731785) (lf 101164196741128) (lf 2214731785) (lf 2214731785)) (lf 1613893) (lf 3277083) (lf 136352327729216)) (node (node (lf 12819112095) (lf 7453367392674450538516) (lf 12819112095) (lf 12819112095)) (lf 66526963769429) (lf 3457381) (lf 139646433181736)) (node (lf 837765199679471754) (lf 2040037) (lf 125351036878859) (lf 1117018059967332404))) (node (node (node (lf 7231862348606289805445) (lf 9371972922318135263308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11585104751532957909018) (lf 14093884496544902398014) (lf 737320)) (node (node (lf 46732801122323) (lf 1071931485487562760) (lf 46732801122323) (lf 46732801122323)) (lf 44535120437257) (lf 3522861) (lf 13691076684)) (node (node (lf 1008911880453079184) (lf 107757508788246) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 6241869909) (lf 3482023) (lf 900814489111822380)) (node (lf 8707655931444491223180) (lf 7315742765) (lf 10200875032) (lf 102261695610938))) (node (node (node (lf 221195) (lf 139646433312852) (lf 221195) (lf 221195)) (lf 96114251527134608856825886) (lf 3162371) (lf 136350985551916)) (node (node (lf 48930482233367) (lf 882782497342144524) (lf 48930482233367) (lf 48930482233367)) (lf 42336231399437) (lf 3408193) (lf 125359358771296)) (node (node (lf 55528894341157) (lf 7453367401470543560740) (lf 55528894341157) (lf 55528894341157)) (lf 53332287299617) (lf 3441021) (lf 1008900881645305900)) (node (lf 11879702695) (lf 17114718439) (lf 83566373699608) (lf 105560230494272))) (node (node (node (lf 647199) (lf 1117018059967381604) (lf 647199) (lf 647199)) (lf 175926223028256) (lf 3162383) (lf 112162668904506)) (node (node (lf 10404368998033136959498) (lf 6493992585651732906004) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 12322920488879407095882) (lf 3490133) (lf 94565113888808)) (node (lf 26940786663461) (lf 13134604253569890156580) (lf 737287) (lf 1117002666804314164)) (node (lf 11215908654132681310224) (lf 811059) (lf 900803493190074392) (lf 918844281186779208))))) (node (node (node (node (node (lf 155653) (lf 1026930672914825288) (lf 155653) (lf 155653)) (lf 11879686289) (lf 958517) (lf 8486340027006813945880)) (node (node (lf 1695889) (lf 7231754255613330292744) (lf 1695889) (lf 1695889)) (lf 106115557171377) (lf 3326223) (lf 126456320278586)) (node (node (lf 2214846491) (lf 738671708118220820) (lf 2214846491) (lf 2214846491)) (lf 101553310987325458780586000) (lf 3473755) (lf 102261695397928)) (node (lf 1333088032240467976) (lf 1892455) (lf 15301640203) (lf 123151745450036))) (node (node (node (lf 2483200005) (lf 9372062992111659581512) (lf 2483200005) (lf 2483200005)) (lf 1556646) (lf 2105581) (lf 1008889886529028120)) (node (node (lf 5436219409) (lf 738665111585325064) (lf 5436219409) (lf 5436219409)) (lf 55531042086981) (lf 3260711) (lf 123158724870216)) (node (node (lf 53330676293657) (lf 855768595756695574) (lf 53330676293657) (lf 53330676293657)) (lf 66526963769417) (lf 3424615) (lf 139646433312808)) (node (lf 26941055082509) (lf 61030211084363) (lf 1117004865827602439) (lf 900822185693216826))) (node (node (node (lf 79790579942186610048679940) (lf 125351037190228) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 103366643761306) (lf 17114710206) (lf 17046683688)) (node (node (lf 1220740) (lf 6124985642184786214924) (lf 1220740) (lf 1220740)) (lf 1663051) (lf 3391797) (lf 15301640276)) (node (node (lf 6644080675) (lf 6494019610548032061466) (lf 6644080675) (lf 6644080675)) (lf 15101305037) (lf 3408249) (lf 8265060173910305767468)) (node (lf 3288719403) (lf 1941733) (lf 109961363914776) (lf 1026922976736215098))) (node (node (node (lf 1400971) (lf 125351439925338) (lf 1400971) (lf 1400971)) (lf 17114341567) (lf 3350935) (lf 13690830900)) (node (node (lf 48930482233353) (lf 765688908372852748) (lf 48930482233353) (lf 48930482233353)) (lf 990904631520952460) (lf 3227973) (lf 126459138850916)) (node (node (lf 1026915284114751620) (lf 91265371340838) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15101296800) (lf 3383707) (lf 1144008871808679980)) (node (lf 16040452267) (lf 1144045712428351662) (lf 6862963498122637312024) (lf 8486511185782886891584)))) (node (node (node (node (lf 286739) (lf 1144024264971288648) (lf 286739) (lf 286739)) (lf 3557187619) (lf 2039929) (lf 900803493995544600)) (node (node (lf 1695903) (lf 5903624711100845686792) (lf 1695903) (lf 1695903)) (lf 7121298999747529801888) (lf 3211543) (lf 112163071557696)) (node (node (lf 2080595991) (lf 792714904183635988) (lf 2080595991) (lf 2080595991)) (lf 48933972254741) (lf 3375457) (lf 112155823800360)) (node (lf 90067113590792198824411146) (lf 16040911015) (lf 16643981323) (lf 123151745499188))) (node (node (node (lf 11074084997) (lf 112157300310092) (lf 11074084997) (lf 11074084997)) (lf 136902151184537) (lf 1941693) (lf 11543085096)) (node (node (lf 10805715081) (lf 792708307113869320) (lf 10805715081) (lf 10805715081)) (lf 112163609419908) (lf 3522857) (lf 136352864600136)) (node (node (lf 123708011454623) (lf 765702099425329174) (lf 123708011454623) (lf 123708011454623)) (lf 52233044189211) (lf 3441003) (lf 94564040212524)) (node (lf 103915728511141) (lf 109412288176133265261609034) (lf 123154631229530) (lf 900822187169611834))) (node (node (node (lf 83572548509828) (lf 1117015860944044116) (lf 83572548509828) (lf 83572548509828)) (lf 12953559213) (lf 17249067201) (lf 112161729380396)) (node (node (lf 1252017190694215686) (lf 7010429357724455305228) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 113263389532298) (lf 3522869) (lf 17046683732)) (node (node (lf 11476967587) (lf 101165807894560) (lf 11476967587) (lf 11476967587)) (lf 69825498701903) (lf 3506553) (lf 9371864818334892130348)) (node (lf 3154468903) (lf 15906480301) (lf 123155503644696) (lf 9150485886046581620800))) (node (node (node (lf 112711552868493) (lf 139646433312858) (lf 112711552868493) (lf 112711552868493)) (lf 12819325087) (lf 3178761) (lf 15301640244)) (node (node (lf 101715631349897) (lf 909828289194442764) (lf 101715631349897) (lf 101715631349897)) (lf 1695823) (lf 3178833) (lf 15435907174)) (node (node (lf 56628003282983) (lf 107764488208452) (lf 56628003282983) (lf 56628003282983)) (lf 6913040483) (lf 3539327) (lf 1116994970222805044)) (node (lf 1450033) (lf 2105521) (lf 774702704831594520) (lf 9371972915721065496640)))) (node (node (node (node (lf 1335435) (lf 1008916274808094792) (lf 1335435) (lf 1335435)) (lf 1387172460461703188) (lf 17181909176) (lf 9371846792941266337816)) (node (node (lf 1140957193) (lf 666607517547266056) (lf 1140957193) (lf 1140957193)) (lf 9445602264933327044768) (lf 3326231) (lf 125357211287616)) (node (node (lf 6375596055) (lf 101165002588180) (lf 6375596055) (lf 6375596055)) (lf 12544308438262509764628) (lf 3375461) (lf 139646433132584)) (node (lf 783720904639398026) (lf 15504023753) (lf 9329000488) (lf 139646433181748))) (node (node (node (lf 11074183301) (lf 8486529206778466173004) (lf 11074183301) (lf 11074183301)) (lf 34638576050203) (lf 69826438225983) (lf 13422362664)) (node (node (lf 1812111379) (lf 882780299124572168) (lf 1812111379) (lf 1812111379)) (lf 15436726472) (lf 3260715) (lf 123158993305676)) (node (node (lf 864779649745617040) (lf 12348751894) (lf 864779649745617040) (lf 864779649745617040)) (lf 12765696388745191309338) (lf 3285391) (lf 837764095804915756)) (node (lf 130303739076749) (lf 1941613) (lf 125351439925259) (lf 918836585679126586))) (node (node (node (lf 109961364504713) (lf 1144039658134208596) (lf 109961364504713) (lf 109961364504713)) (lf 69823350956079) (lf 2105569) (lf 125355869110316)) (node (node (lf 13745439023113) (lf 666609716570521612) (lf 13745439023113) (lf 13745439023113)) (lf 44535388921925) (lf 3506491) (lf 868442)) (node (node (lf 29140078370853) (lf 828759099465662500) (lf 29140078370853) (lf 29140078370853)) (lf 1843297) (lf 3375485) (lf 1008900880974168108)) (node (lf 7449468967) (lf 13503516619794991923246) (lf 136349643374616) (lf 9371864829330008408128))) (node (node (node (lf 918828891648401546) (lf 9371981940512506298464) (lf 918828891648401546) (lf 918828891648401546)) (lf 9371810785588751483038) (lf 3326217) (lf 17046683700)) (node (node (lf 101165338624136) (lf 81369766215700) (lf 101165338624136) (lf 101165338624136)) (lf 6375989323) (lf 3391829) (lf 17046683754)) (node (node (lf 15503515811) (lf 130854232637528) (lf 15503515811) (lf 15503515811)) (lf 59930162274341) (lf 12482723851) (lf 109956800512052)) (node (lf 35737416572945) (lf 974899) (lf 774702705905336344) (lf 1144019866924957760)))) (node (node (node (node (lf 2483101701) (lf 1026930673317609544) (lf 2483101701) (lf 2483101701)) (lf 12752191654) (lf 1007675) (lf 83569997938712)) (node (node (lf 3288473609) (lf 74772696449032) (lf 3288473609) (lf 3288473609)) (lf 46734143692867) (lf 3211553) (lf 139650862661696)) (node (node (lf 12819095707) (lf 882786896194338836) (lf 12819095707) (lf 12819095707)) (lf 53332287332377) (lf 3506533) (lf 1035951066443415592)) (node (lf 1417261) (lf 1876169) (lf 136348770959412) (lf 1144040757645852724))) (node (node (node (lf 73735) (lf 9371981929517390020684) (lf 73735) (lf 73735)) (lf 11585104749883086422042) (lf 14093884496544365527102) (lf 15033172008)) (node (node (lf 46732801155093) (lf 666609712141336588) (lf 46732801155093) (lf 46732801155093)) (lf 48933703852041) (lf 3178801) (lf 136353133035596)) (node (node (lf 8265006124671624741008) (lf 111056043720726) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 6241869901) (lf 3359091) (lf 900814489514475564)) (node (lf 8707709976289488486540) (lf 7315693645) (lf 94568200896536) (lf 1144016568389894202))) (node (node (node (lf 352267) (lf 1144050653250650196) (lf 352267) (lf 352267)) (lf 12953575611) (lf 3195139) (lf 139649520484396)) (node (node (lf 48929945346057) (lf 909804095509020684) (lf 48929945346057) (lf 48929945346057)) (lf 59928820162629) (lf 3440961) (lf 126458870415456)) (node (node (lf 88255274414894044026257412) (lf 7453250308979743342630) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12986944728738600517712) (lf 3473789) (lf 9150593961442522431532)) (node (lf 12819243183) (lf 17114718415) (lf 1026904284635398168) (lf 1116998268757901376))) (node (node (node (lf 81605370723245044590002182) (lf 1144039658134257764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 175926222913568) (lf 3211535) (lf 12482936890)) (node (node (lf 85232590957989897410068490) (lf 828752501322055700) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1695947) (lf 3539285) (lf 1116987273641295912)) (node (lf 22542605918217) (lf 107598678076771388835266596) (lf 737291) (lf 1144024264971190324)) (node (lf 11879702701) (lf 13651140118578578866226) (lf 83568521281560) (lf 8486421118188385828936))))) (node (node (node (node (node (lf 286725) (lf 1035937872303784008) (lf 286725) (lf 286725)) (lf 12953460881) (lf 8523817079) (lf 7379562404179991855128)) (node (node (lf 1302667) (lf 7453115184498247565320) (lf 1302667) (lf 1302667)) (lf 106115557105825) (lf 3178773) (lf 12483117114)) (node (node (lf 2214846487) (lf 738671708655091732) (lf 2214846487) (lf 2214846487)) (lf 12396576851988690042896) (lf 3490139) (lf 1144016568389681192)) (node (lf 1333091880732491784) (lf 1612353545167495266) (lf 15435874315) (lf 126450682986548))) (node (node (node (lf 4630683653) (lf 1035940071327039564) (lf 4630683653) (lf 4630683653)) (lf 12953526425) (lf 2105565) (lf 9150593950447406153752)) (node (node (lf 9731940489) (lf 828753600028393480) (lf 9731940489) (lf 9731940489)) (lf 97926681079912863791333380) (lf 3309863) (lf 125357748158536)) (node (node (lf 53330676293649) (lf 909811792090447894) (lf 53330676293649) (lf 53330676293649)) (lf 53332287234073) (lf 3457383) (lf 900814488306352172)) (node (lf 11068532859376786243596) (lf 61030211084331) (lf 125351037141003) (lf 900822186095870010))) (node (node (node (lf 79791760533807327459983364) (lf 139646433181780) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 104466155389082) (lf 17249067257) (lf 11543150636)) (node (node (lf 10256524826167014998022) (lf 6272559594774731063308) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 58829979623499) (lf 3424565) (lf 15435874388)) (node (node (lf 2886000675) (lf 828755800259641370) (lf 2886000675) (lf 2886000675)) (lf 15034196172) (lf 3424633) (lf 8412634126500250615852)) (node (lf 3288719399) (lf 1941709) (lf 112160387203096) (lf 1144016568390074426))) (node (node (node (lf 1663115) (lf 1144039658134208602) (lf 1663115) (lf 1663115)) (lf 140200686117039) (lf 3449251) (lf 688180)) (node (node (lf 10330573015638421438472) (lf 792710505600253964) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1062962225558880396) (lf 3195211) (lf 15301689444)) (node (node (lf 125355399856260) (lf 792726998811541546) (lf 125355399856260) (lf 125355399856260)) (lf 140752589652128) (lf 3408255) (lf 900822184887795764)) (node (lf 12819226791) (lf 1958125) (lf 7379472332187444281368) (lf 1008911876761583680)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008916274136957000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3557187603) (lf 1693419988264583256) (lf 8265042148516679974936)) (node (node (lf 1695919) (lf 6051198663690790535176) (lf 1695919) (lf 1695919)) (lf 9445602264933595545776) (lf 3227927) (lf 12885590080)) (node (node (lf 4228112411) (lf 855785094202769428) (lf 4228112411) (lf 4228112411)) (lf 12544308438262711230532) (lf 3440993) (lf 112157300195368)) (node (lf 90068884478223274941366282) (lf 1892519) (lf 16644137080) (lf 125351037190196))) (node (node (node (lf 13221568645) (lf 1144026463994593356) (lf 13221568645) (lf 13221568645)) (lf 136352328261784) (lf 1810621) (lf 426024)) (node (node (lf 11879456905) (lf 101164197281800) (lf 11879456905) (lf 11879456905)) (lf 125357748953220) (lf 3162411) (lf 139651399532616)) (node (node (lf 106113677861009) (lf 792723697592205334) (lf 106113677861009) (lf 106113677861009)) (lf 52232909840411) (lf 3457387) (lf 94565113954348)) (node (lf 130304007577765) (lf 109412288176133265261609002) (lf 125351037190155) (lf 9150485882748046737466))) (node (node (node (lf 900803498022609028) (lf 1144037459110920276) (lf 900803498022609028) (lf 900803498022609028)) (lf 105565801365676) (lf 2105593) (lf 11543412780)) (node (node (lf 1252017190627065862) (lf 7231790286609372577804) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 113263389532298) (lf 3359035) (lf 15033172058)) (node (node (lf 11476983971) (lf 828753601907441700) (lf 11476983971) (lf 11476983971)) (lf 69825364451407) (lf 3539321) (lf 1008900880974118956)) (node (lf 4228243499) (lf 1957999) (lf 125354526933016) (lf 9371846814931498893376))) (node (node (node (lf 112711552835717) (lf 8486529217773582450784) (lf 112711552835717) (lf 112711552835717)) (lf 17114325179) (lf 3227913) (lf 15435874356)) (node (node (lf 828750302635262088) (lf 101164465651724) (lf 828750302635262088) (lf 828750302635262088)) (lf 5436465227) (lf 3211601) (lf 136354877866086)) (node (node (lf 10846892702916925472774) (lf 111063023091786) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 7181475939) (lf 327687) (lf 900825483422728244)) (node (lf 26941189365801) (lf 140753462198448) (lf 8264916047727113371672) (lf 1035933474525855808)))) (node (node (node (node (lf 10872766596) (lf 9150593976835685220424) (lf 10872766596) (lf 10872766596)) (lf 11363716796102272647188) (lf 1040507) (lf 918817892505059352)) (node (node (lf 2214731789) (lf 720650709317632008) (lf 2214731789) (lf 2214731789)) (lf 9445602263833815416992) (lf 3522841) (lf 126456722931776)) (node (node (lf 6375858207) (lf 101165002637332) (lf 6375858207) (lf 6375858207)) (lf 102762974726248130400518164) (lf 3391845) (lf 123151745499176)) (node (lf 837765199746654346) (lf 2040039) (lf 136348770959400) (lf 1035951066443415604))) (node (node (node (lf 13221666949) (lf 1026932872340865100) (lf 13221666949) (lf 13221666949)) (lf 32439015923739) (lf 14093884496544902529118) (lf 13690830888)) (node (node (lf 1812127763) (lf 909801896888844296) (lf 1812127763) (lf 1812127763)) (lf 1646665) (lf 3326251) (lf 125358016593996)) (node (node (lf 1008894837821472912) (lf 104459913379862) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1810525) (lf 3309935) (lf 8412580083304722071596)) (node (lf 6936768500368374268044) (lf 7315742821) (lf 1144039658134208523) (lf 1008908577555513402))) (node (node (node (lf 1138699) (lf 126450951569492) (lf 1138699) (lf 1138699)) (lf 69823350956063) (lf 2105537) (lf 126455380754476)) (node (node (lf 48929945346069) (lf 666609716973174796) (lf 48929945346069) (lf 48929945346069)) (lf 44535388921869) (lf 3277119) (lf 16643981402)) (node (node (lf 55528357437477) (lf 792723700276658212) (lf 55528357437477) (lf 55528357437477)) (lf 53332690018385) (lf 3391869) (lf 1026915279752085548)) (node (lf 7449600047) (lf 13503584176538449985582) (lf 139648178307096) (lf 1008911876090396736))) (node (node (node (lf 253963) (lf 9372063005305799114848) (lf 253963) (lf 253963)) (lf 1581121) (lf 3195149) (lf 105565599039546)) (node (node (lf 101165808427144) (lf 828750302298767380) (lf 101165808427144) (lf 101165808427144)) (lf 7449731147) (lf 3424597) (lf 139654620758136)) (node (lf 15503581351) (lf 13134604257418382426180) (lf 688135) (lf 109957203165236)) (node (lf 11215841098488869093392) (lf 1007715) (lf 9150359763266782461976) (lf 9372062987713613070400)))) (node (node (node (node (lf 4630585349) (lf 9150611991234194735176) (lf 4630585349) (lf 4630585349)) (lf 1556664) (lf 1007725) (lf 1116976278525345816)) (node (node (lf 5435957257) (lf 6272586614173472079880) (lf 5435957257) (lf 5435957257)) (lf 46734412161093) (lf 3227941) (lf 112163608428616)) (node (node (lf 1318945) (lf 882786896731209748) (lf 1318945) (lf 1318945)) (lf 66526426865737) (lf 3539301) (lf 123152416636968)) (node (lf 26941055131685) (lf 2040009) (lf 1026922976333217803) (lf 136347495776308))) (node (node (node (lf 188423) (lf 1117004865827848268) (lf 188423) (lf 188423)) (lf 105015911211163) (lf 17181958382) (lf 15301640232)) (node (node (lf 46732801122309) (lf 5682263784414951669772) (lf 46732801122309) (lf 46732801122309)) (lf 1646789) (lf 3211569) (lf 139651667968076)) (node (node (lf 1008911880453030032) (lf 6272613645666841002010) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 6510321749) (lf 3391859) (lf 8265042159511796252716)) (node (lf 8707709974640019669132) (lf 7315693613) (lf 10200973336) (lf 1026922976333479994))) (node (node (node (lf 614411) (lf 1026943867054456922) (lf 614411) (lf 614411)) (lf 140200686117051) (lf 3227907) (lf 12482723892)) (node (node (lf 18143619751945) (lf 76971182833676) (lf 18143619751945) (lf 18143619751945)) (lf 44535388872717) (lf 3506497) (lf 15033253984)) (node (node (lf 125905692565667) (lf 828759099599880230) (lf 125905692565667) (lf 125905692565667)) (lf 12986944728738600517664) (lf 3506557) (lf 1026915280154820652)) (node (lf 16040468655) (lf 17114718383) (lf 83569997578264) (lf 1144019866924777536))) (node (node (node (lf 1187979) (lf 1144040757645885542) (lf 1187979) (lf 1187979)) (lf 106115691389105) (lf 3244303) (lf 12482986042)) (node (node (lf 10604470410) (lf 7010501419716539875348) (lf 10604470410) (lf 10604470410)) (lf 16040714443) (lf 3359067) (lf 6040223784)) (node (lf 26940786663433) (lf 13134604257418382180388) (lf 15033171975) (lf 112156226453556)) (node (lf 12953460911) (lf 991349) (lf 1008889885857579032) (lf 9371864833728054919240))))) (node (node (node (node (node (lf 155659) (lf 109958277005384) (lf 155659) (lf 155659)) (lf 864788446912544912) (lf 8121147495) (lf 864774696976515096)) (node (node (lf 1433739) (lf 630578719991365640) (lf 1433739) (lf 1433739)) (lf 106115288670369) (lf 3227925) (lf 136351925076026)) (node (node (lf 4228128799) (lf 738671709057744916) (lf 4228128799) (lf 4228128799)) (lf 12396644407632502292496) (lf 3318163) (lf 105560230330408)) (node (lf 1400875) (lf 13208400242012121219110) (lf 868359) (lf 136347495596084))) (node (node (node (lf 9463472261) (lf 112157300260940) (lf 9463472261) (lf 9463472261)) (lf 16711688377) (lf 2105533) (lf 1026904285038542872)) (node (node (lf 10805715085) (lf 747672310840082440) (lf 10805715085) (lf 10805715085)) (lf 125907840311429) (lf 3408169) (lf 126457259802696)) (node (node (lf 10625756950164884619280) (lf 84668703784982) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 66526963769369) (lf 3359083) (lf 918828887084269612)) (node (lf 97318390292645) (lf 59930564976683) (lf 7114227723) (lf 8265042167208377647162))) (node (node (node (lf 79791760605864921497911300) (lf 1035951066443415636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12953559227) (lf 2105599) (lf 102266124582956)) (node (node (lf 10256524826167014998022) (lf 6493920523659648335884) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 50033081278531) (lf 3473717) (lf 868436)) (node (node (lf 3422904355) (lf 7453250302382673575962) (lf 3422904355) (lf 3422904355)) (lf 53332690034767) (lf 3449251) (lf 918828889097732140)) (node (lf 4228259887) (lf 1941677) (lf 10201235480) (lf 900825484228100160))) (node (node (node (lf 9887797105876965343236) (lf 1117019159478976602) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 140200686117023) (lf 3514795) (lf 737332)) (node (node (lf 101715631349909) (lf 792710506137124876) (lf 101715631349909) (lf 101715631349909)) (lf 1062970472097464460) (lf 3244363) (lf 136354743648356)) (node (node (lf 125355869642884) (lf 104465953390654) (lf 125355869642884) (lf 125355869642884)) (lf 17181712544) (lf 3441023) (lf 102260621656116)) (node (lf 16040452263) (lf 2105583) (lf 7527046284777389129752) (lf 9150593972437638709312)))) (node (node (node (node (lf 1138821) (lf 1026930672914874440) (lf 1138821) (lf 1138821)) (lf 29140480991253) (lf 206716307161204) (lf 900803495471939608)) (node (node (lf 927837191354318986) (lf 828743704423596040) (lf 927837191354318986) (lf 927837191354318986)) (lf 9445602264933595545760) (lf 3277079) (lf 12885639232)) (node (node (lf 6375596059) (lf 882806691967041556) (lf 6375596059) (lf 6375596059)) (lf 12544308438262711230484) (lf 3490145) (lf 126450682986536)) (node (lf 96218878664867) (lf 16040911015) (lf 17046683659) (lf 126450683035700))) (node (node (node (lf 11074117765) (lf 8412724216084984234060) (lf 11074117765) (lf 11074117765)) (lf 1531963) (lf 140753327849660) (lf 12482723880)) (node (node (lf 11879587985) (lf 855758701897170952) (lf 11879587985) (lf 11879587985)) (lf 1695945) (lf 3195179) (lf 13690896460)) (node (node (lf 123705863905425) (lf 90165859352598) (lf 123705863905425) (lf 123705863905425)) (lf 12765696389844770185290) (lf 3506539) (lf 1116987273641361452)) (node (lf 103915728511117) (lf 109412288167125515646877738) (lf 7114276875) (lf 918836584605384762))) (node (node (node (lf 109960827576452) (lf 1035953265466703956) (lf 109960827576452) (lf 109960827576452)) (lf 1564735) (lf 17249018081) (lf 11543461932)) (node (node (lf 1253401) (lf 7453151215494289850380) (lf 1253401) (lf 1253401)) (lf 13826089098) (lf 3391803) (lf 15301640282)) (node (node (lf 93469629776035) (lf 747687704002871332) (lf 93469629776035) (lf 93469629776035)) (lf 69825364451359) (lf 3187075) (lf 94565114216492)) (node (lf 7449468971) (lf 69826438324327) (lf 126454038577176) (lf 918839882737614912))) (node (node (node (lf 774698310208405636) (lf 1035951066711900256) (lf 774698310208405636) (lf 774698310208405636)) (lf 17114325167) (lf 3260681) (lf 868404)) (node (node (lf 87971199090824) (lf 720657306387398676) (lf 87971199090824) (lf 87971199090824)) (lf 6376005711) (lf 3244369) (lf 139653412798566)) (node (node (lf 88859811084653856798556166) (lf 12348751952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7181492323) (lf 327691) (lf 105558753935412)) (node (lf 35737416622121) (lf 1007735) (lf 8412490000317058220056) (lf 9371981922920320254016)))) (node (node (node (node (lf 872488965) (lf 9371954905720602493000) (lf 872488965) (lf 872488965)) (lf 1387172460461588500) (lf 1007723) (lf 1008889885857841176)) (node (node (lf 3288473613) (lf 738665108095549448) (lf 3288473613) (lf 3288473613)) (lf 5033730115) (lf 3195163) (lf 12885770304)) (node (node (lf 10805829787) (lf 1071957876316946452) (lf 10805829787) (lf 10805829787)) (lf 53332287332425) (lf 3424613) (lf 125351037190184)) (node (lf 837764100167843978) (lf 1892553) (lf 94565113888779) (lf 1117015860944044084))) (node (node (node (lf 13221798021) (lf 9150611993433217990732) (lf 13221798021) (lf 13221798021)) (lf 11585104751532957909034) (lf 14093884496544902529086) (lf 688168)) (node (node (lf 1220629) (lf 74773099642888) (lf 1220629) (lf 1220629)) (lf 48933703852101) (lf 3391789) (lf 126457528238156)) (node (node (lf 1008911880453079192) (lf 909834881834975254) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 6510321755) (lf 3342703) (lf 864785693569187884)) (node (lf 8707709976289488486564) (lf 7315742797) (lf 139646433312779) (lf 1035930175722389562))) (node (node (node (lf 106507) (lf 1144040757645852756) (lf 106507) (lf 106507)) (lf 11732417495893935505438) (lf 17248821441) (lf 11543593004)) (node (node (lf 18143619768329) (lf 8781316788803793485836) (lf 18143619768329) (lf 18143619768329)) (lf 59928551710789) (lf 3350935) (lf 17046683738)) (node (node (lf 55528894308389) (lf 101166076330020) (lf 55528894308389) (lf 55528894308389)) (lf 53332689952801) (lf 3416479) (lf 94565114265644)) (node (lf 11879702699) (lf 13503584176538181550126) (lf 774702701744554008) (lf 1035933474257272896))) (node (node (node (lf 385035) (lf 9150621013826612281444) (lf 385035) (lf 385035)) (lf 175926223028272) (lf 3244301) (lf 109963645616186)) (node (node (lf 1269787) (lf 720657310145576980) (lf 1269787) (lf 1269787)) (lf 7449862223) (lf 3473749) (lf 94564040146984)) (node (lf 126455515504802) (lf 13134604257418382426148) (lf 688139) (lf 1008916274136809524)) (node (lf 11215908654132681342992) (lf 1007667) (lf 837753097467363352) (lf 918844280784126024)))) (node (node (node (node (lf 1409392645) (lf 1035937872572366920) (lf 1409392645) (lf 1409392645)) (lf 1507494) (lf 893021) (lf 1143997876692221976)) (node (node (lf 3288604689) (lf 720650713075810312) (lf 3288604689) (lf 3288604689)) (lf 55530505183301) (lf 3162407) (lf 13422461000)) (node (node (lf 35736342749209) (lf 909808493958610964) (lf 35736342749209) (lf 35736342749209)) (lf 48933972287513) (lf 3359079) (lf 125351439925288)) (node (lf 26941055131661) (lf 136354878750920) (lf 102261695397899) (lf 139646433312820))) (node (node (node (lf 319495) (lf 1144026463994724428) (lf 319495) (lf 319495)) (lf 104466222637226) (lf 140754603065534) (lf 868392)) (node (node (lf 10182981044251920580612) (lf 5903624713299868942348) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1646729) (lf 3244337) (lf 737364)) (node (node (lf 2617548835) (lf 6272640667264605274138) (lf 2617548835) (lf 2617548835)) (lf 6510321741) (lf 3252619) (lf 9150485875051465343020)) (node (lf 8707709976289488437388) (lf 7315497005) (lf 102264782405656) (lf 1035930175722438714))) (node (node (node (lf 1155211) (lf 1035951066443415642) (lf 1155211) (lf 1155211)) (lf 12953575599) (lf 3252619) (lf 12885426228)) (node (node (lf 48930482233365) (lf 6272586616372495335436) (lf 48930482233365) (lf 48930482233365)) (lf 121509793800333) (lf 3522881) (lf 136354475212896)) (node (node (lf 125905692565637) (lf 792724799788285990) (lf 125905692565637) (lf 125905692565637)) (lf 12986944727638820388896) (lf 3539325) (lf 9150611975841031946284)) (node (lf 11745452199) (lf 140203773452495) (lf 1116976278524985368) (lf 1026926274868363328))) (node (node (node (lf 1302673) (lf 1144050653250650218) (lf 1302673) (lf 1302673)) (lf 106115691389089) (lf 3260687) (lf 123157785346106)) (node (node (lf 102265185853578) (lf 7231862348601457147924) (lf 102265185853578) (lf 102265185853578)) (lf 1958095) (lf 3391835) (lf 136347495333928)) (node (lf 26940786647049) (lf 15369543845) (lf 15033171979) (lf 1026932871938015284)) (node (lf 106114751766673) (lf 958565) (lf 1026904284635496472) (lf 109957203263560))))))
set_option maxRecDepth 524288 in
private def p15817 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x85610a83f906f527e61e1842e93db1134217453b89f214ea2afc3b50abd27ae279830c936f115c1b043af89d214b41d74989849e0902198c3490661260e27a830e92f71014206497983c209ca4a4c1fb13d924d6124842e86670ce4199492787ba023a491c9dd04f1239629684e88477082411d455f80ba016c2af456393aa10322afc36d075d109602f80a7011d043e0188070821b0434085810e821b0434491811312910436088810d022a249a087c10f021a24d2049c09d0126026c4724367804e01c21b1c367084a0d8a2aec0ad0ab700b44c44559815e04ca2abc089026515561ed843c8aa30af4159454f88921102239c47309e20c22294c1cb028a016c294449b866e1172243c1dd040d11d61b5837a824f049c0338475093511de24384768a8f082411b41b3836606c42174235846a260a29fc46d008d06e617f82b2836b06e421581b48a73112421e44a38a76143c1ad40cd8946123c06644b381ae270a12bc4b309aa095a238c2f708e114de04e89ea894b0bbc2524535882a25ea298c105136d148e20a8978808f00ec02340438076010a022c03b0089012601d80488763105c1d843af882e0eba1d6c41707590eae20b83aa86631064198432f88320cba1bcc3ff06f10dee1ff837a82db00fc0b6418d80b6063207cc05901f103ee02c80fa859301741644171807e05c20b7c03f02dd033601e80cc819300f406440cb807a032a033c05700cd085620182148427100c10942178806085a188c40106210c56200831486271004189430f88020c3a108c4030421103e1fe840e886b105421a4237883608da199c419066508ee20d823a8473106c11c441187fa1042186c401061910de20a84368877105421d437d87fe0df21bac3ff06e90dde1ff83768a2f151c29145118a8e145a270c5570a6112de2ab84b6801b14fc006449d8a7e1272243c53f090d11e62a7847888b3153c22c44df89c2137a265c4e1099512e627084b889571384255449589c21252287c5110a1d1416288850489f3144427c452d8a7214b2292c5390a49146629c851887f7158c1fd42f98ac60be2293c5630a4d147e2b1851e89af135c29b450989ae1422278c4d709e1141e283853488b7154422d44218abe108229dc55d084114c62aa842089d3156c210445d8ab210821fdc53b07f50f0629883c085f313a417c400d88ba003222dc45b0019116622c800c938702d401e89c280970294013804a939b100c4e6499b80c6266a0ccc0630331064e0318192832b018c0ca419780c6065a038c05f00e101be02f806e80e7017c03940fd80c203f24fbc24b036d0a4e1e581b685170a4c213828a93eb079c1c5c38b02ed27ce0a4816493e3078c1f1447f8056013a03dc47f00f513962a884e493df018c0eb808e859b019416649ed8406023a167c065059d27ae15c830288fb01ec23e846d008d120e241807a93c70d5c4f1447988f201ea29ec5570a7a0fea4f4c24f044526de06b809902fa071406244a586ae0c22238c43307ad031601d80c50a0e12940b6800b000a26da062c03b08e2124406245338076035c06544d58a6613524dfc00d00f626fc22d44e38a7e138a4f3c14b037511ee23d807a930f01ec4c3830293cb0a1c11649e380f60c244c3c98708f1062e02d818a93a30ff44e849e183e209ea4efc25104ed133e2ab84ce93bb151426d446388c613c24edc66f13b3174405d86c693af103c4eac4210a86155c2aa49d3898e12a629c84a888cf119c27c49d1880a103a27fc55709fd15162a385448903120403d44f38aae13ca4e7c4030412084a4e6c209042115862b18561135512be0c6807b137e12ba256c54f0959128629f84a088db14fc23640c7807a031a22fc03d08bd13362b184cc9367100c10889a9081d11d62a8847483eb26cc0fa498387f610844c1853a9397154425749c7807e271a231c07b08c6120a4e4c47d00f5271e0a2816e818b010c00180c4938b271403d448d8a7e12324e2c48d0a7e11f222fc07b08fa117c24680cc8913153c24449bb807a26ea24cc533093114a601f852900f5270e08580c4893f153c24f44978aa2125a4e0c06303c2052c0cc49bf8aa211ea294c529090126f603f8206937702d44dcc07b08fa117c24680c6936f031402189b58912153c235452982da118623084a482cf155c294416182c200440b349b380f612ec2a7847892f3101421b8979081911a621b856108d2154e2a9842081ff018407f497b880a25ea4d8c08b04e526be22383d9087d26864d084cc88cf119c2a549ad880e10324d5c4050871267e4cf84cc9353150c261c557098511962a2846509b609da4d3c1eb04ed089e22882270825269609182788873105421c44c5898a09e423284da934715844d0c5630981263e210898f098913d62a384f489fb158c27e499f8ac615024cec54709890f961f2842e9337077c0c9450d86b615142a3850c9333052c121499780ca0bec16749958492090a4c9c24b085d123e299848e9323108428b898f8a8e156209ec34305d104de09e807f026d26360448138931702b402749898582013a4c3c54f09d50b2e03282fb0595261621082770aaa155c26c49838ac6154a4c0c3fd081e0ddc2a185158aae14524bfc343085d25f620c833b058a0cca4bdc40f086e25e62a089778ac615824bac3fd06461042206c3fd0819) (q (ReplayFast.packedGroup 6 0x26ae1dc87548ac70ff42b146ef880a101c377483b880a101c41d4989876a0ee43294735876a1cd2280ca3d042d0cc6334833f0cc503de1a485010ace0cc44d580f7131126160f88984908b211419d882895d70cec3574ae98806138254ec3c715392b9657286be88cb11942074ae7880e275a286c50d12f52b9619b86c093232644524430f81760c3a56ec4cb15b92b8e18b82a1061920b619c83411059144628884da806f00dc1564ae1823a0d8a56fc3cf081210d256ec3f304212b6e19c833d0d992b6605d8a2e957f090c55f80fc8e6b0ee439a4ad786860d8228fc51f0a811e5618c8794934f093c4d34a1d9476085a2abc3190d4513ee0578557040d12562008a1c81cb13ec24a80e494ab0f3452a4acf86820edc5674ad5887a0f341d54ad3880e103a568c1eb079a0fb253bca7708411d161da87448e4f0ee41db8726959f0a8c1b6841714ff11742888a7e954304745504835848e096c1204747906a0ef41dd8746906b1d741df88348e8b0ee41db8744959b0e041cd82aa8d671acc357833f0d811ace1a0833d0d6500be0178070958b2b1428d4aab863228be5178aaa905f0edc1da882e95970edc1da86b49593055c4fd425d84ba245a563c4c9158b13e41894ac384da11021d7c3b7075d0bf617e83e295830ed42704abf84d608fa55ec269047d2aee20b836d076a2ae64c88376956f07a41f64ab5882e0db41da8a549567113c2174ab192920fb2521c41706de101c29e8a42934326842a3499f84a227444cf85469353273c4d489d0955f0bf41674aad86320c7440949a3934610da555c40d0a8613cc1874a6794ce104254dc415153529be2a18410933b138422e8543133a29bc207453b8a760c4a115c22b13b1243e487888e955302ec2ea43af86de0eba553c0bb0b812a960ab86e495470d2445a4aa188a60d9248bc447088115862b0840c922b0dbc1e783b0921b243448b843312292a7e08b808e953b08045424a9b89c22a662a189d0938b00f44e24a978176172a1d7c417075d28ae18b83190d550c5618a8a2b042d18061ff8600952b048c2de4a93829a077c0cc4601882e0ed454944d18c021342549c36d075d2a3e20a84050ac527564ea8410949f0afc07747698836105c3b44a4b862e0c643bc479f882a105c3cf46018a8a25ea04ac3190636180200fc095003d0d46177835094630ce45184a0f876a292a29ac1db141d0cc619b8330894b028425244b587fa14d20b1c03702c5112e2258a8e88a3111c5274027804e12d2115c22b08a108ee02c805b04752a4620a84e8951f098c21f4a8d82aa0ef44fd4a8b8a2a129a52cc14514b12a2601980c2950f0ce41a086b086cf02941b34163834e0dfc0a58162950b11541f64a83871206e24cdc14d13352a065408a830c8a055c3294a8382a605543354a818c5618f40ac862c809b00b4160804c94ff0eec1ba49eb86720c32093c543067227aa00fc01f024d29f6232841094f7111c2174a7984a222d2033c01f012a019a183c48309e20c1a233c467082129de265821694eb026c0be81c508f226e42358003008529ce51d837c938f072c4e348b58ac22742443c8b505b2221a538c339061d05960b289ce94df0fcc1094a6d86da0ed41bb4a6b86d60dd2528c45514a129a6261821691e7035c47949bb880a10d2085c10b1375299e2a18a6589860842520c157139911de520841080cf019c23b80be91bb0ef446e4a6381760c52455c17902f622aa4feca3b0421033606681708a1727f4285456b84ee137c2b54a61834e081a52fca2b139d254e0be817b12a505be1248240827f04fc0e9816e8a7f14fc27744e389c6139a52ec38d1425296e2238554890300f4089848094b3072c0b844b5814a013a1e9c18d096a135c1e94a3994720f4a491c9230821295e224836094ab13a429683aa93ff091c4ff4a538cd6173405d86c2802705dc009808e94a3091c2174a4f87b210f2523c3bb148d264e22b8992949b00a4028421585420c4427b84fb0a32132c10a4a4b854229261b68374945f0fcc5174a2984c628a2523c29f06e9291615089ea931f100c4c749398a3a12ac0c048dd82aa0df246cc93911ba0b4c46c493985aa0b6449c4a35868628d2521c543081d0a5609882949483150c26189ce946b0f1451a416589961534206400f80be003c031801302ca06f251fc05f00c606ec0da83c9143d28f61bb8a3b8a32131a512c24b00be018c1008a249473141c240498f931e273251bc5430986273251ac06500be0b9a519c36d06ed28c618d830e945f0c3c516c2131457132c27d4a2988961102513c44d082528961e381ba944713a428c8374944314b41d64a1f801e004c0b248e591ca0eb2266c41b0999286e10984cb1435260e4c1845c943b14ec186445188a2104a50dc54d081d28660ef814d02ed285e0ec8a12899b0ee40c48553099a08da50ac05b03861202509c14902ed0bce02e82f308f1032e06d80ca86a30d541a84a11881210da507c0af141b0464047490f92220ae4487419383ae064a2b0c5610a81282e16a82d31199282646980db11750f561d483d4940f018c0f0808e816b02c405a88bc937300f44dc41ff83fe092c1e5806b03752816046808302ee00440274a0385f60aca4e2c105138a032a500c99d09b527fe12d823e93fb25dc21a49fb86d60dda1bdc5110a55) (ReplayFast.packedGroup 6 0x8644644617857a2a0a308c4170f81182e308860b0f2e0ca41918616959b171c2e583190ba51f3621b84050f9923be06d80e101c623ba4cac2491329095e18c8690846308c412b491f8b76193405d86448f83106420d87c08a7f282c48d44ed89da247c16c88d089db0b7416988ce860b027429f830489cb0a5c16983050752030e27684e5059100d601a80c2860b0b4c1824ab582ae16e2556ca19142e06f21eac1cf07a926564ca811b047d2a3e094836294eb173c36280bb0cd929965548672949700b40274a49815a014a27ec3b709f928b61048a2c9487017c0318423084e06f2131c2630a9d27de1ff8ab493a7018c0308994937b274c4e649bb80c6018413682449347107c4934991867a1b0a4b9c67d067219ea4b8c67d066e19fa4b3c1bd015201c21fcca6507f20de24b2c3bb0bd9032605880c892c31ba40ab864292bb0fe4108494d877a25324abc06b037d254e1b58a22908f0ed44c84619908e0c9c30c462186320c8431049518d9202ec338494d82b217b2499c1911329249e0ab85ec91bf070c03d48a9880a0ef458044e3869226ea152c2970592138c15246ff83c6066237dc7210dfe056437d479982a605543cc4897912e038c49348979146036444b4877829a0e2a427c05b00b2237a34ac6db0b9e048c34a475b90da213c18c88768d371a6c37081230ba91d4650b83808beb0f1c4fb45ed8bda0fc457e45ed95fe103a182c2ed060910d620383cf086908c611885ed063217a212bc7510eb60c6c2fa4231864e0c843a641478462051c12b818a86db0db428c852d11520dda497c24b04022c3a3a3c3ff0e8d11f601d847c92530e342a8492781ae24ba479c24f0881239e04d804691c7028c13d4239841208e2470c41b04120fea454c8a502a2061c0db43ab876a0eaa452c3b5151d228656d8ae4913f0ed452447b3882a1eca238c44f08250b960ea847085c70b9421482e290930ae400e804487c30cec22e43db87c210fa133c3db124d09961338265011d201e556880706462122069c913115a034c499489b93fe096c0d38290898b082412884c4892b0ce424a476584a21d92433c087002907ee0de81bf03f606623f3c251134627323e2c20911351ece20d84170f89090e1df83b90f65068e03080630485068612887e6833f0f0c433419d833a259447381a112a906760cf819d0346238a0cfc8e1033e254244dc25104710d7e19e835e912701f40438206832b075c0ca47e3811a1f8a43ac1f1030921c604489bc8fc7020c10347b5823603fa3d3c7e30f4e0c743da47e386321f8a433c0111599208e41188f711e6224a42dc0c7000e11e2425c201037d208e068889b01ba24a2068c0d101a6227a40bc455040206dc148880183c206620c4c1890e5d1316262821083cb087c10e81e502ed1fd60f483e28fdf094413c47e78eee28044e647cb87fa183c1dc8a9a824f1f2c09347e592ce25c421989728c1b18344508953129906060a981808fc70c8c3d1479d82a627323b5c08100fe09ca0c4c76b03121e7239cc73d06321ce239fc73f0eb60c5c3a847e18102020c1f147d387fa290a306c7d31151182e306860b064e2002306c321063218323eec03f14e91e1e4b0895702f622b2308c7870c22292c42547db8fca0f3c3f147d382fe05e445247798fde1f843bc47cd88762844433834910e11f2e3e687d3053a1f723e4c20914cd189631287cb0fb60c5c3f346258c4a0c7418c87c88fdf208c42d831710e91f8618e8319102d049e3fa87ef0fba1f8409389ac915325744a988a8963b04641394b1b8452086a4d0c9cd04a22682422ca3713a120b641688448a03056428045e596360c7419085e496371ce419485e88c1f2c6c18e83210c1d2c6e40383290c352c6615089908c5318a418f882294e729cc1084b0182b22c021d5c36d07552c5e13689ae962b09b42a74b13882a105c42c44b989720692588c2a305421fe2587c455052113f620b833b09f92bf657e83768ac310142b04b0d878a0ba23b0c3bd076a1d824eac319067a0ffc4ea4b07888e10fa37bc1570ded2b6618d80bb1305142e285835c95770f144f64a8f86da0eb2209c2290825264620b8990897312e428e45d982aa1762519c9fd1465288620c841710c51d1e274836d14411d163a2874694f70ffc55d4a4b864a2022518c3cd16050b861fe8a8e85870b0c14c82e0945b02ec5168a3092fb086411f484d89c2159421a4831882a105c43f4815817628c23c0c14b03251d061908ad88e5b1cb41df83b70e9d1cb641383b90e811c9e39387810e591f5600882aa8eb3105c58347438eb20edc1dc87428eb320c41df87588f0f1e1c308479786320c74190860c8f0f0c6c18f88148ef32134191880a8c4b18943ea477783e209da3b9c7730ef21e5c18b87868ee71ddc52583230ee51dde3bb831d0f05189619187c68c23189430883170c391e061df878089fb154c27e897c8ec70f0c53d474b8ec60edc1dc874a8ec71d8c1df883e96170f0c4f6456b8ad610da584c15304212c1e20a841910d52c16136823e892b106424a4b03888a10f2580c9d115ff26042a183f914c92bf61f989fc95f7055c31f4af9878e24d257bc6e5077a195a57ac34915bd2bce0ac81570df52bc636f83370da92bbe1fe89d495db19a419b866693af0ff44eb46f782b21bda51ec3370c71))) (q (ReplayFast.packedGroup 6 0x77c46288d100b6038c46a401391a20e340ea838d00860bfc009401b807a220446388d10036230c0ec838d0611006e46888c7008601ec00d82f105da235c46781dd00ca023a00dc8c70036013c46281cb11a2027401e8881007601e402d89c90942296203cc07b009e23140a288c9118e006c02180790f82076c13e808f07d2081c03288d70336233c1d483d280f7013c46281cb007a2204468809d118e006c01d82eb05f60bfc46a88cf11ae02d41d4805b1471013e01e888100f623240bd88c111a20274463803b008627bc027816305f60bfc143827d119a235446788d7117e232c15c805d03a6041c277407b91a20274463801b008602644f7807b05d60bec17f88c111aa233c46b805d027e074c230810a8133234404e88c70036010c462805b0396271c25084610202026404782eb11aa042e24088ba8133231403285910132233a080c8c500b6027401e8881007607740ed88d711961f040b540998712235c1d4859280f72344463803d1102010c4f7816305f62334467801d05720c12027c1d714c1000600088be8037234403d83e911ae013c46183830132280c46782f5007a220404e810103ae081c0d388d5118205ec00d88d305760d542398046820302741f488d7009e230c1c180991406233c02e81d3007a220446283a911aa074446940c385ea0ae42724099856a013c461807b07d2235c0e982bd11a22334080804313de231401e8881003a234404e88d3009e230c178809900ca023c0ed8a090236011204cc8d105e2027401e88810086233c27680c3052e0ea41a98359059222fc273813b08da033c424407b809e230c1c1803d1102010c1f481fd0402235c46881d300f60ad415e88d3119a007408089ef011e231404c806501860a041ac88be82030bec46a88cf00ba038a03dc09d02e209d401e88810076280c46788d500ba2bf44658433022a01ec24184d509ae09641ea822f032a231204cc03d11020ad446888d3013a0bc408d80990215038e15e88cd11a60ad401e8881016a0402027c38303b200f4440830911a100f601e88d7057e2a0a01ec04f118e07241eb88bf1176041415f8a05118600f402e88cf14060e0c066403d91aa234404e82f1117600f402788c703920f5c45f8105140a230c1ab830705a2038c16588ce81c7013c46388d111760f5c45f80e311a5013e2ae88cd015a0f5c45f88d1057e013c4698359056e28141b18709059a230a184c30905fe07560ea80ca86130c240218012861302bc45f830391a200064648219117600044654005838a11b4250800482172b9445f400582fa042c002816c855f0bec46a832d119d040601d835505de027423c84eb0a6e040416882ca83ab2354469835511ae0534462801103aa0acc49482b5119a265c061c2f1119e13b408083a9052e030a0eac8d7118a073c02d809d01060bec15788cf07520744027888083a30d54178803b0576204c29c882110220c241a7846282e30bc446840018222035c0008533013a012602480448003044401e809d0002000c00d80c71182123450b838f11ae05ae17881d51391046e01f88c500b611ac3e08478821705f44734101813a233c27682ed0605038e06c805d05de027402181c5021603f445e40998132038c02240b5822622ea021c0b51102010c15a88d100fe234c52582b7119902d602188d100930aec469404391a2216c468810102d622fc02188cb023622ec05a88d5130e031c24984f10949010e468809d009222ec02188c311a202740e8817082d7234404e8043118604041eb81170232220445d88bd016a232c02c81d1141226e2050c877118d027604e80a108bd01261c1804911020afc04582b28093141c02188c303a205ac46584b300920e2a283c3830116141c2a888cc8a0f28244688043118600fc080884908d6122423c8007018e22ea024c9b5009112ce08c88bf01ae22ea248c09f0136117e45f83d711010e2e08c811b117e12cc45d423385de2342021ca050085032e1c68176808722ec22f81010112220450482330132234c065848f08de010c00d82e594ba2302119c8bf0232232c46a8117117a0224119817707160e0c46b89c30922141c1724233917e04644658117117a117c0a688c5048a08cc317445f940a2204504845e930f0364469445f82020224440838d1426286422f88c511ae016c0e788bb119208644c388d1117e216c04e8117016a26e21c5c0890715117e460817f08bd261e44080991196261c460817f118e0fa446b81d5071a2864462805b11aa0bdc4e2498781122972259c4b311790f5e15f83d688bf0fa446343d781562b6a051c8d705e2028c1c181c1117600f408881711186077c4628a150a0e0f5c21988d482e3044401e80cd1392117c250800b02e103360038009019914ce4da853290b70bbc46a44ef85de278a166c02b118205e446388c9015a014c07588bf007e00b44668a8311ae074c46888bb020a014c06788d30142261c15b835905e2233c17d84ef06060b4416644ef89de13ac246885a930f0bb402e80a1057e156c4668a0b1506235c50288c3007e074c46988bb06b20adc0828986940b0afc1c68a05056521de1f488d6839307040e181c503922314461887711ad2bf613e88c88ab304642ac4ae5850e2322023c09d008d2b6e02980eb11911f06465811111750f4e0e783d28f2f) (q (ReplayFast.packedGroup 6 0x248a219c3a90d820ea40d888a10192082420d86cd08222bbc2a184f313d6299c183c29902a20dcc00586d883630ea40d886a3063a1b020d8c31906461a7a0d4c40b0752182c0d881a90246102c1d4824b026e0ade116894a836306a406482090b92170c0d885cd0b8e25d4107c54314ce13cc0a881ef93d60a6400541b1956a299a0d4c3a9152e1b02064c2490cba092422f867d075219fc064867704920e6c34082b7076a1a12064c24908be18bc2b88573075219fc05e80b9060e033c216824b0cea10cc4b8842b12ea150c279830d05de0a6414e829b0d020e4433c86830d0a1f4c105820f001a116c258848b01920ba40cd81a9036206bc496892b03de062a22fc2490cf510ce12483a90cf60c6433f414d873217340a685bc81b3036444441db84e6076c55b43f584f227744e843df94ca1b2a1ebc31d0d110f5618385f687a7297c53843a9885a109c1b0438f92a2174a1c5c3190cc90dde34483170d210dd64bb8a10857308240ab82b886cb0944381418d874a06321acc943127a24fc490853111390d561cd8354860b04dc1828365076a0d642e64365818219bc13e89d911ed0d660608a5311ee048c34943558de20ed437343518fae0f3c3ec434f89a21f120efc1df12f50cb63f583b50fe50c261258698860f19ec05d85be860b1b641da86dc860709f436e42fb876e1bc217ac3b70cdd0bce128856085e30edc37241d38812074a0cac12303290bbe19e8ae285d708042fa42af878e0aba172c44902350b5e02b884e859b106c29e42c9878e205a15ec3c703f50ae61da8a32856f10644ea40d58496226a068c0d501a10abe125884a852f029c087428f87fa100c3c8428d88a62b5a13ec5d102461a5a0cac7ef13ba065212cca8d0a22278211ec09d047d08ce0b9814e840f10044c141f984da08720f4c3fd1535079e1e5893483bb07742298129025e099c21e41df93ba1fba0eec45303af0d0c1b2401b8496115400d41d5876a0ef439b41d386de0f3c1c341d187fe100440141c980b612ba0e3c25b043907060ab840309d2108428c84cb038107161de81590a2a130c0e0c95d06ed0656193897a82f728dc4bd4171867a100c56c416d81761a320b5c9cd042e02ec33d4163841229ca0a6c14d076a17420a6c5b902ae0e542e7844d080627ec28e851909be12ac26589cd042216fc1fb84e9066a2be42dd81f103021ddc0b489e8827f0ed458c413b86460c041a5850c82370f7c21e4113880e26ca088c8b305aa22c2085c8d9126d0416053807282030b4c16b84a280fb01f4042813881f711741fa837481c70eec1db887a81c31a6c09b894a81b70d2428540d782ae024410b402b80560142069c4b906ed03160ab82091365030e1e280b588a625fa051c3bb076a20aa050c3b50e8d027650c822280f70fd44c04049813201ec203885f135e026438a8099080e217c050809d0766026403d82710b5601241de8753088e296c55840a181321e2c04c840710be249c04ec39110b9026603d80490a71024651d8378806700cc01580f28093012403dc405080e21a44358391080a1e4c43284050e320ed41f98157146501e61e581bf085a2abc1734065859e0b9a027c3ef15dd012620383d90da1011e05d86688087188430c403d884610ac146403b848e0a3a00ec0d3003a23c40708898803b036c06a888e803708041464013916e22e421988ae80170f241c0400985de045423c400783d22832002c99705c5000e30589128003000400188c3038a074c0504003800622fc000803d11021e5c46581c70606231a001c001000a02bc0e488c68003013c00188c30f2e0002001c03d1102282400188bb0012001c08988d4800f001c46388bb007a1f74440400991760014048803d110201d40624007800622ec0028091007a220405788bf020a0312001c8bb000a024401e8881007605f40bd88c7118202bc46888bf01ae0414003847908d6002400189b8800f22ec00280af117e041401e888101ae001a004c005012200f402488808003232c00488c30002016c462814d000a02040654001917604440028091010200f4440803b08f211ac46880010016231c466804702fe0b92005c005010624a2000c005007a22040578000800f001446888bb012200f4440805b000e23140638163091e23342378848801305a41114005800a02d446a400591a2013c00d80131186071401e888102fa124400288cd003a0ae4023847d08d6002424f816c800b0194462806311a2013c00d80131186071401e8881092200ec02180051392017446782fb140e023c46581e30146017446782fb0aa1001603288c500c6234400d8043000a002c1598a07011e232c0f180a28017128401e88810076006c248804f0026230c0e282fb119e017423d849702fa235417984bb03f209d403288c5008601ec4658079086225e4117823d02da22f400582af01f501e600d801311860714248803d110200ec02782fb119e0174241850911a201e446a407b8036004c46181c5092200f4440803b009e0bec467805d0906142446a88d105fe235c219807986a2234a032c04f0036004c461803d110205f42488528800b00f4440801b0026230c15a8004808f007415c8046809f08cc46a4013809e234400981df118a079c46b808d0036124401e888112520e344668a030186233a027c0130382) (ReplayFast.packedGroup 6 0x394006810104921a1c104841b017e1bb4201842d084e04fc0a881b3139a1304378836f076e0fec35d84090dea296c032413f81ca00340b586e7027e13e40c6c00d01ca1b541d486df073628ac0f7416b827e13e4072800d07521b7c177816b0d5504fe26e85690992134c08080e50492003434382090422054409f82fb0d7504fe072800d07521b7c080813f0daa16341248687084e063437a8a5b0882093c13782710a8e023c4a4818700d606d20b5c0e5001a0d520a6c409069210e2090c5c3145a19da072c427082606c40d48427049204fc080820f01ca19ec2e381210986273c0b581570732294a090c12309b202cc09040e58492040409f81a90362083c1d4824b026e03040ef814d062e048c020881501760392107c62f0b7228b431b41df83be048c107831b017623da107c39d0d3d077e1ce85c2836304fc0d483a9084e0404125841303620e7435041b18d7e04dc06085c9024602ec0d841a98752092408086cd035219fa0d8c31f11ed06a621386c10352104c2e583d3063e0e7435141a988262a5a09fc24b0d1e092c34683a9049604fc0d4839d06ed06a60068308827f003412586990496092408084270cea104c55383d2820304041d48aed073a19843328401073219ac09f866e832b0e64335414387fe211a080c00d0ce10196216842b00c902fe05f800d072a1b5205fc00d075204041cb83950492003412580bf0d0e1aac364814309b215940c684510de90636213842b069209444ef8ad10875050e27982ef07221b9a090c67b0fde1b2a080c3950dbd02fe1ca8698812b1554159400d812a003405f89cf0996153408083a912ea1b0418e8410820717141dd85cc8203003404a81010752228455580bf0d3e273c265854d15a60e5c3624101812a02fc00683a9139e132c2a68ad30db60ea41cb86a281930ff44ce40bf8752092433f8249075225c404a800d017e0c6433d40bf849228bc33d407980f20fb2055c4070f1d02561d48669071629bc006866709e629c43324047815611fa006c3a9001a102c12580950ee602fc09b80470816092c32f85bd02460ada05fc0950752102c0068773016e10b421580bf023a03bc33380270cca198433489750a8613cc4f58299053a0ba433140bf801a0ea420587730192092c32f8669017e199a04ac00d0202025433341018752003408080470192092c3b785fb02460654193845b0f11025600681010b7a003420583a90202011c04a80c90496197c09180bf817e116c33940478f06011c2fe410187520034080838b0cd104061d4800d0cd2003408086670496003432f80c9001a02fc3394101816e0034125865f08b6047452740bd87fa211a006c24b001a1a34125800d0d1e0ea412b80bd0202054420881a90a850406125800d0752095c3e480c8817b003406483a9049602f412b86930c62055c3e440bd84960034346402384a20fd2006c00d0192106c0118637017a1b14203840f0a86130c4e6815707361b0a05ec3a911420e4c36181c101230ed436340238752003445080c900461b3431d80bd061604042a1840f07e2101c36d83930db2055c04889cc82030ea426189cd02ae0e6c36c40bd94de106c1fe84c309e613844e6830713d502ce26c88f31349008e01180b3084e23ca059c0bd0046003415a80c9033602cc31c856d0ade0c6419e820908360ff42088a6715de116c2a1854b0a9a048409284cf09e613fc28784df046e27ac13b81c306e604041a381f481670c6400680c9041202cc533815707361b3a059c319019208240598a6682030cbc1ad83a70202040a059c0bd0046003415a80c90412055c0598319067a106c2088aef0a86152c26784f309fe143c11b89eb065e0d6c16d83a702070bb415240b3863202dc20583a9049602cc09b822d129603e61ab896e8167109c22083190822116c2a6811d06ae137c0788277043205e44b140238752008c05986e106321b2a059c0c901660c6453c83490d7d02ce20280c904a20ea4450820907fa274420d85430a82133c2708977046e10dc1d286dc80470324104841b07fa0ea40cd8023016615f43708251080a077c179897b0a460d340bd834f0206150c2a6832b099e138416684df046e050c1d089df0386027c0e440b3882203241d48023017e08242a184c3139a1b2c1078960804708242bc857b0d9a1b5c12881df05e625ec1a5834f024204942a1854d01660b1c07c400d819208240d88433004602e4006818d04a2077c179897b06960d3c05f8121024a150c2a6805901f215e4163c4cf09be126411b88df13bd063635686d7031a1ba4107c20f082106a627981ee831b119c177400d804606c40648209001a1a8420885430a2a06340d442398d9e055c31c41a98da61f4c368418d8da6283c1c886ce801b008c05e80b903620ea445080c90412106c2088a6715de150c0a884cf09e608ec4f5829906e6063414d829d001a11440d4400d882205442a183fd0336101c3e9853d0286002c2c0800d078106a600586e2831b002c3524023886606c406486bf017e008c36540bf86920bca011c433036210442a684df0a86133c064820914ce008c2a083a90352228420d8aef0aee1a7c2ba86bf019e066c22d8121024a117c1278239046e09dc0598141038602fc24284ad08b211e40c682c7068e0c0417c445f884e110222dc42711e6)))) (q (q (ReplayFast.packedGroup 6 0x8940cf819700422a0c225402184ea115403980c106e2067448f8001120a242448580210282070c04b81f7097e12f424e89cb02b611dc0c544d589a227fc0c883c9048e096c269c1d9044513464ff825b1336088a25cc3c309720e0214ac225052912e61e18263047e043c157843984c61d6401a829909a210e441684b901e304c407844d184c61d6414c8225087220b425cc4d1080e10342a184f30971134653a8857145e1e6a21cc40512f6150c279843881e7182c01a822501e512c61d084b109a1074e4e8851f03a511a62348656815b02b40df44d183d22bbc20d870486570cac3c244bb852e002a25cc5d50ce6298c36544b3885a06fa258c635077e18aa257c33514ad0d4625a8a7d06a1129650c897c82e31f8c1f6407380e61f840b84439894a107c186872c864310e440583210c2511ce1b9831d0e590d5e18e89ea84870d5c121847285d32bbc174804285bb0b7453644ad932a03f2193c3271599129e0aa849084af0a8c12b417182e20fb2252c3fd0ac61034251c3e1150e151419742f3846a0bca1c3c36b070d128632683390c9d127e34c81230dbd08fe3f0823e89330ffc4a94497882a213224ac967036d122e24586c889270cf42e3449187fe2ae2103c419040d00a6014898a891b0c74179848c891f13b429f8918891b07a421c417f87860e020bec17f1156228c0be895482ff257c0bf894e834f020404481348033069c3c040178032005c000448b86721b52242c4a703090bce2e3832905e50cbe19786ae8907199c19c8664875718e419c8636858714540b3889f05860eaa18bc3170d851206203840507b911fe4a6865681f7103c2a185450a2a03ea031c06300be06f223ec3b915dd0cbe1db832e801f0f1c007447b876e1f3a23cc3b70f6111ce1db873088df009c2ae81be864f0c8419386c0862b278406e818482db2a9c0b6860684ef07ac1f4831504ed0a761a0829d061911b6090880a88d30edc325435784861cca03dc40311c101de1f7807a80eb01dc03a42c988920d5a0e6c41711c903ee1ff80fa81b70cdc06d40cd84960b22050c417014101ee20e807a80eb01d40664147839a051a233c41b131d04fe09f873e88c70c0c1da84618d26173409186d888bf2a54334445b88a62be209fc739027e0c8c3a6445988b20c8418e860488b3181c19487c688770a8414f861488730c74194861e8847108c21381b6886f0d042e2435586aa1b12219c6650682198a1f0c6c706821ae21c9c41507250f7642b831910e50f6e3ca878487a7075439a87e88783262457b43af882e1bca1d0c3a10c6d099613287f48377029c0dd43a78d9e0cec35a402f805e06da0ecca1903b10e9613783dd160d0e861a086348727105c39141d982ee07640db417b82a605ea1bbc74306321cb21b9c649077e1a72017c02f03750db6456891301ba252a1adc083011604e21abc27108810d561a086b6869f0f34583434d9432284c0db434b8dee1bf2134c26904d6023a1a3c82f0db90cbe16386be86570c8418e85f8846b0c7411a4007825e001a01dc25b00750c5e19c86ce8613273450089de860f1054234426184c2023a17bc23502021fda0fac2f703e90bee1da836c82cb0c840b2429588ae0a52179c2f30d3d0b76289852711490b66040898c8267020c045813285ab0b6416e82d505a623a216ec96905ba23aa088c111110e0b4c16e888485b323b44b682d912d5083e3da8440836709bc0d94171815201ca090c69f02420c1c35282f9088e104c0b84121860e0bec3558121060e0744352820f05f20c2218ac24f160d0c2616d845d0a8a26b458b86a6860f2c54090430182ce14820b8c2db0cc21a8c0b885c2846b0d0434e420f867a1a8a090c69f046a083c35084470cc21a8c2098120846b1a7c10786a50d4208d417dc5570d5508d611a82f9876a1aa20f0c1990dfe078421f4235867208d2107c2ef041d0bce19c86a085df0d0c52b423585b62bbc355420f8d3a1a7c10781d1046a0bbc567881085df0a8c1dd834105f20bbc1ca881e846b114440783411032206c1b78b03058a0edc16d8a54841f1a740e8820f101e1ffc5888341108e2042107c1d1067608d41dd820f10120bcc2288804841f11440e8844705460eec19d82fb041e0f3421e42fb85b6254c40f420f858a083a179c2db15cd08d619d82f303a20b6c40e881b076e0b1427e84511032101c1b78235075d0bce3d487ad0f4a1e8c151834107761eac162849505e627da17cc2a3058a28c410742f3879a14e43d342ef85b6254a174c40713ad0b6e20b86a8827b0f1409e42cd85021562088c1111105059605d8164858f10641f042b786d6035a152c3cb037d095e1dd836b14fd08fe22983ec82ff05fc4534213958e084c1fb853a846f107c18a421184e2245a107c89f06f60eaa0f7ca93036901860308a9e83bf092411f41b388920f6a085c8d90216236c16e893a83632a2401a838083530b7c087418d8ff62094150883282d70dac0ab8378827f0c7418c873c82030d0434f40e58d920d0435d40d3877a07c40aa80d2817f1d843af83b910f101961b58a46801b003407286c901ca0924006868708360ea4578810100ca02fc37381c10c8102fe03280e504920034343841b07522bc408080bf02a2263a05fc1010806039400683a904921a1c20d8af100ca117427a818c80cb) (q (ReplayFast.packedGroup 6 0x414243839d057e03142c68007011e078c00b82d501ce00242474017906e29ec41e4009819e0444049801702162af423580b101fe122408680c680030d8c146845306c2073c17f80c100e610b4214800107d206fc0dd839d072e0afc0f18a19084a04ac116801d04ad00061468363039e185c16583e9020a0e6c060807306a60e7415f838f018a000424788fb11f2240c483888d120223fc02b86410b461d24116827f013603640f688fd001213aa0e7c3e908a60d842168429051a0d8c1cd8161072e06ec0a582ff0dfe2c544f8410981821f941ef8912818b1bec062879915e61cba062c7210f321d7a059c42115ba275a04fc33d063602cc279830e804709440628023133e253425a88b508ca027c08481cf03e9095e30685de808b1d943b64017802e0112121c3e707c9072e20289d68373114c1a183c503720fb20e4c15908e9037e2018a7681b30bb4169853681a3208c47780d901a2037c44a40d991de036444541458bd6179c16285f2815b0f1c02580ad00a500fe01f81450396072211fc425037d08d6153801484370f240ae8380837706ec017420586020eb20fecac506f907e60ab8a7a83cb19bc0ab81e483ef0d2c37b81550e55079633781590df106b60d685d702ae17820f0c3ff0682095a0c9c3bd02b212420c6c371031a0a8c0c941ad82b21762045c3cb035a01ca044c08901160f8a0eec3bd094d071e18e83230d81070e1b88a8083730f34161406984960f2c1008068836f11fc33741a7947a18ea0cec2a106ad03ee4fd83750a250236039815112c901ce005808d0d6a01cc07d808d00160502039c08d00160e9c1fe819d03d2288403985530a4e0fc4046800b0dca069c374419d811a002c17840fb811a002c1d386d90d860c645108aee81930034126408d81f6023435986630d72105c1da814315de249c064830b0e150236046819d095e20b20cec08d01f6067458a86bc833b03ec35c83b5033a050a046c0fb036e107c0468432836f07a41da86b8833b19e433186af083603241858aee81f703ec19d83410d7d03ee0ce83bb124e03ec1518636834f0d4c2248049058a2b520cec66f0866050c151866481f70ff407d83f107de288a0cbc2f50efd064e14f8804831707a41ef80c882f710dc2e340c981920fbc1fb8a1a807b0dc401e4171946a07720a6c3bf08cd03ce1a080f282832b2c37240f387762ba2046c927074207a2034ca9d079a0bea01dc225007500f6151829f08d900b6151837c804307a4374400b872200b40068069028201a4016803d0042102c240840f0a9a137c005839b0c15002e0cf814d049e0e6c00683c90c4a09e4005811d006a11bc0774069805a067c00683c908a602341088b150a720784034408d833e00b400683c903b200f4010840b011a08b410d824f073611641908ae107e90236016800d0792067c01e8021029a0e6c127800b006a11bc077811d011a03cc13c83f509b61514207840710760edc43e40f387ae11ec3ec403d805a00340798141004200f40798137033e00b400683c903b2102c11680c10436093c07089131296148c53a83cf060503ce205803d004200b4006822d033e0f2407983a5042214e40fc819900d30af424a805f00d103ce016800d0792067c0ec8021011a03cc0b8813f801a0af402f813e82e30f2422989d30446093c53e81eb047e0fb417f8268809f09b411e403d805a0034027803d02830d143b1406980d2099a01ec04f0d6600f4016804f033e05341278140829b00341e484d2828310442a08977081605041db86bd0d6e0f3c3e641418dba1bcc375814d0da504fe005812780620052079c68b076e1a5a027c04f01e3296c1cd82b2809f0e6c046841f004210442a684df0a8613cc016819f001a0f24205800b08de0a6401a80ef023a04a414b80fd037e0af40f5816f04f6093c1868351024d00b6027802d08160c9c1cd86b3027e03ca027c02d07360ff407884730bca183c1798417011a013c2a78b1507e6101c12784cd0656180c3a087b681e303c41fe8411094603ca09fc37701e103d652d82b281e72bbc20c84170da503c639683730822150c23484f307720a7435c402d873600b2046c7590dde01ce1fe840f0946275a027c3fd081e275c2a283e1046a0cba01ec04f0ac60b841d7402d82fe00f401682aa807b00f401a802101de0d6c2a8403d88a60f0c0108551037205c2014c08d136100861cd840b004200a41c8860b044a01ca014c263007a0804010847301ea008401e840b00520f0c1028140805300a401ec03d0792092c0db8021081603c430580f3033e1bfc54e40f388ae0f2412581bf04b612ec14840f18792092c0df8367052a03cc005403d8816008426883fd01e21acc403860b0ee604fc3d3822504121334127828b007a04b40a0c3810ab603ca078c02108e603c407ac32103d2123417b40f188ae0a54098842d06d100a6112802880430e440104029826203c401480f4819b08940e3409793360882010c021040205fc21c802102f6050404b80cc82f70fa4225414182821f5401a8021040a07f4525817701da056e1408220828310e4010828305120d144fc40cd8f661acc17484b10e4e11a4121817b0e95025e01089ff03261f540bf4021872212e426a80210792092c0db8073044a067c06681a70331008626a802100e7067c0f240218786) (ReplayFast.packedGroup 6 0xb6c3ba81210e761fe4003800b077e20340a8833f0165046e1cd816100e503fe054809d84922c141368397013902a60788120814b103c2a184c3139a19f2047c1570e0101d607e883480bb048c360405b8736001c3054059845a030409b814502c501562c4805500ea023c09280a480ab01d4047805900ba02a42af852b0a5e151428289d1081e016c02a85a90666026202dc05d00b6228430040a98b4e023c05485b101fe10442a184ff00b2017419985ae81ff023c18c85a68153023c054854313a201542db40a9899e0d0c03a808f0cde02a44a6845b0b2d01d62c48075011e03fc295854513a2103c2da8407035903fe047807501fe16141c885b51532016402e84ff0b5a0ccc2d240ff80ba016c48a858e80eb03c407f858500ea150c0b384cf00ba016c2d981a506de09b41a783b081ff2c5c03a8543099e0e440d24075811e103c2038585162e023c20784070b0a03fc08d82330296032c047840f080e017402d8997126201d44ad414b811e103c203858504de05d4111411b82362a4c3da822282372a4c047840f080e016402e8997128201d449240ff81fe052c5498801044503fe223808f081e101c2c2805900ba016c08d820f059e251a02ac08f081e101c2c2854f0592295c58a81b305ca03fc06789c100a906b61c88584834b166411d859c815319bc11d859e814b29b41bd855e811f023c2bf80a50a0614b42c4855f000e160a052c57b00b201741998576811f16242bd805d066e162c02d86010732160a02ac27100aa023c02c805b05ae251421280a5015208641ac4035929a06941de8aed006a199a0d2c38b129a19a20d1c25f04c1064e4f381be82fb03f40bdc933002903e60d180f9002905ae22f865e82c70e3c47a4145893e174a081c15f002903c61c880f081b30364529891f02aa06f207cc14b095a2662018c2a9055a00c4152406f80de01c400682928107014c04182b2803b08b400e81ba818f107c2f64001800214e2004c2a10011005e05d8016815b0dac0c9406794b60844033404382060ed42e681631532130c0a2816b08160d4c056822d026e27442a0897701820e441cd860b0086252c07c8ade815b16e42de840b015a054442280c6815b092c100839b05d602b43058a9302f905ae2de85e3123e26a207bc3a301ed058e54c814509e6102c1a981630b9217a4118891f14e1058e08183b50b9a0e444e8854112ee16e42de8a990986058c0a8821714ea0f3c27185c882c709242058353073602b43058163045a1294100817c82c7102c06083530f0e010c0b481d282072a6420b83fd020505161fe83b9082e040e24984e0812707c40aa8092816302c43bb4065820601942e183c50bce0a7c1b88161035a0b2c154814512b101962e1810300ca0ea44f64065868610ec2f3891f0bd217ac0d284f70a3201941ca85f0820716e42e1816302d629241f485c306e20aa40bd843b018214e40ed83df082a040c0e041db923a224415d891a82d70f1c0c241638b720d0c22781e70b7e171c0ab89cd099213e426385190542058c0b5841f06260e5453a41cf82ae2b1c10b41c9876a072a0e2c51502ae0fe20dec637017618b20ddc60d0b7106a650e81a88357269c08341a9877a07220d2c339062506861ff8ace82e30b0423740b387fa02ca0b7c0070d4905b61bf81a9055d04be01580ac8257093c0ef41298cde105c560411184e22522087c3bb002d042609285ec809b055c0f881c50909011e0b6865e806b106457740198686079a003c36308a6000421e80470786001c229803500020fb400c842d07320134116812902120f0c0874109800e0e441bf8453078600041f6875104450136003837f006a114c1e1800107da0e443a88047009a04a400c842d0212043e55f81da8213001c1bf8453078600041f683910ea20882026c2cd0441011e2298035078600041f680070736011c1bf839902622a7414082870182110c084804d0d560e3c487404d866a0c843e585e4806b26dc22983c3006a0fb41cd8a82806b001c229801913f206ac057824d13f206ac3f18871112603f40884007873200d40988129025e0e441e18453000e00041f681eb06c20a3421680cf033e1bb40268381021e06f40fd80fd030e05bc127812b02e21bc41e786f482e305c420486f482e305c443f856b0fe105c61b783b7040a0e12095c83d10821f441e784090ad501361e1839b07da1f8c1c882b2800f00d422981710016110421e8a5b0b1a001a01ac12b13ca00d409584fb001a04ac229804d059a02bc22183c30736014c21780cf01820e3c084801d121a18a430e404d87d204aa01ac39b02fe04ac057804d050a0f0c229842f019e00d41c786ab1226244415d888e8257114c1e1812a830b114c095c00107d904960a88072822309a412240d9835a0362086c15105b9042e09288e306bd041e22383c507d904161b581dc81b317bc2ff81530bb5033e1a1807280871bb453a80431225031e1ea821681631444546409b82a6068202bc1f102a6107c2a1854d096e130c02b81a4812724e45464067874a023a02bcb09042e08340f884df09561ddc4f0818501ba041c033833d003d005e2008212801302ec11b821480032a0c30b836300022a3c2298361051a073c19a842d08520e6c097807305fe00240318949011e078c0dd400985960bfc0978131056a))) (q (q (ReplayFast.packedGroup 6 0x89c36a807301aa045c03a40a5844e1b5451486d7014a038c11386d5007a150c06382010f1a02f40dc866e817b089c36a8a2908661df41dd809c814b10140528151017a08e207dc35301c7089c36a8a2901c6228404e40ef883e10540e489aa81c7107c11386d514521b5c20a86d303920ee436780c70c9d03763678927034d02b605d86be8013055c00440a982aa21d2050c0e3107229b441f409387120e7a042c28705020872022c085072a1a9c16d8093015a066c0548409008a09d4354836f079e037435281d1076a02842a98497060e0fec08a8146808b02a420480ad012602141cc86a503a20dac07780fb0cde0ed40e68045060e061c09540fb810a18cc1cc86a503f21aa2077c0a9079e1aa2022c045060d02a604280ef01521dec201882101260b6c1da84e90a322b2431940ad8c66037435280ad0e4a024c16d8104815b02141cc809305b61a94056864881bb0e6404240938126198204fc41f142203ec2b5856702f2145c1c34093812619dc04283990d4a0824319841f1592055c4fe409381260cd4042844d15f21922049c661010a0e643528633151a1474265879d0cee02141cc86a5151a14742658155042e0cd404f8a510d1202c402682590126093c06e81691636170a077c3990d49027e330842b0852021404f80ef085202142158abb0d3903be080863307660b6c0e0409f96161a92042c6ab013e02140b783fd05b600f42a182f909c1021633086ab01de021435240ef800e027e45086ab013e0ff416d803d0a86138435483b90c91027e04f801d0d49027e35583fd05b600f42a2809f05f2117204fc6ab0cc202164d1863280f701ec3638371013e048404288a1054219bc31f822b039d027e027839d0de101ee03d86c6810b013c378407b809e1bc4222866f00f6104c4ec407b888a19bc1b888a1073a048415081cf0e3a1c1c04f84130bb9013e042807b1142013c20b80e115f619ba027c08500f60dc401e8543098603bc45083fd09c20ed41e0866f0c7e2904027868480f703c401e85410a8603bc04288a107fa1b94371841706de101c27089890cd601ec340804f8492013a077c0f1010a228451483fd007a150c2a684df01de1a4c372841709c22b2c4d783d9035503be01e8543010a22841fe812901de021445086c703f218da077c03d0a8613cc28a83970242067450786d281db00f42a188a107fa1384070c41d082e015433740c994b6041a04ac4a10906253418b408585de0212045c4830ed21382042c08b090601cc0a88085007a150c58a8727010d022e257807302a20214003874500a9021e1fe84e100aa1da2042ca29000e021400789bb019102161e38a5b059225240c24063837a16e2030c3b9161219ba01bca3f143e022c0314031806e00c202dc6850772191a02cc66f07721912021c8a1123e11f44ed401d81e2000e00e80c7000605740af839100860214043809504e6088a021c00302ba040a00ec00302ba057c4e98014800705fc1e480f1036200741e4824901fe05c41cc80c7004e0e6c003802900c208b402c805b01c2000c4ed894b06da171c0b58043152d018600380c701fe00741e48249004e018c0148171072203b411a8191094a053a014c24905b20d6c030813904d60902013c20312ad007607f813f07920e44078801d004e003455680c707360acc0148222804f06fc0da8427085a063c1f682fd05cd00760bf800d01fe0b7c063839b004e0e640788391079227e41f584231432088c4bc8119036203bc00e4107888e10fc08883ec81ff001c00680ff0792039207fc17f07920fac21381bf033e290c09340c7800e0f241258455018e03961a2842e818f0f241008a85018e01ac55782af06fe0b8a063c4550792092c2178a25018e080454281a302da086c4fa8222818f0f2410082ff150901c601786ff002201c40c940bd8402115412583c905d601cc157842f05be086c37f8a84816726f40c140ab8832126a051c33511422acc072409d807a150c1fe84e103d20eba01ec09d051a02ac05980a313a202740038411105a00f43fe8821034211b201ec31d1052216401e80bc8167028c04e800708222744352831d10a502ae1cb80a30dde103a051c001013b0274208840f080e27442058779072e0f7204ec411081e101c07888a1013a19a4360831d02420e5c436886f03f21c6a04ec8a101e21044207840713a2102c18c832308da0e5c3ad83db0e1e07e442a405581660fbc1fb89b280470154011409980aa26fa04ac86702ed023e218800b056a02361ca84450129002e36b800b00af1a841ce86d4801728a402b808f011a1dd409087a50ff2002c0038151101a0cfc23383b710210236046809907361e3204cc08d01320e6c3de4099824a2734265854d013201242074099811a082453383190736210a046c0990ece02343d7409988360264051810881331df41dd809d013210cc4eb409d8efa0eec19889d7072e02aa047c057023604841e2808f0ee21e343b483970f1e101c56985430a9a137c33783b513ae0cd416183cd04ee041a047c09d0f7a0e5c3df8407011e029204ec2090d9e18e41cb815702261b4202bc11b00ae0274090405781fe0b4408d826d135e015c0fb8b15006a1cac063894d14f61d5a02bc78d0eaa1f7c430886314421c5c20383b915a6015c4eb411b87361a8207fc0ff0236) (ReplayFast.packedGroup 6 0x20c202bc00315e10156001859a809f000c320404980061aea021c0030cb100f600185948073000c2d0403580061a62019c0030d0d00c600186f4805b000c338402980061b22012c26d122d008600186f0800b000c07880be80070094002803d0a86130c01088a1000600a4018879d02a6038410b80c7007a150c450839b008a071c016804313fe096c1128096806300140278025018e00f42a0897700420e440188008805b0ff402d84e08053009400280c7007a150c01088a1009e0ff43cf805909c100960148021000a013c001802d003a107c01e854d09be152c287854112ee150c27984c307360114004831d06ae29c4012829b0722016405c80310772018434b85870de61b74105810b0eee04ec1298255013100c632b865b0ca22bd432a402d800a0074014864d07721b1a014c04f013a2284010c007000b013c00280290042001418b40298052001432983b90dc900a60278029000a1ba2014c029000a1b92014c00d006200b401480c300e500a60a8804f018627442a18515000a0e9c0148086806300b422989d10a8a001422d8019066a033c004815100922b2c02a402d800a1b644e8854112ee1514002802d00621a04124800901ee138a018c00500621a4c1288aa3001100c64e88543099e130c002866b108a273c0a882eb030e151c127801b044a294a016c1e9000a2642014c005032e028442284790f85000e002863d005a00a41a9804f114200c4170863f0772000c3154031809e190a016c02906460e6c02240298052001431e4029800e18ea002c029007a150c28a803102a229b4002882700ee00f42a1800507fa0eec4b2802c805300c401e85430a2a05440148a6d000a1ae2018c073000b00c41fe803d0a8613cc00280450066092401a804f0186071c004819d0122291458984e0806b00c4019833508b62282019c03d0a86130c0198035139a055c2798005008a00240ce804f0e2600f42a18033006a130c01c89cd02ae18440e4863e807300cc01e8543098600d44e68157075500d601e854309e600140228009033a184402787b90f760ed44b981ca802b0f2c0df842700f1001601e85430066001405b803514d1001601a8031000a01b402f8033007a150c261851514da2734342801502f603f40c88994806b013c019803d0a8a0ff40ab83930c7e0ed41d5845c800b00e401a8371068600145274039807a150c0198b0d0532071428a889f0c7d00de03a85be806b00cc01e85430a2a00c401a834308b600e444f8299006e030a01cc4c313b629a44e781570e0500d60278033007a150c261854900620f2c01a8201150a01a41cb87e10112276c09a8a69139e24bc0ab825b0e0500d6205804f114200cc116818b026e03041b883b508c6276c47a4033806a19bc1da803d0a8a00cc00440358cde0ed4018834308b600d201bc13d035e06e201ac03d0a860ff4045403387fa02ac3344031836e00f42a18515038629b2016c43309c100a61dd802c800b001410f838d00650016019804f044a001403e82d9163a00a400880cb044500a6111817300290016112807d009e00c4014800500fe05f2018c8a107820272002c2250066039c075804f023a003401480a7015e0ac40188039000a0e340a882230012093c01e854d09be09e4076832d15460d1a019c8a1009e00f42a684df0a8225dc08e840b006a00340198037047a093c13c8009013a0cb455187db0f9900de01b803305b205dc027803305b22c74111403780660b6401a804f002200dc0a4822300ae2c7201bc03305b20d6c0278037006a0034450803d0a9a137c2a5850f023a01cc1e5806f04460d340f5827b00120274346832d0d220d2406e406f823214d411f4033806a0894066812d0066004410f8085143227cc03781ee8067089401a80d5006608940068073079601b40ec815b037d035600a8037806a003401b4035809e037c00480350dd20d2436c4035806a03541a4865a81bf013c01e854b0a1e0474071803501bd038e450803d0a96143c2a0897708161b641ae80dd0eb6214c21a86e481bf2284326865101bb0c641ae40d5806a194205ec3cb0686264a056c33915d502960748a4c812b10a4259408f82b206a203ac67b01761972024c3fd0efe065c163400b864a0112004c00b0daa023c238800880470a84022400b814a02f401e85430016013c36b8415011e0d4c02485790d9e1afc45480f30c9e1ac41a1845b004619f2005c08f0016120c03a8771009e1b5c047803d013a15341de83bb09be1cac3be8453068600643b38aa10fdd002600485c880af092407c400980120254047400b800e1e32004c66700ae002400588a90c9e023c1a980490d7e1d040b2833508b625ca02bc00900ad0296003808e8013002404783530cce1b540248329081a150c27980ad0d7e0c441508095800e1b3a004c3990d9e199c31c86bf063e0022047c667114202941cc86cf0c72055c04786d7082a035404a80de81ab035405685c8811f023c05240d5814a113420940bd80ea1a3a052c6d5051e00f42a180a5003a03c43ac88a109c21b4c1dc864e814b199c02780a5083e0372052c759007a150c14784e10d9e02561da86d280eb03ec3668007014a01d411386d514521b5c0778095013902963338075044e1b5451486d7000e1d5c454886280eb038c22b80a5003202940718457106a)) (q (ReplayFast.packedGroup 6 0x30401886d90d8601a418d88f68003002c01480010022001c0028a530d861ba4001801700121a04128803b139d002602b83c70d860924004801900de0504103400b805200142e64007800a00a43298027003d001600380130022002c00284150d5e0eec0e080ad0011002e0038636800b001c31b8007009e004c00184090022055c3f3800500ae19ec01385c700320024360800d01b6006c0054005800e009c0024013800e000436540078022005400080271552000c2048415004e004400a80bb0026055c02180070fce078401b85c504920f2c05a88a114f6276200ac0110026006c1b5802301ad004e00880270b7202ec00b8015083e006c0118a6b0a3613e400940178036003a00ac011004e16e400086430036000c204836b0046003c53184f70a4a0e12009c02306210046316801d0022000433940118036009401980270b7a005400880170e521e140098a8c802f004400d80270b7a005401980230c8a2374009ca8b01510046012866d003600443328023028619ba008c003081200cc0088251013d004602b833515f21972003c01f123d001600f864c8007006c1e7863f005200141e7866f0006001c1b5801100ba00d428080bb009d001e0b080070cdd004600a866f009a195a002c3cf004e1742001c3cf004e17441e7863f000a000c1e78016800b00441e78057000a00540094005882a00f400283648023009c02b805100a6012c0158a49002202040da809515f20662009c003079a004c00783cf0d8d005e1c18017005a1b1a00bc0270105000e1e7824f0c7e000c00d80290cde009c00b81610072001c01780350042013a003c01510a21d7400780bb02a6241400388a2805f0dac058802f0e9d00e6020803f0c4d005e014866f004e005c313861b0046276c15b4017805219bc00b87c30f720dac017c0230176035a00bc027049204bc01383830182034403382b2800710c4117805b079e18fc127866f004e0e0c014801b00a6000c0178039002e00fe05885f28007006c01483cf0c7e19bc1e8800300aa0dac0ab89cd098e146402383788007066c01380290cde00fc313800302ae188c02f84c4807f066c0148015154a0c244d084c5016607cc08f803e802f19bc0b081e5112e1312002c0290e3e19bc01385b9078e24d419a80050e221c34011800f002e0064030402d802a00b2023c01b0046013a003c0a5000d009e02c8006803f011c00f819b018200a400d80270c6e003c0b08a811209009e0cd802902c2006c0238027003e03040f88015150223e4524888c808f006c2e385b90b7a007c0148153042e131c28c85cd00462372013c0430092007c01981530036085c26484f9009e003c5388008803f011c0128a750052007c03181f10336294c06c8a8d0a3a137c2558314803f018c000802907be294c20a80b104b204141b585c704aa124c06981e1003d00860118026801b008400640478042011a017c021005d00e6010803880cb008434a400380ca000a034c02108c1019e010813280c30084182405f804209f202ec02103a9016e010876a80b308a40014057889a000a02ac0210fd1013e010868c80930084318404580421a4a021c0210b8101060108608807b0084383403580421cda019c0210cbd002e007800b0d8100c60108136805b003c45740298732000a012c395000500861138002803b0654001401b873a000a006c68d00ba171a003ca27000500161dd80050931000e016804f0042006c00181530085000e0018021003600f4450801d08ce00ca001c04f000e0094014802d003a001c0018021001a085c2638519159201b41cb805f004607f2010c035004200b40218001006200f402440218002011200ec01d00060ed4010401d803a0102024c0330136013a022c01d00b2017c0018021076a00b40e0804e807b134401e404180420ee4021403d805a010c01a804f000200c401e824f044605a40f8840300be00841dc8a910952060201ec4150806017c4c283b9004100ee1ba84c0805f21ec3ae87c30fd2026c38f40278176023a006c22700b6115c098803b044e013c22b805b0262075c006804300be00b4024803302a60532012c00302ae00b200ac0410089003e18f8044801b089c00d4005853e0112000c00d000203c42288447073a01b40018005087e112c1278043006a02c40274005800200542238243000a2b0c1264005873a008400080f1000601a41e682dd002a090c228806d000a27ec28e84cb048e003c0304015800203c419a800d073a00ba007c9cd0065003622880f480030074006800100aa000c01e805714f6054401283e9002a01ac007402580aa007401283c7004e0322006c001078e111c00680e480ab0e74046403d803a000403d86e480730f4c38387370fda1e845648a3b0f39003e006800f00cd009e01c80210006009c02a402f800601a453d8020804f0ae401e401b803608040638455078e024c1f6401b8042031c001824b040211541e3802f07da0f3400d81ff00e2009a00dc01b040211541e382ff07d9006e1cb802f040211541e383ed144a099400d892f017a089409a8a29011100be0178a9c80e3061c086402f872e00bc51487e0805f0e5c17f8201078e092c038802f04ba27c2001c0030dcd01be00180a280db000c376406980060312030c0030311017e001848a80b7000c1c740598006) (ReplayFast.packedGroup 2 0x6c0148027000a000c0088001004a1b141aa818d0d6e29d4087400580020012001c0010006001601286e2800700941468027114200043628023002229d4060803100ca073c47b800f0b710006000800500520112000c0270002002c014800514a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15817 : (runProg 6 (evenMask 217) (s15817,get4 s15817 0) p15817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h75 h78 h84 h90 h91 h104 h107 h108 h111 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R (R (R (R u107 (R Z2238 u75 75) 107) u108 108) u111 111) u123 123)
  have u99 := (R (R (R (R u107 (R Z2240 u75 75) 107) u108 108) u111 111) u123 123)
  have u122 := (R u121 (R u105 Z2952 105) 121)
  have u125 := (R u121 (R u105 Z2959 105) 121)
  have u113 := (R u121 (R u105 Z2961 105) 121)
  have u89 := (R u121 (R u105 Z2963 105) 121)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u97 := (R u105 (R u99 (R u65 Z1700 65) 99) 105)
  have u35 := (R u99 Z1765 99)
  have u41 := (R u105 Z2083 105)
  have u106 := (R u121 (R u107 (R u105 Z2112 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2121 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2125 105) 107) 121)
  have good : Claims4 f s15817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5665 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u120 Z1223 120),(R u62 (R u57 Z2971 57) 62),(R Z4797 u90 90)⟩,⟨⟨(R u71 Z321 71),Z6713,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1640,Z3388,(R (R Z4973 u14 14) u78 78)⟩,⟨⟨Z705,Z7089,Z705,Z705⟩,Z2035,Z3737,(R (R Z5107 u84 84) u109 109)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2611 u113 113) u122 122),(R (R Z4097 u14 14) u78 78),(R (R Z5369 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5704 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4884⟩,⟨⟨(R u7 Z343 7),(R Z6796 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1726,Z3501,(R (R (R Z4994 u14 14) u78 78) u109 109)⟩,⟨⟨Z768,(R Z7176 u75 75),Z768,Z768⟩,Z2258,Z3786,(R Z5181 u84 84)⟩,⟨Z1082,Z2720,Z4416,(R Z5517 u117 117)⟩⟩,⟨⟨⟨Z161,Z5752,Z161,Z161⟩,(R (R Z1496 u89 89) u125 125),(R (R (R Z3260 u111 111) u123 123) u125 125),(R (R (R Z4919 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R (R (R Z489 u73 73) u78 78) u90 90) u106 106),Z6887,(R (R (R (R Z489 u73 73) u78 78) u90 90) u106 106),(R (R (R (R Z489 u73 73) u78 78) u90 90) u106 106)⟩,(R u116 Z1860 116),Z3563,(R (R (R Z5014 u14 14) u78 78) u106 106)⟩,⟨⟨(R u1 Z817 1),Z7326,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u62 Z2365 62),Z3858,(R Z5258 u106 106)⟩,⟨Z1129,(R Z2795 u56 56),(R (R Z4738 u14 14) u78 78),(R (R Z5562 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5823 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u91 Z1585 91),Z3326,(R (R (R Z4940 u14 14) u78 78) u90 90)⟩,⟨⟨Z561,(R Z6955 u108 108),Z561,Z561⟩,(R Z1971 u104 104),Z3620,(R (R Z5041 u14 14) u78 78)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7593 u28 28) u108 108),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R (R Z2501 u104 104) u108 108) u111 111),Z3880,(R Z5308 u117 117)⟩,⟨(R u71 Z1169 71),Z2869,(R Z4768 u90 90),(R Z5631 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5670 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u57 Z1242 57),(R u57 Z3029 57),(R Z4834 u117 117)⟩,⟨⟨(R u71 Z330 71),(R Z6731 u75 75),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1650,Z3422,(R (R Z4979 u14 14) u78 78)⟩,⟨⟨(R u7 Z714 7),(R Z7114 u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2055 u56 56),Z3757,(R Z5131 u84 84)⟩,⟨Z1032,(R u116 (R u99 Z2645 99) 116),(R (R (R Z4107 u14 14) u78 78) u117 117),(R (R Z5381 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5716 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z1430 91),(R u126 Z3207 126),Z4903⟩,⟨⟨(R u71 Z363 71),(R Z6829 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1759 u97 97) u106 106),Z3512,(R (R (R Z4998 u14 14) u78 78) u117 117)⟩,⟨⟨Z791,(R (R Z7198 u75 75) u108 108),Z791,Z791⟩,Z2262,Z3803,(R (R Z5198 u90 90) u106 106)⟩,⟨Z1110,Z2735,(R Z4587 u106 106),Z5526⟩⟩,⟨⟨⟨Z166,(R (R Z5770 u106 106) u117 117),Z166,Z166⟩,(R u126 Z1535 126),(R u126 Z3293 126),(R (R Z4925 u14 14) u78 78)⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z6891 u28 28),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,Z1894,Z3569,(R (R (R Z5019 u14 14) u78 78) u106 106)⟩,⟨⟨(R u65 Z840 65),(R Z7367 u111 111),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2404,Z3862,Z5266⟩,⟨(R u7 Z1139 7),(R u126 Z2816 126),(R (R (R Z4743 u14 14) u78 78) u109 109),Z5591⟩⟩,⟨⟨⟨Z285,(R Z5831 u109 109),Z285,Z285⟩,(R u91 Z1590 91),Z3341,(R (R (R Z4945 u14 14) u78 78) u90 90)⟩,⟨⟨Z586,(R Z6993 u28 28),Z586,Z586⟩,(R Z1976 u104 104),Z3680,(R (R Z5046 u14 14) u78 78)⟩,⟨⟨Z917,(R Z7742 u28 28),Z917,Z917⟩,(R (R Z2506 u104 104) u108 108),Z3885,(R (R Z5336 u90 90) u117 117)⟩,⟨(R u71 Z1175 71),(R u120 (R u116 Z2911 116) 120),(R Z4774 u106 106),(R Z5639 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5683 u109 109) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1310 u28 28) u30 30),(R (R (R Z3097 u28 28) u52 52) u64 64),Z4847⟩,⟨⟨Z334,Z6740,Z334,Z334⟩,Z1656,Z3428,(R (R Z4984 u14 14) u78 78)⟩,⟨⟨(R u7 Z722 7),(R (R Z7132 u28 28) u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2160 u41 41),Z3763,(R (R (R Z5153 u84 84) u106 106) u117 117)⟩,⟨Z1054,(R u120 (R u116 Z2693 116) 120),(R Z4172 u84 84),(R (R Z5395 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5734 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1458,Z3211,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩,⟨⟨(R u1 Z389 1),Z6857,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u107 (R u99 Z1799 99) 107),Z3521,(R (R (R Z5004 u14 14) u78 78) u109 109)⟩,⟨⟨Z803,(R Z7232 u75 75),Z803,Z803⟩,Z2319,Z3813,Z5224⟩,⟨Z1119,Z2745,(R Z4659 u117 117),Z5536⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z5775 u106 106) u117 117),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,Z1557,(R u126 Z3303 126),(R (R Z4930 u14 14) u78 78)⟩,⟨⟨Z547,(R Z6896 u104 104),Z547,Z547⟩,Z1924,Z3593,(R (R (R Z5031 u14 14) u78 78) u109 109)⟩,⟨⟨Z864,(R Z7508 u108 108),Z864,Z864⟩,(R Z2426 u43 43),Z3868,(R Z5275 u106 106)⟩,⟨(R u7 Z1146 7),Z2842,(R (R (R Z4747 u14 14) u78 78) u117 117),Z5606⟩⟩,⟨⟨⟨(R Z295 u78 78),Z5845,(R Z295 u78 78),(R Z295 u78 78)⟩,(R u91 Z1598 91),Z3357,(R (R (R Z4950 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z7043 u28 28) u75 75),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,(R u7 Z1987 7),Z3696,(R (R (R Z5052 u14 14) u78 78) u117 117)⟩,⟨⟨(R Z943 u27 27),(R (R (R Z7763 u28 28) u108 108) u111 111),(R Z943 u27 27),(R Z943 u27 27)⟩,Z2560,(R (R Z4065 u14 14) u78 78),(R (R Z5344 u90 90) u109 109)⟩,⟨Z1193,(R u57 Z2939 57),Z4779,(R Z5648 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5693,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z1372 91),(R u62 (R u57 Z3130 57) 62),(R Z4863 u106 106)⟩,⟨⟨(R u7 Z339 7),(R (R Z6754 u28 28) u75 75),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1712,Z3446,(R (R Z4989 u14 14) u78 78)⟩,⟨⟨(R u71 Z739 71),Z7146,(R u71 Z739 71),(R u71 Z739 71)⟩,Z2254,Z3780,(R (R Z5171 u84 84) u109 109)⟩,⟨(R Z1075 u117 117),(R u120 (R u116 Z2703 116) 120),(R Z4291 u90 90),(R Z5406 u90 90)⟩⟩,⟨⟨⟨Z87,Z5742,Z87,Z87⟩,(R Z1470 u30 30),(R Z3234 u64 64),(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109)⟩,⟨⟨Z450,(R Z6880 u108 108),Z450,Z450⟩,Z1831,Z3534,(R (R (R Z5008 u14 14) u78 78) u117 117)⟩,⟨⟨(R Z808 u78 78),(R (R Z7267 u75 75) u104 104),(R Z808 u78 78),(R Z808 u78 78)⟩,(R u62 Z2354 62),Z3830,(R Z5248 u106 106)⟩,⟨Z1125,(R u62 Z2781 62),(R (R (R Z4733 u14 14) u78 78) u84 84),(R (R Z5547 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5785 u106 106) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1577,Z3317,(R (R Z4935 u14 14) u78 78)⟩,⟨⟨Z553,(R Z6909 u75 75),Z553,Z553⟩,Z1931,Z3615,(R (R Z5036 u14 14) u78 78)⟩,⟨⟨Z882,Z7540,Z882,Z882⟩,Z2472,Z3876,(R Z5294 u117 117)⟩,⟨(R u71 Z1161 71),(R u120 Z2856 120),(R (R Z4752 u84 84) u90 90),(R (R Z5613 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5858 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3382,(R (R Z4968 u14 14) u78 78)⟩,⟨⟨(R Z621 u14 14),Z7084,(R Z621 u14 14),(R Z621 u14 14)⟩,(R Z1998 u35 35),Z3713,(R (R Z5069 u84 84) u117 117)⟩,⟨Z971,(R Z2584 u52 52),(R (R (R Z4089 u14 14) u78 78) u109 109),(R Z5361 u90 90)⟩,⟨(R Z1207 u56 56),(R u57 Z2946 57),(R Z4787 u90 90),(R Z5655 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5666 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u120 Z1224 120),(R u62 (R u57 Z2972 57) 62),Z4821⟩,⟨⟨(R u71 Z322 71),Z6723,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1643,Z3390,(R (R Z4974 u14 14) u78 78)⟩,⟨⟨(R u7 Z707 7),(R Z7090 u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2052,Z3738,(R (R Z5111 u84 84) u117 117)⟩,⟨(R (R Z994 u28 28) u52 52),Z2613,(R (R Z4099 u14 14) u78 78),(R (R Z5375 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5707,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u91 (R (R Z1393 u75 75) u89 89) 91) u123 123),(R u126 Z3201 126),(R Z4885 u117 117)⟩,⟨⟨(R u7 Z344 7),(R Z6802 u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1729,Z3503,(R (R Z4995 u14 14) u78 78)⟩,⟨⟨Z777,(R Z7179 u75 75),Z777,Z777⟩,Z2259,Z3787,(R (R Z5189 u84 84) u117 117)⟩,⟨Z1088,Z2722,Z4545,(R Z5522 u106 106)⟩⟩,⟨⟨⟨Z162,(R (R Z5762 u106 106) u109 109),Z162,Z162⟩,(R (R Z1498 u89 89) u125 125),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R (R Z4920 u14 14) u78 78) u84 84)⟩,⟨⟨(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106),Z6888,(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106),(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106)⟩,Z1871,Z3564,(R (R (R Z5015 u14 14) u78 78) u106 106)⟩,⟨⟨(R u1 Z821 1),Z7332,(R u1 Z821 1),(R u1 Z821 1)⟩,(R u126 Z2388 126),Z3859,Z5261⟩,⟨(R u7 Z1132 7),(R u126 (R u120 Z2809 120) 126),(R (R Z4739 u14 14) u78 78),(R Z5573 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5824 u109 109) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u91 Z1586 91),Z3328,(R (R (R Z4941 u14 14) u78 78) u90 90)⟩,⟨⟨Z564,(R Z6978 u108 108),Z564,Z564⟩,(R Z1972 u104 104),Z3635,(R (R Z5042 u14 14) u78 78)⟩,⟨⟨(R Z913 u84 84),(R (R Z7623 u104 104) u108 108),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R (R Z2502 u104 104) u108 108) u111 111),Z3881,(R Z5309 u117 117)⟩,⟨(R u71 Z1171 71),(R Z2877 u117 117),Z4770,Z5633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5671 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1244 57),Z3071,(R Z4839 u106 106)⟩,⟨⟨(R u71 Z331 71),Z6733,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1653,Z3424,(R (R Z4980 u14 14) u78 78)⟩,⟨⟨(R u7 Z716 7),(R Z7124 u108 108),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2151,Z3758,(R (R Z5138 u84 84) u106 106)⟩,⟨Z1044,(R u116 Z2646 116),(R (R Z4115 u14 14) u78 78),(R (R Z5390 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5728 u109 109) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1439,(R u126 Z3208 126),(R (R (R Z4904 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z365 71),(R Z6835 u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1760 u97 97) u106 106),Z3515,(R (R Z5000 u14 14) u78 78)⟩,⟨⟨Z794,(R Z7203 u75 75),Z794,Z794⟩,Z2299,Z3805,(R (R Z5200 u90 90) u109 109)⟩,⟨Z1113,Z2740,(R Z4624 u109 109),(R Z5528 u117 117)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z5772 u106 106),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R u126 Z1541 126),(R u126 Z3294 126),(R (R Z4926 u14 14) u78 78)⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z6892,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,(R (R Z1919 u97 97) u109 109),Z3570,(R (R (R Z5020 u14 14) u78 78) u106 106)⟩,⟨⟨(R u65 Z843 65),(R (R Z7449 u28 28) u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2409,Z3863,Z5267⟩,⟨(R u7 Z1141 7),(R u126 Z2818 126),(R (R Z4744 u14 14) u78 78),Z5596⟩⟩,⟨⟨⟨Z289,(R (R Z5834 u109 109) u117 117),Z289,Z289⟩,(R u91 Z1591 91),Z3351,(R (R (R Z4946 u14 14) u78 78) u90 90)⟩,⟨⟨Z589,(R Z6995 u28 28),Z589,Z589⟩,Z1977,Z3689,(R (R (R Z5047 u14 14) u78 78) u117 117)⟩,⟨⟨Z924,(R (R Z7743 u28 28) u104 104),Z924,Z924⟩,(R u57 Z2509 57),Z3886,(R Z5338 u90 90)⟩,⟨Z1182,(R u120 (R u116 Z2922 116) 120),(R Z4776 u109 109),Z5642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5689 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1311 u28 28) u30 30),(R (R (R Z3120 u108 108) u122 122) u123 123),Z4848⟩,⟨⟨(R u7 Z335 7),(R Z6744 u108 108),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1657,Z3430,(R (R Z4985 u14 14) u78 78)⟩,⟨⟨(R u7 Z723 7),(R (R Z7133 u28 28) u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2161 u41 41),Z3775,(R (R Z5156 u84 84) u106 106)⟩,⟨(R Z1072 u117 117),(R u116 Z2695 116),(R (R Z4176 u84 84) u117 117),(R (R Z5396 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5738,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1461,Z3231,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩,⟨⟨(R u1 Z392 1),(R Z6858 u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u99 (R (R Z1814 u67 67) u97 97) 99),Z3522,(R (R Z5005 u14 14) u78 78)⟩,⟨⟨(R Z805 u78 78),(R (R (R Z7253 u28 28) u75 75) u108 108),(R Z805 u78 78),(R Z805 u78 78)⟩,(R Z2320 u41 41),Z3823,(R Z5231 u117 117)⟩,⟨Z1121,Z2772,(R Z4679 u117 117),(R Z5538 u117 117)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z5778 u106 106),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,Z1562,(R u126 (R u120 Z3304 120) 126),(R (R Z4931 u14 14) u78 78)⟩,⟨⟨Z548,(R Z6897 u108 108),Z548,Z548⟩,Z1925,Z3595,(R (R (R (R Z5032 u14 14) u78 78) u109 109) u117 117)⟩,⟨⟨Z875,(R Z7512 u28 28),Z875,Z875⟩,Z2454,Z3873,(R Z5285 u109 109)⟩,⟨(R u7 Z1148 7),(R Z2848 u56 56),(R (R Z4749 u14 14) u78 78),Z5607⟩⟩,⟨⟨⟨(R Z297 u78 78),Z5846,(R Z297 u78 78),(R Z297 u78 78)⟩,Z1603,Z3359,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R Z7049 u75 75) u108 108),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,(R u7 Z1992 7),Z3708,(R (R (R Z5053 u14 14) u78 78) u117 117)⟩,⟨⟨(R u91 Z958 91),(R (R Z7765 u28 28) u108 108),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2579,(R (R Z4067 u14 14) u78 78),(R (R Z5353 u90 90) u106 106)⟩,⟨Z1199,(R u57 Z2941 57),(R Z4780 u117 117),(R Z5649 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5694 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u62 (R u57 Z3131 57) 62),(R (R Z4864 u106 106) u117 117)⟩,⟨⟨(R u7 Z340 7),(R (R Z6760 u75 75) u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1714,Z3470,(R (R Z4990 u14 14) u78 78)⟩,⟨⟨(R u71 Z745 71),(R Z7147 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2255,Z3782,(R Z5173 u84 84)⟩,⟨Z1076,(R u120 (R u116 Z2704 116) 120),(R Z4308 u90 90),(R Z5411 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5746,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1472 u30 30),(R Z3235 u64 64),(R (R (R Z4914 u14 14) u78 78) u84 84)⟩,⟨⟨Z456,(R Z6884 u75 75),Z456,Z456⟩,Z1836,Z3545,(R (R Z5010 u14 14) u78 78)⟩,⟨⟨Z809,(R (R Z7278 u75 75) u104 104),Z809,Z809⟩,(R u62 Z2356 62),Z3833,(R Z5250 u109 109)⟩,⟨Z1126,(R u62 Z2789 62),(R (R Z4734 u14 14) u78 78),(R Z5550 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5788 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u91 Z1580 91),Z3319,(R (R Z4936 u14 14) u78 78)⟩,⟨⟨Z555,(R Z6911 u75 75),Z555,Z555⟩,Z1936,Z3616,(R (R Z5037 u14 14) u78 78)⟩,⟨⟨Z889,Z7572,Z889,Z889⟩,(R Z2475 u64 64),Z3877,Z5296⟩,⟨(R u71 Z1163 71),(R u120 Z2859 120),(R Z4762 u84 84),(R Z5615 u106 106)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5859 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3384,(R (R (R Z4969 u14 14) u78 78) u106 106)⟩,⟨⟨Z625,(R Z7085 u28 28),Z625,Z625⟩,(R u99 (R u71 Z2016 71) 99),Z3715,(R Z5071 u84 84)⟩,⟨Z973,Z2585,(R (R (R Z4091 u14 14) u78 78) u109 109),(R Z5362 u90 90)⟩,⟨(R u120 Z1212 120),(R u57 (R Z2948 u41 41) 57),(R (R Z4789 u90 90) u106 106),Z5658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5667 u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u120 Z1228 120),(R u57 Z3019 57),Z4826⟩,⟨⟨(R u71 Z324 71),Z6725,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1646,Z3412,(R (R (R Z4975 u14 14) u78 78) u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z7091 u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z2053 u56 56),Z3739,(R Z5114 u84 84)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2634 u35 35) u52 52),(R (R Z4103 u14 14) u78 78),(R (R Z5377 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5712 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1426 91),(R u126 Z3202 126),Z4887⟩,⟨⟨(R u71 Z361 71),(R Z6808 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1735,Z3505,(R (R Z4996 u14 14) u78 78)⟩,⟨⟨Z778,(R Z7182 u75 75),Z778,Z778⟩,Z2260,Z3789,(R Z5196 u90 90)⟩,⟨(R Z1102 u30 30),Z2723,(R Z4567 u106 106),(R Z5524 u109 109)⟩⟩,⟨⟨⟨Z163,(R (R Z5767 u106 106) u109 109),Z163,Z163⟩,(R (R Z1499 u89 89) u125 125),(R u126 Z3291 126),(R (R (R Z4921 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z514 u27 27),Z6889,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1879,Z3566,(R (R (R Z5016 u14 14) u78 78) u106 106)⟩,⟨⟨(R u1 Z823 1),(R Z7333 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3860,Z5262⟩,⟨(R u7 Z1135 7),(R u126 (R u120 Z2812 120) 126),(R (R Z4740 u14 14) u78 78),(R Z5583 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5827 u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1588,Z3333,(R (R (R (R Z4942 u14 14) u78 78) u90 90) u106 106)⟩,⟨⟨(R Z572 u28 28),(R Z6987 u104 104),(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1973 u104 104),Z3663,(R (R (R Z5043 u14 14) u78 78) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7639 u108 108),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z2504 u104 104) u111 111),Z3882,(R Z5328 u90 90)⟩,⟨(R u71 Z1172 71),(R u120 (R u116 Z2905 116) 120),Z4772,(R Z5634 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5680 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u57 Z1245 57),(R (R Z3092 u52 52) u64 64),Z4842⟩,⟨⟨(R u71 Z332 71),Z6734,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1654,Z3425,(R (R (R Z4981 u14 14) u78 78) u106 106)⟩,⟨⟨(R u7 Z719 7),(R Z7128 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2157 u41 41),Z3760,(R (R Z5144 u84 84) u117 117)⟩,⟨Z1046,(R u116 (R u99 Z2649 99) 116),(R (R Z4116 u14 14) u78 78),(R (R Z5391 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5731 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1446 u84 84) u90 90),(R u126 Z3209 126),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩,⟨⟨(R u71 Z366 71),(R (R Z6844 u28 28) u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1762 u97 97) u106 106),Z3517,(R (R Z5001 u14 14) u78 78)⟩,⟨⟨Z801,(R Z7204 u75 75),Z801,Z801⟩,Z2310,Z3806,(R (R Z5204 u90 90) u117 117)⟩,⟨Z1115,Z2741,(R Z4627 u109 109),Z5530⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5773 u106 106),(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R Z1547 u78 78) u90 90),(R u126 (R u120 Z3301 120) 126),(R (R (R Z4927 u14 14) u78 78) u106 106)⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z6893,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R (R Z1921 u109 109) u117 117),Z3589,(R (R (R Z5029 u14 14) u78 78) u109 109)⟩,⟨⟨(R u65 Z849 65),(R Z7491 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2415,Z3864,(R Z5270 u106 106)⟩,⟨(R u7 Z1143 7),Z2825,(R (R Z4745 u14 14) u78 78),Z5597⟩⟩,⟨⟨⟨Z292,Z5838,Z292,Z292⟩,(R u91 Z1592 91),Z3353,(R (R (R Z4947 u14 14) u78 78) u90 90)⟩,⟨⟨(R Z593 u75 75),(R (R Z6996 u28 28) u104 104),(R Z593 u75 75),(R Z593 u75 75)⟩,(R u7 Z1981 7),Z3690,(R (R Z5049 u14 14) u78 78)⟩,⟨⟨(R Z938 u27 27),(R (R Z7754 u28 28) u104 104),(R Z938 u27 27),(R Z938 u27 27)⟩,(R u57 Z2512 57),(R (R (R Z4049 u14 14) u78 78) u84 84),(R Z5340 u90 90)⟩,⟨Z1183,(R u120 (R Z2928 u104 104) 120),Z4777,(R Z5643 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),Z5691,(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97),(R (R (R (R u65 Z34 65) u67 67) u73 73) u97 97)⟩,(R Z1312 u28 28),(R u62 (R u57 Z3125 57) 62),(R Z4849 u106 106)⟩,⟨⟨(R u7 Z336 7),(R Z6749 u75 75),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1658,Z3439,(R (R Z4986 u14 14) u78 78)⟩,⟨⟨(R u7 Z725 7),(R (R Z7134 u28 28) u111 111),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2162,Z3776,(R (R Z5165 u84 84) u109 109)⟩,⟨(R Z1073 u117 117),(R u120 (R u116 Z2697 116) 120),(R Z4184 u84 84),(R Z5398 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5739 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1464,(R Z3232 u64 64),(R (R (R Z4910 u14 14) u78 78) u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z6869 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1818,Z3525,(R (R Z5006 u14 14) u78 78)⟩,⟨⟨(R Z806 u78 78),(R (R Z7262 u75 75) u111 111),(R Z806 u78 78),(R Z806 u78 78)⟩,Z2348,Z3824,Z5241⟩,⟨Z1123,(R u62 Z2777 62),Z4691,(R Z5544 u106 106)⟩⟩,⟨⟨⟨Z194,(R (R Z5779 u106 106) u117 117),Z194,Z194⟩,Z1563,(R u126 (R u120 Z3305 120) 126),(R (R Z4932 u14 14) u78 78)⟩,⟨⟨Z550,(R Z6898 u111 111),Z550,Z550⟩,Z1928,Z3610,(R (R (R Z5034 u14 14) u78 78) u109 109)⟩,⟨⟨Z877,(R Z7518 u108 108),Z877,Z877⟩,Z2459,Z3874,(R Z5286 u109 109)⟩,⟨(R u7 Z1149 7),(R Z2849 u56 56),(R (R Z4750 u14 14) u78 78),(R Z5610 u106 106)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5852,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1606,Z3373,(R (R Z4966 u14 14) u78 78)⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R Z7072 u28 28),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,(R u7 Z1993 7),Z3710,(R (R Z5056 u14 14) u78 78)⟩,⟨(R u91 Z961 91),(R Z2581 u52 52),(R (R (R Z4081 u14 14) u78 78) u106 106),(R (R Z5355 u90 90) u109 109)⟩,⟨(R Z1205 u56 56),(R u57 Z2942 57),Z4782,Z5652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5696,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u91 (R (R Z1390 u75 75) u89 89) 91) u123 123),(R u62 Z3181 62),(R Z4866 u106 106)⟩,⟨⟨(R u7 Z341 7),Z6767,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1723,Z3491,(R (R Z4991 u14 14) u78 78)⟩,⟨⟨Z758,(R Z7148 u108 108),Z758,Z758⟩,Z2256,Z3783,(R (R Z5174 u84 84) u117 117)⟩,⟨Z1077,(R u120 (R u116 Z2709 116) 120),Z4399,(R (R Z5413 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5748 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1487,(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R (R Z4915 u14 14) u78 78) u84 84)⟩,⟨⟨Z460,Z6885,Z460,Z460⟩,(R u116 (R u99 Z1847 99) 116),Z3546,(R (R Z5011 u14 14) u78 78)⟩,⟨⟨(R Z810 u78 78),Z7295,(R Z810 u78 78),(R Z810 u78 78)⟩,(R u62 Z2360 62),Z3835,Z5251⟩,⟨Z1127,(R u62 Z2790 62),(R (R (R Z4735 u14 14) u78 78) u90 90),(R Z5560 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5817 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1583,Z3321,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩,⟨⟨Z557,(R (R Z6912 u75 75) u104 104),Z557,Z557⟩,Z1937,Z3618,(R (R (R Z5038 u14 14) u78 78) u117 117)⟩,⟨⟨Z897,(R Z7578 u28 28),Z897,Z897⟩,(R Z2477 u64 64),Z3878,(R Z5299 u117 117)⟩,⟨(R u71 Z1165 71),(R u120 Z2860 120),(R (R Z4764 u84 84) u117 117),(R Z5616 u106 106)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5865 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1637,Z3385,(R (R (R Z4971 u14 14) u78 78) u109 109)⟩,⟨⟨(R (R (R Z647 u73 73) u78 78) u109 109),Z7086,(R (R (R Z647 u73 73) u78 78) u109 109),(R (R (R Z647 u73 73) u78 78) u109 109)⟩,(R u71 Z2019 71),Z3733,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩,⟨Z976,(R Z2586 u52 52),(R (R Z4093 u14 14) u78 78),(R (R Z5365 u90 90) u109 109)⟩,⟨(R u120 Z1217 120),(R u62 (R u57 Z2966 57) 62),(R Z4792 u90 90),Z5662⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5668 u106 106) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1229 u84 84),(R u57 Z3020 57),(R Z4828 u106 106)⟩,⟨⟨(R u71 Z325 71),(R Z6726 u104 104),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1649,Z3415,(R (R Z4977 u14 14) u78 78)⟩,⟨⟨(R u7 Z713 7),(R Z7092 u111 111),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z2054 u56 56),Z3756,(R (R Z5123 u84 84) u117 117)⟩,⟨Z1023,(R Z2635 u52 52),(R (R (R Z4105 u14 14) u78 78) u117 117),(R (R Z5380 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5713 u106 106) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z1427 91),(R u126 Z3203 126),(R Z4890 u117 117)⟩,⟨⟨(R u71 Z362 71),(R Z6814 u108 108),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1757,Z3509,(R (R Z4997 u14 14) u78 78)⟩,⟨⟨(R Z780 u14 14),(R (R Z7185 u75 75) u111 111),(R Z780 u14 14),(R Z780 u14 14)⟩,Z2261,Z3801,(R Z5197 u90 90)⟩,⟨Z1103,Z2729,(R (R Z4575 u106 106) u117 117),Z5525⟩⟩,⟨⟨⟨Z164,(R Z5769 u106 106),Z164,Z164⟩,(R u126 Z1530 126),(R u126 (R u120 Z3292 120) 126),(R (R Z4923 u14 14) u78 78)⟩,⟨⟨(R Z515 u43 43),Z6890,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1882,Z3568,(R (R (R (R Z5017 u14 14) u78 78) u106 106) u117 117)⟩,⟨⟨(R u1 Z828 1),Z7337,(R u1 Z828 1),(R u1 Z828 1)⟩,Z2403,Z3861,(R Z5264 u117 117)⟩,⟨(R u7 Z1137 7),(R u126 (R u120 Z2813 120) 126),(R (R (R Z4741 u14 14) u78 78) u106 106),(R Z5588 u106 106)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5830 u109 109),(R Z269 u14 14),(R Z269 u14 14)⟩,Z1589,Z3337,(R (R (R (R Z4944 u14 14) u78 78) u90 90) u109 109)⟩,⟨⟨Z584,(R Z6988 u108 108),Z584,Z584⟩,(R Z1974 u104 104),Z3665,(R (R Z5045 u14 14) u78 78)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7737 u28 28) u108 108),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R Z2505 u104 104) u108 108) u111 111),Z3883,(R (R Z5332 u90 90) u109 109)⟩,⟨(R u71 Z1174 71),(R u120 (R u116 Z2909 116) 120),Z4773,Z5636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5681 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1296,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4845 u117 117)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z6738 u28 28),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,Z1655,Z3427,(R (R (R Z4983 u14 14) u78 78) u109 109)⟩,⟨⟨(R u7 Z720 7),(R Z7129 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2159 u41 41),Z3762,(R (R Z5152 u84 84) u106 106)⟩,⟨Z1050,(R u99 Z2658 99),(R (R Z4119 u14 14) u78 78),(R (R Z5392 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5732,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1447,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R (R (R Z4907 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z368 71),(R Z6852 u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u107 (R u99 Z1796 99) 107),Z3519,(R (R (R Z5002 u14 14) u78 78) u106 106)⟩,⟨⟨Z802,(R (R Z7211 u75 75) u108 108),Z802,Z802⟩,(R Z2316 u41 41),Z3808,(R Z5206 u90 90)⟩,⟨Z1116,Z2744,(R (R Z4635 u109 109) u117 117),(R Z5534 u109 109)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5774 u106 106),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1553,(R u126 Z3302 126),(R (R (R Z4929 u14 14) u78 78) u109 109)⟩,⟨⟨Z546,Z6895,Z546,Z546⟩,(R (R (R Z1923 u97 97) u109 109) u117 117),Z3591,(R (R (R Z5030 u14 14) u78 78) u109 109)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z7497 u108 108),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z2417,Z3866,(R (R Z5273 u106 106) u117 117)⟩,⟨(R u7 Z1145 7),Z2836,(R (R Z4746 u14 14) u78 78),(R Z5598 u106 106)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z5843 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u91 Z1597 91),Z3355,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117)⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z7038 u75 75),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,(R u7 Z1986 7),Z3691,(R (R Z5050 u14 14) u78 78)⟩,⟨⟨Z940,(R (R (R Z7759 u28 28) u104 104) u108 108),Z940,Z940⟩,(R u57 Z2518 57),(R (R (R Z4051 u14 14) u78 78) u84 84),(R (R Z5342 u90 90) u106 106)⟩,⟨Z1187,(R u57 Z2938 57),Z4778,Z5646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5692,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1314 u28 28) u30 30),(R u62 (R u57 Z3129 57) 62),(R Z4861 u106 106)⟩,⟨⟨(R u7 Z337 7),(R Z6750 u75 75),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u1 Z1666 1),Z3443,(R (R (R Z4987 u14 14) u78 78) u117 117)⟩,⟨⟨(R u71 Z733 71),(R Z7136 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2253,Z3778,(R (R Z5166 u84 84) u109 109)⟩,⟨(R Z1074 u117 117),(R u120 (R u116 Z2698 116) 120),(R Z4239 u117 117),(R Z5401 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5741,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1469 u30 30),(R Z3233 u64 64),(R (R (R (R Z4911 u14 14) u78 78) u84 84) u106 106)⟩,⟨⟨Z440,(R (R Z6878 u108 108) u111 111),Z440,Z440⟩,Z1829,Z3528,(R (R Z5007 u14 14) u78 78)⟩,⟨⟨(R Z807 u78 78),(R Z7266 u75 75),(R Z807 u78 78),(R Z807 u78 78)⟩,(R u62 Z2351 62),Z3825,(R Z5243 u117 117)⟩,⟨Z1124,(R u62 Z2780 62),(R Z4719 u117 117),(R Z5546 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5782 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1574 u27 27),(R u126 Z3306 126),(R (R (R Z4933 u14 14) u78 78) u117 117)⟩,⟨⟨Z551,Z6900,Z551,Z551⟩,Z1930,Z3613,(R (R (R Z5035 u14 14) u78 78) u109 109)⟩,⟨⟨Z879,(R (R Z7527 u28 28) u108 108),Z879,Z879⟩,Z2463,Z3875,(R (R Z5288 u109 109) u117 117)⟩,⟨(R u71 Z1158 71),(R Z2850 u56 56),(R Z4751 u84 84),(R Z5612 u106 106)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5855,(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3375,(R (R Z4967 u14 14) u78 78)⟩,⟨⟨Z599,(R Z7078 u108 108),Z599,Z599⟩,(R u7 Z1997 7),Z3712,(R (R Z5065 u84 84) u109 109)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z2582 u52 52),(R (R (R Z4083 u14 14) u78 78) u106 106),(R Z5356 u90 90)⟩,⟨(R Z1206 u56 56),(R u57 Z2944 57),(R Z4785 u90 90),(R Z5653 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5698 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R u91 (R (R Z1391 u75 75) u89 89) 91) u123 123),(R u62 Z3191 62),(R Z4867 u106 106)⟩,⟨⟨(R u7 Z342 7),(R Z6789 u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1724,Z3498,(R (R (R Z4992 u14 14) u78 78) u106 106)⟩,⟨⟨Z764,(R Z7158 u104 104),Z764,Z764⟩,Z2257,Z3784,(R (R Z5179 u84 84) u117 117)⟩,⟨Z1079,(R u116 (R Z2716 u84 84) 116),(R Z4407 u117 117),(R (R Z5414 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5749 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1495 u89 89) u125 125),(R (R Z3259 u123 123) u125 125),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117)⟩,⟨⟨(R Z462 u14 14),Z6886,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u116 (R u99 Z1854 99) 116),Z3547,(R (R (R (R Z5013 u14 14) u78 78) u106 106) u109 109)⟩,⟨⟨(R u1 Z814 1),Z7320,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u62 Z2362 62),Z3854,Z5256⟩,⟨Z1128,(R u62 Z2792 62),(R (R Z4737 u14 14) u78 78),(R Z5561 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5818 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u91 Z1584 91),Z3322,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩,⟨⟨Z559,Z6920,Z559,Z559⟩,Z1968,Z3619,(R (R Z5040 u14 14) u78 78)⟩,⟨⟨Z909,(R Z7584 u108 108),Z909,Z909⟩,(R Z2480 u64 64),Z3879,Z5301⟩,⟨(R u71 Z1167 71),Z2868,(R Z4766 u84 84),(R Z5626 u109 109)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5871 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1638,Z3386,(R (R Z4972 u14 14) u78 78)⟩,⟨⟨(R (R Z651 u73 73) u109 109),Z7087,(R (R Z651 u73 73) u109 109),(R (R Z651 u73 73) u109 109)⟩,(R u99 (R u71 Z2022 71) 99),Z3735,(R (R Z5086 u84 84) u90 90)⟩,⟨Z982,(R u116 Z2602 116),(R (R Z4095 u14 14) u78 78),(R Z5367 u90 90)⟩,⟨Z1222,(R u62 (R u57 Z2970 57) 62),(R Z4793 u90 90),(R (R Z5664 u106 106) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15817 ok15817)
