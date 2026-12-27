import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s38964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 57349) (lf 57349)) (node (lf 53328528793625) (lf 1008923970718318616) (lf 53328528793625) (lf 53328528793625)) (node (lf 55530505150531) (lf 8486484160886587736122) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 7453223277486374420500) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952419553286) (lf 13690830888) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 1103503963624030216) (lf 6376005711) (lf 6376005711)) (node (lf 1630363545429098538) (lf 891813892027105312) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456905) (lf 12885426183) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 11543707692) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 134701315031078) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007253) (lf 1044943972181000260) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233353) (lf 123153356161035) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282388631) (lf 13691076684) (lf 12282388631) (lf 12282388631)) (node (lf 15101305045) (lf 101164197216264) (lf 15101305045) (lf 15101305045)) (lf 3326231))) (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 774704900767809564) (lf 123708011454609) (lf 123708011454609)) (node (lf 15503843527) (lf 1080969471739166784) (lf 15503843527) (lf 15503843527)) (node (lf 56631493189671) (lf 81369229721620) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128485) (lf 1008908577555300392) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192721) (lf 1103512759985618956) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995246) (lf 972878685588357156) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12013756563) (lf 14630871130) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688745) (lf 8265105209906579554348) (lf 62125695688745) (lf 62125695688745)) (node (lf 9076770979996205891734) (lf 1103503966308384816) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 206716307161176)) (node (node (lf 120409073868947) (lf 85769960259608) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414162721943142426) (lf 131955757547606) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913148743045081579550) (lf 7453151215494289850380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309861))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 123155772080156) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1008922872817385556) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 891813891356016662) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 131950455947288) (lf 647215) (lf 647215)) (node (lf 837764100167843978) (lf 981901273039798312) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14295916739) (lf 1103473178237517846) (lf 14295916739) (lf 14295916739)) (node (lf 62129454063665) (lf 972878685991010346) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 116558702747794) (lf 983051) (lf 116558702747794) (lf 116558702747794)) (node (lf 132504104607917) (lf 125356540198966) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691900407449987498008) (lf 1103509465343000646) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260675)) (node (node (lf 1946329101) (lf 12214255640) (lf 1946329101) (lf 1946329101)) (node (lf 1581243) (lf 15301804132) (lf 1581243) (lf 1581243)) (node (lf 8265145767599913156766) (lf 8560027917512914272268) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244337))) (node (node (node (lf 188423) (lf 3342697) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 864776898415689756) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 125352379498596) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243881) (lf 7453205266386399789082) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7600842271574581133446) (lf 126453166161960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 126450951569448) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530389) (lf 1103500666699710496) (lf 119311307530389) (lf 119311307530389)) (node (lf 811091) (lf 108863999836230) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 112159515148364) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 112163071557696) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 7305586267904576503816) (lf 122610379350219) (lf 122610379350219)) (lf 3326221)) (node (node (lf 2214846487) (lf 954868679756480536) (lf 2214846487) (lf 2214846487)) (node (lf 12953526433) (lf 8043744286519220420662) (lf 12953526433) (lf 12953526433)) (node (lf 123709958062240) (lf 6051207677487115059220) (lf 123709958062240) (lf 123709958062240)) (lf 3260741)))) (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 53328528744465) (lf 117655797940248) (lf 53328528744465) (lf 53328528744465)) (node (lf 11953868503918561476612) (lf 8412670166292385923136) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108474425509) (lf 828753600833699860) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 614411) (lf 3473779) (lf 614411) (lf 614411)) (node (lf 819750800901554310) (lf 15033172008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 1103466580496564236) (lf 7449731147) (lf 7449731147)) (node (lf 16175177933) (lf 999900283084193824) (lf 16175177933) (lf 16175177933))) (node (node (lf 1543675923) (lf 13691314252) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 8855274919476792344620) (lf 11879702695) (lf 11879702695)) (node (lf 122610110881943) (lf 1103500667102363686) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147447) (lf 1044943972181082182) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 126452897874022) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 119860995244116) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 1071957875511640072) (lf 14832803997) (lf 14832803997)) (lf 3195163))) (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624773776) (lf 1008892084880736284) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564253833) (lf 112158239965260) (lf 14564253833) (lf 14564253833)) (node (lf 108203214782563847118798886) (lf 1044916484390387732) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552835717) (lf 9060024344) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 1080966172666970152) (lf 1400875) (lf 1400875)) (node (lf 12396716473473078771728) (lf 1103473178103300116) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175194343) (lf 828759099599880230) (lf 16175194343) (lf 16175194343))) (node (node (lf 46730922074131) (lf 15301640203) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446957) (lf 8486511174787770613804) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348821) (lf 134703463465030) (lf 53332287348821) (lf 53332287348821)) (lf 1941725)) (node (node (lf 8043618171440365453450) (lf 117653515862040) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 126458467762266) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 8559955859918876213260) (lf 123710025195679) (lf 123710025195679)) (lf 3260711))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 131951865233436) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1035944470581657684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 135805189808295) (lf 999900282413105174) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 819740903416971292) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 116555346772008) (lf 3288703019) (lf 3288703019)) (node (lf 14430134419) (lf 1103490770423824406) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 101166881472560) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 1035927979182309430) (lf 1237015) (lf 1237015)) (node (lf 1080969475564880044) (lf 12214796342) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101272279) (lf 134705073340496) (lf 15101272279) (lf 15101272279)) (lf 3514795)) (node (node (lf 86322065875085) (lf 14227767320) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550856879) (lf 16107044970) (lf 12550856879) (lf 12550856879)) (node (lf 53332689952801) (lf 792710505600253964) (lf 53332689952801) (lf 53332689952801)) (lf 3359031))) (node (node (node (lf 1237127) (lf 3457387) (lf 1237127) (lf 1237127)) (node (lf 125355869642914) (lf 1008892086491807772) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 1103463281693196296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66527500738601) (lf 6494019610548032061466) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473613) (lf 9329115176) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577765) (lf 100067101294636) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098997070630109332) (lf 1103478676735262756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023669) (lf 1071965575314260038) (lf 2023669) (lf 2023669))) (node (node (lf 963870385950048390) (lf 1008922874092453972) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 8560009900915381501960) (lf 122610245066907) (lf 122610245066907)) (lf 3260687)) (node (node (lf 6375596055) (lf 1008918473160097816) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8265123229802647207990) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 828747003763834900) (lf 7181475939) (lf 7181475939)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 87046201075363972919820304) (lf 1080987063388209176) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 8412679173491640680512) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 891813891221798932) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1663115) (lf 3408249) (lf 1663115) (lf 1663115)) (node (lf 8486322024707295297670) (lf 16107044904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 1103478675124649996) (lf 13893198023) (lf 13893198023)) (node (lf 15906480301) (lf 6494001601647080685604) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422773267) (lf 14227767307) (lf 3422773267) (lf 3422773267)) (node (lf 1433771) (lf 8855301941074556616748) (lf 1433771) (lf 1433771)) (node (lf 122609976631495) (lf 1103478677137915946) (lf 122609976631495) (lf 122609976631495)) (lf 2023655)) (node (node (lf 85232590831888008332066826) (lf 85764591550488) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12886417590) (lf 14227947604) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034775) (lf 5903624713299868942348) (lf 53332690034775) (lf 53332690034775)) (lf 3178785))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 8855211860285916020764) (lf 2617548835) (lf 2617548835)) (node (lf 14497136776) (lf 8412679184486756958292) (lf 14497136776) (lf 14497136776)) (node (lf 135805726957799) (lf 828747003898052630) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7527046280383705464964) (lf 1138712) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 1008911876090232872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 1103490770289606676) (lf 6107603027) (lf 6107603027)) (node (lf 16175194287) (lf 909828290939273254) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190509573) (lf 15436177510) (lf 46731190509573) (lf 46731190509573)) (node (lf 91882494582086001678942224) (lf 1080958476622889004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53332287348761) (lf 134705074077790) (lf 53332287348761) (lf 53332287348761)) (lf 2023647)) (node (node (lf 18143888236557) (lf 131948911853592) (lf 18143888236557) (lf 18143888236557)) (node (lf 483357) (lf 125359358771296) (lf 483357) (lf 483357)) (node (lf 15101321375) (lf 8559964867118130970636) (lf 15101321375) (lf 15101321375)) (lf 3522857))) (node (node (node (lf 10000343173) (lf 3457381) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 7896026204447548293148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 1008923972329013334) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076843046387410583718) (lf 7969903249436533407766) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433739) (lf 327691) (lf 1433739) (lf 1433739)) (node (lf 3288703013) (lf 1008923970718318632) (lf 3288703013) (lf 3288703013)) (node (lf 1744981) (lf 1103509462121775126) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 972878686393663536) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47832447000599) (lf 100064618807350) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 117660227125306) (lf 1466419) (lf 1466419)) (node (lf 52232909905995) (lf 1103512765085892696) (lf 52232909905995) (lf 52232909905995)) (lf 3227913)) (node (node (lf 121506572181645) (lf 15301640216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1532063) (lf 7896071254737473241142) (lf 1532063) (lf 1532063)) (node (lf 1585320401054597152) (lf 909828289194442764) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391803))) (node (node (node (lf 22541129293829) (lf 3244399) (lf 22541129293829) (lf 22541129293829)) (node (lf 125355869642884) (lf 918828887084204072) (lf 125355869642884) (lf 125355869642884)) (node (lf 120960038027404) (lf 1103473177297993736) (lf 120960038027404) (lf 120960038027404)) (node (lf 13282196226605860044840) (lf 972878684917268506) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5435957257) (lf 11543863340) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 116559775957036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232775721031) (lf 134701180911652) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 118759604551760) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 116557561659476) (lf 13745439023113) (lf 13745439023113)) (node (lf 1396180759362289686) (lf 131954281152576) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 999920078253867162) (lf 8560027915313891016712) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195157)) (node (node (lf 14966595743) (lf 963886874261880856) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 8855464076158700388406) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 7453205263087864905748) (lf 15504023779) (lf 15504023779)) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 123708011454623) (lf 125352379449368) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217821735768159698950) (lf 8486484164185122619456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 999900282278887444) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786663433) (lf 918836583665713192) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714439) (lf 1103492968776024076) (lf 16040714439) (lf 16040714439)) (node (lf 62129856929871) (lf 828759099465662500) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161191059) (lf 14362001419) (lf 14161191059) (lf 14161191059)) (node (lf 1958063) (lf 8855355984270085161004) (lf 1958063) (lf 1958063)) (node (lf 135804116066455) (lf 134701986119728) (lf 135804116066455) (lf 135804116066455)) (lf 16577781943)) (node (node (lf 102814874558611) (lf 954848888546885656) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 123159664394326) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756520526) (lf 6493920523659648335884) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3326241))) (node (node (node (lf 1089541) (lf 3244383) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 112160655638556) (lf 3422871587) (lf 3422871587)) (node (lf 15571026056) (lf 981901275053113428) (lf 15571026056) (lf 15571026056)) (node (lf 135805324288167) (lf 828753600967917590) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 647185) (lf 119856096296984) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 954875276826345512) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839151123) (lf 1103509461987557396) (lf 5839151123) (lf 5839151123)) (node (lf 1974385) (lf 1044936279760633894) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 16107044871) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 116560447045686) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865689) (lf 134705744511044) (lf 66526426865689) (lf 66526426865689)) (lf 3187075)) (node (node (lf 1946378253) (lf 963864884028997656) (lf 1946378253) (lf 1946378253)) (node (lf 1423172670513840156) (lf 15033368672) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 14967070927) (lf 7969687071156861091852) (lf 14967070927) (lf 14967070927)) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 55528357437477) (lf 8043618171436002656284) (lf 55528357437477) (lf 55528357437477)) (node (lf 981897982089117834) (lf 8855473106447699329120) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129454243941) (lf 1071939182068891670) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695879) (lf 116557561364520) (lf 1695879) (lf 1695879)) (node (lf 11068262641749675245580) (lf 1035953265466703912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531272257522515988) (lf 1103473178908606496) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132506990739632) (lf 111063023042628) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 84023517546404981246148614) (lf 981890281211904064) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959840787) (lf 126456320278586) (lf 3959840787) (lf 3959840787)) (node (lf 1558297154224275482) (lf 630578719991365640) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178765)) (node (node (lf 990878240020267148) (lf 983064) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 8412634131997808754742) (lf 1581121) (lf 1581121)) (node (lf 123709890961569) (lf 1071957875780075532) (lf 123709890961569) (lf 123709890961569)) (lf 3547567))) (node (node (node (lf 9740061028098481635332) (lf 3375473) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 56628540203047) (lf 94566053412904) (lf 56628540203047) (lf 56628540203047)) (node (lf 129757137707148) (lf 134699301765128) (lf 129757137707148) (lf 129757137707148)) (node (lf 16175145189) (lf 828753601639006240) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731940489) (lf 12214951990) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 1103512761596231716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 1071975470918910040) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346057) (lf 117657073287254) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639127) (lf 119860458373196) (lf 12416639127) (lf 12416639127)) (node (lf 15101305051) (lf 828759097586614280) (lf 15101305051) (lf 15101305051)) (lf 3211543)) (node (node (lf 1302679) (lf 1035944469373550616) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 918836586618650682) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 6493992585651732906004) (lf 15504007331) (lf 15504007331)) (lf 3342667))))) (node (node (node (node (node (lf 90117) (lf 3490125) (lf 90117) (lf 90117)) (node (lf 35736342732825) (lf 1026938369496236056) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042021443) (lf 8486529196882861523002) (lf 55531042021443) (lf 55531042021443)) (node (lf 1603338648727339076) (lf 738671708118220820) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 106507) (lf 3359091) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 14227767336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 1103509461182251016) (lf 7449747535) (lf 7449747535)) (node (lf 1630363545428901930) (lf 909828290536620064) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879587985) (lf 12886007872) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 8412535047308448284716) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748119) (lf 1103490771497566246) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1044946171204288580) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421454868) (lf 123154631426144) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 100617327796375) (lf 131955086458956) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 972878683709308936) (lf 15101305037) (lf 15101305037)) (lf 3490073))) (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (node (lf 864779649745649808) (lf 10469310492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503909063) (lf 8043744298613848326220) (lf 15503909063) (lf 15503909063)) (node (lf 65428391780423) (lf 1044916484390289428) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112224777) (lf 1026922976333217832) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396644407632502292496) (lf 1103464382010146836) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110620845065368920025317422) (lf 1044936279626416164) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 15033491552) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 8412679162496524402732) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061472918) (lf 1103509463866605616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 206716307046488)) (node (node (lf 6862900449933387776138) (lf 327704) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550824107) (lf 14362280022) (lf 12550824107) (lf 12550824107)) (node (lf 123710025195735) (lf 666609716033650700) (lf 123710025195735) (lf 123710025195735)) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3408225) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 125354795368476) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 8486529211176512684116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 909828289865531414) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 9060679704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837765199679471754) (lf 1008922871206674472) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14295916691) (lf 1103478675795738646) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138960) (lf 1044936280029069354) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 116558232961156) (lf 1138808) (lf 116558232961156) (lf 116558232961156)) (node (lf 132503030833297) (lf 126456051843126) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900407449987481624) (lf 1103512763877933126) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3318163)) (node (node (lf 88521223397525) (lf 12482723864) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581239) (lf 15435907174) (lf 1581239) (lf 1581239)) (node (lf 1843297) (lf 828753600296828940) (lf 1843297) (lf 1843297)) (lf 3309873))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 8265060165114212745244) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 1080989262948466788) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500754985) (lf 7969714100451206758426) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 9329000488) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 1080990361923141672) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510599237781) (lf 1103509462792863776) (lf 121510599237781) (lf 121510599237781)) (node (lf 811059) (lf 972886383511928902) (lf 811059) (lf 811059))) (node (node (lf 118209782210711) (lf 963886877550231636) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550824099) (lf 116561118134336) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 8559964864919107715080) (lf 122610379350171) (lf 122610379350171)) (lf 3162383)) (node (node (lf 6375612447) (lf 963875879145439256) (lf 6375612447) (lf 6375612447)) (node (lf 12953460897) (lf 8265105215404137693238) (lf 12953460897) (lf 12953460897)) (node (lf 123709823844512) (lf 828744804740546580) (lf 123709823844512) (lf 123709823844512)) (lf 3293509)))) (node (node (node (node (lf 155655) (lf 3260753) (lf 155655) (lf 155655)) (node (lf 53330676293657) (lf 119854821228568) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940561512599404548) (lf 954868682172563520) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 130307497681061) (lf 828755799856988180) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1155211) (lf 3506547) (lf 1155211) (lf 1155211)) (node (lf 1035923583015338118) (lf 15301640232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 1103469879031496716) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 1044936279357980704) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812111379) (lf 13690830859) (lf 1812111379) (lf 1812111379)) (node (lf 1450159) (lf 8265006130714777223212) (lf 1450159) (lf 1450159)) (node (lf 135804250415303) (lf 1103503965637296166) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 8560289160376162697290) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 126453166309478) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 123159530176596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 8560262102494514708488) (lf 14832738461) (lf 14832738461)) (lf 3244315))) (node (node (node (lf 1597575) (lf 3342681) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079184) (lf 85769960357916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15637995657) (lf 1080976068808933452) (lf 15637995657) (lf 15637995657)) (node (lf 131407277777123) (lf 8560262109091584475156) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112711552966797) (lf 196615) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 918839882200645672) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716473473078755344) (lf 1103478675661520916) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507192058063) (lf 8560081975002093977638) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46731190509587) (lf 15301959780) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446953) (lf 1008900882584829996) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426882133) (lf 134703731900490) (lf 66526426882133) (lf 66526426882133)) (lf 16376496348)) (node (node (lf 8043618172539877081226) (lf 123151745089560) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816283967642) (lf 14630600794) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025162959) (lf 8781316788803793485836) (lf 123710025162959) (lf 123710025162959)) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 10469965852) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 1080980466855444564) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870068535266394310) (lf 1044936278686892054) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433745) (lf 918820094950866972) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 1080980466318344232) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 134700241387542) (lf 14698569923) (lf 14698569923)) (node (lf 132507192107185) (lf 891813893100847152) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 30238247673875) (lf 100064887128118) (lf 30238247673875) (lf 30238247673875)) (node (lf 1080961229026328720) (lf 105565599039546) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272277) (lf 134705744511056) (lf 15101272277) (lf 15101272277)) (lf 3547567)) (node (node (lf 121506572230797) (lf 14362001432) (lf 121506572230797) (lf 121506572230797)) (node (lf 12550856863) (lf 983146) (lf 12550856863) (lf 12550856863)) (node (lf 53332287299617) (lf 8560081960708442816524) (lf 53332287299617) (lf 53332287299617)) (lf 3408183))) (node (node (node (lf 1368199) (lf 3506539) (lf 1368199) (lf 1368199)) (node (lf 1026915284114751620) (lf 11543085096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 1103464381204840456) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642281) (lf 828755800259641370) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 11543085063) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 102266124582956) (lf 130304007577741) (lf 130304007577741)) (node (lf 1098999269653364884) (lf 134702523777060) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007267) (lf 111063023091786) (lf 2007267) (lf 2007267))) (node (node (lf 963870386419851398) (lf 1026937272333533268) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 30239992635415) (lf 125357211287616) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 6125057697579801018376) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 10805829787) (lf 1026932871938015256) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 8486484158687564480566) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 7453178241490100633620) (lf 7181492323) (lf 7181492323)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 87046201075363972919787536) (lf 123153356161048) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027664488512300269574) (lf 963875881427320896) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1099005867797004452) (lf 909828289731313684) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 26940786663461) (lf 983080) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 134702523580428) (lf 14966972619) (lf 14966972619)) (node (lf 1080994217999302828) (lf 828753601907441700) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10134659219) (lf 14228217940) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 864785694508711980) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 134702523826218) (lf 118211661586583) (lf 118211661586583)) (lf 2023639)) (node (node (lf 85232590957989897410068490) (lf 774704900767711256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1515702) (lf 131955623329876) (lf 1515702) (lf 1515702)) (node (lf 53332690034767) (lf 6051198665889813790732) (lf 53332690034767) (lf 53332690034767)) (lf 3211553))) (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 100066027552796) (lf 2885984291) (lf 2885984291)) (node (lf 15570878600) (lf 8486466160781729382484) (lf 15570878600) (lf 15570878600)) (node (lf 131407277777095) (lf 828750302432985110) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046286980976582794) (lf 100064618266648) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 1026926274868150312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933443) (lf 134700107169812) (lf 5704933443) (lf 5704933443)) (node (lf 16040911055) (lf 101166210482214) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182728842672787832836) (lf 1106026) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 91882494649641645491191824) (lf 102266795671606) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882073) (lf 134705745166440) (lf 66526426882073) (lf 66526426882073)) (lf 1958111)) (node (node (lf 2214830107) (lf 8053391384) (lf 2214830107) (lf 2214830107)) (node (lf 532525) (lf 126458870415456) (lf 532525) (lf 532525)) (node (lf 122610245099727) (lf 6272586616372495335436) (lf 122610245099727) (lf 122610245099727)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3506533) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 8264961085922410414108) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1080981566367072342) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9076870068535266164902) (lf 8560199059796312801302) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695883) (lf 1138728) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 117654858416168) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 1103512760656707606) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085498367919587504) (lf 1044936280431722544) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 47830836371475) (lf 100064887242806) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959873587) (lf 119859250413626) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1103512765488545886) (lf 52232909840411) (lf 52232909840411)) (lf 3260681)) (node (node (lf 720662262378037388) (lf 15435874328) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1499311) (lf 8043645207327418089526) (lf 1499311) (lf 1499311)) (node (lf 123710025212121) (lf 101164465651724) (lf 123710025212121) (lf 123710025212121)) (lf 3309885))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 1026915279751708712) (lf 1368103) (lf 1368103)) (node (lf 129756131049612) (lf 1103475376321282056) (lf 129756131049612) (lf 129756131049612)) (node (lf 132506789404901) (lf 999900282681540634) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288604689) (lf 94567329103916) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 117659287601196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 1103500666968145956) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 127555697705040) (lf 2023635) (lf 2023635))) (node (node (lf 48929945346069) (lf 1008923970718318599) (lf 48929945346069) (lf 48929945346069)) (node (lf 1396180759362191382) (lf 12885884992) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 999920078253801626) (lf 6494001586253917896712) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227925)) (node (node (lf 10671579287) (lf 981901273039798296) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 8043645209526441345082) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 7969714097152671875092) (lf 15369789635) (lf 15369789635)) (lf 3162443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 1080990361923141656) (lf 106113677893777) (lf 106113677893777)) (node (lf 14430036163) (lf 1008911877701107776) (lf 14430036163) (lf 14430036163)) (node (lf 61029942616135) (lf 1044936278552674324) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727649128487) (lf 954865381221548072) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040845519) (lf 134699570298892) (lf 16040845519) (lf 16040845519)) (node (lf 62129856929839) (lf 8560081973902582349860) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 14362435670) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 918828890037256236) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 1103490772168654896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577650871)) (node (node (lf 120407060603027) (lf 963856087935844376) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840811) (lf 125358687682646) (lf 3959840811) (lf 3959840811)) (node (lf 105784551419033653416149022) (lf 828743704692031500) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178789))) (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (node (lf 6644097059) (lf 116558702215196) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 8412724220483030745172) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 8560036930209727168534) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253963) (lf 123151744958471) (lf 253963) (lf 253963)) (node (lf 6862972516324592599178) (lf 112157300195368) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107586579) (lf 1103512760522489876) (lf 6107586579) (lf 6107586579)) (node (lf 62129856913489) (lf 1071957877524906022) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670533) (lf 16107044875) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849709) (lf 117659958689846) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769369) (lf 134706147213380) (lf 66526963769369) (lf 66526963769369)) (lf 3195139)) (node (node (lf 18143888187405) (lf 1008900880973791256) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953542839) (lf 126459138850916) (lf 12953542839) (lf 12953542839)) (node (lf 14967070879) (lf 828750301761896460) (lf 14967070879) (lf 14967070879)) (lf 3522861))) (node (node (node (lf 738671712145571973) (lf 3424615) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 55528088969221) (lf 8043645193033766928412) (lf 55528088969221) (lf 55528088969221)) (node (lf 1679437) (lf 1080987063925211232) (lf 1679437) (lf 1679437)) (node (lf 66527500755045) (lf 8560262110191096102934) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 119856096297000) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 125351439925288) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544182333624451366932) (lf 1103478676466827296) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974947) (lf 12348686404) (lf 974947) (lf 974947))) (node (node (lf 84023517546408279848181766) (lf 954875280248963148) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11289668611578869858322) (lf 12483117114) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1558297154224209946) (lf 828743704423596040) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195149)) (node (node (lf 990879889489035404) (lf 954865381221548056) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362477601) (lf 918834387595395126) (lf 4362477601) (lf 4362477601)) (node (lf 123709958095064) (lf 8560181039900245147660) (lf 123709958095064) (lf 123709958095064)) (lf 3178821))) (node (node (node (lf 9740061028098951421958) (lf 3408241) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 88858040197222780681601030) (lf 12214255656) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 1103490769484300296) (lf 1695823) (lf 1695823)) (node (lf 131957033582820) (lf 747685504442744864) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10805715085) (lf 12483354682) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 1103475378334548006) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1728691) (lf 1044957171689521246) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 119856096542810) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107859607) (lf 123158993305676) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 8560081958509419560968) (lf 14832853205) (lf 14832853205)) (lf 3227927)) (node (node (lf 14966579351) (lf 1080980466318344216) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 7896161328929044070458) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 828752501322055700) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 53328528777241) (lf 1035945568885194776) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 8412634137495366893632) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339044) (lf 8191093040436098662420) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 221195) (lf 3391859) (lf 221195) (lf 221195)) (node (lf 127005875298467) (lf 14362001448) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 1103512759717183496) (lf 5302214727) (lf 5302214727)) (node (lf 1630361895557480490) (lf 101165807829024) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 792721505079361672) (lf 12885426187) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449468967) (lf 8412553061706957799468) (lf 7449468967) (lf 7449468967)) (node (lf 122610110881991) (lf 1103492970520854566) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 1044957166320730180) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573015638421454856) (lf 126453166194790) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12282290327) (lf 13691191372) (lf 12282290327) (lf 12282290327)) (node (lf 15101304989) (lf 999900281473581064) (lf 15101304989) (lf 15101304989)) (lf 3522841))) (node (node (node (lf 1597573) (lf 3211609) (lf 1597573) (lf 1597573)) (node (lf 1008894837821505680) (lf 837755296490520604) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8486466157489704943750) (lf 981896877006602316) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808136231) (lf 8560181044298291658772) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 9060024331) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727649128457) (lf 1035930175722176552) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396716465226540220432) (lf 1103469879568367636) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13503521126143666798638) (lf 1071957877390688292) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7748434236364146507923) (lf 15033171979) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 963864886311043116) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798001593970114710) (lf 1103512762401538096) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007277)) (node (node (lf 8043492070650799079562) (lf 105557411561496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12550824091) (lf 123159932829786) (lf 12550824091) (lf 12550824091)) (node (lf 123710025195727) (lf 7969660049559096819724) (lf 123710025195727) (lf 123710025195727)) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3440993) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 126454307012636) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 8855464092651374805076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941351) (lf 101165136740374) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 10470088732) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 1026937269984591912) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 134702523662358) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792662138928) (lf 1071957877793341482) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954848892909928580) (lf 981884783385329718) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132504104607889) (lf 12214681654) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709622509781) (lf 1103512764146368586) (lf 123709622509781) (lf 123709622509781)) (lf 3350935)) (node (node (lf 88521223397517) (lf 12885426200) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581231) (lf 131956831289446) (lf 1581231) (lf 1581231)) (node (lf 53332690018385) (lf 8560054939110678544396) (lf 53332690018385) (lf 53332690018385)) (lf 3326257))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 125905692565637) (lf 8265096193911231774748) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495239061920104516) (lf 1080990362460094566) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66528037642341) (lf 6272640667264605274138) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 131950724382760) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125901) (lf 126451891093544) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098999269854716114) (lf 1103473179177041956) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 679987) (lf 999907981276201030) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 963886877818667092) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550824083) (lf 117660629778496) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 6272586614173472079880) (lf 121510733373595) (lf 121510733373595)) (lf 3211535)) (node (node (lf 2080595991) (lf 1026926274868150296) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 8412679167994082541622) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 8559964871516177481748) (lf 1859683) (lf 1859683)) (lf 3342661)))) (node (node (node (node (lf 548871) (lf 3293521) (lf 548871) (lf 548871)) (node (lf 87045020344130017658339344) (lf 1026943867054456856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11953940565910645915652) (lf 8043744292016778559552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307766132901) (lf 828759098391920660) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 1035927981061849222) (lf 15435874344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 1103472078054785036) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 972865486348484640) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422724115) (lf 13691347020) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 8412580083304722071596) (lf 16040468655) (lf 16040468655)) (node (lf 119311441649815) (lf 1103509463195516966) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 1044957166320730192) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 131950724382826) (lf 50031738740763) (lf 50031738740763)) (node (lf 12886417590) (lf 125358553464916) (lf 12886417590) (lf 12886417590)) (node (lf 8265136760400524181660) (lf 5534689831825006821388) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3277083))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 1008911880453062800) (lf 94568469331996) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15638143113) (lf 8043744303011894837332) (lf 15638143113) (lf 15638143113)) (node (lf 128108608643271) (lf 8560289130689348747284) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 6346382602072256233604) (lf 1105944) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438747488291) (lf 963875879145439272) (lf 32438747488291) (lf 32438747488291)) (node (lf 1728595) (lf 134702523645972) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 101166210383910) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 15436144742) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695639569) (lf 8486529189186280128556) (lf 62125695639569) (lf 62125695639569)) (node (lf 48934106603545) (lf 16443179088) (lf 48934106603545) (lf 48934106603545)) (lf 16577847519)) (node (node (lf 1286173) (lf 125351036780568) (lf 1286173) (lf 1286173)) (node (lf 532539) (lf 131956025983066) (lf 532539) (lf 532539)) (node (lf 15101321431) (lf 828744804203675660) (lf 15101321431) (lf 15101321431)) (lf 3326247))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 7527091322972686172188) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 981902374564741206) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266394278) (lf 1071957876451164182) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 963856091224653852) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 116556286296104) (lf 3020251173) (lf 3020251173)) (node (lf 14698569875) (lf 1103500666028621846) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 909828291610361904) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47830433718291) (lf 1080963973643681803) (lf 47830433718291) (lf 47830433718291)) (node (lf 1080969475564880016) (lf 112162668904506) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123159866687700) (lf 134706147213392) (lf 123159866687700) (lf 123159866687700)) (lf 3178761)) (node (node (lf 88521223348365) (lf 14630469656) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532087) (lf 16107110512) (lf 1532087) (lf 1532087)) (node (lf 1585320401457315920) (lf 101164465553420) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424567))) (node (node (node (lf 1630343) (lf 3539307) (lf 1630343) (lf 1630343)) (node (lf 125355399856260) (lf 837764092583575592) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 1103469878763061256) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040680) (lf 8560054946807259938842) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2214731785) (lf 11543830572) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 105564659515436) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269854716052) (lf 134701180813348) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 2007251) (lf 972888582535184458) (lf 2007251) (lf 2007251))) (node (node (lf 7896026205551422750854) (lf 1026937272601968724) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1396146124410372118) (lf 126456722931776) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 120410684874907) (lf 6493992579054663139336) (lf 120410684874907) (lf 120410684874907)) (lf 3326223)) (node (node (lf 10805829783) (lf 1035940071326973976) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 8412724203990356328502) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 7969687075554907602964) (lf 6913024067) (lf 6913024067)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 1035953265466703896) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106338197510) (lf 8265123235300205346880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008066820260004) (lf 101165002522644) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 22542605918217) (lf 1035927976698888232) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 134699570200588) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 14362001415) (lf 10403094675) (lf 10403094675)) (node (lf 1433767) (lf 8412634126500250615852) (lf 1433767) (lf 1433767)) (node (lf 135804653068487) (lf 1103509463463952426) (lf 135804653068487) (lf 135804653068487)) (lf 2023607)) (node (node (lf 102815008792731) (lf 10469212184) (lf 102815008792731) (lf 102815008792731)) (node (lf 12886417590) (lf 14228062292) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034719) (lf 6124985642184786214924) (lf 53332690034719) (lf 53332690034719)) (lf 3244321))) (node (node (node (lf 1597603) (lf 3490139) (lf 1597603) (lf 1597603)) (node (lf 3422855203) (lf 102265050841116) (lf 3422855203) (lf 3422855203)) (node (lf 127557845958792) (lf 8855401042256591503444) (lf 127557845958792) (lf 127557845958792)) (node (lf 131407277777063) (lf 8560009908611962896406) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 253969) (lf 116557292929048) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 105560230330408) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933395) (lf 1103500665894404116) (lf 5704933395) (lf 5704933395)) (node (lf 16040911023) (lf 972878685722574886) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980732527781374738436) (lf 868363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494649641645491159056) (lf 105565330604086) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769429) (lf 134706147819630) (lf 66526963769429) (lf 66526963769429)) (lf 16510730462)) (node (node (lf 15944730714125) (lf 11543085080) (lf 15944730714125) (lf 15944730714125)) (node (lf 532509) (lf 15033253984) (lf 532509) (lf 532509)) (node (lf 14967070935) (lf 828747003226963980) (lf 14967070935) (lf 14967070935)) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (node (lf 55528088969251) (lf 8486322014807327686684) (lf 55528088969251) (lf 55528088969251)) (node (lf 981897982156300426) (lf 1026943867457142880) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9076870067985174806694) (lf 972859988790345750) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 116557292929064) (lf 1302663) (lf 1302663)) (node (lf 3288702989) (lf 117655797940264) (lf 3288702989) (lf 3288702989)) (node (lf 48933972254741) (lf 134702523695130) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990128) (lf 1071957878195994672) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 84022336846697872777953286) (lf 102263910498362) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 123157785346106) (lf 3691405347) (lf 3691405347)) (node (lf 50033349713947) (lf 1103512766159634536) (lf 50033349713947) (lf 50033349713947)) (lf 3293449)) (node (node (lf 990879889489084564) (lf 868376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1499295) (lf 8265006136212335362102) (lf 1499295) (lf 1499295)) (node (lf 123710025212065) (lf 972878683977744396) (lf 123710025212065) (lf 123710025212065)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3309935) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239321546787) (lf 1035922479140667432) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472097464460) (lf 1103478674856214536) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15638257893) (lf 1044936278955327514) (lf 15638257893) (lf 15638257893))) (node (node (lf 5436088337) (lf 12214919222) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 119858310889516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48934106488855) (lf 1103503965503078436) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 999917876880851032) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768329) (lf 1008923973604081750) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639155) (lf 116561923440716) (lf 12416639155) (lf 12416639155)) (node (lf 990912328639266970) (lf 828753600028393480) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277077)) (node (node (lf 1302683) (lf 1008922871206674456) (lf 1302683) (lf 1302683)) (node (lf 13624729795) (lf 8412580091001303466042) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 8560009907512451268628) (lf 15369789603) (lf 15369789603)) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 8053932056) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503777987) (lf 8486529200181396406336) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 1071957876316946452) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 57727112241161) (lf 963872580610506792) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192781) (lf 1103503963892465676) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856897071) (lf 891813892295540772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 14630838362) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365801) (lf 7896161321232462676012) (lf 26941189365801) (lf 26941189365801)) (node (lf 8191327264458147414166) (lf 134701986218032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1693419988264484952)) (node (node (lf 120409073885339) (lf 981870486713761816) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840795) (lf 126458199326806) (lf 3959840795) (lf 3959840795)) (node (lf 12913153249393756454942) (lf 666609715228344332) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 3422904355) (lf 117658213859356) (lf 3422904355) (lf 3422904355)) (node (lf 58829979623499) (lf 8486511196778003169364) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526599) (lf 828759098526138390) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 125351036649483) (lf 385055) (lf 385055)) (node (lf 783720904639398026) (lf 112158239719464) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430150867) (lf 1103469879702585366) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 828759099868315690) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85771907383428) (lf 16107266160) (lf 85771907383428) (lf 85771907383428)) (node (lf 132504104607919) (lf 119858981978166) (lf 132504104607919) (lf 132504104607919)) (node (lf 12691792317210438565912) (lf 134703462613062) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3227907)) (node (node (lf 2214830101) (lf 1026915279751708696) (lf 2214830101) (lf 2214830101)) (node (lf 12953542831) (lf 15301689444) (lf 12953542831) (lf 12953542831)) (node (lf 14967038159) (lf 7453205258689818394636) (lf 14967038159) (lf 14967038159)) (lf 3178801))) (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (node (lf 55528357404677) (lf 8265006121918684200988) (lf 55528357404677) (lf 55528357404677)) (node (lf 44535388921925) (lf 8855473108646722584676) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273498665) (lf 6272613645666841002010) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695903) (lf 123151745089543) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 1080989262411497512) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 134702523744288) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 974931) (lf 127555697705028) (lf 974931) (lf 974931))) (node (node (lf 84023517546408279781031942) (lf 963882479503720524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 131953878499386) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 8559955857719852957704) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244301)) (node (node (lf 1302559) (lf 963872580610506776) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 7896161326730020814902) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714764448) (lf 7969903243938975268876) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195205))) (node (node (node (lf 9731907717) (lf 3441009) (lf 9731907717) (lf 9731907717)) (node (lf 88859811084653856798556166) (lf 12482723880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 134699301863432) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 828759099197227040) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 12482723851) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 11543593004) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 1103478676869480486) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1108019663920054450) (lf 1071978769453793374) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48930482233365) (lf 1026943867054456843) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802102669463) (lf 125358016593996) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853197) (lf 101164197117960) (lf 14832853197) (lf 14832853197)) (lf 3277079)) (node (node (lf 1826975) (lf 116556286296088) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 8043744288718243676218) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 738671707312914452) (lf 1876069) (lf 1876069)) (lf 3391821))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 53330676293661) (lf 1080981565829988376) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021381) (lf 7896161332227578953792) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603336999258325028) (lf 8781388850795878055956) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 3424627) (lf 352267) (lf 352267)) (node (lf 127005875364007) (lf 14630469672) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 1103463281961631756) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 972878685319921696) (lf 16175177957) (lf 16175177957))) (node (node (lf 1204243) (lf 12886040640) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 8486340038001930223660) (lf 11879702699) (lf 11879702699)) (node (lf 135804653084887) (lf 134701315129382) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121147479) (lf 8560199086184591867974) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573015638421438472) (lf 1080990363735162982) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16577388695) (lf 117661971955796) (lf 16577388695) (lf 16577388695)) (node (lf 14832804045) (lf 1044936277747367944) (lf 14832804045) (lf 14832804045)) (lf 3162395))) (node (node (node (lf 1204359) (lf 3227993) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079196) (lf 864776894657396764) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15638143175) (lf 1026932873280389196) (lf 15638143175) (lf 15638143175)) (node (lf 108203214782563847118798918) (lf 909808493958610964) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112710479093893) (lf 1105931) (lf 112710479093893) (lf 112710479093893)) (node (lf 10920940892388331929636) (lf 102261695397928) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 101553901350691461298487312) (lf 1103472078591655956) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503521126143398363182) (lf 828755801064947750) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 8412697176895033917484) (lf 62125695672361) (lf 62125695672361)) (node (lf 1777753) (lf 16443179076) (lf 1777753) (lf 1777753)) (lf 2007261)) (node (node (lf 8043618172539944263818) (lf 112155286634520) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12550758555) (lf 125358956118106) (lf 12550758555) (lf 12550758555)) (node (lf 15101321435) (lf 8191020978444014092300) (lf 15101321435) (lf 15101321435)) (lf 3227943))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 10469851164) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 1026937271326900308) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143297191) (lf 972878684648833046) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 10470121500) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 1035944469373550632) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134467) (lf 134700241289238) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792259289136) (lf 8560199070791429079082) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 116558702747780) (lf 981884783653765174) (lf 116558702747780) (lf 116558702747780)) (node (lf 864788446912544912) (lf 131953610063926) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564384981) (lf 134704670638160) (lf 14564384981) (lf 14564384981)) (lf 3482023)) (node (node (lf 121506840682651) (lf 13690830872) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581215) (lf 15436021862) (lf 1581215) (lf 1581215)) (node (lf 53332690018337) (lf 828759097855049740) (lf 53332690018337) (lf 53332690018337)) (lf 3277107))) (node (node (node (lf 1122439) (lf 3441003) (lf 1122439) (lf 1122439)) (node (lf 94569074278532) (lf 8486511165991677591580) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104460) (lf 1103458883646619656) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454227497) (lf 828753601236353050) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2214731789) (lf 9060679720) (lf 2214731789) (lf 2214731789)) (node (lf 97318390243469) (lf 131949449314344) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 1103475378200330276) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1666396739890462770) (lf 1044943977549987910) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 963857191810515078) (lf 981901276328181844) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 837769598262853778) (lf 119859653066816) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066955) (lf 828750301493461000) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 6375596059) (lf 105561169854488) (lf 6375596059) (lf 6375596059)) (node (lf 106115221553312) (lf 8486466144289054965814) (lf 106115221553312) (lf 106115221553312)) (node (lf 6913040483) (lf 6051225691885624573972) (lf 6913040483) (lf 6913040483)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 87046200935750735069642768) (lf 1035951066443415576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940565911115702276) (lf 8265105220901695832128) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1099008067021611234) (lf 101165002424340) (lf 1099008067021611234) (lf 1099008067021611234))) (node (node (lf 1400971) (lf 3375481) (lf 1400971) (lf 1400971)) (node (lf 1035927981531652230) (lf 868392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 1103473177566429196) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 1044923081460154400) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 14228185172) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 8486367059599694495788) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415255) (lf 1103512761730449446) (lf 135804250415255) (lf 135804250415255)) (lf 7986667575)) (node (node (lf 85231410240267290920763402) (lf 9329115242) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12886417590) (lf 126458065109076) (lf 12886417590) (lf 12886417590)) (node (lf 1826911) (lf 5682263784414951669772) (lf 1826911) (lf 1826911)) (lf 3326235))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 8264916049926136627228) (lf 1335331) (lf 1335331)) (node (lf 15571026118) (lf 8265105231896812109908) (lf 15571026118) (lf 15571026118)) (node (lf 128108608643239) (lf 6272586621870053474326) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7526974222789667537028) (lf 196619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 981890277923356712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 134700107071508) (lf 5839167571) (lf 5839167571)) (node (lf 16175194319) (lf 891813892429758502) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074117) (lf 15435874315) (lf 46730922074117) (lf 46730922074117)) (node (lf 91880723694654925561987088) (lf 1026915280154820652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526963769431) (lf 134704671424600) (lf 66526963769431) (lf 66526963769431)) (lf 2023663)) (node (node (lf 18143888236565) (lf 126450682626072) (lf 18143888236565) (lf 18143888236565)) (node (lf 483373) (lf 14630715482) (lf 483373) (lf 483373)) (node (lf 15101321423) (lf 7969669056758351577100) (lf 15101321423) (lf 15101321423)) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3424613) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 7822239228152575868956) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 8412724221582542372950) (lf 120410282221763) (lf 120410282221763)) (node (lf 8781695141208057757862) (lf 1044917583901917206) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302667) (lf 1105960) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 981902372551442472) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043744303020015894674) (lf 1103503964563554326) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057856689) (lf 101166881570864) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 30238650343447) (lf 1080963975456096310) (lf 30238650343447) (lf 30238650343447)) (node (lf 1080969475564863632) (lf 116560715481146) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1794139) (lf 1103509466550960216) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 121506840682637) (lf 15033171992) (lf 121506840682637) (lf 121506840682637)) (node (lf 1532079) (lf 7822284278442500816950) (lf 1532079) (lf 1532079)) (node (lf 1585320401457315872) (lf 891813890684928012) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 1026915284114751620) (lf 864785690750451752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129757137707210) (lf 1103472077786349576) (lf 129757137707210) (lf 129757137707210)) (node (lf 13282196222757368004648) (lf 828759098794573850) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3288473609) (lf 11543085067) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 112161729380396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 1103490771363348516) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 1044946176573243466) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768341) (lf 116557293224020) (lf 18143619768341) (lf 18143619768341)) (node (lf 1396180759362289702) (lf 12885770304) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 999920078253867210) (lf 828752500516749320) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178773)) (node (node (lf 1319071) (lf 112158239719448) (lf 1319071) (lf 1319071)) (node (lf 5033746499) (lf 8486529194683838267446) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 828750302298767380) (lf 6913024035) (lf 6913024035)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 123705863954589) (lf 1080989262411497496) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504854511622) (lf 8412697187890150195264) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1099008067021611172) (lf 972878684514615316) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112241189) (lf 100063611633704) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972615) (lf 1103490769752735756) (lf 14966972615) (lf 14966972615)) (node (lf 62129856929895) (lf 8560054952304818077732) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013707411) (lf 14362402902) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 8486421102795223040044) (lf 16040452263) (lf 16040452263)) (node (lf 122609976533143) (lf 134702523875376) (lf 122609976533143) (lf 122609976533143)) (lf 16577781975)) (node (node (lf 120407194837147) (lf 918820090991050776) (lf 120407194837147) (lf 120407194837147)) (node (lf 1573049) (lf 119861129461846) (lf 1573049) (lf 1573049)) (node (lf 53332690001951) (lf 6272559594774731063308) (lf 53332690001951) (lf 53332690001951)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3162463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 105563585773596) (lf 2886000675) (lf 2886000675)) (node (lf 127557845958792) (lf 963886876543598676) (lf 127557845958792) (lf 127557845958792)) (node (lf 135805324288199) (lf 828752501456273430) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 385041) (lf 117656804573208) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 105561169854504) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 1103503964429336596) (lf 6107619411) (lf 6107619411)) (node (lf 1080995317645164718) (lf 999900283486847014) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10182981044251920580612) (lf 1138794) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 91882494649641645356941328) (lf 112162400469046) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 53332287332377) (lf 134703462531140) (lf 53332287332377) (lf 53332287332377)) (lf 3162371)) (node (node (lf 1946378261) (lf 954857684640038936) (lf 1946378261) (lf 1946378261)) (node (lf 368669) (lf 131956428636256) (lf 368669) (lf 368669)) (node (lf 122610245099679) (lf 7453178237092054122508) (lf 122610245099679) (lf 122610245099679)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 55528357404707) (lf 819740901202378780) (lf 55528357404707) (lf 55528357404707)) (node (lf 981896882577490058) (lf 1026943868396666976) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1908841) (lf 1044917583902015510) (lf 1908841) (lf 1908841))) (node (node (lf 1433735) (lf 116553870016523) (lf 1433735) (lf 1433735)) (node (lf 3020201997) (lf 119853881704488) (lf 3020201997) (lf 3020201997)) (node (lf 1531272257522516036) (lf 1103472079396962336) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507124957360) (lf 108863999754308) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 84023517438318590189256710) (lf 981890280943468608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405331) (lf 125356808634426) (lf 3691405331) (lf 3691405331)) (node (lf 1558297154224275530) (lf 5460866824533992112136) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326217)) (node (node (lf 990879889489084556) (lf 16107044888) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 864793395251757214) (lf 8412580088802280210486) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 123710025179297) (lf 1044936278015803404) (lf 123710025179297) (lf 123710025179297)) (lf 3522881))) (node (node (node (lf 9740061023700435124228) (lf 3342703) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540153895) (lf 1080958476085461032) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970472097464460) (lf 134702523547656) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145191) (lf 828752502127362080) (lf 16175145191) (lf 16175145191))) (node (node (lf 5436219409) (lf 12214255627) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 123156845821996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 1103509463061299236) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 1044953873154637912) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233367) (lf 117656804851798) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639143) (lf 117661435084876) (lf 12416639143) (lf 12416639143)) (node (lf 999919527894007962) (lf 8560036922513145774088) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162391)) (node (node (lf 14966579355) (lf 1026937269984591896) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 8486367067296275890234) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 6125057704176870785044) (lf 15504007363) (lf 15504007363)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 131949449314328) (lf 123708011454621) (lf 123708011454621)) (node (lf 14430101703) (lf 1026926275271098432) (lf 14430101703) (lf 14430101703)) (node (lf 57731273252903) (lf 909808493555908628) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786647049) (lf 981886979388424232) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750395921) (lf 1103509461450686476) (lf 53331750395921) (lf 53331750395921)) (node (lf 61030076833839) (lf 909828290805055524) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 14630469643) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 8043744281021662281772) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798002144061571222) (lf 1103500667773452336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 206716307161192)) (node (node (lf 120409073901723) (lf 1008892084880637976) (lf 120409073901723) (lf 120409073901723)) (node (lf 3959775259) (lf 14362165334) (lf 3959775259) (lf 3959775259)) (node (lf 12913153249393488019486) (lf 7305577262904345001996) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 119857237147676) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 8855446078252865290324) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526567) (lf 101165136642070) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 126452897726488) (lf 647199) (lf 647199)) (node (lf 837765199746654346) (lf 963886874261880872) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14698586323) (lf 1103472078725873686) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 8560081977201117233194) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954848892909928580) (lf 1106040) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106114751766673) (lf 123157516910646) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691900403601495457816) (lf 1103503967784779846) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3252619)) (node (node (lf 2214830093) (lf 94566053412888) (lf 2214830093) (lf 2214830093)) (node (lf 12953542815) (lf 131956697071716) (lf 12953542815) (lf 12953542815)) (node (lf 14967038111) (lf 7969714092754625363980) (lf 14967038111) (lf 14967038111)) (lf 3211569))) (node (node (node (lf 73735) (lf 3309929) (lf 73735) (lf 73735)) (node (lf 10773096719422698307588) (lf 8855301932278463594524) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921869) (lf 1035953266674679908) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642343) (lf 828750302701420570) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695919) (lf 126452897726504) (lf 1695919) (lf 1695919)) (node (lf 130304007577771) (lf 125352379449384) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522401300) (lf 134700912377888) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 974899) (lf 130854232637508) (lf 974899) (lf 974899))) (node (node (lf 100615985488019) (lf 112159246712908) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 12483231802) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287405265141786) (lf 828744803935240200) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260685)) (node (node (lf 2214846491) (lf 1008908577555300376) (lf 2214846491) (lf 2214846491)) (node (lf 12953526449) (lf 8265096208204882935862) (lf 12953526449) (lf 12953526449)) (node (lf 123709958095008) (lf 8560289126291302236172) (lf 123709958095008) (lf 123709958095008)) (lf 3227973))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 79174032212100) (lf 79174032212100)) (node (lf 88859811120682653817520134) (lf 12885426216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465223) (lf 1103500665089097736) (lf 5436465223) (lf 5436465223)) (node (lf 1630363545429098570) (lf 101165807730720) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715081) (lf 12483387450) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 131952938975276) (lf 7449485359) (lf 7449485359)) (node (lf 122610110882003) (lf 134702523793446) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007269) (lf 1071984267011932264) (lf 2007269) (lf 2007269))) (node (node (lf 48929945329673) (lf 123153356161031) (lf 48929945329673) (lf 48929945329673)) (node (lf 12282388647) (lf 126457528238156) (lf 12282388647) (lf 12282388647)) (node (lf 14832853149) (lf 891813890416492552) (lf 14832853149) (lf 14832853149)) (lf 3293463)) (node (node (lf 1318945) (lf 981902372551442456) (lf 1318945) (lf 1318945)) (node (lf 1017928978064261315) (lf 8265123232001670463546) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 55531981545509) (lf 7305649324896429572116) (lf 55531981545509) (lf 55531981545509)) (lf 3440973))))))
set_option maxRecDepth 524288 in
private def p38964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c7b4506f820201fa611c4f7184501fe014802300fd1fae3f5809aa0d741ac0b2506d80d2059c835c0211f491dd64398774a0d31afc252506787b208aa832c7e70e991d0e02f80890e86413a828c05f20a13fae7f580c29f6f0c047db47f5913e1fd2831c08f060e038222ac09108a91d8e02f80c30ec622743a68077000e3ee2830c34301c13fb60618fed02ad417e07e905c88b3024422c505d80d60c24070505ba002084a82cc6b90951415e2e184a2a0ab03341a65047a08e1162829c03b0135414614c83351eba3eda827c47d00be0fbc20a504d80be1052825c0c30ec6227440284a4a0931fac04b504780560382822c3850ca101d602f800900e91db63b680c2a087017c0ba8156889319f42244f318b923cc2820c75110111cfe02f873ea07f1d8c061503d81861d8c44e874d00ed3ee67dc827c910b228444286e6a0772014251503981da01ee02f807aa06f017c14a803f00e540d63a887c0a0673f7c03d503182ea03b414c82fd00293fc602f80749f8f017c02080748f571724254401580be3fc441e87ab04f600540038fc69fe3017c3aa877f1fe13fae7f58280a05f0b141a34fd18036030c7e8873a8f6f20f43db4fd3811e3f4a816c06903f614240b3502b87c20e5a3efc88d0fbd40a612082f29e6f1b3479b47f18faa1fc27b1c1cd1ec51fae3f580c2a04f015c170824104cd1d963b280c2a04b0f941cb4f31818612a47988762a0470c343685021807a017c07681af00ea1dc40994fdd847e3f7280fc05f01ca025c03a901d8ea21d7280dc4b70b2215627d5c06b1f55406625884d6855f021c1575017875e2d6a3e8c8a10fa140563bd8794a027019c0288fa4a023203c3ea8760a01f03f417383469ffb022c07e82e71ff940364ea8b91025a291a805c30905111ebe44087ae9f63030c7d88074a013032406a8fee9f3f12c429c8f9e8e931d2440c4fab86123eaa803cf730b9d20be450882ea00b173c7b9872091272254449476b8ed6030a409c8a110253ebe07d8fae8ee31dc444f874e8f4703e43d14fbb80d207e47dd47b3913a1eca801c2370c4a0a0a3d3c88d0f4d40063ca8751911a1d427ffc17504191efe03080c31fda05723dac7b50f7e0cc23adc89f0eb53ece7d983309ffb015c0564ffb913e1ed27f5cfeb0f4d3fce10f83e69fcb018c7f947eb8ec622743ac47a38116013c0564745809e01440ec47438fe2030c3a2876c8e731e8c3d587390e861d343f78fe48ecf1d9c061473f81861d8c3b387390e7e1d343f58fe59fca01da7fcc0c3082a1d9c7fbc88d0fd53fd63d5883d0fdd3fce11b827c9fe301cc00281549fcf3f9c06147bf913e1efa7f7c05100fd3fa67f480c28ef722343bd4fed8ef63fae44687669fd31da47aa81549fcf1dac19987c38e861f0a7f2c00908293ebe04581cd1f5d1dde44e87769fc7018401f80ed02ea3f860398fdf81863ec67d8874c9fbb0c54035837705111e36439878c9fb71f9c3c84fc39f861e8a7ecc1e502a93f5e44e87a28f13227c3c44fd5811e0c447e9c24105851f9e44e87e69fa3227c3b24fcf8f22083a7e6c0f3041a030c7d88790834f02340d34fcb81920d1a7e4c0f900fd1ea608981648efb1df443987a89f8f05540398fc58eee3f0e44e874c9f831e4c7dfc89f0ee109c604782709e9b02447a64fbd8e861eaa432c8a110c93eee1bc81649f731eac06187430ed509c618882be84d309a40118270835702340d54fb7846e09ea0d5c11b03553ed61978fb381861ef47d8c89d0ec53ebe02a80ac9f5b01ac18a8fab847e0a2243fc06b062a08fc14547478e8e21fa7d4c025006a099a7d3c10106953e9607f807e9f4702340d547cf8e02161c272474b8e961f3a7d0c24904961bf27bfc58b1efd3e7e26c8f9d90321c843a4c74911313e6e10285ce9f33028423c4f979e9e00da7cac24100ae09aa3e4c8a30f913e4e25884d89f2315f43954f8f82a20dc2443c8870dcd205644a88148f071d243c14f8d80b209aa7c5c811105b228c4164f89905a228c4474f8782060d1a7c2c21f0bc52076451881c867b0d1419e80e08d931b243954f83806200cc2fd4f818b16028410e81d69eff086c05081d69efb1c3c298815109f53dee3758f2c9ef30c3c15e4f778b0e1a342374f758e3a17347b9c893112a21127b8c4af09ad3dbe121824107553db61d5808f04820c4415e4f6b8a2e14440924f6980ce040403f4f67822e04f2291c3f50a453d96048849107ea11627b1c11302793d8609e803104d93d7e1988f5d8f4622743de4f5b892e07ec28b85c09eb3033406e82249eaf1fb47aac8730ef93d4e31686370df93d4606980d9006d3d3e12182450df93d3624984589e97126c0704f498232133a7a3c58308e93d1637886f70a3d3d0e0f885c09e8303fc0f682249e7f03fc79ec06700fd20de44e88369e77044c09f422d8b0611e2113c22d0192089a79cc6910e553cde08183e506993cd62518f338fce3cc644e88048a47024424884508a3b148c379851c9e5f1c2429d87209e5b162c3954f2b887a1a0a794c71f0c0a3c9e448884d91422132792c6ed1e471a44790c5830e553c7e21e855c9e3b191c7894f1b8e0e14cc3904f198246069278bc7090e412c461da83b7162128c652f83b314613c5626084c3006d3c4e123830f05213c462c88f0f896e155a153c277054d) (ReplayFast.packedGroup 6 0x15728a7c0630fde3fdc7de8767002209f28a6c089091221228a5c08b01f603828a4c02104cd451e04581d6a28b08b422a51438eb61fa26e4c0f101ca03bc6e4514187de44fe20a913da0ca01da89dc49703d614448928569043a170289cc04300c2039c89b88890eee1d6289bc1bb012d44d637f826ca267010407782a500ed44c62c281daa25f010420a912da0ca3fc2895c04f015d44a608d908c8b6716cc262856ea24f07cc08d81a288ef1a4423b51258ad23c62891c30b219e0d2a890c5030add447e0f98164a23b13142bc85a30add446e08a81eb0386068a88cc0eb008e118c04d51178346069c091856e8f6b0b1c11987b4a22b1d3403b511383da0f8c1155111807e01da887c033022e0464212863d8c7a190c37e510d82063ebc0e6805505d602bc0a3910b8b0e4426380872aa20f022c0ec51058b121caa881d07903a544062c580b0a1ff1c5439a50fd8b5a176a1fbc3f907ee1bf287dc58308dd43e67e1827ca1ef12f427250f590d220c42ab50f38d5e1cd2878c30b02060f8c1a350ef8962155a876cf6f04d943ae2c8820ea1d3125c21250e789022122872c06903f20382871c03b08c63fc4870d01d0131437e40784a8a1bb07ec0b250db88c6129286cc0211e793f3e3bb8fcea1af07e418583df06f20f5a86ac30d068d41f6034907ca1a70c0c3b350d18a9e064a867c6890e5543361ae83aaa1971a2c17a43bf877e03827a5c1fd1e9543262a390c7897a1f3a862c5cb0945430e1f58412a18313bc0b350bf822605b285ec27d2177006420a50b9870e0e0437e4f4b86323d2a85bd041094542d6800820ea1671dcc09950b188c60262857c5cb041d42b63198424801321243b6874d0fe201dc0048412a02b171c279820f202a055a7afc2fd0c3a1af47af827ca15713dc0ae50a990923f3a853c4d5026942960d68144a107420c1eb50a38b962842850c02904cd0bb6176872aa13f0e640c7426f9e9e09ba84ecfc31f6d426e3a88076a11f014c79e508386321cd2834c3690719414e30f905187d61052826c3e10719410e3898734a07f0c64818c49901c11ed617d87b505613dee3468f7b0c1d40864168556a03f0e641ec83d6a007073c3954fd983ce21227e2c0731f8a3f627fac7130b5a1cd27f7c0511e793fae0a1858903ad3f8e02a81cd211d3ee67fa84148fd7020c3f54f6180c63ee2588c0631fd528c607b90688e8712143a148a385fa414239cc0650e7122860f08fe2913f03c425147ab89021eaa224c089089122760329002912b042c810488d8106407a445c0591ec122260f09082910f0784821488383c240c2440c47f209921de041905280ef017c03b407380be01ca03cc05f00f1063e042818e84f7018c13d409b8106026a158c087056106460428190832702140c9441580ca105204bc083012d1116044844488270194209441980ca106220bc065082d09fe031827e8507018c141427d80c609f2140c06305010576030815c82af01840ab415980c205620adc06102b5055603081548887022422144478112111a04cc08301310276041809c90eb127423242b3810e0aca439cb11146121be0348fee90d32254443485b912a216a410c89510411f3644a87cc909f225442747fd91421ff239ec88d0e79209e44688268f3f22343cf4773911a1dca424c89d207d1cde44e87368fe7227443747d9913a1fca3ebc7d90fad1eee3ec87ba8f631f643d847858fb21e12423c849108d20d642488349033212440c48039092200a431c88110d12176440885c900322044004851910221423a0c8a30e812186451886290af228c42b47d58faa21da41fc7d510c120f63ea883e90571f54415480f8faa203a3f2c7d50fc90ee641e83b890bf20f443a483b907a217a3d0c83d0f410d6e439835a905321cc41d47dd90e620a23cbc8730f2d1cee44f873a8fa7227c3ee479d913e1e72373c88b0dcd1f1e44486e68e83220c37343b98fa60ee21adc7c706b5006e3a0801a8e7b1cf400d473b8e76006a39bc7370035426618883c105853ede0318fb69fb3043c0308fd8a127077c849500b80d6402a7bcc08f1ef13d9e02c8f6688a3024422840b1811602c2308c6ff0c213c760358f1c851301ac14444538122114a22bc09108ad0a460358290851b01ac146428b80d60a2a147c06b051d0b0e04782c28577023c15d42bd811e0af215fc08f057d0b0604782c089cf1c04273416580d205920b5c06902d505b6034816c815f022c05740ad811602b2059c08b016505a6034816882cf01a40b3460f8dfe183a30bc6ff0c2d184e37f86128c2b1bfc30a44ed8e0213b2274c70109d1139638084e489d71c042754f19811a3c620d2c08d0349068e04681a2835302340d44f1380d63c4a84bc79504193e96034804f1f4942560c0820e8f5301a43d45093810a042c0d7818ea1231a34395508f81f6022c05780ad1e460892846c06903da05926f8c69105e136f66de81b1035e36826decdbd036a37c2835c06903da41aa7e4c04f00d23f22845c69108dd422602a813ca10f07c42eb8224884b01b421244e389c6051a3fcc7d50ff142163ac8787913a1e1a52cc3ad14b1420e084816f02a9420633b834ca0ff06f4107507d83da038283dc23f04d91da6211852081871da40615079809e019c7e4507780a63cfa83ac5490bc541ce0298f68a0e3)) (q (ReplayFast.packedGroup 6 0x3cf4968c023051101d63a987ed00ea104a967c2fd1ec11ce639c827ca59b1bdc37d8250a59707cc2868166a59315fc0ed52c784624b16182827ca587050c09e92c18b12139295fc4a32137426c40452bd88fa1174221840925771f7c3fb52b981ba033411552b78ad23e8a95acfa105114ace0568f2d01614ac62a98192a55f01840f4876aa55b03ec0e280aca5570ff437e52a9804604f2953c56b0a454a961808282a54707240a345b38afa11342d952a18b5a4a7e2a485daa53b08842ef529b83ae44c408a8fa2a53312541fe8452a52f16b42a285daa52b085c4c3529390c620ca948d1451e8d4a3e4e88a43025a2e32946c8c5025a243a945c92704b2233a944c06902ce00b40704e5580d60a2c01780e09ca3224442686029b5f14cc0a88daf1caa117c72852838d524a063888734a34b1c1438e498d897a1c6c37e498b8bd2180a4c3c5850bbd26160f791de92a7075c0ea80550161253e2f8928092971c6c28d49498bd2469433f49318d2e17ac33f48e58d2202ac17947afa5060344017828911e2498c1c980d30122022c047894b0cf61a3c35b82f305ea0c6c12987af129e23944c3898d04ee23a67538eb10cfa3aea3d7c0d1005e0a243d7898b12a623a44c782770d2e3aea3d7c9490e3e225c3d788f912620a9c469494ba5060344017828911e2498c1c9894b129e2394942898692974a0c47892630726252c47080d301a2238c35b86971dfd252e94188f124c60e4c06980d10122023c4a58ec31dde1adc4c2867d1dfd252e94180d111e2498c1c980d30d6e03440178289250a252c77f5287909e21f24a5c69712954a1613b8eb8a50723c4931893d927a250c33588d2a1f343e403b48f191e223fa925c12d24954a0633a860ea4ff049c26c527d812202342bf8572a4f70c04424527986ce1bf2478c3af11e149ae2c1926aa4ef1014373c6e724eb206426b5273811600b400f808d24e3050c0ec526f887a3c426f4cdef1bd206c46cd52598af24962936c46308ba3742935c68908e949a6045801f011e00bc13682f4a4cf022c04782f305de1a3c91d52658a961392931c08b011e0d0491f52618e520bca92ac08b011a49523b4c7170ed1463e2c08545231d497e24486a710be1daa4a4c7090e0a252292ec579044911d6048808b08e9496e2f48604a4b3024404685a70ae5495e335871ea4ab161410f81d6a4a710f433f5251887a155a927c091011a15ec923524d918e22c409689129f1f1c3c7c7524b895e14b426c5249887a1a127f5c08b005a007c0468feb03a5491e25f8574a48b1ca40eb5243803e00bc133462b8c561bf2920d13505e948fe34582f2a28312148a0523d85ea48ee00f802f04d91d2e1b8874b0e3d48e6048808d246f13142da8576a46b1c241b887210e971d2c44d523380763fc480e8876a4631d2426c522f81a203141a54dbf836a36fa916c30f048e0a2a915c309243d48a6126824f0df9489e37e824f07554896788852f0b22488e41788430b9d488604382fb0ed5487e11f828aa43b018c1188736a437040c1f28346a433189420b5217821e3fb290ac45308b2484e2be91aea42302242438848a41f0a9475c520d852a08c412f520b82f2056a904c0fd05ba02c2903c1f5074e068a902c103240707bc0705201820647fe0f880e0a3fb0c1c16d91fb84820aea8fcc1ef06160f8c1eb51f79bae010c70d51f58bd23ca28f9c4b10ab147c6793871ea29b01a48a651ef898a4612303c5e90c0d47b622f845d1b3947ae8ae8680a3d31b148f3c747112d44b68968412a3cb36940bc8d8ca29b01b428e513d89321cd236fc0fb1b450dce23f913d082d0db61b686df06e541a61f090688f6b19f43da47b98faa1ee2223c05902850ace0f2810f031d06361858346801b122433e830301d6117c04c87590f661f642228447001a00648a6818d0565478e82084a4a3c3407404b50a78096429a8efc08f062203828eec315051104d626a81351fe1476e09083a50b6a3e8a3b8c109021e363a09ac771026947660908fa2a3af1cec3a74fed80c23fb2842d085012d47562fb91d38e321bf28e8c33f0d22473e05182f2a39b123430d8414a3971afc19a51c98a1a471e0f9811b02d947160fa83a706220f5a8e1c3a705810d3e07e80b086930d3c0658348a383162c05581daa37f46fc8e08a930cce2f028e0c66b0cca2a2a8dfcbcd237b2a443348bbea377179c30251b9895e14a426c51b790ae212a8dac84d0c0946ce2c0872aa363160427251af898a15c20a3c115034505060a38021028146b637b860ea35712fc3e751a98b4a114a8d3c4bf09c9469630191a3909e219a8d0c6870db1467e2bd84bf09cd4676409884d0c061b8426b519b897e13aa8ccc6ff0e55465e33c860ea32b1c6c2925193897a13a28c8c8630d09463e25e84e6a31b1bbc395518b8afe46128c4c8610ff5461e42185cca30b06742b85183881646063e98806a2ff082c2e8517d827613aa8bdc5f50be600da8bcc4bf0add418619d9060a2ef1cd48bac6e90e5545ce35886af042e177a8b8c6b101c1085e10e821701c145be8a585dea2db0c6435b516b8a96176a8b4c3410da9459e189916584820af28b1c0890106456a8b0c089010e45528afc6850e3a45764498866a2b712742335159a036455e41888930e4145562f48684a2a7125435b51518962) (q (ReplayFast.packedGroup 6 0x1b62871c0eb21c51eae07a87aa88931224224489d8606227244ac17b1129223601d888ca4cb1604932539f8afe4e7a436c57b10d94d8e23e9362a76307dc9a3533780864cda987c58b261d3cde1868f36a75f07b40b352cb82364b2a9d6c659237547be2bf91eea23f046c88f488980c2222243bc0e510ed4ade0fb92b6a24b07dc8925157a2ae4ea405853aba33611528c2c45508a600d41fd918505814ea60118025274f0af406f8452a74b1ca439a86f3074e15c29d1c5eb0d094e863128738a73f06742b9539d8e524e660ce93978ae21bec1d553938e5245aa8abc0cb019a0af401a8452926b126c18980e0924b12742e647498e923c6a485c54b0bc5234610f898690db06749b3455f847e0a2216cc86d12760b642af890b0d2223422afc55f272e24a4044808308ce1fec43093928abf4e5c494855f10da24ec0448083126a242c24e892522ae200423484050f76244249ac2d910da24ec360869111de24d48b085e910ce0b444278604a2af225c16c886d12761b042af872922ad4e5e436893b05b21a3c468c8ef064e23428abc5a70bb6149c2a489411232247e383871c8abf21b449d82d90112020c043891f0abe242c8ab88331002119c35f88632731455e48f9157124a4e5c488854b0e520214044855b2737163c2ed455fa2ae249448f93971222152c394808501121a343e78929126a12b42ed91610b1e21ac41a855ea72f021404491511066218c9cb8085011245444198863100221b449d82d90106021c23386bf27333cac49a5157923e021404493991066455c8a88910a2af247c0428089273220cc2ae84ad0e52455c272539990da24ec400886322c64e5e485868d12524e4e8b08934a2af022429385471282246438388fda2ae3c42436c729010a022404186890d0e24d4485892922c221ac401883508d2101448888fd124a21b448f855d1e2212b448c88f78a8e1392436c729126a1a1c494916110d6200c04480830d12242c23484051222219c44984bf09ca149c2a38941264224623ddc54b27310b66041808711ee24ec345868711de24d4494916110da1eec16c825911a123f60428089080a24442a584e5095a12fc2ae891e91ef250446880850112021c9c99397078623dc384925711221f4449a86850dc60e861e083a111f94e6625f91b0a72f219c44983c324ae4e5638488f6a727234433580850112241449a939310ce21ac4328893106a21ec92b86c50dba1c0c383869512321cd42da858f0abe247a9c9d16112521a3c1d988eea723197412c91baa71f0c24147413789aa04da9c6c031004209b29c5c23f05194e268ae8720a70f1b1c8f38722a70b03bc39c538387ca4d629c0c49506261ada39cd13f0e714a9611b92a4a6ff1c4c26285b50a354df62da91aea6f70eb44e2537980b205129bbceef1dfe19f47614e63880a181a6dfc3b7160136e66dc8dbf1cc54dd62c084e6a6e7040c2f053718e3217c4325536f82020d329b6c3ab05b63db29b5c71b0a2e0e2a95bc123256d4da62e584a8a25703e48954f3b80a23cea9b3c4bf0ae1051e0fb8146a6cb17e401b536387da11742214f79848e3de29b0c04d0c02102a87fd0ff07ad4d7e08d8fbaa6bb288c516825914854d6e1a3868b069949760e3925d03494d66081822304560d1c1a683898b0a4c721c1c09100d20e241c18fa10dfa0ff401b535786120a2a9aace0d1ab641cc6fd535388c6011c075847f07d64d4c86187e91fee1f4c40484090a6e128a9a9c463008e03ac2968531081246042514fd1810a043c0f28fd0988314b429885331881394638285e71ca21c7a9a8d3150e3d4b1631292c4a203031c00e910101594d3e2c581da8f3f1d743cf8260a69b161c275534b838a02ba9a4c68d0dfe3c8298dc23126354d1e2b581a4a68b099c30a5221855e1edc910534386d247126dcc1bb035e36e29a0c1e9267f13dc0ab533d87660cc299dc3b5065d428600e90a0a66f06ec99b5339810e08dc39d533781ce026299ac7730f154cce2c190cea6631bdc275532f8b0e4cb625e84eaa6570b4c04d5329912e1c8a993c83d0f014c96118827aa6471bec37a8524a6431c1c390531f846e3d827f2c3011fc94c76345872aa6370a4c967531982ee0784109423b81ae031c1a64239847608e43a053178e3a4c563a0888e9af71fb47fb8f550ece003c0ab4d778be21842329cd7b1aed193e32986f10c9d4c4e0f08d8ca62338fc0ba8e7ea61f1a440558478a61b0fbc221521783ca485a985c713117d4c262bd872aa60f0354063822b25d54c163448452a27f0064003913ea607162c86753018d0e183a97fc0411fe24bf620587d30e9d4bee1a083e6a5d701a403392ea8297053c0a58fd0a5f31d343f38412a5ef09b497ac68f0e554bce81b874d04f22122897c3eb225d4bc681a8330917f01b403484bd0a4122ce3e98408915322a445f88b2a5df360c0bb8d5ea5d74ba49758d5b00d2019c976c16f1abd4bae03492e900ce359a974d2e902ea05ec6f152e99bde05c4719477d85061df40ae4e8982ea3a226bdc2931af54b9e4208f7c917f09dc45f52e585b60d1a946d28d11594a2e94588eca5c715fc39552e180da01a40338e411afe05d474052df85320a5474c52dd8d1e185a96dc5f10ca14b6603680671afe0a6476552d7805209b2420c81d10814b563488f90a5a7) (ReplayFast.packedGroup 6 0xd8c1b290f308a600aca36541b96e62da45b58b6116da14d4202865b28364692a39c65b234951c606580df0676114c1798025015d51be5218a391ca22912a30c3fd0bf54ef68e794610dfe519c1e093e127be506494183cd055210eca378a3314824ef4522546f879a4a0c154843b076a50a45b48b35277b17ac29a93bca8db024433c860f0c2e0ff41328036a8d717c43398610a8d328e41da8b60a8cf15e43955465899a06842b8546187825182a31c65b0e3d518615488c5239e10ec94193f9a7c250649ef93e32852455432d886727f2213c1da898b080a2d82a2fcb81178639462028e50a8bb10147b853f99472290c20293f8a8b71c5c32554558cd2288a9facbbd0cd22a3a96bc3f50922114a8e7c57f231b06749fa48c58afa1a0c9cc819f833e23148c680dd28a94636341819f118a50bca2b8091092a0c648e748c58d06067ca178091118a11ac17a938d07a2516c0d290f30dea0eaa462c3d10d0623148c683aa918b067c0d28033283e11620cfc57d23320244341844d0afa4e5c96b819f118a516e83091cf06321b5296bc57d089a0244395834123a21bb417882f30ae202a40cf83bd25ae03828e7d061239e0382a2cc46b0e55515e33c86d0a8ab11641fe9196a88b0324a2254538e261bf2a28c891105e3c42a27c091289b3c54272544b827200da91ac1512469512609e84ea9ee7173c7b9871ca88f3e242ae5445834a03340198458a2fb161c8be5443860e0b0aa20c21f2535461e4179186a87f0eb45ac543d96aa0eb45b4541796a60eb45b34683a82e1a0aa1dc8671126495aa17c02b285d50e637b864aa86f131c01b5435872e33aaa0bc0ab282d50ce0198025028550be06c8458a82f162c23c53cf8b1646623e3c6e90e691a0e9e7868322be50bca1993c122be0aa421d93cd279212c42f4868510d6218c41a9151282e28d41ce87c70e061cd2a0bc43b28660aa49e093c90bd21a141d8941722be4efc39a852b0e262d42a19cb5328630ec451f53518bd61c149a8542f8e6a0c4437893f70585206640c8852a2bf1254189915ea85b1c4432a542b87fa183a8c8c24f048218428afc2c3006a1162341d3cf23221a0c8af53898e0a4e244985429948a0ed45b654278cbe4692a12c1f302360692341d423078250649f086ff1e420f0415b82b51eca0aa421d93f3284e28fc52085350d061c4c38a8a3d14663c447c48f168d073d94154843b0d060f345198f17112221944988685284a2912341c6ff055210ec34a849527021a0c22c85f110ce0fec44986fd1e2e0d745195427876a2da45b38535282e24c4341868516da1a54a12c5e52849505e258886710d6205441a9416a84b1c4432a83cd0511457e8c893cf22bd506652583b516e5505e8a881b709b1457e8af85830e561ba41e88735092a505c051822ca7d72244391515fa8460f04154843b27da4f84a0c92810e6a1c4c9e5915f076a29245258a43148a19949f58930a8330f4424a872f08b2505c1fd83fd014650643938478a8470f049ef541788b200ac8ef541590ca21ec361540d876a2d9a8c8d3cf08765034a0b8495283e160c36a82db055243cc94186f10e261c549168615071e50549ef93ed23220ed451f8a23147a2914519859104ee3ada8c8ca3703664642a10c2230bbd3e2e25891511f16135a9fcc5e927f2180aa0fd17521e5507626481612329506e8ce8890a82f4f3c04884590056505c1e89060a82f4f3c22c83fd07f6505c37f86d50e5e5062a0bc2b7279e1164012826d282d50661d186fca82b4fb4a0a8b6716e648945b25417a79e116401582f701220ad405183d101c150561da8a3f1496489451e541381ee412aa08c12d1f3d503e012826ca3232d8c5b38b6b22a217a48c88832a81b0adc84c5405892a1b529e7d405279d502e1889294a8133f5417b540786220b0a26fc53509bd5016055857d08f1500e01480d70585500619f82f6a7ff2d3c1d68b62a7fb17449fdcf730e454fe68d1868490d321a44338684a7ef090430a53cfa79e15f49fac5710dda1caa9f9ca49076a2dc29ded3bd1e2d457e5b58b7316e22d942f486650e0e457a9f8c1eb04454fbe0f580e0a7db29041da8b68a7d745748d253e9a34618129f3c8910e394f9670a8def0b9238629f1cb6b076a290a9f0ca3b076a2d8a9efca47076a2dba9e7c3a727ae4f3a9eec20b13294f6e123830f05854f665ae83b114914f5e06580c9058600c40d153d5822a05129e7c44d279d27c629789f0a7a707ac11453cf81224f3a9e8cb55076229029e7c311240e07d401380e0a79b28ec1d88b4ea7932d5c1d88a42a7774f249dd53cb8a6a14a45d153c9876a0eb451a53c7875a29f29e2c66914fd4f0e1c78d2ea7832d6c1d88a46a77f292c1d88b5ea77b457434253bb946e0ec45a553b98a6a14dc4ec53b783d60892462c8c5076a240a95fc0f1257d4a6e2c2929aa02b078c80a4137809604da90ac4952429394632d8e50a4831c94920407581e201d295ec3ed25794a163319284a39703dc8e5509581da42521b9c0f106e5476e0fe91daa21f12648874f5f85363d7a9dac48314611d0e0788742914703bc451525d83d64972889c10322254cae022932aa673018c99c52d386124b4a958c1e725612636380898ca41b00fc9065219891a4862858c0eb216148161859204a26f010c89b53b38d12)))) (q (q (ReplayFast.packedGroup 6 0x507e02a80aca44b4894a2f943908aa1254a2791690d16507aa27d225279d507e0cf941f0b124f7aa24d30f27bd511618486d2a44b067c3809439244a16042ef944508aa115c01a8033004a0feca2484eb03861cac34594770dea43ca912d225287210eca2f8455079a43cc3898baf17722d245d18591096e3c4441888211efa2762a17d4a516e550862fc86fca44b50e40cf945f08aa115c01a83fb250643cc37a8713078248942c085df284213ac0e194770d16507a912c457004a00cc01a8455285e1c0421d92250bd2520c2c4944f0e56149c34594b10cb651cc44894a3109a20bc432860522aa0b3457a8f1115e5520e06e843b034a0eac15491552852219c4499462a44b1c0421d94830b121cac34389d117622e9c5b58b9b04164892a41c3fd006603740d291570d160eaca0282db0c2a4f8aa3cd4770dea195418a94aca8ef0eaca36c3110579517e0cf94458d12442aa10c0dd0b0250826dfcdbf149550e61e09439033e21b48ab5421819a5082a1cc19f26131c043459308a7f315ec25f868380b213aa0cfc683033e2e429a2c68726894fde9fb82bc833f0f040cf52ad896e2c728b4c68b22d147c6368935b0dad381ea1c851a91fb47c44c542d78a5e23f20cfc68305ae2e545b18e07033e4ab45c6419f8d064a0c5c785eb05ae2e2421d9463112221948aa867f05521a5439a8ff50dea2e1c25b93f916ea067c72853f9a8c622444178f1f03120eaa703c683172a0b5c5c4942f08762e2c9418b8f27f2381c5c653f98bd6518c448882f10ca3c4433f8b870d2a410a728c3b315e11a0e16b942f07821a0c703c6871c0e067ca5546839ca2067c34193cf87824ef6a458afc9ca34a0c3418bbd28be2f2a341c3c105ae1a0c72892ad8dfe1a1c703819f0e56115422b858501ba43cca02803307fa1bd40d2936d0c29394616b86831ca21a242c1819f255949d64c58853a4ea214a728c2d70d06115422b80df006a4ef415e8e50989b12bc6264e51a1e61bd4941843b1ca24f3c39485db0756149c0c483b316d62d9ca5a8b60a79f455c2c2941ea77b0b5c22a928308ae43cc37486f50d0600cc06e843b0d161cac2c281a507560aa49fc4e078d0e381a341c68307820b5c34393bd279e381a9dec68705ae50bc22b946d28ed455e8ab94828d070f0416b9479296e17a40cf8689250650bc048843b0d064ef434a86b10cfe455c433889307a203847cc9419148214d4a224f998b163e62a22d41928e650a29dec2d708b200d4a3c819f0d1250bc0488735079e0f4437a86e901c20af4796944507551a0ea3c819f0d124ef20cfc68905ae50bc048819f0d060f44a0f9060a96f0f34941843b17622f045d38bbb168214d42f5870511fa2e6c38987350d2a3c5c44888650cfd51e694182d708aa43cc37a86e90e061c4c1e09478a96b10147c554b383960bd2a3cc457004a00d422a941b28f20ecc7285479892a10ec345872b0da2163432b826d296617a4a3c886722aa0aa417a81cb075551e6449884f0c061014a3c8b84a9672ec45e08ba7173614d4a28d4510e3952c65b694af87662beaa56c2890ca94ab62ef93bd25594fde2fa93f6a8172f0c959c663151d067e2c5819ea55b50bc0488459228a009407d92b3255a02b4377940b07552cb61d98b2ca947528c5b453cfa79e067aa55c45728db00d4019946ca95310148ce54a784b23ca2a52c3b31601528e1d98af6a9372d9ca4ac3b315e91a0e0cf868311c9381e9a293bd08b137de6fb8e070c4a37faa3ec0fb01594e9637486eb0c95398e2c185da8acb13dc6d342d78aca1a2c3448e6305ae4e7657883b714754b4e08092d285af159434486870d1610ec941918505ae51f452342d78aca526c16b51858e524e748c2849527490b5e1e0868925061a1c345843b1ca20b5c1d98b7285af5284a4a83b305ae28dc8aa82a92739525651c9479273a22441549494a9430ecc5b54e519ca22c02a4fc1650a4952761549154a93715941db868b16021a2c343868925063942a4cc83b0fdd0b5e20282d6a8ff0edc519539987662d82731c7291cc64e72521c3b7148515969cc857d233215928bbc857111d15969cc857d231a0f042b2947f27be15f48bb8695231a4a0c21d8a43145a29142f4867f10ce213c9c88a22a92f14d45d9549590ca4552a49c2591505408e81186d8a9231be47b6548f8e320e2a4a5c4c51295523606d8222a9170ecc5b7548987662be2938c0a124e1521e38b84230a35521633b86d0a8ef4d14a3b53998aca51fc9cc83c1290728b41d98a36a73315fc9cc941f230951fe2b2947ea9031a54368547f8782455aa3ecb8115fa2ef45e18405012a179c23487ff109e180c32d8bcaa8f71cd434a867ea8f32dfc5be94638e0a518a728caf915de394457d5477a77a114aa37c6950da94e662bf9398a5570fec9555345806a00949a253bd81be0334a3753a7812a11a28abc3b52779398e9d393a922ae067493842d790ce21ac42788031cc60b5c2344c558b923152a3ac3b315f951c63798570a8df0d1ca0253bd876e2bb29d3c03100664e9a9a2c3fd2689473e33c8610a2df015c05745658aca473c1e093e0918b0c6c1784565918a4ef48e7947107a245bca3a92830aca51bc525516f812215e4a0f8453005641848b782f2a8eb4ef41e09283118a0ed4a0d85658dfe1cac2b283ab0dea) (ReplayFast.packedGroup 6 0x93ca514257a62a3c5a127d4c304ae0ae41e6947529b6093c29a83b315ea2ba45798f1705ae16444108891113210f4093882f108e4e6480d85cf0b16513a127c535277a0f34a6d85e907662ba45798f17095e2244447874110260d4426b824f080a4e6215cd4a504af0ae4a618b7304ae0f345b794db16ca2d9c16b843b087a2d842c5843f8d1211ba168c689163e196ca58825d8d52521212bc3cd0a6a2bb44808b6f16e2536c5b28b670cca12bc2c882d7163e1c7421f8441059a097412b82d11122225c447882f10ca1d1c40e85590d021b1c27d869b09423f4215cd4c316e614d479382b916de2d945b084af278a543a793c535079a2dbc5b894db16ca17a433284af0e3a543c4489399110a0d4412742b9a6061bbc127c19d0afe548c9fb94c11eda0eaca3b8f7907a2008c127927105712c7e38e8a019e4e496a42ac5390a5628023d8c70f0f61208629a87211122204c8dc84d909622c7a303d5150c0d1ec60a888210ab10a9e42a87b1054d45f62c4819d097e54942ba917d2a594086810884aaa6b030c414859aaa67108c32754c180625302823c091208d1fde0c481d488871cf424487f7088554c64d18a7b02a22a12a97c52928b9488e29892231e214fa62f486c505920b449f486818bd21a02913d22728ed54b622794bcaa5709644d155298bd61c3434b952784ee18a2a92c58b2a464fdca3b83ab004600a4018831124520f4407084bf24e1548e2dc844d0ae5208641084faaa43124c2e05293a52619fa818c06d2061547e01a84ceaa3b137440c898aaa370b54a8b52478b1206749235519887a1192a8bd48916d5527621e840520323e2c40b818910c652741d55515905a212aa89c6d920e610caa88c3f708492c9e59383b3182d543e2029274aa1b07540eb950b80aa050a7becf7d136954267be89c4a2b31c1c8ac543b8e0a50ec49855078cd60cac9c3550589361702973d2e70b9954062639452a99f124c22a54cb898e1bf29d4c49d0cd60c9c9c35397887611ba7c4cfbf0fd12c7e60683b3163d396625b85911ef921e622980250286539a42bc85710f10b568a88e5905aa0674a1c9501299615fca70937d079a0f04a6d94c30a6a3e242c794d327321274a6785cd0cae49bc42184af1026136409394e703b2015c3094f89833a15fc2b8939724fa15cc265918527523e22a81c6750c9954062bf94aaa9ff124c22942d585aa0f04a4d5491912e217431442d585aa4546a52846787822dca16ad4390782538472c93bd298612c429a9399087a524416a8831106620bc40a880110861364a698127093a4e2423385d12962024c0ff894f0e52076a16ac43d292214d425891511e22155c0c4858f29960f3416a94d3271252c4388926f084619447bc83ab0df60d941e8949ea9fb0ecc59a42d58cae19d4a6982d5271253ee3848b42a9231a1c33c94911066218c8cb85e5290219faa48c68722a20624a4854f98be253b2a7bc6950e69513e0c4944ea32f1a1c8cb54f58d5e1b42a79d45b062e0a22a78c7370fb6102aa77c5f10c2553b6211945aa8d71a1ca3554eb8d0e185aa74c801102d3e763848f9d2031539e0ea81d901f602c2a72c4b11e3d474e37f85f123a5538e2da91eea3d747ac38f54df8e0a17ac98a9426814f162c34680a708f1532e37c85f528ed530e57883b316c5522e33194b0857300a412882b901c14fde046802f28ed48d647683b312053e269fb80d70572530a72cc58929563e2425f886d033a16e42dd85b509d6163c2ba83cd217e537c09d943908a600d42f9947706a20f0439994cb2916195c33a923517962d245e68b85174627645e38697093a054472c5235a9b648d4a67c71d1132211c2e6849d29a548d65bb89c7246a2cdaa65cb9917722cfc91a89ce9f131624a568f88a8970ecc57442d58e3a224444b8899277a1ff43a388472732127421e86c70ba2119c1ed82d515d93e26a1c85892956537ca6594e1299e1624a5583cd29b63e241e0858909d604ec09c86ff298a538c32b865f29ae512ca5886130e223d3c01b841d0c960ffc3598454a9c71c7444893bd105e49bca4d8f11087a4e669cc8aeea9c30f04a5154dfa9a22ee45d1853113b1532e2c494ab078250e41e694a32996533e5e58baf179a2e14a5b8ba2a9971bec37b84ad29b6537c32b86131eda0624a6594cea9bf1c7444894d3277a2194a6581891eda0eac30982a90cea52c4a6ec5eb0d2e1a02a6dc7090e0e2cea937caf307662d927c4c9d7168e49bc7c48f2ea9b32de42c88b76a4df2e845c18bad24de2f22a6bc06700da10caa25c5f50be617c4a258f51084a019c21954cf9122533aa6aca7f076629aaa68d4d1139e14cc5cc54d395fe0ecc5b854d18a7614bc4e554cfa99e19ac5428f1b1345533e5d08f1b13ad533633586631789532e41794cb07662dbc5b08f1f16cd532e57e8aef1e3e2bd2a64c9bf0a622c92a63c4bd28a5531606280cf04563faaa61d4bd006e53060cc9476a97f03342e054bd86c60d9401b5107811a441aa5dc0df019a0d2aa5cc1d503b203ec11554b7893a52d621e918691ef12f42c488f6a30f16448c38f10a95b12f447b544b8b121bdc2fa85f3289613aaa48c60f2922185aa55c6872331522e1338612a9071a344a7545f9e9e099a2aec1890ab9513e0ff81d4a8731bfc3468f2c89f313e4410c8211061)) (q (ReplayFast.packedGroup 6 0x1bf293bc3bf1d520a746bc44778b1611da93ac57f0add48d647d83ad120546a608a81d6a30b04742905151813e075a823c21701c2027c94d4f81899a15c2605c30d06990efe14d82a51ae90ef61de83be93ff161439549e3813e0cfc17949b99372302a4f0c9e10a56278429c89e293e727cc295853913fd3cbe033806d086130b68c5939f1827132c229479b832a161408685271f0a1e6a603c53313f52786603853313c127ce4f985331859112e2258f46963b312c50f852d18a526e6609852d13cd112e8a2844b1e991e6ea17810d0a4e065443d8527032a161472885ad229a0f3c939879a936f26dc2958539137126de58e8533136d39467978e51170d3cbe29585391395394629989c890f746ac7c0410d8782043443d81950b0a1bec79784e491d7148486e851a90f70434475942f0e020654981887b2982161494b83d1079a05b472883911c8e411c77b85db1de216bc22a8eed0b0a4a5ca6d871d112221349de88fd0cee1174a988aef27222dfa823c669072254c472348eb821a1c040ca858524fe3cbc086819511d63e062c287cf09da13042c285e30bb607347a684709e5f0434728c54b032921e61548878959f06742ba487b832a12fc0ce9477006a21ea475c195033a21b4a3b83ab1f0207f42d2802923bd181e3038f1e90f7161443691a90ae921e621d86848f630e5c1c5479b8b0a1cde2ed85e30b5e085a373c3ff29790d6e2f4867e86a31254823410d8782043212bc4af159d04369de94c3021a0d74377835122a2095c981835b0bd21cdc9cc840507662bd457484b10e121b9a39bcb67166a2d84258870924ed0d6e377930310f1095ea61810d06ba0d448a8835b0e6e17a41d98af515d212c438482568e6f043437d92ad0329156e0a88e4686b7530c086835d06a21bec8a88195255a2d9c25885e916e22cd43328709262d043608694c3277a0f442ad93f70e6e0d6ca4a473787a2156c9fb8b6706b752740ca9399246a4c0c34486e9079e4612086d4d30ab645443d88e51277a53040ca81ad076617a433283d1073223ac4778af5096249d4203840325222bcc383871d163e2244409888509b208d4086873700361dbc3cd835b0266097c1b48151065605b41c883491c791ec68a8855b16c62dbc3328aed032a4fdc2c2887b0d2a2d9c79789031fea4a045b2858f0b5e0f341e78217166a1ec44e2545b896212bc606544f8b5a4a0a43cc3650df606542c2819d231615d42d28878a79f007c0a19106a55b169c8c552918b0a4a8293fc6930e5549c610f858520e9207ea498af08f6312bc38781510f6213ec0c4881f03aa204c93f52278fea201a8c2d17d0b5e03840509290a2fb16148b987349efb12c49564f2f96de3cbc5b64f45896212dc61b4f2f8cb21a5c43d455b832a4fdc2c2819d0b4e51dc1e8939f231a0f3c01491851f02548c0704555941a14cc62741958782065225dc52f0a76280a0cad51b29c206549e742d787822dba0cac3c10329093e19e83e6832b0b5c8a8819529c6093c37d85550bd20d7437a835109762bb457a8ae9136a3c5c384820b112222644328885108e489c2e744bb8976526a2aac5890a4e139225dc35d29fa17a41ae8351035a0e6438483b3120224144e28f2f112222644328885108e12ec7a285cf0ab6173410482010aaa063c33f91550f1a120c18180c29e8b17a437a922685af0f048be9151032a0d7416b8af515e614bc7be42d7849e45f48a8819506ba49c47a282d6a2fb06541ae915129b653440ca824f0df606748c5857f0aea10ec2c7924f22a20d741b186f90dea1bbc91a917d25ae1ccca3c94b10cb651cc58f88911132219442391550b9e0b34576820b1369506e3608fb2a6cb17dc9b253298e121dd20cac3c1032a528a937c53b0a5e26e2913c58f0aa251ea0cac3c103290ae612c82b88eeb17a43ba4195a2a2065429d89b522a2065429d83b313893d16297926e832b4ef48a8941b049e3d141e68aed136a082c25e870129822ba478b8899108e173c2c7871328a606549134f45a836093c9949151079a12f438094c10e26514c9138189032a163c1d9855b938a2cd47978891105e156c21e90c916c106560ca81650a8e3d12a0dc3cd2652454412782d71efb2bcc5748591096e3c5c447881d1ef90b5ea7e870129b60ecc5b28591096e0b5c21e939926062dc4332871d111e2074a844f6d9eda18129f4c2590cd22082994c3c1049e4ca4a4d53c5841605447195329833a1c0425f886d0e62489a8acc52f22b14c56383870917c1280633b95328eeb19a4a534593884610ba16ac68908f1093e1e0824f05aa2be416a94a1049f0f0412794a285a34044251424f849e538c0d68a0122a20b441e083cd0a6a2bd457e88ef11d62bb457484b10bd21c2478b88911132226c4098885108e1f5c80c84d906aa0d5c2028403080e1cf400d88090eea04cc10583dd0b9e17442ca859301ee1294191876685a30ecc500824f29c6454429a83c1079a49c416a932929a60b445b7941b16c21aa42118677293a1be4a2d42d1879a0f0459a870916de14d498a82d0a6532cd43848b6f0a6a199458f931584b229fa938c3b316cd488635486d09edb21449944f278b7a1cd2500c3c1298521ee9f4887b109a219492d82cd0d012086500872289af0bec91044a181ee1afc17f8fb2857319a458f424f8782) (q (ReplayFast.packedGroup 6 0x4bf48f3c0e500ed397e18982c29be737cc7518ed305263ae26f9cdf305420a5c7544df39d320a6c7494ded8b0e13b26ddcda51bda06c46f94db59b3a36546cf848d04620fac7dc4c5f9b7606bc6da4ae5836a397a56ecadd18be2b7c573865915c9317612c8bc095c7479c3634add98ba2b8c56e865f15b131965a0825915d12b8e32d866515c5317633186690cd6317262fcc6518c6198462f4c658cba199c632479f808a0b4c3cf932aab8300fcae055d1807e3fc2977d2ef030205d472355cfa29204f2ae6c10f02ad572e93f813ca213160488455c9821e0642ae3d229057557161238635051540d681a832eab871ccca16462f8c5e1bf2ae0c29f00e556fe1f78485082956f601d8ff0937f02544df55bb83f605aa6d9c087010a36caadcc16f1b3556de04382fb058e3ed2adac2fb066956ce3f28760ab63014c13682672b5f1a3c30755ad81fe07b411550af81ea42ba187c247061e0a22ad5c11320120592ad4c55f00a6032c79e55a782020c241a654b9a97207b40ea54fd823653f2ad2c0510285568e24883f50849568630e92c70f5a20fc336559fa29e1054acec01300323d82acdc48f09061732accc68b05e1565e2bc85a70ae156560898168ab270c5c147559183f205aaac7c5910b9d2c5e354864a962b2c6c32b8a710cc619a43358b17162a2c643439220ab1b11f4252516b8b0245aaac5d11f0a490ff637b85710aea0ff4a7f558989261142943c6c3250e180aac3c45d0d85557e2c3847890c703dc2408fb490a317a442888632abe1812a0ad4150cfd56162da929aa9d314a443a94e91ee1560e312861d1dcd4e1617e9384a2bf07ac0d1401b87da013400d503d839206927c8c05f20791b2e912915f0d961bb439385708d971b2c189849522be0b0c01a8f9108a556067d0828caaff03dc19884a5101e1f12abec03d021606bc076957b832254dc7f8536188ba4d82abcc1e909e6529aabbc48b218555d623f84f5218555ce24283ef082542562e381e3212955c608d93b0826b00f409a50ab83d242aa9b3c3eb246b1354204492d8af64d9a387c70f122d23ee1e183928e1f22b491a870f02a224b449f8f1b111e1f241e088fb06a60dc2ab7c0ef00ed445614a9114925b0da449180d5018e08ac4965235a46a0f0c47a523591ea0f3491a556d8d1e253aab4c7531fe14f163ef840aa0031bcc398918a9d130eb447d4d85821212e427d427984f218a24a8ce491d123612473c8e70e26245a473c7151246239c06380d5045622b4496c39100d2240c9e288f491cf1c4c48b892311ce1c0c388892d0e2a23d44a8852f0e42223c3e483c111f626261a9836e92a309dc467420d81da08348008ff091cf1c4c035806912ee55a44738e390e2a25440a888c291cf55a447388c30e2601a4033801d005255b46af8715053a0a544a88e4b1c6e09dc136860d129e2622ab6c97702a20f0c4a8556b86d20e4aab4c7150725401629a9004aacf1c4c03680692acb1314ab248bf8a8e22faab2c5b50a49479e8f3871eaac701b40358eaf09ee3ada6b4c17102de35a290ec6f90de20e2a88ac03f243a44520c2c0f101ea06128ebd1d700ed48c6918871caac3213443291bb2abf1a0412982a905e14cc634793310c293ec60208fb0aabb1a1c4a7555b88aa1a248a255598c8e4e627f1c7251fc5472e17f91ca910f05bc4434477815611da567c57f159d10fe2c3843eaa4b1a3430a532b81d24caa89bc0e7226d3e062bf8f80a5e71a3ca9251a78af6469a94bc113275d497e2c09296a25b018c979414b80c2052a7f4c08924bd35ee0308fe888e701846bd447188e61ca42384fb98c4a3ee4962488783c2529a03ac17500ea3d544438017000a44b2aabc9ff0329555619f833901c155162bc9544aaa71c1c299871caaa33fdc20a4e8d835e1174746554f8b62177a8b8c6af22e155361109546aa9711342b75549861a4802aa3c3c7078a0382aa2c5a70bbd550e70b8d8302e2391aaa0c2f705ea0ce41615401813e5002a9fc08d012215d2a9ec161071554ee07c80b0aa7317cc30755378f121d3aa99c6450df954c610f9130aa5b1c6432855258bea098c3085191a3220b0aa91c6ad0585546e0f58fa2a997076c0eb8115088d131e2fa91ce87ff131c1ff54c98e36532a1bec37d0df94bb61d68aea9657532459552e9a5d2359c9768d5aaa2b023404783aaa39f1a1c8e75509818a03441a34f8183363e029a2d34508a5538606f94e0a9fb07cc0b34fcb81b63f2aa70c0cd068d42c602390b08583090416054c183ea3e8a8a4c031229152c60ab800f1091529e0848156a94b0d0417b49df93be14d44ed52fb87264beaa51c341280e0bc2a50c67d056152761fd8450a86f01a40fc811f286e05b2a4ac38b03f2059a373c6fb0df21b9aa49cd831da20a6475a5485862a0a2a90bc6ff25c53d4627b9216989b15fc266819b189a3d16a7f8574989b15fc93a857108a6066c7a84c399e8a313461c547b832e15c2a3cc71927ee1bf296fc03d1fe127864f08d6f25be3a4aa3ac38b0a0f047c37e44ff89fe141c7a753f786be4fdaa39c50f0a061bf294dc4c524e927864f0929aa7ef0d8401b5399862e0a2a4f0c29f052635d24dcc9e113714c0e6c38ed305323ae2956c71b09920d8437e529b9d524b7c6bc519596e60eb45af416382c6465293fc1170232) (ReplayFast.packedGroup 6 0x1b3433b828b11ae334c6648cc10c4a331a46bc8d71a0634049a0845d1a16124c68248d78f3a00fc02f8701052a08c41308d451a6e101420088d70e7535169a092c51a76354c22e84931a8949de24c84270da104d61a0813509de16ac46cc397195904d692083430682149c083872711b2178c2ed81f1026949a607884a920823fc209ac397044634b465681ad01e205fc09a8d26a49f32b4748ce910b55236674888d8a48300841a183411fd53a463808e910a5214bc5ca4e919d2257fa91cc38f18ed3fae79e8dbc9d2314ac5dc4e61a45a48ac17a4deb891e22826dec39718ed36ee01a8025248136e6380814104460e5c66e817b195935ce7f684731adb005c2094ab195623a8c75c82951b0d2ac6558829d052e35ba558ce93054635d2514c1f50755269693b9302932326444d2820b040a289a4d2cab1040628a24c8c9ab134a081c4c84d6b8242068a329c6531ae63a446b586531ae63a446b64d738ca60a8415182971ae535ae14d8d6a92eb0eb448349698d1649a24b2c9650a5614d44ba496592ca14bc4b44db78dee1bcc58b493d893a1742489c4af0a561362469c68d1279231e4698feb11a6250c6db88c7249e244c4589627249e022c04685391b72496491c854c9b6f588c469802d003e04f449088c7121a24dc21e8db69b7336e46dd4db78122022c0468dbd1bd639840dd8db69bd70244045808d1b7a37aab17d1ad24c924f62c3847491a7234c49e562d8b02152c27648d3819e0314469822b044a498c47892630329432e045808f2195234eb16894311a619a4495562d8cae1a1cb1683e30db158b606780c5044658ae3438585233158a63268adca79f15fc016924f279d589e927802d003e050ab12c6890da14a4e21e92930aad588e048808b08e158863488f2ca47f022c047923e9d230a7415282a31d21587e34782f2ac3b364c3008d9cac3715e42ba50cd811e023486656198362083ab0bc4c50aed585601a803306cd584e346860eac231624a5554218e225082a01c2f505ee500c831444d889a16942b7560f85ea03f4057560d8dfe4bd2b05c5b52085582639486d0903f1bfc40f5607880a262ab02d07307cd57ceaf98b94abfb10ac29055f7821207a40ab55f3880a2e12663cccb1992331c078912eabe31bbc017808f003e022ca8a924111e1236638088d9170d4f2e2b58f42a77303c40778d1c94234174326427f84620a5413f49a9876a28f246cd3cb173123565448bb104b22bda40fc2e704d116ae9dc817302fa16ac66e8cbd0d5b0de41c945ab8a4e4ee435689a90a72235429d817f02fa236409386ff0e021c94af9907920ee03fcafe95ff2bee4a3caf88a110b56088c06f881f2aaa0bda40fc701103d580e12c8af0abef41e410f95f7072e34cc649842b2c0334b49a98d28abff1c045c555fdabfa57faaf9d3b902fe31dc50bc8fb072d26a60bf817d0e0226a4af98a17172957fe83b8cecabfb41e483b8c8d19ee10ac678935319dd57ce09387012bee13545ca49a9abe626a2afbd5f72bf70e5c69355f7843e54c483c8c6ca773149c38089c92772272cafb89ceabf34194ab948d58e0223544b155f78e4e43f2afac21f0bb916ae39385ab01c157ce29c812d149557c638089cb174614e45c355ef84624a7e17e827c9893028c17b4c458fce1f6a621c47f1e6a55ca61ec0f11f8d2b2e8b88ff4958b16f48794a178a6e2ee2508c6e90dda07c40f6851e8b5716ac94f4a038cbe285a4d7cc3d0a7627e24d4c7011729236609387270e0223624b7c5350a7228424b6c16500620a4246ac6e90dda01a403685208d5b1ab44b7896d11a925be38095ef186d25b637f8ba30cd225ae29c8a0291ab1c044d48abf0a722b52356c6570a4e1bfc46a896b12da14e44d686650cb626c435689ae92db2a4c4b5c5270cae1bfc4b6865d0cd22f1c8df86ad8dd21bac211864b0dda146c24d852103f61c9435695f312d525b637f8bc112da149c46a85390cc61bfc2118a1492db149c32b842e92d701a409387270e02038446cd1072499235632b86ff0dd61ba438087250dda235446c896d188e25ac331866b188657c4afa8c4491b3195c37586e90e021c94376865d0cd2199c624896f12e257dc62548d58cae1bfc37586e90e021c9437688d5158a236456686650cb62b2c56395f7884657d6290864b0a3607ec24d86ad01c257ce36c8101086d57c637f87010846310aaf7c6ff0e0230c43348abea6cf012c9b355278e1a549aa15d42b08a547ae2f586970cbe47aaac3c6972b0e24c2af6c09f05ed57ae18d8850a20b1c0488255e98aee449c29252b5862a4ad21fdc3fb0ace11628ced19d27cd579e1c08164abcb1bf432a8fa1062a0dfc14455e38d1e0bdaaa4c68f0c213aae07f82249d2b1a1c3684d71893655224c4c2771311194e74a86531ae13a5674a8299052a3a6a74ace95053e3aaa6b0c05f00c201946b055b581de0a9436095b48423172410855e180be03bc17d80c2ab83570414f90349eeb1c1c2c88f74abbf15e42c281a4a89b1624a2652bb87da111495d840aaa77013ca9d4f9d8a6a3e72810c4b10bd21014301843d2041574e25b925098bf1c2492b4ae5aba62b9462f55dd8d9a4e02aedc68d0c2d576608a81190ae1575e2c484eaabab1c9c0ea55d38376317a736c087010a39b29d0c48d27414bf602083ed08c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3fdc7de889d06d201c484d876680e303b40388d912672041c846509ba23e363c0ef904d1b21403e79e842b0042367c6638164a0171aec6d1425f84660b1c12f462b8c6218aa7ffc09f03b537a68b886d4933f26644cf8535134130ee29c853b18752b961d783b31695142e5728de88a03142c28086fc9fd7144428a8fa09cc3191cac94e279d0e359c0bc8e32991b33c46768463191938860768ffe9afb26d4516812d15e1354e2bf947a993b162c2374c99a6f6270a531d3111af91de68f68e20833f067c71384611b45067e231845d1b4104d6078909b1a89012622e92ba80370d040cf8dbd06820e5c39386ff06821a2c8398ceb003634bc2169079199257ec6998d2d08f218042318b7c80371de4656804919ba019c00d85ab09de4ebc0248cdd198a13d427981ef1a5234c424b8134911333cc65f8cef193a329a3bcc01b201d01260cf801b0e020d040248369247256941a0804906d20e3c65682c50ef2324c0cf923903fe006c393868b0d7234b44448cc514c64f0c2f1924e911344dc3b0880f0ebe1e5c0dd80e7071e07840b790af278610a46948d2708fe436a3bcc34100920da40cf8d528093067c1a08dbd00361c04ad28c99221a0d04730839721be3fac187900b198a33ac6568d13045e018408488890092021c3bc84290e7634a41f58d269fd7326488683411cc201ac0cf834306761a2c7f58023009e0a2c17a9139085a1b4289cc6ab2a460f2c09a510d80a641ea86fce61033e006c1a183410d1636f44378a629cc307fc00d83411cc21c04ad290dea1d71264875507b8dfe41ea875d5590c8e00d42124c99833e0d046de8c9903fe006c1a183410d1621bc53190df8e4e0e5c46c8d2f0bc63a42531c1ff0e4e40b41cb907911b257ec69885df192634b40ed84790376118c2e48a62a01f1c04ad24e61833e0d046de4dbb88fe4da264ccc9906820e5c0cf801b0dd21bbc3808341058a0e2c91c8c93198a44e4ad28cac9933067c37486ef068232641c58d53a0f248e264cc341072d067e1a08397033d32262d790f29597120c934419f99320b740458c8900361c041a1833b0682067c65788d91a262b2c6628d531b7307bc1154d538d7236e42e18171007e1c9c69680f11aa6176c934920108fe01b46944db98b8605c401f86b908f649a46964acb811601a483e81ed25722b2c0b34d5380be175c69884811aa61d34ae84d539a6207a408480870eee2124a53934106020c0cab18d291a6a337e24c9204995f07340a2419f995e1c9c2f1870100363264a85834119ba23646448caf0b861c9c1a18d2d0bbe40b466281e102f603b435c95d10ea61d5c3cb880f041e12ac0d6845b033d32be64c8c8900361c041a086b919ba03b4a8588d902f63a446978d2d2ba232bc3ab8777101e337c3d58d3099bf1c042a6902d09de221c6624caf81da00fc3a68caf1a5e0604ae84caf900a1d3407687010a9a3fc43d581751a621424662419f8e4e1c0437686b9015e349c0128d2d033e35146954c9986823324657834306820b1444681ad0e020e5c0a08c9911b132be65780f10d16322401f834306820b141cb8cc919be025c3ae875100ee0a8c14a8d3319fe341633b8e6099bf0e5c38081ad1b72050446c81bb02e233740f68cc4993b13d42d54c99837606d466e93f119a9322664c8341199232bc64e86ff2476322400d834306760d0416286b919be118cafd4cdf81e21c0491988770ec20e5c22388d9101e05c42528cc508f641f2669c0e5246533261cb8c92995f0d041cb8d2c833f114ca7f845701ba067c0d18570828b01540a24c9588ba351433e8c8b900e1fd42224c8986760d0464480ed01ca335c8078c8a9913322400d870106820b1464c943519be3254664888d035a06ec9bc8cae998f0da444e4c9d868250d2644cc8919330d04173943499130d04663804100361c9c380868b0d7211e46698c9b191a0b6c6648dbb1fe21d5c40787ab193a341424d8d45193211442a7856b1912075c0ef957d26f2321a6a2c45d2b193416650848329fe129422e8c9899a7006c1a082c5286a01043808cc91fe222343a781ad03761d6c9bc911919653326380817b088e2362663c39719b93306182829d0ec504d637f83430d164184831808b2479006e1a083972482006c0788d2c8037009c016801b20c211ec09a8113198a045466a81e5010a490437f938d19d600fc08387270dde1c041a1833b06820b146608cdd02ea05040eb82dd0756344c1eb86af06d234d41818d7a998311ec38086b90282443411581ad1926170c04b8d2d21be1d8200dc0dd026a044c662811519aa079437f938d19d6490402f81070066009c01687270e021bb40fe92051a6215c400d814091af07947aa878d0f2e055c8758190803733540428727035a075c16e80ab1a2611441198d271a56006c2a9878d032104d6013802d0dde1bb41a1833b1982049409a81f501c104d66608cc724820d041cb86ff271a33ac09a8d2f1a5a03c446b4cc1998e0d041cb88d9023633240f68cc09993335466e95d5035e2652660c027005a0d041cb81351a5e1ba41a18cc10455331e9208341072e236409a8d2f004e00b43748343067605c40bd8cc519ba41f40f692b91983088c2eb917c91af490401f847b00de041c018833b0d160b1435c92771fe21d343a787570eee3f5c40784a50866) (ReplayFast.packedGroup 6 0x1d427b95d11b4e1d3442483032c81596e07181011aae368c0818d912cae3654124824b006a05d40f080cd190e109428084ef1fd63694ae88da70b961d3441b859eacb3321c23e847f090236846cf8da71fd6568ab2bc08706020a5491c88a0ab8305946c6501f85f60b1cae0901f055d58ce27784f72c6544a60f481e703c636346c791291b2159563f3931f1e3a3c4c6cf8619082d3cc62408f30aca7120c6d15651a4520b0a886c3a727b526c60808d99085626c48868da8a1bf437c6cd49b181fe36446d181011b3210ac2148da91b4a1b040bb85cb136226ac36c87290bc552c640488050ef652c2b27c091118e36846d48da308564d846cf564d80ce0404070564b8d720d22b24c2951b360dec6ca56479b360dec6c6563d83ba07840ef8d8d1b1e142408d8166a6c303d4032847d01124d846cc95c52c7a20243b381e303c2077c6d38d8d1b1e046cb218dbb2c8b40b46d256438d7e59063998daaa6c34d846d391ed1b3a040407a847d085a3cf46d28021218a20247fb95732aea13bc6c6963f83f6059a9b0d1ed01ea11f42e484a310123fdc9b09572ac7b3fdcab984ef2c7a07840ef8d8d29fa363ab1ed5c500ca022423e80f51092201421680f508fa36948f690c4ab8b0be417d82fd05fe365c6ca95c51b55548e149823105fa11fc03280f7093612546d38da10112548c6c881e30b922124402847f2c7347b42515523811211fc03295230fde3fdc7de876704f607a40f383691b1a44a46c7552387de548c20a861f1b5125b60328d9901ee0a7c01f80770e9a1f9c7eb896d1b2a0bf411891cd04f636ac1b4849b092a369c6d092112ae607a40f384ef1b1a471c6c7496d9b3203dc14f803f00ee1d5c40787550f861d343f396390c3258ec6d5849b092a369c6d0957309ee36341c2896cac77366414f80f705fe1afc9168331058e365ab1cc47b01ee413c6d084951b561afc164c2c9095158de07f86df1aae0a7c01f9498ac6b0f7c6cd563382da3632b18c4831b55589e11f8d932bfe01fa7e8cd971b26366417782c71fa157fe12582471b2e094c0808d9905de0b1c2158da90c2658747e8c2a114e515967a5856484bf57546ca82fd00ca10b46d28d9d07d6366c83b8f3f1b2600e411882931b4611fc07b95751fa21fa43f78d8f0f3a3ef413d836904be0f848e28d96abab22746d583170c6a0a2c0118f3e913b409444e8d98ab1b07bc9ac489d81fe3cf46ce946d091a00942168da52186368c7fb86bf01ee202425284a908b6067c2e2889caae30f946cd5563878608aaa91d57328db13bca368d8d28f707b4836546d89ea4ce29b0c4f1267310b46d2518187d611fc463946d0d9618046cc80f70d824ce430f8d95062e51ec2099523092a36846a2918126c1548e07f806720fa03846c681f10ac951ee300804d07d61fa43e993611b421fc43ab87ef107652646ab946d0d9612546cc86c128f619b2a4cc0f100ed51ee30d8dab0c3e365418b806b0fe21d5c46391331aae03fc9015339a6721052365cd9b1b3a41cc6c9804d28da019c4638d711b4e0c341f580ff08fe019464383e5069a4d640f581ed1b1e3634042810f09ee104c3f487d30e764d841198da10d96365aa36cdab1f723664812d0251b354fc632b84110a4e10ba9b4c0f70d8212a29afc42d1b514cf6163829306611fce8258d9501ee1fcc40288711fee123425482c90c3221fa352c37b1b350b262468881209e105c1648da10b2e1a946d35339a93219b23dcc30305621ee4351531f86ee366a988c3ed1b394c0e043931ea5770da493bcd97238a363a934c293249f364c6d1904b8c4a123407b86bf1f7236a48e68d57085a41dc6d28d911b7620247fb8415082e0fa41f782c909e236846d384932096114a8e6c0f7060a0a649d04f5f81e6078c15f4a318ad611521c3c3871b2e3f943d687d50d4619f46d085638ad63d921c3c49703fa019c643831123be0e9c07f92b71b2207846c685170356449c8e38563070e3ffcae346a18c3a0a6c7f287ad0faa1a8433e8a311b41128635e861d05360bf4031822f0022006400382371b2e0c4415e82c3058a0e9c1988d8f0f823fdc3a891cd00ee367c6ab84a11b4e123c0f39240894301b424b81fd23be368c07f84830942077c6c846a18d7a187417e86a0857f1af430e829b2482021c04280111b2e363c7af83a706220b1415f524185fa018c7b08fb3045e08dc162946d1b2d330630e90f9198128c614d85619b463ee46cf8f651b463ee46cf83f500da187405f81dd118e0bf464392411b1e07940f38d8d1b4e145c2b385612b46059c0b5802106d251e414087ad07fa203c22d8a30a48315ac6d381e91b1a48f69af8d9aa473120c2408dab24671ccc6d350f98006004487c51cb811211f43b15139a0d2366a86dc45b25ad412e0ff81e103be36346c7934f2ae13f9e643872a8d4b11fc35288710fe63fdc402841514620fa422d94fe8d4b0bfc35f847f0d4d135e1c2816487e7426c6cd42c980260bfc35f80f708fe01943b6904b0faa1a941f783eb07e6006400980f708fe019423487fb10c21a141648fe7075a135a7dccfb921b644348e550dba1b6443614d82a11b36365486fcfdd1b25436e7dc82ff0d7e03dc99e4fb98c360bfc35f847f0f7a1fcc353489da9fe369a038c48d0c4a08dc043830500c63ee420a87e90fde)) (q (ReplayFast.packedGroup 6 0x48ac9c78d9306d200fc03b8fdb1b1a13dc6b690aa82a7021c181848d23a6019499f876b1f7a1db43f880730e7e054c20b8d8d09de3f6c6ca8cc702d5474e032933f0eda1fc403986190e7e054c20b8d8d09de059c0b58361023e59248e9938d1b25528618194a0a16f0c3435b447388e6104a80ac483202937ae03982f905fe37aa80ac1e100c24cfc2e586bb296212a26f5d64d1b3101ce6d18073090259823b8d0db095501ce6d1933f03de36440398d5703f207d40fe8d8d1b1e1dc46d390b71bd636940d990149bd701cc6ab8deb0852367a85bcdeb1b3e05dcb2b48d782ee3692039d65d03de36446d1933f00e6365485b8da9053a07f46d381f903ea56846c68d8f0ee201ec3a981b311ad42de0f78d911b464cfc6f58d9f00e63654b328dab0c663674ad3830105fa365c6cc81fd2b4257746d38fc7033e172485b55a79bd6367c6ce8da3267e01cc6ca806303ba1d9c3a88fc7084e569ab32cda3267e01cc6ca806303ba568418295d58ece1d44a36cfc71b394cfe07880f5267d37ae6f5946ca84317242cf4deb9bd613dcb305053885a36a48298d9c9bd737ac6d181ef1b2207f46d385c908fe0774aea84169bd7368c0f78d9108fe03d403a8d571bd636940398d950c3e4d7a6f5d4211b46077407a85cb02ee37ac3bd8795215e0ed41094deb82ee37aab2ec0852cb9330614e83051981598e16190d188b20e64868565f8e521b62b2cc0f301de4cfe6c8825f1aad37ae0ee81f903ea07f46c68771267e369a039c1f900e50dce31d828a80e7036c039815ba63e0a22039c0c900463cf4a1080731b1901fe2408f9080e7355c0ad80ed02ea01fc6d59659047e364c01f80730e9a1ddc0ee81f506e61dc40ab407f9aae05d4076815b03ba594c03f965f0006001401f8d7b1b260bfc1818d991bd6365ab2fd5a102b603b403f8fc52cbb07d46c7415ba63e032406d82890046056c79e95a11aad056e06d82890046032479e80db02b64c7c147415ba8da59746d486351b5618ec6cf848d2cbe056cb30c1fd1b4d597e06d8289047e364c6cd838f1aae366c14f83df1b31056e6cf84f70c3207741b4815aacbb355c06d82a31b26366c1bb855eacb3036c14595591b3e0a241b4861903ba07f46d3848b0d4a363427b815b82b61e043f88152ac7b13c4abb95d58b3e20a43f655a79b4a47940c081ed1b215686a10817528db07e46c6542183de36420a9c4f7082d01fe1b480c901b60a24187823f1b2e364c043830302a601fc6ab53f185b60d2a81fc369051137ae7d583cb23f91a8603688c701c2477c18a830b1b2e36546cc8087046e40fc07786a1259d1596182847b0d4d135e01881f909ad054e0f781fd1b2237ac6d3402f848e365c043823f1b2636349f8831509ee369c0fe822f0c32321c01785651b42054c6d14565819a09241fd9420805f364c6c684f71b4e08bc0178029004603842498da31b42054c79e8d5682a70fbc032803f209e1d0c3f481530e750dce1238d97047e364c017802928da191c1b985651b3d51b627780352632596c6cf53f1848e365c11f8d9309de00d40178029060636ac9688f4b1b4e13dc6cf86472633126421252d1860636ac17d8d9906e657428c0c30f1b2d3f6e184922b051e59246c94fd1820641f279bc47d07da11126dac42b1b51337e12f8d9101ea10442168da51b3a36d42e58cdf1b761ae435f8d992b4e0f6479b8d8d2aea3f6c98c4f378d4a4b4a66fc04d07d603d423f80651012203c7fb9575218610546c684ef09e218646d3922d03f6365c043823306061cf43b681070cda05b244ec3ef0829097e968825e8d971b046a2425f9b2a097c6d486cb1b5622746cc90731b260a5cb0e900b2b41227612f8da90d7a0a6c83b8d932c3a5682365cd9504be36a43658d99053622746cf96591b2e41dc6c9961d05de368c1638fd10d82185c3438a76913b097c6d4829b113a4fc46d2489d84be36a483b8da30852364c8c08d9e8d97019c12f8da9118e368c3658cdf1b3d097e2158d9f113a36ac12f8d991e6e366a12fc25f20d711fc6d1425f9b3a57546ca889d1b565714a3690c304be1fbc6c68fbd20d60da4b1e5181a3023672968cd9b062a0ddc9688f3eacb3126407f8067130958f6b1e823104f60a4c14b8d9b1b323cdc6d456578852369281fc8c70c3e18746cf903f1b5558f683b8d92a8271f54353477d801e00443be4f5d8d7e03dc17c8315062236546cb904b24d2364c7f28f5d26791f1635f94128cdb0784b234373810e191c6cf80650c6a36a407180cd0192032c06283731aae03fcb268da31b22366423f86c105f60b1c1508fb30662078c3e28da7101e58f46dd8da486e718d46d480e3007e0a8c03b874d0eaa0dcc3e18d9905f60b1c19886458d82368a1b9cda306e611fc2418d9f0c8e36aa1b9c1031b22368c07180c9007e18640438c870cda367c1b984ef2cae0c0c6d5863f0c8a59646c6965b89ee48cab2cc38502da141e08e8506acaf017c45088491b1a077c6c78385238d19b66d1803f29321864129874d0eaa3f5c41d96571b2a191c31d8dab1b520a8c35d961d0cd9595e1198301052a09f27e1cfc300ed57460808d57020636446d180cb2cae3654ae89659051557460808d571b46040c6c896571b2a032cae88d9f2cb60a2aae8c1031b2204046ab817503c2021c02f8da301c6) (q (ReplayFast.packedGroup 6 0x1cfc016802700e6112407080e30d4a3654031811b1b1e047c08e80b70066321c3de84250c321c4437e862d1b52402c7f486a703be21c46c887a71fa209f42508d988f7b1d0c6d58489005a009c039844901c2038c3528d9500c6046c6c78085023a02dc2778f6b1b4e079c2a995d101851d0e39f802d004e01cc22480e101c61a946ca80630236363c042811f016e041c01980310e66369c0f392151b42121c90880c30ed61ef43c68fbd25620e641618d9726063edc30c83690d6e0f5c35c83d9067a0cd46cc473f805a009c039844901c2038c3528d9500c6046c6c78085016e54cc6d4873f1b3e10ac2138d9d1b46355c6d28041053236649028d9103be331c280874d1b4e212439996308e7f00b401380730892038407186a51b2a018c08d8d8f010a02dc08380330e7e36ac3129269091a3664b2692051aae36446d181df1b36030c3a190d70f1a43446d0473f805a1a946ca84492a6636a4013807301c2321c39f8d97023a047c315803300621cbc37e82bd0d6e17ec1a1868b0c120bda39fc0330236047408f8449005a009c03980e1190e1a946ca95331b5218ac83580e300c6363c04280b7020e1ccc6d381e701861e34b0e92151b4111263528d9500c6046c6c78085023a02dc083847b0f1e1cfc6cb8ad70892367cb1e92691b32366c1d590d688931a946ca878f0e7e365c23d80630236363c04280b7092e124424c8da71b4236ac0f385530eda1fe4988844895af1e3c39f8d970236363c08f95dd1b3e125c24884991b4e15dc6d08dab0aa619f456b55dd8d4a36543c7873f1b2e11ec031811b1b1e021405b81072bba58f66d5849b092a369c6d081e701861e34b0ec39f2561577611b847b0236363c05b92c50c4a1eb498187f103ce57746d383ef113b124c6d0473f8e7e426c6cd473f88f61a946ca80630236363c04280b701861d9c3c68ff70e7e36ac44e84911b3e1894aee83eb1b39577623d8414913b046c6c78085016e11ec3528d9500c6030c3c6873f1b561d9c7fb81070062368416183992562369c24b8d9f0c4a227239fc1070062126c24a8da70e7e3682a9bc4591b4154ce039829b053a3664b268d56a42b1164229857d0ae141ae8358da70916121c6cf8da1242a4c62835d53320d6367aa99c51726311e3e99f8da28d4b1a94a9946498c82192437e473fa5620e6416143f3990e1e3c6d5848d0c3202141f9873eaa6700c414440b7816e0be40188289263e02da81bc15d1eae55ca3c7c63f2a6502de05b82f9020e00cc0108027005a00c40398d95060a0bf41808dab1b32365c6d1878f240a59346c88d572bba0e64a5e83a71b1e0af49b690611b261ccc35b803f052a369c39785c92c3a047c2668d8d08b205d46d090372a6e4ac2b0ec619018202dc64386fd0c7a367c8a092bf1b42116c94c55dd9b2a0be41808d9700620b0a3c7cd950602365c17c803105860c146d584951b42126c6d38da30602365c0838399074e363c2a992b10f1e1fe49b18d9caba320a42d055a787be0e5284dc379213548f62e28481267e203c41e84a308b6148c2a78fb10b35322e6ce8c8b1aad3ec60f481e71b1a48f46c74c8b8b8a120499f8fc70e9a1d5c41b880f113e116c291854f0b31315603981668a03017c03685c50a4e120499f8073190e1d9c4248751100a3f1c44f91d323ca116c04883f50922148c2a7953509de1094280816b0c5a008426694788a03017c2e2933f00e654d4279824b82ce363203fc07f190e3fac6d38249049614046d285c51b56091c6cb8303010e120c99f842b1b3a355c02f84d71eca13147d085191b1a47940f48fb089af120c6d0819f23a619f41f68c8a80ff00d421295a3263211ec24b8da11b56369c04495a71b2a091c6cb867d00fe109c2158da51aae36748f685c507da322c44f407f848e365c181823f1b26092c6d3933f1b5231546ab82a3007e01fc0f484d71b1931566d48da704be10a46c885e10c26587462a55a78112125c6d3847b267e08bc03183052b4e36a435d85651aae097c6c88f3183c63cc22b2c61d060a0a7413e87ad0faa1592ad3c427085636946ab8d9d23da17141f68041113e4afc40382950fea364c22282412ae319f46cb4acb853255ba1fdc5c903c6367c23f8acb0c360fea565c5c903c6367c1f5847f082a3fdc40487ab0d760fee6d4842d2c7a369202dc09100e6124c02d83838616593202dc09109261ccc6d58acb1b22367c6ce8073190e355c2188dbb0c3218946ca922b061241746c9805b245a4e3c1458d97006257441fd83831b1936ee23f933f225e05d46cd8d8d0a120de4add4acb80e6097c08184310bae55c4115437d907a1fc46ce933f00e6321c3b88d9f08fe36ecaba90c3218a1afc6c684ef09e2116c6d58da72532059cadd8d9b06c2047c1be47718b964cfc3b88da70902078c3d5936909461afc6d4845b1b56148c319854f2b4613bc2cd47719b3a172c3b8842b2b4e355c6d5804103021afc56547718b964cfc6d486c10ee1569e2e581ff267e01b418d842b1aae04146ce81811f8e1d5c40791d32b4302447a551d3a67e36840cf847d0945409624c8073061a59344638db49fb70c6412f8d9100ce01cc08083df2c9e0d3435780e0998f03b40c08ff082a7054c0f190251b21054e99f848d00ca0c0c04380c310921db47aa874d0fe2474c0a986251b2a) (ReplayFast.packedGroup 6 0x367c24592328327055c6ca83f31b1a079404280b91b3e12342e3830b0f1e02e46cf848d02ae36541f98d8d03ca02140c985c78d4a36620c9c3f31b1a055c6ca8d9b0172367c24681e5016e0214030876d0fe21dac42f87650f12171c3128107006601cc1ef83d707321a9c0c986b90a9e4dbc6ab834d019a368c22c904f1b41171e05c8d9f091a055c6ca862507e636340f2808500c202dc1b4878f05071dac3b68fbd0fe242ec14141578062048e18a815a8173171c6ab81570c3202e41b483f31b1a02dc013802d0c5e36546cd8123016a07a40f081e5029e369c6c88d8f092e0f848e292051b2e366411b829904fa3f5c3a6807a824702e43178d951b36171c6ab815902ae18641b480b700660084013802d00e6321c3a187631b320f7c1eb8711297a1dc414e82951b52364c31686fd02464db23b8c0b9016e055c30c81590b8e355c1b48d9b0ec636641ef8da3267e4c0c3b88d968ec7171c6ab815902ae186405b9659053243e43b14771a38a363c04287628e870c2c1888d991b2e596414c93028c5f02e41b4803123b9171e1f98d8d04be36440f0815902ae009c0168073084210ac4d88da31b52038499f831906160c546d58d99057e36520acd2391b45055e6d1803302b210941f98d8d004e00b499f85c71b4e14143178d5723ca055c05f81e103ca36446c792051b3236747e38757101e590c252845b254e067a39fc041267e04d42528da108b64a9a0abc03302b210942e38da70a0a0fcc3178d5723ca4cfc2778d8d020e055c350cf550ea651b2317c03302b210942e38da70a0a369427783f31b1a02dc083825f08561d0c6c88da91b3a07842e5901502ae36ac3c09025101e20f46cc877123a5171e99f803302b2109427783f31b1a018405b81070b1e07a4240862f1aae097c21584290e8636446d48da50bc23fb4a5887ab0b8e24bc32f89808c5f00cc0ac842509de0fcc6c680b7020e18bc0ab86a11fd918be05c83f31b1a05d46cd8449a0d236420acc0b906d20fcc6c680b7020e00c406f847b092e124424c82911b4e36846d18dab1b2a07a4044933f02b23fb46c687431aae479466084271b5105666d1933f07e63634030847b092e369c0f480b70922368404488490e9a02e40a884f31b4a10a46ce8fc71aad02e61f98d8d00c202dc08380b908f6125c24884991b4e36846d18dab03d2022499f876d0f7e203c2798da5084e36746d486bb1a8902e61f981591eaa1d4c4388d57017236543178d990e7e479421384491b391cfeb2c946c8c5f00c439f83090c5d02e64388d5702b23d543a9877f1f7a02dc31c87f91b3202e439f487182b21e04407825f085236446d18d9d1b4a172c8e9837d1b321cfc81296308ff30fcc05b815d053a36a421391e528d905760ae80768c730a64565815d800e09ea0acc3f31b1a057405f81e903c2079439f8da71b22363c6cc825f0242048c6ab86391b2a0a640ac87f91b4505661f98d8d020e13bc28291e502b11fe639f8d99016e00cc64384250c3218f41408dab0f5a1afca094639862a18e20aec3f31b1a02dc0838033004e00b40ae815509de1d0c2128d570c3247940ba84271b22366c6ce8da31b524814020933f247236643fc86c1054a36547c8864706ee1b5c4a647f9853a43e4588474384be10a446b8d908e7f0c2c1f98d8d016e041c013802d00e60384b2680e30206355c6c8817503c205546bd86a19eaa000cab44639805a009c03980e107e636340188c8703d207840f28da71b22363c89d81210c920a2a317d6531b56191c1454449a26636a21f9c44907e6128618c8daa891308ac6c843f388920fcc1858d9887e7112406f811f023a00cc0188c87091236541f98d9f0c9210940b0828c87e712246ca96590942355c018811d023e18bc6cd811b1b1e047408f80b700620dec1f9828c8c5f321c1528da91b360dec14686390c5d128622480cb21b11226244829924d20a6c6ab8db51b3d1226b2c84a10892046c6c78085016e12246d3848f0d42355c3528d9f0e7e18746da473facb24c0c1888d968d4b5964312931b249d1a86250811b1b1e021405b8f910ac301046ce4489aca6018cb2c84a10892046c6c78085023e047405b80330ed63ef4b2c80df019601cc18882bf1b2e36a411b900f258a355c2448d9e8943112406f80cb0236363c08f811d016e00cc013802d016a02fc0f381df1b4e36447a5825f240a0c546d58d571b32365414c84892742367a244c073190e1a8428b8da91ea61092224c11b1b1e047c08e8033005a321c3528d9508921cfc3a18dab091236842508d9f10e236447e88d990ff2079c6d38517084a15847a98da88ff300b40138073089203844388d910dbe1d0c6d58fd11b321afc241873f01c61a946ca811b1b1e02143fc924090e31d0c6d596530236363c0ef87f90912368439f802d004e01cc22480e101c61a946ca8063010a02dc08380330062030c3c693032cc6365a3fcc4a11b3e12246d087431b561a946ca811b1b1e021408e80b70c321874ad18da90a1a3dac2158da51b4e36746d185011aad12863a18dab0e7e00b401380730892038407186a51b2a046c6c780b70c4a12343fc44898e8636ac39f802d004e01cc22480e101c61a946ca811b1b1e02dc24484a11b3e18943fcc7f91b22077cacf47f981c61ef612f93a11aad12863a18dab0912)))) (q (q (ReplayFast.packedGroup 6 0x366415082bf858e0cc202dc05b1b45048e17f876680b7048c6cf84731b523ee46cc86bb267e097c6c88d9d03420fec7fb8da71012016c6a28da08247048c210812308e636a46d186bb04be364424b8da70b920afc62c84290bc10afe34a812308e6368c12f8d91092e369c2e482bf29021ca434581db16520edc53342bfac12177a091c4731b52231c033802d02461e246cc829b054236546c98053047e00dc1fc95b082470afc6ca962702450afe15f8da7091e11cc6d488c704be36440398f5f0706366215fc4731b52231c6f5825f1b220afc05f81df1b1e402c1c342bf88e636a43c48d992cb2594c15f478988e636a4463807307051dc617e847f0c3e4da44048ff70f4e42f2239c7710f123664ae28da3267e097c6c887631b1a4ce423f81e102ee13d423980131ae511ce0bb84728f13097c6c8964f0f6a1e246d547b59b46097c6c88073204a1dfc6cf93611b411e266ce8da304be36442158d9f07f64d846d3805b1b411dfe24a830d2c991df60168c548ee310ac6cf476584be364401685c90b9659146d347639b3600b47dd447383c213d423941a188fe41420aec25f1b2211fc24a849b1b42369c9b085c926d236a20adcd9f1b2a056c6c987631b5647347dc8d5719be36a20adc2fd00ca4cfc23d802d00e6412c6d58495093636846d3808907de056cacf876b10921d9c30f8fbd0e9a3fdc6d484132c6613c41b487711b49056e016807303c607a46c88d8d04be056c6ab95730fde1fc47de8757034205723b1c31b01be01cca91896d1aad1d0e6d584951b42126c6d383ef0112019499f847b005a01cc1238d9705f61d0c3b38ff7082658cc27b96468e870dcc89445c79b321b04b2c8499092236ac6d0828b047e091c6c98d9705421ed21b9c1e92c8d01fe03f837288330df424b8c871b3210642128feb2909106699f803507d20fd46ce8da108fa48b49cc8d971b561afc64a43f382ea591a1bed31f271d0a0e293802d23ca3eec6cd427585320bf4b2c802d00e61d443d3807b0c7247940d0c36902c9066e6ce80410532590c09a8da10eae203c3a687770532568c2778d9d06fa48f46c88da70a2e3634b21819b2272482a0cdc0bf03ca1cfc6c74193a40e363a0adc02d00e643020abc30902b502e60f19210816f1e543a88cc6805b00cc05c8d9f0326363c016847b091612143a18da6805b00b46d581a1246500b63c7819b0172367c1f98d8d00420a0c6cc8da3005a364403a8f691aad00b620c82750342369c01382831b32066c0ab8d95016e02e46cf8625005a097c90083e30206355c24994e1069a486414a8da10d721fbc6c9885f05b655c435144198172367c0ab8d950c4a1e3c0cd83f31b1a02dc20c81e10f7a3642141c0b91b3e055c6ca86250f1e066c1f98d8d016e49a420c81e11b22097c6ab91cd1b4509d60ab8d950172367c18c8dab0c4a0c2c6cc8f5d1b45066e3c780b91b3e0fcc6c684f51b4a13bc0ab8d950342369c0c98d8f004e00b413a81e11b22097c2eb87331aae36ac0cd8da3239a366490083e32571066e2eb80cb01be3d0c1e2819b27a509d60ab8d950172367c13a830b06220c646cc8d971b56021c11b862524d24b3a13ac76307e636340ab8d950506366c0a883690172367c27a8da50342369c0c98d8f00c202dc03987670eda1d943a887d51ff61df43bf82750b8e366439983df1b5647141eb8d9707320abc35382c52c95171e14c829b0b8d1dfe0ab8d950326363c1f98d8d00c202dc01893031ec2365c11883a7238647146c991fd058a0f647da8d988efb09dc30f807b0b8d0a0e0d08da7050659023b8c15d085a355a141c1571b2a02e46cf83f31b1a018405b862505061d8e0d08da70326363c01980891b421a9624986a48e873684352c56b08b118be24993ca834300c40d08d95062a40fc0d08d9507e636340f480b91b3e13dc0c98d8f016e041c3c787bf010e16868868d968893186414541a1889202e46cf81a11b5618941f98d8d03d213dc05b81070f1e1df43df4449889236641b495a71b3506862248d9907e636340f480b91b3e13dc0c98d8f016e041c039830d0f1e06843df85a106d236441f1810307ae066411141a18326363c0198031010e02246cb81a11b4116862248d990f1e0fcc6c681e90172367c27b80b7020e3fb40ba95b91fb6355a224c3f31b1a07a405c8d9f09ee018405b81072cb211246ab825f1b2218bc6d585a11fda1db40bb87f120a636922d0c031010e365c2d08e5e8c5f59641f98d8d03d202e46cf84f7016e189493484188b43064c1d38d8e889359641f98d8d03d202e46cf84f70326363c05b803300620a6420c86251b56112404380891b2e368418981a1892a0b0c0d0845888930fcc6c680b703d2366c05c8d9f09ee041c7f687bf02ea112220cd14f2b3a10620c9c1930b41171e9af8d568327064c6d583f31b1a021405c8d9f016e009c0168073061a1e3c2e380e12c9a040c6ab8d911b4605d423f8f512465171e0c98dab07e636340f280850172367c03080b708f6125424d876d1b42369c3f8862e8b43064c6d583f31b1a079404280b91b3e018405b8d992cb2171c3b687f10b42125424d8da11b4e18be1f784f70825168605c8d9f07e636340c98dab1b321ccc6d384f72cb2079405b808500c2171c3b6883d006616842a785532a6d171e0c98dab0172) (q (ReplayFast.packedGroup 6 0x1c418d805b1aae01cc03f8da9118e0a94070815d0b8e367c7dc8dab0e86126c24a82911b4e36841b483732c8e13dc81b9573000a1ce20aecda902ba10846cf415d8c3211ec02d8d5700e21b04152965900e63ee46d5849b092a369c6d0904f0fde3fdc3e1880926d21eac2e18d9104560f64ada83371b2e0b147bc407f80e2016c6ab807f1b3e11fc0ae86190c6a36ac17f86bf04760b2414f8d930fe61a9a164c05b1aae0afe2b0949884771afc23f805b1aae59643a687570fce203c164415d80fe367c038831b00b6355c039921f1b2600fc14f94990eaa1f0cb1d828b0e8639520a9c2fb057d01fe31d807f0c7601cc24c8e5480e336640ae8da900e2054c6ca863b06f9054e6d18d9900e201b4039823b02a6120c23e8dab1b420c3404880e082a712240a98d970602021c02d8d571b36368c99f8d99070e017c3b387a7094355ac95244898476054c6cb82371b363664038806d070e05746d48073017e0c2c1ef80e109ae0d341a380911b561ae41628da108e719f43dc423b82a6365c11b830100b6355c6cd8da3267e3664038838700be037c23d8497092212646d38da11b5608ec84d81e91b1908ee33e80870eda1dac3ea87b70d46528435c82c50695054e02d8d5702a6366c14a8d931b320f7c25041539b464cfc6cc807100da0e1c0398d9b0476418c0a9847b092e124424c8d931b4e36846d5823101124b1c1828fbd08e63d8211dcd9b1b464cfc6cc807100da0e1c0ae8da900b6355c02f80731b2e021c1808fe51f7a0c2c11d80e108f6125c3b58da708e7426c9578d8c8477365c04888e11b4218cc6d5867d11c5054e6d18d9900e201b402d8d5700e6418c0a984910d7236746d08135808204d2038c4731b3e0e1c02d8d571b464cfc23f80711b42413c7fb88090912365cb1a823b0d7247b42524489ac6a01c46d08d9f1b4611cc0ae8da900e612246ca830921023952244c38700b6355c82787e91ff605746d4823709ae36aca50830b205d01c60389635060f0c2c1a6423b80e608ec8314153860e4fc2038c47300e6024482e8d951b46367c0ae8da900b6355c3668dab060a159414a8d9300e20d04850833c80e305746d486cd1b56368c3678c870e56016c6ab83050aca0a546c984a11b2e054c6d38d9b08fe4cfc1c380731b3a0fac897807123ca174c6dd848889430c1c97244739b3e0e1c0ae8da901be128439485012c6a135c1a68dab1b461ae42398d051b2911ce162847b00b6355c1828565052a364c16d8d9702a608dc239456580b6355c99f93a08a0358d4a7044a181be3f9cb1a935a88e71ee46d3867d11390e1e1c38d9502ba36a4b1a84d71b5618946cf83871b2a05746d4963509ae36ac18284271b46367423984a089af1b3460544a180e601b48318d971b4a135c04884a089af368c03984d70b86172c2444473892e12446d38da1011236742138da500b6355c7d8850084c30a54118803f293209843d08754870f18641be415d82ba1864336815d118e01cc30e861f1b56367c186903082bb016c6ab815d00d6365414e838711bd09fe13f83f3807e3f0a1c3cd9b02ba01b403586570c9e035c39983df25060d320aec8c700b6355c0398c87070e0a74151815d1b2a364c6cd905d06123eac23d878f1b3a10846cf912f07e64e0c6c84387870e36ac46380730aca11cc6ca45658aca231c039905d0842367c6d1805b1aae36743b2c1a100821ce63f88757293115962b2866d86fa3652322cfa1051515961c38dab118e01cc239c47309430c2c0704473860a016c6ab847b0f1e1ce46cf84970922368c6d38da10d76472c2b281e7046e363c6cb83a723fa08c46c94387918e016c6ab8073061a368c070933f093212546cf8da1209e1fbc7de86b302ba450401f8d93245636547f283839b2e097e8fe83a707464db20aec05b1aae0a741518d952456364a02dc3870c32097c02d866d1b31016e6d1825f070e18641c18d9f00b636ac2398da9118e019c039847f09420c5c070849502ba368440483ef2aa1097e2398da9020236646d183831b3e11fc1c3861904be4da44048ff70342367212fc05b1b56368c12f8d910b9248ca1c3c3831b3e11cc6d488c704be36441c38d950c3e191406580cd01c60404a998d991b461dc417e847f0eca4c4cacf46458706367c2398da9070e365430f805b1b56231c12f8d9100ce01cc32284a11b320c343bf8da301c2368423f849b07de369c20a8f330f5512866ca838308e636a4463806700e60a6c25080e102b6368a250c05b094119161c18d9f08e636a41c38d950c3e19b43228d988cdb0e0c6cf805b1b5611cc6d488c704be36440338073061a1dfc6d180e11b424cfc23f849b07de369c20a85c91fee0fee4049638870f016c6d5825f1b220c5cac9922d2732487c3368d970046364c79e80870706367c03284731b52038c0808d991b460bec16382a108fe506a1c1c3830ec626c46c6438380b636ac24c84731b52231c03380730632038202dc4731b52231c033802d00b6186430e861b1b2a367c9168d971b464cfc24186bb0706364c029823f006e0fa41fa8d9d192a36821c1c4731b52016c30d8d9f0c3a365430c8383019657fc145438388e636a402d86190c36367c6d186bb09064cfc30e8d95245a365c18188c704be364403984291b3a36942e584a909ae203424887c320ba) (ReplayFast.packedGroup 6 0x55e0bc81731ab505560aa885513e9055629a89f082a719642f3928682474bbc71340f38d1e1852060c3b3164102ee295945c80ff0ebc5aa407b8d220652039c3192405016e0a092e8805f03f402b80b11e5a3ff2016c1152079005607981228023154c611400980123afc1678e9a80130b4c1658e96800f03d4873400580220da40178d950ec63634002800700123eac6c992d12301002602d80150011004602d8015000e04140178d95000a1d8c6c680070022365c9688d93047e055a008c02f1b2a00443b18d8d00b6355c00a8d9102ea001c071802d00e6091c03d8d8f1f8a00e401f8d9305b6099a03dc3a7240e470c7d1857f1ffd00be6cd87631b1a016c6ab80151b2205d400380e3005e364c01f800505fa36641ef83011b2e00440168073071a0da47e28d8f074e481c9648fa2805f001417e8d9906020e0a008c005000e033406580c500b6355c0088d9505fa0c141809533052a36646d58d971b52364c6cd83df0d9a0b6c1a44011800a03040084015800a001c0818d9905f6365c17f8dab05fa365406087631b1a00546cf802f0e9a596cb2a402f800e040c6cc800505fa3654b1b90de802b001417d8d9705fe36ac17e8d95263e3c72004c105000d00160ac80091b2a0014008d31f0ec6363400380e30196016c6ab8289051e3eb46c9829f054636646d481030c76368c6c88d9f005e01d2002c0091b2a1d8c6c6805b1aae00140ba8d9b1b220ddc82640058ec63634002815d000a01ec3aa87c30e9a1f9c3b18d8d03d2369c0f28d8f0012365400882751b32001c36f801506fe01fc6cf80bb1b26168400380e32c86054a05dc0070dbe032c11f8d9d0892068203fc0070dbe1d8c6c681e91b4e07946c78c87083244ec3244015800e001403d874d0f661d8c6c681e51b1e00246ca801104ea366407180cb00b6355c016807300fe365c00a90de80ff481c10d91c4802b08cc80f40058012365400887631b1a001c071805b1aae017c7f08005007e35ec6c983690335004604380851b2e44346c740098ec6363400380e30196016c6ab802d00e601fc05d8d93046205543a687530f663f5c3cb827b06d2366c00482831b32407c6cb801107b20f846c881e11c4222840d680850325004602d8d5700e602ec6c98231000e038c065807f02aa1d347eb827b06d200243d982831b32407c6cb827d0ec6363400a91c5225a07946c740098ec6363405d8d93046201fc0aa874d1fae09ec6cd800701c6016c6ab805f02ea00246c8884907c200420aac0bb1b26016c6ab803f00fe055205dc07f0ec63634003805b1aae02ec0ba8d910dbe071c3a682be838f016c6ab87631b1a02ec6cd81751b220f8403f800701c6017c0168c871fae0044424800903ca09ec7db8d8f045e365c90391c3038e0b8c3954011810e02140088d971b1e4d0c13d40bb80fe1d8c6c6800701c6016c6ab82831b3202ec1ec82910ea61d5412587970f86364419781e1076e3882148c07f00f5092e1f08d9a81770a0c6cc807f0ec63634003805b1aae005405d81e903c2369c6c886df00f61d5c407824b1b3e4734b20424b800e1d8c6c681e11b221b7c0f48da703ca363c03f805b1aae3674b21873e80f7001c071805b00f6355a05dc07f0496001a00ac7631b1a001c071805b1aae021c04280bb1b2e363c9a18014850701fc3b18d8d000e038c02d8d57020636440f080151b360da41ef8275010e021493b42758ec6363400381031b220784125c0e300b6355c02f903280ff1d8c6c6800701c6016c6ab805f053236646cd810307be36440ba81e12baa1d8c6c68007020636440f0805b1aae05d40438085257601fa0cdc23f000e032c144415b8bae18ba0aac00701c601da03fc0070ec63634071805b1aae003c350815480e31d4c7e34007800e367c1258071092e3ec46d340718496368c0038d9f00da01fc6ca807100b6355c03982751b1a07940f481e11b1e369c6c891df011a3d2c6cb8dab0d7e056c00491e51146175c833415b800e367c02d8d5700e201fc6ca8299049609d46c6807303ca363c046806d03d2369c7a58dab1b461afc8ef8d9702b60bf4b2c819b0e9a1d547eb87c31fca0cc499e8619058a364c7d4842484eb056c3be419b80b6355c038807f1b2a0a64b2c807a82b7001c6cf84230496368c0038d9f00b6355c038807f1b2a0a64b2c815b1b1a07a46d385051b4a47940cd807a82b713bc6d1815b000e367c03f8d9500e2596402d8d570a1a145c6d28da705061714645827507f63682125c15b000e367c036807100fe365417e805b1aae0a64b2c80730496365c6ce80411f2202246d0849123bd092e0ad807100fe365417e805b1aae596402f80870ece016c6ab807100fe365414c8da30ea20afa11dc041293105760f08d9082b7368c0ad8da7000e367c036848308fa36acad08da082b712046d1400986d200b4039814f2b81001e6d1841100e201fc6ca82fd00b6355c14c965900e647340ad847f1b5605746cb808f062603840348d8d0476229402f88490ece3e44004874d0f4e001c03d815104f5057603f8d9500b6355c0388299239a36ac208815b0632057411d8d8d21ca02346c781e7246508ee0f4923282bb01fc6ca8237010e11fc02d8d5700e20bf414c965900be00b403988490ece00243a687a709de01ec13d8151049501fe18a8da300d6))) (q (ReplayFast.packedGroup 6 0x43ca533ca09173e228444e868b07b22ed42c88bcb035a22845da8959220a2e42504c8a1176a2f2c46d8a0894b31a2c1a0873929492826450889d068228245de8a5905c6296e5e5868b0cae19dc5e191a5112221348dd825305ee02ac5c094a911ee2e4252cca09177a2f2c450889d2782296432b867717862a3c8d285e7112e21748b486952a4e0eec5a24a5991420b8c44e4a09914222744fac67905c5237e46f8f7091d7228447549f1a03606ccac74959895e1c1c29a8721200a224444788991026207442389131ee213ec6c285cd009607840b7813301ea1dcc84b48eba61e227246dc53b13a9229610585370b9d09461428250914306dc5e54749968a15661a98f8e836f228446d858f0b4e2eac2d68b9f096e1c1c3a488a5129a1c7c448882f0ab206240db8b910b0216bc4758455170216c4499893712b22dbc1d68b5b079a2d144f881d703b2175c3d48daf13a927c604f83cf01c1256610f81d7013e551a452cafd114a4ef20dbc8eb1702236c2d38bab0b5a2e7c25b87070e922f242c7852b0e422244409882f1f2602ec2ac8bbd036e1bfc523858512da1cac10f895891d7236c2d38bab0b5a2e7c25b87070b1e160c47587250e022e442958721112220bc9cb855691d7160c39588eb0d1a1a445de8afd0f36405a4d8c691220926be8f4871e930316147c2496d89623e4c2ac87f7824e1fda4b3c7170846381a4acc7290e4a4ef44ac868f17022ef433294a892b33ce49de4957825a48c24a2c5852be9247ea838a8e91d7291c1db872b0d222bf246dc8eb0a4e236c2c085850af22e445238bab13aa04b47c98813112215245e58f1b173d236e5e588eb128a177c475852709de27544ab955311b6223c34a87c9103a1cd494087151786247c5a249578e9225365e489478cd62a3a46dc8eb0a962e443a48bc90a4e554c44b88990e8e1e0c36288db03fe0f0c10f8b45148e05440968182928b15245cf48db91b62dba48fcb9f0e120da40a8959106da3e3c372835309fa2d6c31283c107223932475c8eb0bb5156e299855a91d7161445048e387824f02450d42327810b5e1d88b5b076a0b5a3a4c8a117964a0c3a48bc30e521a1c34493932542176c5de8b8117222e7c293865b0bce2386202945d11bf206430147499796237c2a48b9f0e0e27542a58b910a4e22849418bc30e92195c33c8a8f177a179c38e8891109a204c16d939117022bf4987924b148d1d2645088df0a922e7c4ea854b17222f2c4998937204653d494a8a47025a1d2448948df979622842ed85810b0a15e45c88a4717564a0c5e187052822275246dc32b151d228e2c185de9143228c45086d5126624dc2d885af067a237a450c8e311c2175c2938bcb1146163c2d385ad0d522eac5cf88db178612dc3838b9125662284448888f102620bc40e8f7112263c3c27d843b21f62e044ea80bb08ba05bc5de86791d1d238e5e5858f0b0216142c185790ba617545c88a4717022eac25885ad173e14ac3548bc3256622844488813105e3dc44898f0f1d1a1562470c8e10b5a2e7a470c9371266178c0f88bcb0e0e236c5c885a722e22eac10e89d52822291a46fd0612779236e2c0870111af228c39548b98146112a451c68b15fa228c452c3c1202d228e34593bc914316b448f8b9e913b2bf41d783b716b6065452348719d8a37641658ed490bf1c5c29045b78b6e354a3fcc5f905851fce08e83668fab148408988ea8f7f0c5414747bd8cc254a23dcc5850bc51ede1c583150c891ed673c8e3902ea35d23d0c32b1da51e3e1a988848f1321f442d95268efb11fc2524763808e1024ad980988e8714bc58f473f8a5e4c8239cc26904da1a2c81446df8a1253f2353c4af0e0e48c2351c54b028501d623f80748d430784107467d82fa429a336c17b2af918be37c93008bf70a442fd8f832551171e38885af0b431acc39a4565876e0ed4585456181965232280ca45171e04b44e9448981f602ca22cc4790afa116423844498a4610c205bc0b7212910960be90af1f82429a20cd49908fe4be21fdc1d700aa0752114c05900ae0762067c0c5019e08a21c6c4052a390e1e08a81a483d704540f581a4870703ec1bec055015d0dce2d48d52866f1ba479c4331874e4ada180c49d0d850b8e34583410db10b6e2028602859f17c433a8612857f0afc38387091fea2f841e683c317fa0eb460642c788464b6a15fc2bf058e1c245f483cd17fe0f0c1d68c1485931a4417b42c78e060b1c98a85ad0846152428e851b03f213240b242c78d6a1acc35482c7059e16b492f83cd07b2108c2a4941d0a3a45341c28fbb059243941a6801f12ce22e446d8f3d0a72524a164c0c5252a0b22167c6b50d660b1c38383cd075a2ff2163c7070e120b1c5f083c318190b1e38485ad059e0f0c4ac8957252a0b1a167c5ad059d0b1e2d682c7059f251c4a28bd30a9255342f042c7879a0f0c1638bf285930ed452c42c78762296a15fc7050e122fac1e183cd18320eb460042918066009409e4283825a290213ecb93025a292213acb89049704b451f41c79882071c29c853b185d091ea4b89ae8467024424991fe8463164491140098012372c6e082c71b89071e6208c51188214dc61b419b9c8a38540b88d80832707ac755415582aa284c4fe8529141105760fb952082b307dc7d14157aa86055c6f1817f1abd) (q (ReplayFast.packedGroup 6 0x6de38281b684731a5c16b41b78d2e26ba0cdc0ab0591061605a8ff080bb0174456412f8a9a3a1a02ec903004e00747ca84d102864c1c49f8e8900d2019c00e802709a2050c0cd81570a924ba42ec852700da01ac02e87091e2e2244447889910261e0c4538917095e05446628e411abe38e46f18185047204bc094872b07663dc447683eb0d1e10cc8eb8927036e195c14a8b1e9f2b243c49f890300d23e549858e890ab6245a744ce89079a23d27cac5470a961c3a7c7c4b709f53a9629c853312c53a767528e9c9f0b01ac03389e09d4b18947524f6b8bce52427b0c4af262d3d7e2c085da9ebb1a5c36145ef8b5a45322f6c5ed0bdd242e2c0890a9ea3086c8a84a4394862be21d4c6fd0752571a54ac7050e122a5242bc7bd10ae1b1279bc58909d93cce09689129e5b14d45784f1d892e07f45ff4f1b83fa4a02787d335031d3b5639286d09d9f44ac3d1858321153b1604693ee9d7f1c9c2ed4ea19d42374c07b8dc69d4303a40758ece9d37375c0dd8e8a9ccb03fc1f344a79cca129a74bc463008e0fac0d08c4508153a3e2b38493293902e62e480b88f4319ac3d04e8d891a105a615c4f7206d2cc655e8c2b0cce309a192c32506562cc2734c47d08be128c732d011013539762c084ec9c773c542754e3587d638d20aac1c702a938d6032848d1ff11d0e38387429c5f1bf4713c4cd099600da710cef90d7e3b42092c6f7024936ae0298f3d0196487c11f8dab0c6a18fcad84dab9b5610ac7104dabab52014c79e80cb243e08fc6d5826c9c43014c79e80cb243e08fc32095b09c0f1a44116499f838e267a568c52b0a6a2b4255bcae714f20ca455b4df5818a3cf26f5c4830d7e12a26ecc5e303e2176a6e5c5eb0d2e4a4a6e2d3790c29370638291ea9b77015c1364db58762292a6d9c1e910c536be03b8be9007a0012603c52b180d36ae33a93709b53125422946cb81ee1b2a6d3cc0b2286446249ac08f126936960428fd89b4713cc4ea40b988fa03d405c903a9b4307d41d28d6a81df03bc15292f12265367ea13915d29b936769128bb49b3701840318e3a9b3309f44eb47c589061f126cacd9503a5365e7ab89d49b2b4b240d54d93810e0bec3b34d91aa9a0f9a52fc68f0cf2297a6c7c6f50df219326c6c7cf0dee54926c2c49d0d8d360629a8f929af71c14331871e9aef19d46bb4d739d423b441498eb49acb17aca934d5781160bba52fc60f22f6099430b4a27944e19ac52f427584ea2732682c0fb0445337e4ec8a4b025a2e52092c12526c933061a682ee991737d46b48e34990f1be43db48839cd239747328e2f1106359262dcc5b0a6e312a601cc03075a307262cce7f1d02359c73b8e8507d6013420c4c55898a4df4a2981f51ad5314689391ae989b16f489e4c41823a05a261bc6f90dea0dfc3264c2f96a20ec451e44f9896e13e4ae94a5b83be296a336c1df0cd902de02080b68ee30a6c3b84c23810e57825adc03116b51e6e2fe879a821b17f4086487b8a9621ea60cc299241d3056242930c981b117479b43378b060cda605c47f21850afe2e182be98030b847ca477f81221dfa226c57908992ffe045905e97fb1a2487d4bf381ca56f25f5c3412b312fa601d91e682e705ccabc4be189e255da5e9c54723252f0e34594a4977b160c94e4bb58af645e21c1c1cd070507ae0e181ea958b1c4c5624bab810636ca0d5c1f303552e7e34594a2972316148b94b8186c251d25adc02118992d162c19074965303ec9a5415d8ad60572588c0591f2d296e0739618948f469c0a049d583ca5732017c2e7005d251e243845d0b924d8c913889e926f160c2f1493380b204f4a268446923f00fc151949891bf167446bc8370f2122862f3865b0a56237a44ec4050a6a46723a4c53b27f63e6a16bcbcb05ae2f243a4889d0d0e4fd244ec2d717921d2432b8bcb2442502a3a4c8a1176a1d245b78bcb113a2e7c297891f0e0e1c7444c88472b1e2eac16b8bc927be0eb47b98b5b0b1e48949cf489d85ae2f243898ac5179622845da874916de24cc49b88d7172214d444e93df075a1a2c5ad83d120c2299c36c8a5b1779235e3a493df0e020b5c5e4858911ad247e3a48b6f1142291c5da43db87b64ff216bc8a1176a0b5c24e8b81113a1d24a2442d7979622845da82d7172214d448f42d79796251c4ea82d7173e2f2c4508bb50e922dbc105853b0e462264423893d21922e0216bcbcb11422ed43a48b6f0a5e1c1c38e889711321d1c42382d717021dae24e85d107b61b1a16bc2d70ed5247e3a4891f16dd20662f3952f0cb2206416d4a47841627524f1c68b22092536b1081948e931d245e548ebaca20bba2f7c5e70bde53c246dc5fd0cf51d264ea83c111422ed446d8b9f0a5e4c8444787c916b6236c5cf83c30e91236e4508bb511d6236c5e548eb929a2c443b5c8eb148d0ee61dc876a9313086c1f3494d970225345e5470d8e1a26224a6c8a1176a278c5e4849d1652225c44c8747108e17342c789e3179222845da87130e6a1a544a683009653278c4a68722962306b44714611851648ac2fa861096170d14533c6870cf21b62504d0072641278e47188a1113a1a2c1a08933126e299c5d5857f0e561bb43748a090b1e463493a94052a8e1cd4a0089e315fb090472f4a09914222745e59309172206b45048b9f07b225645da4ad78b72) (ReplayFast.packedGroup 6 0x2ab45558aaf09f22ad25ffd1bf0cae1b4434586d729c23f2c4638d8f050e593421991bf0cae1b4476a868b0dae3f2c6c7828726b253845ff900b0e3210743208c370dfa17747a4913122ad363e8df86570da21a2c1cb86d729c23b548058719118e363c1c5830b018e53f487280fd248a455a805c65708461524217500785e236ec17950018dee14443254ff980363f2a7f6c689276603f42254feb8a1a0e2a7f4c16102793f9e3278d8f26d53f6e9b9965f0bb53f6658884ea9f8f1aac7e2c4210c9d252e24d830d01c1168e2d1894a8bdf15e42f74ab38a6614ac4fb45a58b4a2342551caa3075a2aca008c13900213f0e089838a97032e04a4a4fc18e5213927ddc0fd1fe538867108ef09f73162487b4fb787263bda4abc53912ad3ed629389809f6302ac2c581d68abb162c2ae4fad896e43d27d5c2f31e9e36ea153c2a7272121a615588689f43278c0ca4f9b8a5e240a45cc5af11713e5e2d38d9c90c30aac340484b909621843404f958e2237f437e4f8583de43fa797c1ed02d53bae06680dd04453b6e2de80e089cf16248cf84e7098609aa76cd2b71e5d374e6e98dcd9db2117c22e8dcc9db33b642318dd09ba7374c77584611db53dd64788bea9ee3495405088d10b5e2faa2d0c7130b7a1682135c26b03b13d2e47d83e69e5f2ed4a604f158b5e16c477ac3c513093b8e1c98ff287b70f6c3634ec581fa0d32752d11f297130ae0f4810918553a265628bea9c8b161439b40b381fa02ca71dc6952a4d00460088e3a926b004449a4e2f80223b12713c0111c5d380e0088e26824b00440924b1180222c4252fc01114bd36460088d90926700444994233802208ca6ffc011252937f6008936480e700440394de9802237a26f0c01128f136b6008917a9ae30044a264c13802255525f5c0112a8d2e46008954c959700448b84a59802235c2373c0110dcd0ef600883bc941300448be498980224fda4c2c011208d093e008824e92ef00444c24963802248024afc01123bd2576008920492a3004483049498022452a10bc011042d24fe0088b90924f00447a5433d80220cf2070c01101c100de00880369247004478a491d8d16488248bc8592a4d243e4328858921300442d3900122f9240e2c88a0891eb082c49e473780221cda473cf390f35233e2d39597182615ca466c0110e2a45f2450c4051141214e1bc95908e1f445c2b946dd85520c6c47246db8cca1c3a301c405113a1b6c36e88530c05232ea5493e6918714e438748b9802249ac34485b120c21b5445c91708abb02ac23b81d908761572460c69101560bd245fc7472bd61b1245bcfd305e522d621e8948915b00441e395472aaa262200ec43d080a408400e89489153004494085c706324a523c1c0312a3d1c3ea5493ea8d9f0d9409e45ef8b4e176a2f2c4f72a6917762d387348a0f169c2ee436b8b6a147a135d51b03b5053e1bb830e81b3004404581451e2a1f3a06bc383039a04f40a081190f9d03561d381a6818f0f8cac6406d89ee369a035c11302cd01a6283816680570fac20440118022233a014cee31d6a189477c4027924a0c0400ec58f29ed0046008814f0725004600888e700521c9c394892301aa031c013801d115a1c3c45f814325d60894801858b0afe053c49f80d90056114400e8027117e050c97581ff121e23d4484891d0a6a3c5c44888991026211c80c926d0ba1019e2978f74805300a400888e7117e1c3a02ec29318e100a602e83c3002200a4013801d027e031c06a822507264bac456402980ba01a41f0805d00d6019c01483e313c101a602e801101aa009c387950d2ace0f047d14029803a00a41b582668023017406b8011068201a41b588fb1f0901a602e82e30cf2031c00e85850b0602bc52c401181ae004433c94d68023009c2f285830b023cbc2a485d30b0a15e488080d52bbe0074015802904d6009c09f80d908a201b4034928d251637846ff8dfd1c0638046f380051c0a118c00845e581ae01ac033801d0052053c1c9826715623e1433c86cf251633ac39544b382ea05bc634436b803a00a489a92f681af035c0a7c3c300b9035e47a956b01ae031c035806900ce0dac2a4854b115a12cc0a7897702a238e46af8299052a38f471b834b05ce381c6d68e451c7e118c4af44b3804e00742eb814325d5053e2938f171122204c2a5854900ba035c063806b00d2019c0a781511c72357c14c82951c7a38dc4688e451c7e0d2c1738e071b5a118c465414f91321e0c44888130b8601a44b185e51152053c25985ee829f053c72481e3030522a602e806900ce049c09692e9043e2332259c5c300ba01a40338027003a12cc70c891712a117be02e92e107c64b622f2c06d00d601a40338e391d5e35d475b814f02e212ce24584b286d7230c48185ef1182317c447870906d201b40358069116e257456588b5124e12bc7238eb51dc60dac45484f70e823bd42f295c2959716042f1495d80ba087c565895d124d2b2e02e806b00ce0f8ca49495d804e007409e962c9187230c481c05d003a01a40338157004e240c091495ba1322faa493cea5116e14ac45a4917843e04fa481c21f027923b62968f709197256c4ae8f331195229e2bd919a90733f5c3a68aca89b711fc20941b78cbe06da259cf930b3620e47fb90c3082612cc26d42c98d1e441202ec39700b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125432744bb897615520cbc5c70e22169c61688cf032e420a4d6c0c913592cb62d388a8964f1614a41821f1fe60b3ca658c33069f0b9c1a74b2382d25654261937495872b0c5d34b0387824f62503cc07186a14e45034a2da07e2c0c51649e593ca19ac51189e50cd60ed41d88a7f162f0f0453e467f962e19fc5ef4b178a6a14bc5ee49e589f2279480a8b0daada3752583c5b52b1646ba502c68d14092c1659f853516712c0e1d78a349587163cae948558a6a2152555cba10a66275a4fcc4f9237d279627c91bc937b45b47fa491d8e0e1c245f2466388464bcc2f894f3058d13e627c868b0cae53d427c891d0cae0b8c4de89e50cc624224f2d3c714fd26f61e88aa292d701640e9491d923a13e2484d43f16d91cde384870517dd19fe2958be289fb48942b944f989f213f439b867f162e2aaa451cac51d12032410d824e8cff19fc8ab4737918e195c8b5854b12163fb421c85b101fe2b2c82680e08cff13f432b867f0a96242c2c084ed1e7e10e233fcdb7118e195c33f44fd89fa228c39b86ff1e91228e8ab8737918e195c27e867f8d0e53d45858bea8cd31a1caed919727663ff42f9845889fb13e433487371fb62c144518ac313f22c1c4638909001a2f9c4b5800d0e4222444478b2710ca207433f83b3162a2c0c4de8b2f16463df427e467f93ca30246088bd7180a307ca2d84fd82a217ac21e84fd0c3619fa583cb2d183927e632d89f90219228e582865711452c16463865711a21ccc2d885af203d2b0e5618b0516192b0e32d8ac3075a0ecc583473789f219a40ca87369fb7231c32b85ad158a3fd42a48fdb00e617827f6d4f50b5e1abc394904b0bbd3f1e64483c71722093a6dbc4f91b6d2f9e3828be6962f1a1c4638589232e2c5c61bc6f7186e36b27a4c6872aae2b9278dc4b124a12aae0ca8aaa9b6f290c32d89fa94d7288c1db8a6a93ef30ec4fb47378c82198c4fd44f9801a231c7f684f90b1236dc0ca83cf0a961cda6dbcdb71e351aae2c486aa955b065457249b996660ebc57446ab8e2e108c2a384bd0faa4cb22dbc5b7098a3e04a4f44f99fda003446386571f8e1614aae871124421aa49419025114616c42e3944f0bba1c9436b90f10b1e0e5418585e307ae0d1cb268527021a03f4134924522620664a198f490d564ad42088ab1155a13e24dbc9b7076626e27e3cfc71fda06540068f1b8cae1aa478d83d7209b0c2c36b4fc7801a36de46386570e22488435483c70e4a1b5c19e84211f8e36dc95a4af996ae0ebc57c4ae595ca4bb4576504ba1e21b5a2d4c2190b51259e2c78966a08f016401b503f876e0ec45754fedaaba19a2163c717058d19a67f68a430cd229aa7f6ca43076e5152434c35310d1228eb1286b127663e1c1a388a32a8a3fb25f3c7070e122f9a5facbf505e140f607d82f2a06f10f48ad50338d22442a818caff205f0ebc5ae5025918e195c3888c890d520f1c80fc33d0dad405e0a08004a02b2bfc1db8a4894df0edc1da8a6ea0230ec41d78a20960b0eb41d98b04923b195c48e500f822658fa805c5af01c13f9e98c90e90e693f6607e837c801b0f0c00683cd1fb20eb453e866b16b93f6653f866b16e129b60ca8ae514da2bb2619c05700b2076a006c00d2aba1a1c32b94f507860f541e68aa318652c2601b8dad299129b61d983ad14da19ac5844dd5a99a37527e0c0a704cd30fe34789fe93f72bec1d783b716b20654522496f92de30fc29d89fa9e3b2e0c16b843d175939c680985e29bab2a3432f8a909b1f184c30b86f71f812b4606d80c906950a1e56882869b0718fc30945a98b52177a58bc021162e195ca9c86ff118e183c37b86f11fb130de09c95d69867522c3204c3185164e64a224c1796ca0eb45a84c03a6321b425fbd5a308e12fd68b782f2962f195c30b4ab39b06385c0bd8e86940b46b43e7496b956625ac61849f9940a30cc29989f8940b14e42958a04961f0eb45ab4b0d961a0ebc5fa4ac3961e0ebc5fb4a0d8a8e3a1a4fbca0d0a6a27da556c3b314e500361e6800c9547231c32b868b12a21b62006caad001a2b0c551866318052b0e32d866915192ab61dd8aac956b00840584aad8cae46fc00682e3155719043348663177526b610a857f032e254a2dbc4c50b6d1ec612386630cb630ec4d646abab4a10ca324d29b224e585a320ca7d075e29aa006c3c3001915d61db8a6c801b46fc3548397237e003432087010cae2ab436b81fd06164d64485857524424d6c08084328aeb1c0438c8657083a10842e09221097e15ec61b93050c9215d4a7e838a89db10e402884ec8c830e5c35484bd0a8e521c211885f0cae0e147f3463f9b5610ca143cabf0a5e2b0a006d1bf0cae1aac3d8837f155618fc2a681550f622ab48df86570c820a141438719118e0e5c6978ef10dfa07f435483cd2c4a36dc2e086d71df24adc7478f1d1c4e258c9ed8e711dda375401c8e871d8206c4006463f88461c648df8657162e2ab446387b1050e46fc32b863f0dae108c0fe964d08651ec65568aab0e3246fc32b8ab503fa1aa49108c372c4a1704326872907fa53f43d84bff87a6038255ac657237e108c354864e8c83190421743cb87920f2c07046ab81be033435591f0955f1c9436c4aada50646fa555d1bf0d522ffa27cc4f90e0e2ab43348c1089f32aac3348c11183e301427c8c169557) (ReplayFast.packedGroup 6 0x24041dc43659b0a2dc21a3c5891dee151c60f8e4b02a22d9205dc3b51445004600880bb0d0e0e5427c86791dee0d94b1786d90a923bcc81181411c3649346958fcb29c20d1c7c3816b2c9a19a49a280fd1d36016c7778dd708be265a695c6791de61a1c36c85c30dfe0b147a482e714be4ccca5591f71bae00cc2bc80eb1cd2115c7774365802213e405d8679072a089c74589911e92557452e839527160d92008c0bb0d0e1bfc4ff801098b34e3cac986d489f71bfc1c442b9827604e46d64011955a13e405d8395298a0ae400884fb1e924f1c33c8ef70a9a198c9c59285287d13ee05d94c500223d2427c80bb072a19e477b854d0cc64e2c53f8365a50a2db2008c5890cf23d2452f92f304ca004215cc0bb05720666a62819885733d2405d419994be06641b2936d14cd04be2f5878e817704bc9f1812f01760ae4a4489d1171a13e4384871d111e20743e4839509f62e6c62c904d1761316634584f90e121c7444c8847041622942e883ad0b1e2d5c8f7922508ee2e9c5be8f9d08c611746958e832006374227dc68b125627447ed84af02a213ec2c79225273e2e9c72c8bb113fe1ba450442b993c62fea097c0bb09f20e5409782b91b721c2438e8891109a496c2778c59076a4f844658a390a924f0c9994c598282094c1ca822714ba3a2c7438def0cee10b421385011ace316413b829f1cf24e3c73e4db9a4be089c52e8a0c85732fec27c80bb057204bc384871d112221941ca8b1f1822413427c87090e3a22444328b1f20a20eb47998db9209d41464e488cb138d413e5c588cb16f536e627c87090e3a22444268865163e262c44c8847112e21741058f730ba2163c6dc4f33969e232c5a64db98d1617a49128db90e26097439a8e3b16fd36e622e8dcd1d06027c6dc4c119506232c54042b991ee04be05d82b91e661c241da812f147a05444ca412f872a04bc27c83b527c230444659333147104be1138a5d025d3cce3808c170b024c748ab4c17872a089c60b8e33876a265260bca5d135212d60a895911c650ae605d84f90e121c7444787c9112212d45598b07182e043415c4c178e3a225c3458389003651bc4284c11ab223312583c70909f21c744488ab310ca153426c89c91196230458f89c69567305c5c344d9872a156c55991c72b2a56b488142b99822156457582b914f912d64f188c0817713e4384871d11222194409884d072a02ec5b5916124b6262c583804d09de3ccc0a08a7f146e27144808b6304aa04b420184d91c36385c25a84270e76385470887e909b53cce27c87090e3a2244426904b0d1644241138a37138a2da41028a0c960f13e4384871d112202ec5b28813160e367651b89c51e662d8a583c4f90e121c74448884d20961a2c884870901762d9427c8a37160e2da41d88f731f362d2c2c78d9d16cd02ee27c87090e3a2244426904b01762dac384871d1122213482588650bd2496c1298879113a41362a493c30711227638488f716d22d8444e8b62a0972dac92d8bef94fe096457640bb8e122fbc5b5868b09f21c74448886510262c7c8848b6516c202ec5b14bef93c615349e184f90e121c744488b6b0d16204c44796210e5615fc40e8b6517de51745b0503f876a28ca812c3eb0831407e7c194529db71a5c18045bf8b7e3b6a2b0c56112912c7e58f85e92023094c43c5001813e038260bc86509f22c7c2f494a904a62ddc43c810d182d2ace2ad816b2b2a07b45594fed8a9649948d384c108ae3bb44e3843d13991a7e2a59265234e130422b8eed16ee10f45cb42798bd61a7c13c4fe190f22cda7edc9d10ab22d5a36ecdc10dba06da556caad22ad3e3e92c8b2c8b5315e42d447178e2e40027bac3c11ee9180e29a860291cf162c47348b98b4e22e26f5c0f71bd5396e2408e5a986b03d461a421181ea084203ac0ed00e93df633a94f89e9319e4a7542c78cea0b1a06ac1f501a931363898c4c96b700cc5ad4c418702310279fc05f1fc1325623e8c949d4b017c8eb47c585fe1f12308c3090c2118e617e8638800f078c0034e5b83c6508213fc29504fd375617d933c9b6f0c149d04c3588fe4312108c1e3042118be33c862e8ed71dac5b2815113891dae61689d7138e1dac4e74c2d82a230745d04c1fab2a3a9260ecb7711ea2e62608c3ad13852feea8b88c1821a2b9243cc8c110f211da593d30f166d2c36a6d890d16ee065c454815116f2163c7c74b0794ba28dc4e2820516d129761da93dd148127768fa82d68acb159452e49db93b614ac29c89dc93b7276c2998bfa90e715f44394a6f82aa3bda536c6fb1b42565a513c6b317d528960b88e5a93f3149c2f1815493cb153477b48738e22108c2628b068fab108c38b84bd0faa464a27cc4f91baa195c43989f90d1e17c4307487390e627e427c800d13ca289c5128dd4944f19043359030944b06545f28393164d15d680885751449288683b960490e727e437f887314421a3c4ff89e4944313e4a69866b29a921ce4fc84f9161a13e453688730cd629bc51083b3144d30262de8bea980f087c2c291a92a61301657883af169d2fbe4e48b8b170e39645c44be58a9626025efc54b1646156a5eec19520612f5e0ca8af892072edc4eb8ba10416173c481858f10da2eb2597cb71075a2d72587c899108e14ec105893d261e2df2327cb0f16d515562f884551b06)) (q (ReplayFast.packedGroup 6 0x58b4932813b0dee35c413180f2817716240088533072206b4293819910f6497c38484f904022e6c1a980ba84031c2427c871f112220bc5918b9b16ee245448c85e9017623f479486e506ae0d54026840124ca469c39e84c1172e1e2c22b843d1e3e0acc72141998a4e43dca684197a95a303a094d25f16c902ee38f88910bd20dc4442401185ae00444e080bb0022512c59a40bb817604a4008903e825304a434786ff017600441ca84f9032e06644ff8201168e2cdc36e849f168508063918899108e2cfc47a8b468333065c094868f0dfe02ec00889ff09f21c8c44c8847167e2d1c105893d13622cda0cbc129017613ec00883ad166606647a4412989f202ec0088395032e29ec100812909f21c8c4488865109a497c47c8b41168e536c4c5832b2a0e2c7c0db8b3724ca2d0c22e854b098222a4a7f8eec84031c8c44c8847167e2d1c105893d164d065e00884f913c604a65a08723112221942f48f6d1672094ca548fe081772cd4008c12922ae08040088129032e13e434787090e3a225c42e80bb0f7a0ed44a78a44840304a48ab8011032e13e4384871d112e217453f87bd2ada2db2008c01127e604a60cb84f90252080413c836507b70ecc4da43658dfe1c2438e889710ba0e5434783650f7a541c4ff840d261e0f6c24fc675068e2792206d56d13620f6e507849d13d90d9634786ff0e121c7444b874713fe26ac1ed849d261e269a13cc12913890806094801113ad04a60cb801109f21c2438e889710ba0e54100827902520d241b287bd0f4219d4a5743658252535213cc0110252534a100c197002213e4384871d112e21741ca812906922dc453f87bd15da2db419386751da504a60948197031f1bfc61f412984020d9427c8011032e2ab409487090e3a226442388970e8e21740c7832b0f7a541c362869504f24c3c7be8bb3093a2dfa13cc54d09b23074a418b9c831f2a24105893d261e2a02094c1ad0e121c7444c8847112e2174448882f17262edc49d8939041622941d685d10b1e12045ae840d23de2eb47cf859502524c3c5c1849f29ca063c1a3878d178a09e4061440d8a9a13645d043658402065c00884f9155a1c2438e889710ba2dc453f87bd06ca0d1c5b643658a9a13645b243478cea198a100c011072a0d1c100840d096a0cac1b283490a963b4225ac19700220b24a69440d8402065c37f8c3f29a90d1e0088197072a08045b8858909f21c2438e889710ba0d1c3de890716da55b41a48aed295a0c9c5b28151115256ec71e43658592065a1a3c6ff25ea5352100c19705922ab20cbc19727c6065c157834709f2065c100801106ca1c2438e93f3112e1d1c42e8395076a455c9f08a2311960cac3de94690d8a50a470385831e721a54940907901464a8469795bb210e016a1b2c34709f21c2438e8891032e08044098395146e36740a08b6316ca04b42a48e16868f065c1578201032e0d1c92f8395076a2f7c51e4347a4be0e542064197832e12d410084f90e121c7444b885d06ca2a2c19587bd068e24ac5fd8bbb0d2202ac23b85c7165a45121a3c4f90e121c7444b874706ca1b1434a8347032e08042c28891105e49cc5be8bbb1fea22a45968ac317350d960cb8011177d0d1e0cb89d10402065c1ca925f17be2e6a0cbc4f90e121c74448884d24b612d41008011112e1d1c42e8865068e096434f83650656541c3de86c50d2a230458f90511fea13e4384871d112221344c58585111e20741ca8ab302a2065c46586aa832f16145c78b75032e4a042e3845d08aa56ec72143658e3a22444328aff06ca2e4a34fc201072a1d9434f8fec8ecb13e4384871d1122219458f88c08d3f0e5434f82008d572c345bf469fa4be2f7c34f4347840213e41ca89a30d561d941a388c08ecb1c2460846aba4be2f7c54244b596d6271427c82010e121c74448884d24b6094c2f4858510ca0e54825887916c252a45b194ad081b2f7c5b24371895a4992104c2f528860bda100c20104120abe71989c4841313e41ca801104020abc113820906e20504384871d11361f5c52e8def1b320f7619583dc86e305041138b69146e08145b1812d1bdd08261008209072a089c52e8a0d182d0abe11389911d163a1c33d842d084e18646b38e851cfe1d947404209844e0e5451b8b69040a3a1c2a384b516c908060088201041213e4384871d112221944d184f9155a275c4e889cf163e541c24e89c684130824100801109f21c2438e8395155a0abc1b8832b081a2c3c5d8440d8e3a226c3eb889110ca2c7c82783b984160f721b8c4f90e121c74448886517262efc1b2c8cb163e2e0a157c3b3075a1c2438e8899108e225c3a3885d1122219442684d10b1223dc60f83650656541c3de86c50d3626c46168e471c96109c2168e3f1c82357c02081a107d61fa47fd87d30812103422e925b04aa0abc8aa436592062cba104c201002213e4384871d1132211c448886504110d1e384871d1122219458f8a8a841313e45568a8915222a2c1058b1f127a2a02100c9c509f2004410084f90e121c74448884d209621941048b6b163e2272104cb0716d50806384871d1122213453f8b6920960b140d68899108e223c3e488970e8e0e541a3867b0d5626c45b0820106a61dac1b8420196e21c2438e8899108e225c3a388910ffa24f41b2830122c6080410483210d32) (q (ReplayFast.packedGroup 6 0x224440985350252137a54ec68f1aed2a6600882d7152a283454c8a451aee1a3c54dc3c114592a6600883b1076e2a646bb868f07822baa54cc3c116b12a5651183b1162d29e61db8ae894d7270c1d889948c2f288c1d88a7c857b2bd41db8a3e851b0b3c7a4828d09f20af429391a70c2e289659f8b47166e2d0c16b8a251679185e30b82bd051a0b3c7a482d7150214ec4e98a0d13ad185e1678f49051a13e454a857594d61c7a15ec2cf1e920a3400884f90dfe15d434780f30c2e1bdc378958114f20af418d8a99168e2d0c0db82d695331c8c44b874705ae2a045818a97941a36145bf4a81976e28345d94a7989f23d24167828d0e4629ae54488970e8e2a0454882d71db62a322bac28d1e92264453582cf0ae92646a3f8ae8857b0af41c98d72857b10b415e457585ae405450689fa857b0e4c4f0428d851a3d2493286f701e64052146c28d0a4e58b493291a70dee1bec26180f3027a008c4c88a2c851b0e4c35c85810dfe58b42a594ad24ca363c8d386f30dee1bec261867501e604f40118051057a0a342ba94bb2a2210c22bad4930ae929be5c98f93175929a64da83b71329290652083b715ed1e3e5e28bad17422d1c2f584b707821e3c5ae4a6193520f041b344a781d6129a264c4c90e264614a294a5d92ca0df406582c28c57314447c44358c5618f421a4325864a2ada068c08f011603140688cc0937726ec5954a5189f21c8a515d07920e60bca509c0c9297d282e505843d13dd12d625a851a812b28ac55e809514f10c961928c21064a284a507c6b31f89212e425925a857b51dc15e8f18914308a4a7345b78e2656142da85b6873f20bc432839f29c90d3e02b834e87b71a2c1ed455197e22fb40138bd884af20bc4508a0f0f1e095c5288ac7158215449c4439f873e3caa528cabf15922ae4ae98ac0946f1a5c51b4a4f954e2a9454c8aa1153e28962f58a24946f10f4a0a4a2f954e2a9454c8aa915362a7c54e843d0a564e22514d229280d1d2e38483530e95289634b843d093a5052487c43d121d287e38984c50b6a582c18c86b7189a1254af44a13864e2c4a05dc54b0175283e2f485eb15b122865648adb15762b844508ad2921f24c448787bc941b317c8bb87bc84af12c412b4529895e14a4a8749178cba17a4ab08916940f16444ac49e7887a16447d649bba4de26ec2998b2093bf0c9c4d749b7878e068a4d4c4c528a5269e24a87348b6f4b5c2db499b8992407a303c4050c0d14de623853718ad265e0fa81a6932716ec6a949838a9a29ba387d397271118a62f3862888df0f542d386ab0af20f4c8a9870e86cb0d9423742038406260c1058a68932351dc15e83869307279c1018a60857b036c15e8a2886e70dcc07048cf940e2c72103c20713411de63bc88cf1ab925e693e8e030ae102c613580b101923e8a302d1b70c0925c601280350122389c22a4965ac1e0bc24aac8f305562552101c2050406306a48dc659143d081e509820713cd24664b28971130614a44bc491583d239ca1c6c4b10719241e62d8a1e9207361c74581751c952406257950e91f3147c213852491eb38ac5128d8a8ef3322c0bd81751bc9067e0cf87791c3d234e22a94cf21e5233e6b48d62919b0a546db48559366215454b48cb9d6a05e471c461b8c36187430f8ee88c373abc30d8eba91833bcc76e84631bad22e601e803b00092296346910a913b13dc774485582a22b52420c8411cb120767748ebb0c3e3bfa3d0d48507151e263c483008ed716b4466476591a630da39ec8b90bbd1b962618ed88d3f160c49b869f1bb2341236ec3d50e2a15e41e685a70bba1c3c24a8453119e00cc0d146ab8e2a177234fc44b1cc5198e8ea8dfd1bc1174622e84631bb9141e2bc850686d71314389836a84bb1a2c12e4595893a0c0449e89250d8e566c17f81e31f9915967c9855d824e157227dc08f01160bd226cc5e92022496a25ad4370a39127e2588f932032539421e85570096042c0f38f0f02651036347921687b7432c4a895ed01c10dc642a8b870a5e2e2a1b2d5a3086104a60de893c818312fc7a2892c817716046f691ab0f9e442c2608f5f1bb2178c7f18f4d08e1004616b801101762702008c0bb002214e40608129179e0ed452741298182004429d8533017604a41b2925f076a294a1b2c533076a2942094cbd124be2f52060c0110a72030405d8b38818300442c480bb0a6614ec060925f0a662cea060d4ad17c502ee05d8365018204a41b840c186ca030405d801106e20f6c9488195075a277a1edc0c1017626dc0084371938a0d960088539018202eca6140c1818202ec0cbc3db138904a61da83b31325030605d80110a6614ec09480c10b0252b400880bb0a6604a41d98af28183030447b83b5076628ba094c0110a7614cc05d8129032e16242b243578cf2576a157c405116909e64cc852b133502ee13c80bb055d09e605d80110a724f8413c80110a6602ec1ab925f13510d5e13c80110a6604a213cc0110a764fb405dc0110a4e0e4405d827906aa161487e8e5086ab272429a89ce84f31c243808589033209e461f89d084f313e438f889110ca20bc29385e91e52094c79b925f2362469c43c9595139613044e68457138e574c21e84f31c8502ee00880bb04024a4472842018a7614e45c540bb802214cc2938589017606642c494ad1236) (ReplayFast.packedGroup 6 0x745a6428781e613e412d867b0f7e0e4c6f98eff0d362a4212bca2f050e095a361c78f179115d610d9401013e1ca4922830583b60454a6042df87820f1c1de825b01e613e40a5857f2c162d6c0b68575067e47e416f92810b722fac046914685bf47e41ef82c5035a19ec3df87af1b363a2c6998ea31d723bfc7258c1325c60c140f0847b05be0bac7618dd7010e011407390488aeb13e40a5857f07820f141de92670aea1c4494085b917d650047a8809f0e4a4adc475457581e613e40a5825b0332582c33d87bf17ce2ad42ba469b951e1a5c546469989f21c7c44888970e8e289416b878f152e2a02200c9af14a62efa1dec25b01e613e40a583bd0d2a0f0439988d10c821a4c88284f913722f7457c870913be2a721dec25b01e613e40a58693220a0f041de840115f10ef627c814b0d320ef21b7c7bf0cf60dbc7d38df2877b0f0447883c7288223442d783931f760ef234cc25b01e613e40a5960b0d26441497186e90bba0e4c0aa86178a9a34ba1b7c67b0fed096e1e184f90296096c345926328020f1c1b6cacb22d1096e12d84f902960db434a86a9032a0dbc5f389b90c821c7c44b82d713f621746b2436f832a1aa43d7861686db096c27c814b032a0dbc1b6869929b60b5c2f489b9149a01fc320877515d62bcc57a835313cd1a660ca88f10c2f0e4c451440185ae2a744dc93290c810dbe27c814b04b60f1c0ca88f106de1c4456b840086df13e40a5825b06da06541b7440197d60cf410d8a5686df13e4320960b17ce0b5c4dc89fb0e3e1dd44478aeb0f921c321b6c0f309f2052c12d8bd6865b51c439a425b878613e40a59255078e087c46885af0726093a0a5c3c3152a0f0455c86170d862acc16b85e907821c2438f88fd1e52224444b888f27a24f6412d82550ffa27943a387c9060236148b184010d361a64196829306de0db41a9814b13852ade0ee85c094a7294c5c1496d8a6a009a361ca950c2e2acc4b6869507822a6c16b8ab724be536c38f88fd1122225c9ec88650e8e0d6c361845d13c92ade55b870915732ccc1d88a32956f1c7c448889727b221349e688bf156e1ca49508c2e92db2a6c1e083c71fea536c55986170e3e224442682d711fa4f64617896d0e22171c2ee8455156e4f3438091b315720c6c1ef8c1305d62b8c6e6890c9573499c1c98d90956f17a4b0385a5166e0d4c5a6496d8c2e0f049ec8ab305ae03cc1e3867b0f7e25b43dd81a7156a0c6c1ef91f9036e3a2c73a81b314892ad61c98df292db21349e6896d2c0e283459b4ab381e62aa230bc3c30782185c0798a9b06822aa43458ab30d2a1aa416b8851112e1c7c6bd94fa956745a454d4aa987824f22553c18b16b92a7657b8aef0c062bc253dcae915d62bec5798af106a6179c2d2c52b1ec10dce92a85a506e5295e1c983e694a72edc3018b9293cb28e41d88b4c92db2dfc2028b8e8fef1efc55843bd92a60ef44ad46f19afa0edc9ae4129ac2a4aaa079c0f3153a2a92079ca5714a62a9c55280f3298a1fda079c6f114ae2a943478a53025225b407985f507a6501c17a82f1013e0d324b6c3cd02511bc65528aa714a604a437f91cf2196297c378896d14f605524b6caa7154a432c52f8679239e294c09484f90dfe1bc44b6839702c227923dbc1610f6d2a9e52b85852c1a2a960948a5315430f345724a09a4b2169c5044a9f81d639a254cc3ad16c1297602a8a5c94f705844b6c39712d929e62c7946494af294c09483cd27750ae637b82b92bad294e1e1812892db1bdc643426b8b12008409d826a92b7530455a944092a7087c2c28952918b49fc6e2425186be0942263c8970e8e065452b8bdc825f0eeca034129825e04a427c896d098e23142068a9d1449131e00884c712b623124b6c1290dfe161497a88c5825e00441e089b8825f294c008896d025e1a3c37f8a79151e03cc16786f70de22a3451488c5036d29e654884c7173d295e16b807f149a3b6c4fd496d802204bc1e086408fef162407982b92661137e2d08bea8333169c468412f825204bc2c486ff25ea04bc09487f709be16240cc44df89be0b5c4b68b83141a0b3c5bf496d8252137c09787f705ae2f7450682cf15024ea457d47f782522f94008412f85ae137c094870909f21fdc347818f081a295c38e8891112e22643a3884714f2294c6bb8a8112da2e4c5d68b5d178a12c40974a798d1e2e0c5068d7716fd295e6bb8a810a6a2e4c5068b8e94a70f04008496d941a009c4928ba90e2616445ce47f785ae137c094870909f21fdc0ca9031141a27ec388807f149a495c24e889711322b8c3a38847064e3cb401347f785ae04a400887091f6a04a410f858509f21c744488813105e23442c785a707821fdc5ba896d16f1293657783af16991fde4c887f71809264657a83af16a51fdea7287f71f25137e00884c712b604a4008962b28d61a1c37f95570f5e137c5858e8929a1137e27c946b025258ac384871d112e217434382d713f617aca93869528ad01fe03f8af6851b53d47ba41299e9204a4581801082532a640948a3314f62cdc16b8a790dfe1a3ca338b3d087a2a74a1d8b4282532a641468b3909be2a6459f82d713222cdc27c85350e46225c3a3889110ca1a3c09495871aee2d0a26fca9909f2295c5268a530a6a12743918991112e1a3c3a38f5d1aee2952094c899108e)))) (q (q (ReplayFast.packedGroup 6 0x25544c74945a9fa4a5c92249338a4e26040aa491592920bda475c68f041117ce37f86f70be61eda473c68f0046099405495408f6f1c6c4c487b7006d185634785f504c61852471d03d17e9208638d882091bf1644949466997f20ebc58d43578d0e19e41ab8f7b2a26107c33448d78dfe3d2425e8bd30a8e45247a789328c8b0a2c3c186448bf31c642fc48bf90fe5252456c6fb09c921cea9589b490c70eb45b9485183162eba410c3612a791fe60348f8302cd1fde95584568f37151c6b8813b2bad1dd637b86fb17011cf632c8bc68d872c041d78b5e8d374b34272467fa4522592320c1af203517e6a478113292916962998b648b3f3114015426b814a09aa226c08d011e022c92282f4886b160ca9f844d01c10dbe0478d5686ab01ec00843518caa109c326407b89f201ea173cf93172d08562dc954a80f706cc03d82e7136201ec38082e70366239c10a821f1ee22344aa285b1288109c611989a6842b01ec17390c905ce06cc03d870111ce5344391888f0f9217f42fc864118ca09644da8aeb0ab22bca03dc1b305ce01ec1e0827107c60852138c8e51faa066a10ac58b06a901ee2d281b305ce162c2fe8435042a086c939839300f61cac69983e317d637a4100867b0b421dd203dc1b3086a0e4c2fe826905ce162c939821b042a16941ec87250d1201ec100877507c62fac13883c50b7a16cc2d086c30f1e0d4433d836f2b261cf47618ed31cda3bcc77d8d9b0cfe1a6c2cf47758726162c939821b0a9a3bdc33d8a2707c638845ee46c382ca0474361469b8d362454718469b83ca079c7244435886a295a2b6c5b90d664a0221ac1b305ce10d47cc858b22ea0f147ba834b21e6124c64e443587820f1c2d281b305ce162c2fe8725224602847bf8101269e04547d18143004611c41b3856b0ada10d4439946114c110d62a68e510d3610d4940473dab0a1684a6091d913351b0e2d0899a8d3706cc0ca869b0cff19fc2fc469b97ce06cc0ca8a7a8cff0964320462b806a2c421aac0ab0d2247040eb81152996050c0118208840308041aa45a583660b9c2d284e781561a4446884e7089516960d9879b11a2169c2d785b1288202847ba44e7843e162c05581d70d2215ac7a342e7836617f400e84d304a60b9c1e085a50e02162417685f90a4e139c09d826d048a090c12d94d08b4b007412982e70cfe1692173c5fd09a600740d982e7220a0ba47714035806a503a2d2c01d04a617e2173c1b3003a17f4269821f0b0a0e4ca6582e71fe5141e10f9255128a141c1e08f148b2b226442388970e8e22443fe91630b2915d64ad895289a709a400e41b3802213e42ba81b30b0e1c0479c8a9a83670f043618a2d0aea1a444718ab90e12134c9e893cd07621c7c4488897102620bc34d93d9117e1a5434b8b592502163c80281b3037a47cc8dc8b530b6a30ba269c8e315721c2451685e90aea28d451d85a506a61c4c38f88fd1122221425684d3096228fc2be85b51e7218ac0a08cb88d8715d42c186c315724f34384871f1122204c9508a6b249630ba361c5750b06238c2f492a10b4b536c51a8a33147628f41a985a48d371a441a088510d2a45a234cc7d9207515d627c80110aea154412983b105ae17a4794870907822cca33fcb050e1227722fcc82105ad167e17d88628aeb13e451987090aa2094c4ee455594ba08222a8c01d27760f342a844dd880a13722a8c01d002110060a8874a877b1d1c6c242dfa25610c2144c7050e122952143c57f12f109d62c1873c818315ec060414b8532052a128c5f904a1096e38094c684af19d42aa40d980aa0362124c0f51e6107461f68c9483972f7480a40c78616031a06bc05501ad052e23f9384824b06b413a402f903e00ba00ec3c309f2052c1de83c1003a049419f91f903961acc3fb41cb81e613e40a583bd078204948fc825b003a072c36183df06361ccc1e381ad07b219ec3d78efb1d16304c46881e308f63bcc12b85c9042213bc46b859e83970f7c19f8733035a0f642a7927d0fee289c23d867b1df63a2c77981e30b92237c1084125803a0ef427c814b24ce049435983931159049607984f902960ef4933801d0e660f04162825b07b219ecac981250aea2fac24a88d107263bec7698eb91be63bbc779806305fa2a4452780891b661d2c51241258cf61ccc1e286b7092a56145da88d114ae0f844c1401d87820f141e383bd04b603cc27c814b05be15d4143831b07be47e436187750c324a043fb80d30f1e171c24b94db08020074a16830f0512008c01882490f0653040b68f9519aa34b46898cc519ba349c694808503ca0c0c07a8e34803b03cc27c814b077a0f0416f828723f2072c12d86c30eea15d43fb85c70f1e536c38f8899108e225c3a380d30e220f143fc812502920b5c34d874b0039072e3948698824b1bac37c82f50e5602940e581d10249007659e867f0aa22cdc00e8b388fef0f041e38beb011a022c92294028eeb03cc27c814b077a0f0416f828723f21b0c1ef831b078e096c33d87af1a66304c3ba878f04ad1b0e2c491050d330bac182c30503ad095e5f384f90e3e22443618a250d32095a3c7c7131e4d1dd6a2082eb13fd0a1e27c814b077a0f0416f857524ce2fac14385c7250216842c7839307ce07fca6d871f112220bc16b94d11ee62e945cc95d316f51a6e5a98b4f16ae) (q (ReplayFast.packedGroup 6 0x32467f8413110213bc27b86191c724e047538c23105216742a7949d08a21bf4019871502d9000e07d8e7901f235d40328eb30902038c40488051fee028c00380031b4a004c3da8e67082613bca7e40a381fa3aa40668cff05fe3aec051845325321cbc4b840a381fa3aa417d8ea705fe3aec07c8d7501463aca06aceb31d6e120428c80d51d620fd45898dc301f203f46ba8ea905fe0bec46e8ebb1d4e20246d487510147028c8b38b179d5a278411d4b139d6e146406a8eb11d661204589875d0ec21d4440788dd1d52040c0808e791aea2fcc48f817b1c112c4e75b851901aa3ac41fa80c5162635d408080ff1d5239e417f82fb1d763a9c6d4845b1eca4cac99b857d1d263824aec8241208d2c4e06a8eb1017a3acc24080e3162e3aa40818e79162638240bd81bb216a2fca58bc3f505fe237475d88091b521d4422d8be9063a21da589c0d51d6202f4759848101c6247c3a68757106e203c251845b0a46153c2ce4b0d8362399a48fce79007601bc064891f17e50356759848101922c3440488070ea21f7c3fa875b01aa3aa407e81030202370c73c8d7508be4cdc01d8bf31c12247e66387b51d6a143403540d59d660bfc17d8ea7123e370c75693632162153c2a981ad01aa399a587cc1917d1247e7538eb301f235d45878eb9123e409c7494b0f9d66195c756804108ba08ec1f68c0d08160a7c4254b0d9d66038c251897388ba3ab228cceb31d6e120428c8dc301f203f407d8d751d5225cc46e8eb1144a3ab24b9cd7500be39e4759848101c620140018da503021ed473392cb1d69237675980e30946116c46e400380be20244028751000e000c7f848dd8a463acc67f8deb26d23aec75c8633253226a4ad145199d663adc24080e30106146471c806103d2212445d45199d663adc24080e3019a032c06285191cf203fc7e88d7500be00ec4b98eb107ea23746d28e67161a164c95f4b0d823635d401d8ea91d66038c06289e1161a2fcc3a7875b15d7164c5754b0d823633fc88f94fd0e3614342898eb516222c1e0bf8e0892e735d401d805f1d523acc24080e30196117c54f84a3257e0b14165880513c23a9c6d291fb074e399a28cc0831d663adc24081ff0a3213bc46e8973000d25fe16282d305963a4c8b28ea692e7017c6ba8429085617844dc8eb9001a25fa46eceb301c622ee40287b78946164e2318eac8a333adc0f180831d6612040718519109254d4402854f0946116c22f8b068a3307fc0628cff00be35d4080842b085201f475a85e1117623744b9817d1be6164c20d85190a2638247a787b72b552c267048afd1d612c1e2918eb0960b06ec7e7888695fb06b40d88e67022a4d1a57dccd326560b141658e9315ef459c7534af18f6a05ec284900f1c11105e6ba8e7917e61ed40bd8e0900d613bc28684171d5d2bae04d8099059606b49038ea695d301ac7044ae18a1238e256fd3371c112b6e73c8d750f6a05ec3d48e0895b332e439542a7864e09641534ad3872e260a0cdc19b15fa2392547cd9919be14046e0900c856b0ad4179489d81da42a22aecefd113a3932189d28f06aa337a16fcdd71de6361c77d88c10076120425342978c6a0c5c90f419f8bc2398c7af85db0b0a157416f81410aa215e43948ad315b213ec0cf86d905ee238c33b842b01f60c4c916894920fa08641cb8157151d067e56c85db0af2398c2f08f5f0b0a157456985230282154418d86cd26e60d0421c806f22563cf4011955919be0e5c0cf93551c36383c14b8e0895b3176c73185e11ebe16142ae8f490282154466f8ab5205637ea569c2df1e9205042a88729086210bc66f80ff22563cf43668021004a0bdc92e8451156a379c0cf8e0515a6380216fcf490282154434a8499092a3bac16f842f1786337c32b86cd033e001455a8c27163630a46fc82cb10952b4e2a98c248abb178475f80c70bb616143948f5f1cc61784533938d006a09a49bc88e3048236a4600826d00a6397c1e083cd07a20e5c00881651ba6055c4f744358b4e1a442c186ed0dd215c42ee81f5063210d405193d72a8a040c17941a989624c844488813105e157448940b1816206a246fc4b711bd2b263828f6b28c52b1e04390d295871aec2524417a186105c76f86251d592b060d88dd6957f126c2ef4abb84d233dc55acab515252ae66198266956b31745804ab389f2361254ec6ff16112a5e1e68010819f53140674a9587aa2ffa547c9e1136522e645c8ff08fe71bf412187f2951b4b5c33c8432950311746a283ed230529ee0328089090a1d9a149c2fd05264c92530c46311b71d84407875d0fbe3fdc1f581a10efa102c30c86b911b50a5e14b860115be576c55e4a5d83b6075c08a95a494ab2fbc5b541698a1a05a2315d23b0c55294e6018432949f14bca284a3d833a4b8c37783aa9477152c6f6451589f21c7a288c5150a223d3a519ca25244e4d8a517c4631e6a0682513c0cb01920f5a512c47d08ba227a1d2c3a523b1279e043927a89171ddc3f384f7091635b49a049e580823fc461e80ed1cf5277e3c18f4e93bb0bb445049b982d205ac01080c91e79269e06d89a687ef0fdc7f349a781920d324cdc2e906910c1e10482f101fa0c1a4bcc0df20a92596081834c891f017c0328d7e891b123c2468ee492b70a4409e89891f851dd6379877492ab3abc2458eb692a7) (ReplayFast.packedGroup 6 0x7943e28134837f032406580cd1292370c7598463018a258c75480ff1aea051c001817710ee334c3ac81bf0fb2175c509815d077f153c1df41bf9d6a06fc465417780061be437a86fb019633fc16282cb0d31051e75984ef1d5a05dc0a38d75187a1d343f3877718163abc28b86711c710efe9b18eb0828f05dc75684ef1d66038c08080f901fe0efc7548dc31cf23abc28285171d6a38e42e581e1160a382402881470eba1d7c3bd88270f2e275429e86a11cce13440d693d4828f3acc8589119035a06c41658e671d4e0e9c0a341778b2e03fc73c83bf1d5e141428b8eb502ee38e21dfcead01f2370c0238eb308c613bc60587e90fea1d6c1df45978006165c2778ead1d6635d43db8eaf18161fa43ad804107d6106400186f50df6033406480cb018a14843da894912c6370c4f084630e5d1ede282851711951a661d48ea68ce313bc00189d523b6399a2cbc381023a43720dfc17f223e38241ae911a80eb141403a8eae81ab172c0c0905b198d000e75680d51d6a06fc6ba85971b8603ec73c81811d66172c07e8ea9000627943ab880f1bd604d22cbc1bf1aea035475a80031d6603247568597119605fc9a98e091d5e145c0354597882e031406680030196165c73c89631d5206fc6ba897f19a518c667f872a8b2f3ab40df8d7501aa3ad401d8cc70eae203c3a7875b1d66172c00180c908c642c4512933716110e1e57e8e08837f035475a80031d66038c06480f901fe370c73c85cb1d5a118c0df81ad037606c47048e6715fa0e1c758854f08fa1a649b141bf81f2370c7598ead08c606fc75780d51d6a03fc73c85cb02023aa407190b10ec2203c25586c108563ae20dfc0d51d6a06fc75643bf81f2370c07f8e79266e382407180c90132165c0d681b10a9e0c861c38e66837f03fc73c80f91b863acc0718463008e30d440488071fee1f7c3ad957500564d9c04c8e3909a238240d68f3a81ab000c75980e301aa3abc1df8dc3037e04047548ead08c610b475c86c10efa20247fb81a10e66186a0dfc3bf1b863acc06a8eaf0006033406580c51aea06fc73c89630c6219c47568253018a03340658e7912c63aa4759847f0642195c01d80e307d61cbc3ae87611fee1f7c4078c0b0342102c9da84a50e1618a48db93ac8e5f031406680cb12c63aa42eb803b01c621dc04c82c5059606b47538227078247ea37ec4ef181519c67548e93002640749954631877e105c6e141bf9b8635d475981ff020a06fc756459781c6032499b8099182a2c220dfc1bf21c50efe06a800301f203ec08280151d5901d6277850900ea38e200ac0fd1d5203e46ba8eb31d5e11fc07180cd019601048978ff10c321d343ab8751101e005435c86bf0d6e3aea00aceb30fce302c27780fb1cf203f4754847f00ca038c6a284a91d62170c0ae8e67010a077c00a81358e663aea082ce7915e235d206ac0031d66141475684271d7203546e180f901fa35d44d28ea922661b043aa813510763ac4ad1861909f219c206ac4271d723ab475980e308c603547548103020235d40828519077e3aea28cc48315850efe3998002820b39e440488070ea21d6c48f8ade81ab000c7568eb308c6024c67f80cd084e3ae4282831b0d8210a46ba8105134a0c842eb8f43026a120c7588ebb2b46159c31e40039d66033406480cb1d6e120400185c90b8a39e475a80ff1292040c6ba8dc31d5202e475780d5084e0c8675980e31d722c3c36091e281ab000c06480cb019a3acc75b85c91cf225242c98dc28173032406580cd1d663adc2e48e791292370c2c980c90196033475985c91cf225246e181031d5225fc06480cb019a3acc2e48e791292370c07f8d750076017c0818ea90902038c43b875d0ec23fdc3a8880f17d2129419087eb0b2e02e2001ceb701aa3abc0018dc3077e39e4051c0ff1aea00ec0818ea901463acc24080e3082e128c95f880713c21d6c43b82c505962bda20bc5931d650efe04180651d66120407183bf000e22ea1dfc0a31d6612041df8d7502023aa417d8ea7082e201c3ad8eb301c6032c2c9932b1d2609048b28e5f058a0e9c586809c882f3acc07180cd19fe128c254936908b6117c35c8eb90a323ac21dfceb30902038c1df88090f6d0efe03781ff1d6603247fb875117e61ed40bd8e0900d613bc05ccc0b1d59028e75d80a31d5204046ba81031cf2019475980c901720efc3d58809100a1d4441b8bf31cb61ed40bd84ef15d10efe759848101c61a745178eac817335d401d8e7903c6020c759848101c6032400387670e9a3fdc66384171d69028e04180651d66120407182ff0d7e37ac1248807100a39e43ad88491b4a03fc0f48e671aea38e401d811b15d5000e06a8eaf00ca3adc75980fd01f63aa473c80031d6202240518ebb05fe1afc12440a39d620fbc07d8e7901fa3aa407c8d7500ca3acc75b86951d5a12040208a2508ba4afc404880701720efc14f87df0fea0bec205884b1819004e58b8d74800703f47548eb30902038c001874d0eae1f9c4078013094637ac1f4845b1b523aea001c0fb1cf2078c07e8ea900ca3acc24080e3019a33fc00184a309524da46f5845b0d723ae475d85191d4e364c0518ff70025146694c8da9270218c44b840a387d63ab2009ceb301fa3aa46f58ebb0902038c251845b253212a435c80fb1cf2078c07c8d75019a))) (q (ReplayFast.packedGroup 6 0x302c205870b09a213bc2f3813f252e46d40e18e3910b2399c0f287c50c5103b6704805f020e044c08a8e391196399c0f287c5084e3abc1f5847f082a302c205870b0bda181431440a3800639e40bf81711d6a38e405184271d5d028e1f58c0b081613bc2fe938d275d007e6e18463008e027400f802100a601447498e0901463ae430080ed1d5237cc995879f0eba00649e240ed88c6011c0018e79005a03b40828eaf0fbe10a420784d51d69041623180eb000639e43ae88092162128c0d681b50b86064c73340ed88c6011c0018e7908220fac74b840b0c361f6c52c87e71d6e302c27b84ef01734ebc71c40a3885a10ac75a93531d5d00b624184811d76296475b40038002000c6ba802d1c7205bc7f78e08813b000479e409788c61d8a016c0031aea00040168eb9085a0272016c02d000635d405180971d65028e0018d750002027675a817d10de382204bc0f529fa13bc0f992cb0dbe3abc7568eb712aa302c2e48ff710124da43d584a31d521aec22e8ebb0efe3ac2016c0031aea00040168e0902fa025c75a409b8002025e86c8ead1cce38240d7902d1d6e10a4759895501ea17240a38045a0f2370a016c0031aea0004437400383fe01bc0bd81810f6a382475a8113020a3adc001802d0a1a05a4a7e85f91cce568c7568eb10aa6251c759402d80de07fc3da81f9005a01bc0ff81811d6a04140bd8e090f6a044c0b380451b86151ca8540459cce255475781b1022601140b3402d80de07fc0c08eb5020a255475b81e302f638243da811301da017c000808d03e6447ca7e84ef005a370c0418097035a0814a1281a3240e153c1e58ea72a6a166c18188291d76202c24a8eb31d62117c251402d811a4a8c0e4802d079616cc1be40979d5e53f4022c4ef1d5a430c3f4875b002b42c4759400380de07fc3da81f9008a1ed2000c0c50192000c37a809b1cf200046e180f91aea02740d6801502f62b6c704805512b500560008dc301f235d402f80fd1d52005475b809b1cf2078c75985c9012e120400180e3019202e475380a305c2278481c874d0ea61d5c3cb880f074a084c3d58e670646369205cc05f03c61724240808705f6308c6c982490f2e1d44109832b2071028e00180cb049a0e8c15d409d8002043c6e1404587022b6a000c0151d6e026c73c8eb30b9212040718083082e128c403880510161d6c3cb80a30422026400080450076001c7498d7520e63aa418f809c8147028c704809b1cf2025c06481ad03620c82051ceb3002a3adc04d8e790b92120407181bb037d026e00a8eb70006033406480cb1292040c6e18ea901363824051878b01720b1416581771d4e399c0f3824d057606d4085909e8173028c3ae80c9019603344a48dc31d66446475640a38136382406480cb019a25246e180ff1aea005475b80030ea22fcc0b8817f1c723ad408e8eaf0172028a04dc0c9019603344a48dc301fe35d401d80030dea1bec75980c519fe045c168809b04862c441f4826d04ce17f41628ead08c64464ad9840a8137032406580cd1292370c07f8d750076040c7548eb301c627847498be905a61d3c3ad859301350b460818ea90192032c06689491b8603fc6ba8eb300b227847498ead17d20b4c061d01d2231025e00a80030df63acc2a780970186399c2b887290afa0b446e181b1036a39e470480ff02063aa418e805913c23a4c17b8ead05a6118c538431d8006153c04b80c31cce0b446e181b51c12045c00a892d21490b4600a80030a9e030c4968e67012e06b407d8e79035e382408b81448187025c0d68da10005025e75980151d6e120400180e3021e370c1688e7901fe040c6ba8ea9070e171405c8eb51d5e0efc08e8e39012e57242cb8e66812f00ec02f80830f161e343a8875f01862fa418e80968b2f040c75480ff1aea000c6d08177038622340b88e08823b047428693ae877f005405c8eaf1d6e3acc2e28eb50006079c0f48e671c720e048e4438781c63acc00a8eb70902043c0df8dc285a3043c6e18eb3002a3adc24080e30b9206fe756814788c60b448584121906e1672087c0030192043c08e95e6821f3acc00a8eb701f639e42e480f91aea038c71c87b50d421e543a889e51d59005600180e3028e06fc73c86711d5a1a646ba859713ca1d343a987870f2e0484733810f070e370c0df8e790242399c0d78e0900aa000c08b80150279048675681bf0d32165c6ba89e50e9a1f6400a80031d66032409081a527620efa1c3cead037e1a642cb8d7513ca1d343ec80151cf2000c75980c903620e1c7338eb102420694367c54f26c51a6600a81bf1cf2000c06480f91b861cbc0d881bb1cce38246b580510d9d00567568eb3035a1a6400a43a988523aba00ac0151cce06b47568003028e06fc73c867101c635d42cb89e50e9a1d4c3c38797021f083c2e18a130a9e31040c8810f1c7100560d68ead0006051c0df8e790ce21be437a86fb1d66038c0658cff0f6e35d42cb805f13ca438c3a88dc301fa005404f80a11d520ea49538ea71d6211f46c947b7835a1cbe7568eb30d33040407c8ea91b86118c8588761101e4ed409a467183c2310471c438783760e1a2cbc1bf028e000c37c86f5019233fc03487b4837f3ab40df8e670192032c06689491b863acc231808301fe35d402f80c512c63aa40a380030df21bd467f80691c72) (q (ReplayFast.packedGroup 6 0x260402381ad0006035404c87590f0e4dec15940d588c63aca00ac1ad01aa1d7c00a40d5835a00ac2e180031eaa1e5c4ea86a11cce070c73c40bd97e6039487040b785f2038203ccd75000601e45f989a515623ff46e1402b80563ab203ac49b01c100ae03a8eb51d66000c000802b1d6e171424080bd1cf2035471c886f1aea30f405b8757035a203c0bb889e81ab12042e284f31cb603d40018829107a202c3cc84a3037e1a8205ec001026a00ac75b80751d6a3acc05e8e3909e612042e2800303ce368c06b87811d5e20f42cd854f0aa63d9475840bd800207b443780bc805700ac73c9013000200ac73c81f11d6602f66ba80bd044900ae03a8eb51d6600ac001800119fe172c06a8e3903f621bc6ba8431087230f47ad85170e9a1d4c2a787d9217e1e5c519813f1d62246473383f52b46159c52d8f531b8601544c440d581aa045c6ba40d583c23acc03a8eb50b9603d4001800100de010461e80d508721d4c3ab83d90f2e203c35081ad02ee227c25589ab09060cac75d84d71d5106fe0d68176827f125c0ae81f71d621b3c2e040759d66000409f80750231035e6cb8c0a80eb01d406b41778002116c231837d1b8501d60018ead187a1d4c3cb8e7901ea00ac0d690e31b86072473381df041e172475b80750a9904fe7598ead027e404c6ba413f8056050405ec003035a073405e41359cce070c9db40d78056050205ed0e31b8502d653d95bf0d3a04d2015c02b1d6a3acc26880bd016a3ab48d381bf1d5e04fc06b81771b8506fe001842b1aea30f43ab880f0362289475895a30a4618cc22d8ebb0906227a0bbc02b234e3ab405a80bd1d6a3acc268800302ee3abc2158d75187a1d4c3ee853d0363172c2e28e791d6e125c7a141779d5a00ac75a8eb309a2000c2088c0b08621fb43ee853d0b96171473c8eb703e2073475540b591ee00ac05e80b51d5e43242778eb309a200041be8dc31d5a035e605804708c6167a05ad0c91d6613440018001085635d475691a711ee010461e852306fa1d3c7588dd30fa602d205ec02b017a035a09fc4f109ea3adc8078e38823b27ac4f7865b13d9035e75a8eb300063ab421c91a7085e148c758845d13d2172c2e28e791d6e07c424b85c111ee3aaa05eceb9118e00ac75a8eb3000633fc2c387cf2192281427689231d5a10e4009930f137602f4749907304823aa475386c10596370c06b8e79219e428a05ec60109762762015ceb309a200042708ead0a8e02f422d802b02333fbc6ba410f820a280c50c41058cb6246a015c00319fe03c40208c3d0e9e1d5c3e9880f005610242078eaf07d20fb42138eb11d720244ad185190c023aec749910f0c862c4205ec0bd0006151c4e540bd9d5a3acc2688003020a3abc1f5810f022e35d402080bd1879045e0008fee821f3ab400084631b860e0c02a837d1cf206b40e48e67021e3cf46ba410f83be03d42778003008230f4106874d0ea61e1c3cb820f0b923adc8078e39075a0aca082cead084e3ae4082845d25ae3ac2082c00309f227ba076cc3d08ba0fb405ec8b30e9d02d61f684088007000c759401fa02639e2009c141027a04642724003803e000c83c8d748007004c082801f000639e400080b5044a17642c18eb506fa2c1a05ac00303de39e2009c10501da3abc23f801f000639e40008cff021e170c0bb8223023a045c6ba80b5027e000408280031cf2043c0bb8223022e02d405e83d919fe007c08e82c50e560bb41758ea913c240d40094177803e41e40018e7903da38e40828d75119605c470481698a96050208bc10f0b8604140768eaf08fe007c0018e7919fe086408e8d7501e2045c09fcfaf091251f4704845b004205c42518ead1c7220241f581671fee13bc209411799fe007c082811d1aea03c41ec80ed1d5e11fc03282ed0e563a4c17282eb022d04768958f390f45043e00f9079000639e40008105044a07b471c801f19fe35d40b88e0907063ce47d7410581da3abc00f80031cf2000467f81cd1c1204146ba817102fe38e475a81ed021e08ac75683eb039e07b401e872b22260474277850f0a0610644d289e100ae1834176826e823b0f0c0b541179d522784adb8ea6821f3ab400f80031cf2071473381cd1c1204146ba817f1d6a175c75b81e70b8605c471c81ed007a03b408580851d5e043c08b8eb10aa628ca08bc0031cf2007c0e78cff0e5604140e681c508da277406389e0821f0fac078847f00ee3e4495f8ea50eae0be422e913f101e252475884a9092a1a7475d4105a0f2007a076c01f20f2007c0018e7919fe35d40768e0907063ebc348810500aa3d8a082c8cb28b23ebc02a81cd0706138c84540ed9aea3ab407880031cf205c40bf8e391d6a14349d794fd0066399c2138eb901da43a4ad193191d6e3ac475d855308ba4d8c913851881db000c73c8d7502e238e40f6817f1d6a14340b5811d084e3ae40068cff0eea007c04584210c7a257475d86d7134a1aec573401f803e3ab2051c96f120d007e00f80031cf233fc063401f803e35d46e18ea901da1f7c00f8d751d52370c05180ed88c61d74404887726564ed416282cb1d262bdc75d40a39d5235d402f8463008e020c0018e791fee1d445f48b0f2266278414f80a31c12016407681051d5e043c94b85130a1a4b0a087c4271195041670480031cf20fac23f84150056) (ReplayFast.packedGroup 6 0xbe407084951d762b1c34e82ff1d4e1df4754845b241101e623f8007009e01c40018ead008a35d461e874d0eee1d44078805f00024d0475b85d702ba08cc73382f9010a07943b34071802a382408381090171013e7568003009e1d3461e80451ae9013e2778ead000e1f9c3bb8c0b1d5e141404e8eb6808b011400fcead002a382400f84ef009e01c47578eb3002e03ac2318c0b08fe06b40da8ff71cce202482b819280e3013c2148006809f007c0498ead000e000c6ba80e5009e141475b809d1eaa01c2027cd7509de3ab400380151c12000c75788b90e9a1f9c3bb90c3017e2554a538ae0803f00547048117000e003c71c815b1d6e07a400a8e09021201840418ead0096000c0008eb3002e03ac0d6801f09023abc2488e2f0852109c17c8fdf00f1007e23f934109ee1e043f890c2801f046c9d740079d5a007c0d680d5000e399c0078eb703ce0054704810b022a370c75a8003214e1dbc3bb81731c723acc21280b6803f026408a8dc301aa013c0078eb7000e399c75a80151c12000c00080af1bda3acc75685c509aa035c29e84ef09e6007c71c899f1e8206bc73c40d7802a38240858003104a208c7df8777214e05cc0d780d6813304546e180d5009e003c75b8eb5002a38240008eaf09e20264057845b1d663ab46058c4526cd02660078eb71d6a3abc00a8e09000e399c0858003035a026475640d5801e3adc21d80d51d65035e71c80b79f4a39e2007c00f022a370c012c46d08d618c2007c00f004a53fa007cead1d1e124c00a8e09000e399c08581151b863ad4001800119fe02bc0d690a70ede1e1c0078e79039e11545ad83fd0a9e06440f28e3921724232007c0151c123ad40038e670216077c2128eb2800f001c75b800f035a4ec401986a4801f3acc75a80071d6e3ab400a8e090006003c71c8109214e1dbc3f395750ac63aba007c0071d6e15ac24980910002046c0d583cb21b9002e3ef88091869001e75981151b863ad400a8e090006171408c8133038a39e40f180f5041e1e543bd81731c7207cc75680f50b8a000c0f1820f0f32203c3ca88270ee61e44048843b002a3824000867d0f56002c00780d7016e001a099c119022a370c21d8eb301aa3ad42e2858f002a3824895846b1d5a37b426a85db14c9046675981151b8606b421d80d5225611ac3d186910c6103566ba80f101a9045e73381b5002d045600a8e090382005a073c0151c1203660dd801681ab3ad475880151c1235d401e80031d6617142408ff10e9a1d5c3f3880f0946116c06a40d7906e1f9c24085c51d62000c24884951d5e3aec27886bb1d1a188c26d85410d3a1c7c2cc83f11b4a511a06acead17c24b5c7574097abf23fc2021d0b31011005e7598ead21621d743b98ff7000600547048043002e3ad409980151c1204240858e391cce4b2ca7e86fd1d5d005e858875d0ee603ac26a90a7002e025a04ec0151c12000c277850d2bee38e204ccbe11f12429a02ac4ef09ee53f471c402d802a382400181fb03e207dc71c8e791cce06bc350401f8b863acc00a8e0900063ab400f802d03ba10a46ba8c3d01e21d4c3cb842700aa120475b85d703ee39e473381af041d015675c80031d6635d461e8757101e170c0158eb101e2227c254936908b61ae475480990a4500b600f8ead0b863acc01685d71d6e120402a84291ae901560018c3d00561d5c758880f21b6227a016c01f1d5a170c75980151c12000c0008e7901ea10a46ba8c3d00561d4c75887970122124407084271d7200b40b58e39037a1a82016c30b001a26944d9402b987a4104512401f802a382400f8e3902123ab47598eb5000600ac6ba8c3d0e9e3efc09b402b9d5a3ad400a8e0909aa000c2158eb909f227f200fc01f03da41b40f68ead1d66170c0018cff1aea30f43ab8439101e289475895a30c6e18b4034401f8f7239e47568eb5002a382426a80151c12000ca7e8999035e399a00ac02b002a0154756801f1c72044c7598177013a3cec6ba802d01cd02762c0925f252e178a00fceb3022e35d406a81151cce02747578ead000633fc00f8c3d09061d3475d8777221e13bc4ea40d5802a035c73380d901aa35d4028813c81ab39e475680551d6a005401585c3000603543a9879714b642246e140d99d5a015400a802b000233fc08c8eb703e217547598177202635d4016801f1b86120ca0f837d1d760bb449a8caf0d36036208cc0d71cce015475a802b0b86000c00084f31b461e047aa882b0ea614f42688119002a000c5f980e7828a370a06bc055002a035c52381ea81af035c02a85e10055035e02a8015005644948d8814081ab0104663409d800201542088fef086102662d489a6805b000c5f98757101e1d4c3cb874f0eb6039400a802b0b86128c240848308fa3adc75d8eb12762024457d8e671d52296c0168e7880ab00ac00a8168803f005401585c3000605dc61e9041113d005601585c3000606b400a8dc300aa07340e48e791cce077c7568eb301ea083c3ca8751187a02746ba40159d5a005407280e7003e35d200ac1ad0056170c00a8eb5013210a47598eaf08fe051a04cc1ad000635d48718eb2802b005471c81ad01aa011c0018001017a21bc6ba40158a4e011c0d6802b0b86000c00a84f509e63abc75b80d7038639e435087930eb6026422d8461254e3ac206bce670056))))) (q (q (q (ReplayFast.packedGroup 6 0x576c07982c7002e4b740278df31525013e1a494bb17d5005e5e380cb019a040435b8df3002e2af496b8dd2808b3d24005c0531bea002a00fc8c701220e3c0088eef12f6263c21e89608017007c029800b16163cf2005c01f00160404533400b803e002c0298dad2b5e011486a91a0808b3a5400f402d9812410a015c5751459009638284f90e3e131c516401f801636ac16380530dfe3cf406280cb019a36b4ad786b70e261cd4133851109fe10ba00bc017002b560c40e400b9b56002c4108033058e014c83c8f3d019a4524347845908a641cc83b8dab07ce003e83c8011178e005c6e98abd04ee2f6a005c39320f241cc1cb8031025e587c8a4400784ca2ab2001c0cb061a2842000cead00023ad400a8e09002e35d401e80071d62000c26a80ed1d65000600b8d75001e002c73c80071d62000c00084271d663ae475680f1187a11744638757101e146475d849900e5005e00b8eb51d66003c0038eb1002a38240018ead00960fb422e84d508124af43f0854f0fba10ac75c84f90a8614fc2e184ef0361005e214800f803e002c73c81ad002e370c7598025001e03c4015400f800e3ac40078eaf2ae61fc43ab801f001639e40d680171b86009400a8e0900064b7c015cfa51ae9007e00780251d5e002c73c80071d62005470480031d66007c7a08d75007a03c404b401f9d66003c75780071d62170c00f8ecf1b8603ac22f8c42803f3acc00f8d74801f002c73c802503da00040158225001e00ac277800b1cf200940f68cff02d61dd4016401f800e3ac4001801e805b00549ba8eb5001639e40f680071c12000c000822302d653f41dd8e672c36337c13c89f30316276a007c02b09de002c73c802503da001c75880151c12000c00093af001e047c84382251cce3adc2bb8553133a152c092402b89de002c73c802503da001c75880151c12000c0d6802b1aea00f40168071001e05ac73380450bae3adc75981e70aa603c4abd4045801639e40009562805b10c4015c4ef001639e4a3d80259d5e002c73c80011c7200ac01284f709ea3adc75a9087035a41e400b8dc2804b009471c80071d623abc016957280870e9ca03402d802a382408480071d620fbc2428003000233fc3f487ed0fea3d54222934113aa3adc733808d124e23a419883a70e6228a2015ce391d5e001c75880151c12000c6ba803d005a00acab9402d9aea009471c8eaf09de13dc27a8eb71d6a002c73c85d703e20054704803d000e3ac475783ef090a000c75980f11fe21d343ab87e70fb2203cadf8c15088a129434b854f2a0a3aea012c0251d6500ae3f687f11eaa1d5c0c294a6804b001c4b98eb08017002c75985c901ea001c7588487002a382400180251d5e3ab402583ed08ba00ac2518d75101210a43ef92351d69009675680071d620fbc0058eb30b9203d4243800308ba00ac2518d75101200947fb84da804b002c00a84f100aa13dc0228eb4803f00ac756400b81ce370c00f8eb51d6603d475b80071d62005470480251d5e3ab422e800b08ba4d9a012c0010116249c75d81fd000e3ac424b80e112be0c2c7538ea90d7e0744756401f9d6e007c75780071d620054704802d004a13bc284957300ca38e2016c0151c123ab402580071d62007c75783ef090a000c2e18eb301ea117401584a31aea20242168ff70fbe3ae40d0840b0c3217f40828bfd0239009675680071d62007c75783ef090a000c75980f508ba00942168d75187a44bc3a687570ea21f9c3ec880f26c611143be854f0d2e3aec24d8ab70169009675680071d623acc22e80f51d5e3ae40128e6703ee00b43be8809100e3fdc3fa81a126c6186c2a79504805b231c00086c10d763aa44a58eba804b231c0038eb11d66117407a80151c12000c00080250a32249c75d4025835e042c0258042803f001c7588089002a382400185051d5a012c1f68eb301ea11f422e8429084e35d475c802b187a4bfc2e1874d0eae18043c387d9101e3a4c09f8d450d96399c3338ea904be042c0ef90931e7e3a941568ea6800f0054704801f1cf2001c06c8dc2800f009400f8e791d5a0054704800300023acc07a800701ba11ec2498eb7009e078c2e4820f035a06bc89580af1cce35d40108c3d034a1d342a78120800f3acc00f8e791d5a001c00a8e0900f200b427785050a123abc71c847f218601967ab8886805b01e400f8e79000e0054704802d1d5e148c953854f0852399c3368d74805b01e400f8007002a00b46ba912b00ca174c0ea856b299d01960168d75225601e400f801502ba07542bf8454805b01e400f8e79002a382401685c302ba2254733402d80063acc7568c3d0ea61e5c23f806500f2007c73c80f5012200547048001005a038417c80991462399a04cc08503be06bc44e4079803e39e475980f5002a38240018eb703c6172483f804f9d5a001c00187950ea230f46ba83a90f22000c75687950ea230f46ba8ff71d6e007c73c8007002a302c02a848b008b026c71c401f81220004759801f1d5e124402281ef01c1011600180071d66011400f8eaf084e3ae47568d75187a1d543e180f105f20c2c75489a50d820cd41d980ee803f000c75680451aea30f43ab880f0e9a1f9c3a880f100be013c00f8dc30002068403c8e39275e003c0f6816b0042399c042809903ce3adc1e98232813311fc04880010ece) (ReplayFast.packedGroup 6 0x149c86482010b0643f208fc65f0cca274ca4189d0823b0c5c72a405f8dfe1a1ca33805e81eb0f341e193ba81671bcc37d84c3117d026e5058a1c812b39d45608e8a80bf299c02f90731e91017e08f809b024219e448589870d0e04cc2e18a67026a02cc35c86d1061a017c07a80950282337c6ad40958d72047c04d81210cf2299c34386d1061a04cc4c385c3121604d4059805f01ce1ae408f809b024219e453386870da20c3409989870b86242c09a80b300be025414e955d0c22000207acd871d16375c08e817b0282386a02fc0f309f2097c8398ef31b0e3b0c7458dd71df603d43d5805f0902078c40488050ea2279c5f9800112060e142af41358cf21ae41628343026a03cc27c834f20e60b7a09ac141058a19e435c8cdf1c32385470d8481118e297c0108033015e3cf422b80e71ab6384c01d845f094d04ce533812f87be0e5a092c7330da90486399868728ad026e08f867929062d1404d95da823f1a1c33c86d10236466208ec9ef137e268208dc5d90baa067a08ccab519d5045e43989d0822b53f436f912082230044a0c410584a6212a073ccdf202d0366a9d8a5c812f0b5c0888b5d01ce2e4c0828bad0962025c37f902f27b22bfca1c868f17063c744ff8bb712de0364448882f073e155c78886950b1e410c5d0411187822a5a082c0970dfe04445db8579022a041481794670d1e2bfa08ac6ff25ea4052082c111176e15e4082809701e606747b782290b4e0a1a088c0970dfe170c0e5868f02222d7497183c127e5044604b85c303961a3c37f839925c64f62082c57d012e1a348cc409781ce2e4c49c893b177e025c5d0852b095e1c1c9908891111e2134409886528ba2e0c1aa800d020a153c08882d7022e17a492d84d9080e100c3a08aff021a08d45ae82ab10c20d642218684822304449f9410582222dc45df80971742039c5c9852b26422244409945d17062eb41d98aff0352045204bcbbf012e2f14a31889101ce2e4c5df8105176e46fc04b8bc50bce213416d8b830b064a8204bd1bf020a2edc5df80e71726108c2a4810b00f2275c29c88c30e462e0c4488355102620bc2d189d7175a29bc04b827c820b044427c80e7172614d45df872311222194426860317060b5c2f4925b04a64fcc43c94d281cf039c58193f281cf04140738bbf0b1258340e540e781ce04145db811911ee2e8403d800d003a094c3a182d68233046447b8ba082332dc40828bb70a5e4c8444c884713ae082c7cd85cf175a163c25f918b165d0416082925f1555045e16b84f911f904561da8a48820b04143dd8bac820b04149f980e7020a292492f8ba1096e0454418889314a104565c182d71e3e0f045534111977e042e1e1807a820b1604082821f24be2e840738b8305ae13e43918891105e574c2c78986820b04145df960d29a5041659783cd06a903b634a884a81cf039c07640ef8e0e13e4527843b1eed03b62c387011e724052073c87b261e072a06cc7231e2e00345a340d793ae035c05b83c301af27641aa89d12aba274c4e089a30726035613b87bf000102fe13b8000817b0f0c05b40b984ee0e4c00040b7879a326205ac3c1032d02764da83af1385026e8d090730d0e465ca8983f914a5026619589a2812f12c42b2408d814a0bca03ec6970656215a03cc34904d2534c03c807d011a0e5c74c408d86520c9c53f407d80f2534c13494d506920e5c74c832b15d901e6a698a5500f20caca6a4079aa2e01f403c80710a922354a179517237e01f4293872311361f5c52a83b910e501f6a69942f237e535403e8ae30e122a84632407da85e545c03c807104d201f446a806521f901f6a8b94d504b201e41a4942f29a601c424e8aef2192580c29a83971da101e6a1783492a2e01e4a1791bf29a6545c3838ae3135e120c38f889109de0d241cb88731da619ec21684270c3235e47648ecb091e00fc2ff83eb082a1fa43f887572932096412a88ef0e76053425c8e3d110a53f40888e6e80f30e5c43985331da101c6542825915e501962c185850aa1013e10b80458632177200cc21b17d5005e52e874500fa38ba00ace371ade05d473b400b80160034549800b002e0004163800d178e187c30e80090e36269414e8d7f1b12107c85b862f1fd610e2005c00b002e00041b480091b0e019400a8dd7009e3b0a005c009002e002c02288210e361bfc02b8dad2b5e3ea413389891e9e01e41c5401580ca00246c38017058e002c00083690bfa409c6eb8edd00762fa412f92fd0e9a1d3c7698eef1fae1f4c17e828104f60064205845b151a4b5c9c0801480cb005c00489a51b0e002c02288210e361bfc032868714be235c0638447005e3a2c70d8dd723ee05ec0dd88c10179019603280090e36002c37f8071048a090c7a78079a8e6144c21b4071808a005c163800b00e209942f995ae80e3005c004805580aa2692032c0170012269438d921d071656bc317805587860d22027d09d17d1011604888c71dde022c6eb96231de6117c4864017802e00242118432802f21fc005cf492bb603cc54982cf25ba002400595db01e64b7400486530f7e0ddc1e183251af23b4c1518e9880170d2418583c307be0a3c55840098016576c0798045002e023c04580090d1e0bd2004c8c70116023c917800911e5005e50b800b002e184c16785f52909005e83c80450016)) (q (ReplayFast.packedGroup 6 0x6bc3928475036a06c40028125089506d639281b503632b7433d8a171a6506be0f7954e824b160c39280fb01fa04942ef415b8b06001449b85db1bb216bc0d7872508ea06c421c867b036a088410e815a836b2b2c070830b0da906c683c822c835f160c95083f7266619ec21741ab83b641e43bc41a98a624b9a0d2c7292965067616b84f924b503a66e480f701d235620ccc6870dfe555a0cbc6412b1d064e5628a948323003438f418b8656361203ec66100f906166c680f2825b2a0c0968a2282ef048c04c413fa90604fa031c06313cd05ce3838a4e82d315f410a4165812e2f320aec1f50749056e344869e829b14ac35341458cc21e2209fcf6504ad04d661d85368263151c3ea40e78b0a43f2071c03f10720a4a06ac0e701c604c45db8bb9151204d459f807b07262ec4171867301aa2eca09bc5eb24a504c616b8131026b0f0c071413195122ee40988bb1167e28345d9867502622ec45dc8b3f141a2ecc2f895af01cd04c61aa8bb881c7038c0088bb8822b0f544a8410981ce4c3c9f640e79482065403f40e5897a1e6a071c3cd2879037e62c800081071a2c32b94f51545011619d82b48067161cb064005800a00cc022804f81ea0042022c00500665062002cf8f2a8a49642d38579000a020c10e81c32b2e15cc379804504e2013a041c5790b4e176c0b4800581060f3492c871501be013c536800500660394893915f0062038a072c579079a1aacacb86ed0d9211ba071c3970f41037e04180050d56169c1e68715006615e424a86af1dd644742b9856f1f02071437d8471072e19ec45f8dd32c1a2a94334406d81d6051a002c0830d56169c38a92590af2037c027847b092a12642b981c50009012e07291e11b5d00162bc85a70ade1bb497183cd000a58340198ae4800b17bc2bc85a70ae6045438a8a0906d2170c2a784710d260b1456e80e3000a38947838f091bb6012c54f400581ce00146f28e2d00da38a2073c04b0262039c7298e57153e36c2073c10901cd04c67858ddf153e3c32073c4f721564c9c2cc40e39e063c147118e4f18563c0206fc08307aa00cc1118103079a11bc9d986dc810700cc04180110b4e15e42e18bc703de039c7fa85dd01c61bcc2b79597244a568c51391f907ae037c18a8223027e0e440d68001091a18947508ee11b9e051c76b40e783de00cc041801124b2169c2bc86af063224fc565895d07ae176c07f83911f2e489427e828f0002337c88e81150269038e0f780330022169c2bc8ff50bba1bcc374856f2b2e4894ad191c7238a289c8fc83d701be0e44111813f071215744388b24810704c40a280330b4e15e40f7813701960334071821d01fe03ec513946502ca00cc2d385790b86153c1c886b71fea1774379856f2b2e568c8e28d6122ea053434880112756039c66f80831c2a382c7068de31c32384470e848305f607a42f2413783de00cc92c85a7026e01cc18c849507ae4e7c111413783de04c40a280330b4e15e42ee86f30ade565c8e2813701be088c09f814d11ca0bbc01a8452829b00cc03c41378b4e177437995970066496409b80e0828b00cc92c897912b904fe0e28560826f037c775819d1f0904d67068d5b1bc60a6442a41318af25834019812b802250ba019c3c10066551410f8a2c80670f042bc960d02560664098803301ba068caa2803100422ca41f19407271a0bba019c19924b200cc098c3c10af210d479c40338af2169c1e0812b026215bc2298033034603245f54131899a26da095c5a70af2565c2b9832d09963c946d440d7975e035c5d1412184722f3205ecbaf024204c405e83c1277e04ac5e64131826202642a38527026a04dc1e69194826f2e8c5a488412b1d04d62a58bb8823f047c6df4131817a02642a58bb9179a0814525811f0257151c5d1854b1772149c4d88b85296e0b5a090cdbf0a96047e0ca86c2817b02f44f1854b1f421b0a05ecbaf0a8e152c04c8dbf017a149c5dc8ba30b2208c4ac7843b108610fc41780d7816a2e1205ec1ff04060f0c97d40b9aa4a03ca05bcfa11931027624b913c8133019c06b845b023d019e03389d102622762033c06713ae19e403389d72aba274c343809d032e4bcc61880b70131027603389d72aba04844e9406780ce276204cc9a301722702033c4f9138e019c04e89c911620b5c0958099139639449908891102620bc4a7868f136a29a41db83af165a127c4e6409981321c2405e89c081333fd434a85ad116226bc04c89c5115204ce1e08a6a82570b5c4e981b701322714090c3c30255019e0338201138e273c24e88ab024206b427c8723270e02642ca406780ce23dc090411f93b204c408f89d082630d5408580b68257270430c89d900f62744079938b0172268a090ca6b1c660f044e2409da4be019e03381ad09f202744e58707138e22ac4e794d10e3a165444b80990779019e4e58707138e03cc4ca84f90026273ca68849d00ce1c744e688990af64fe445383b1108e04f44e18a790b99004e2c0962d0a96016400940b5aba60b5a04ec5852c1a02d404e411f938e1a34a4189d30242047c38782d6823f271c08f948313a61c14090871d1122219440985fd115e22ac2be85870b1627344e4899509623e4c80c8131025617b444286b905ae2a3c4988441047a53c2090c1210a4e520c34694d10b0608b483c83648243) (q (ReplayFast.packedGroup 6 0x840288e1b02fa05bc74d91371dee392c3af902d0f2e3bcc1088efa830f0b8c56e83e7030741cc96e41778e2a1c443df40f9aa4a19ea075cb4d2b0e2d62068c697179502c62be909080772ebc80c8811105a43bc2c7803b0162234406a9019102e200443a8bcc81632ebc01d8f8b14960f04068403b975e3e2c80c8817103620043c2846908ca03ac0dc8093031250bc5e6886328320b1443a8bb90b0a02640eb81d903fe049c0c381830076421415940898252114a043c21f0b0a1bcc37d87f7010e0fec1e086e4810f130c10f8585130213840ea83c101610216002852702aa0dac9be81c3223d020616b8089010a250427c916101f2219c12988930aa21c8c29380c701023ee40434081810a4584433889301010226042894109f20b5c8b0886711261c8c29380c7218e0204043c941122214d406a40858112021c0bb889110ca021449793a305ad02164948941010a0f6400883d3079a0b640d383770be2250427c8089010e19d4b098a0f232250ac76341a7928213e4043867523223b0a0bbc941010a0f6400884f90e46031c0408941038605da040c941010a0f6400881910e0a24bc27c8723018e149c00283d521fa16141e683d30b8e069c0328fd5010105de45e853b12f902164a08177272a250404285148357031c3914085920a224416b88650112021c34286e30fa2021404383a082ef0f0c48240f9a4b6468c8b0408187aa02040708369010a021c5d58e6b129203e407e837906ee220a0b1c1ab20ee23d20aec20b013104f608582c5155904c66598cab0d7e32ea091c011232903967d582f081a321445af40cfa0520bda04dd41903664f8a007c0d117a6033c02c8547234e23dc86480a9097a0a449618113001e148c0ae400f872a497c47b82270a8e469c864809b02624e2c1ca90c9001d03460688bd3019e23dc44540d18a8e23dc5e980cf1ece02a41c98a210872182412d409b82460e5411380110136072c74140cf815204c4a56872921922f4c47b80e51fb20bd4789813d0a8e469c14880d10a4656242288449019e1472068cfd90aa2034209ec0e511ee4324054813117a6151c1a0833f06fa04f433d8fef087104f630a83c111d50396a56872911ee43245e980a90a8e0bdc895837d070603243d4839302ed03461c78bc71ba62af405f8bda819f033443740a9819e02a40688bd311ee01644c685fb0a8e12f47f48768819f23dc2a384bd09ca2f4c864871b097a1c0439483cd019e1552068c4bd24ca070a067c0230cfd02a6054835f06ba0342054c36106be0d7406785870d2211d4054932f006e04f41fa8476819f033c1b0835f06ba1be425e85870d2211d4054932f006e04f41ff8fb1089e058a067c35d06be033c05480d18a8e0342054c4bd0d2202a49a680590411034625e84e50e5216248c98f670aa9033e06785450b0222b2067c35f019e0f0c0728226819f03441e180ce81a30d84380918f0b021cacb06868b01a22f9409e40d186c21c6c25e87010c5603420b1c36106ba05640b18fa28397080c10341c98b6a1924ab241a3a98256140d141c38786001c4ba90cd11fd001e1e180071e920f34572868f0c2a501c1834007879a0f0c003861515c9001e1e181c301ea072c0e680070dfe4ab438a8a9d039200da0e6d30f1f81072e38a86ff098a16d44d4958521724c8c47c961325ad072637d838108360ffca67852483872ab42f885f504ca0e5c2f941c1878616d41b5937f0782447c20d841f0c92484c22941bf80f627da0ded2d3072647740118e651e7906ee656872a836f073c1f3407583e201d20dac4f9130506c65309118835f08fc6dd4185828241e48098a5c82d71ef416b415dab121472038c0711735056e83c908f05ed046e9c68446821f046c36a40c7818e394429394d1021e056c4c08aa882b70044092c3cd0c9d043e2c081852c1a46c472e84c300b204f44c08aa10021031e16b8355018e0eb404c8533079a2d42063ce51018e53441aa84f9021e1c1c09283cd185d049627c8e5129a2031c08787070a4e141c5b2410fa06617a42938f2904a6154428385a50131031ea6880c70d7217f472880bb0d264422063d4d102ca39442c083550e02149c1e9872b0d160f3451688f11c8901ce0878a1b142a19945e340699476160c95080690dd21c541c980732a9e177c0b5872d018e589456e81b12c4206da063c58300e6177c2d780690e5a1c54950954f02d6178c1c9867b084e10b4344926b18b209d4974824f000209a408b80111d3a2f1a039c0690dd201cc999867a80e701a438a86e91476160c950933300e6175c0dd407395ba06c4468962100f101a651d85832542116c00285c3035e01cc37786f900d204940da87350bbe0574063815b06322b7433d8e751da6392c7798efb0c8a03dc03084810002128c17e8da5100906d60928583254206d433d81bb887241e45fb842e836b175c03985830dde06bc95086f900d2049456e867b02b63ce40db415b86ea0e4a092c0730dde4cca039c583035e28ec950815b024a4ccc7908add0cf61a443fc8079036a01cc2eb88fb036f09a47258e8b1d46386c0b7811680e7160c39a85df177a0f044788072836b16bc1e188d103630e4c1898e1a824b160c0928c890b5e2b7433d85df205634ca092c5830e4a11d40d78005036a06c409285df01f6556c7a341258b06) (ReplayFast.packedGroup 6 0x21449580890afa3ce437686e902d215c439a8beb067e47440cd93d681130f0c03d808507822d5c5a083530e120b5c00280d5016213e49e48089171a14d438e80c103722e6a060c891171a2df425788850bd62eec12e871102a2025a044c2d701620f0c03d83c1010a1c049848bb5001e025c21d80c727122eec388856d011102c61e08085078601ec57c408581821bfc00281cb016215fca1c840d25c626b4042860d09f22d6c22381b90a9a059c0b180668163072c06086ff000a02c42a683c3078216d426281a318aa1ca40e041a3878217c40d18357143d068e0e483c72c160f0494c92372292068a0e4c3c5098a16d4b05871307820f0c37f89f50d1e4b541a381c125321adc20f81c88383183c38986ff0c121fcc47c40b1818205040e080b111f6385a058c0c1016236644fa8a9a816303040e080b1000a07346be8a69273a0edc1418a39275204b20e6c0c1038213e4391889710ba40340e581cd0e52073c28080c10382002c33a8fb6839f1c142f58d9f0d2e0aa43138a2b082210c20e0c005038205520e6d60d153502c637f80b083971bfc05880f28183030445280f281830f048d380c1114d06e61e185b6818312fc0e58993287206e427c93f90af6583437f8547013201aca2f8fa90e2a03041c9911b1442240a0e5d3f90af65834ae741b9a7f215ecb06860d220a573c453412393ea007c091411193ea4eec00fc6790d1e27d41e6811129ea0f4436c89512c46007a088c3cd081a27d408841b3969209dc549411586863122067c1150da902be5fa8e5f004602bc06740cb8356164406541ab973a2d44542870d1675069e02f8aad16161a1c146419fa9ea0384565830b0da5064602f83c31559042e08583c10d0e4414516418b9f524524267400b87860e5c0054187969a29f40c58b4a817302e407aca99169902e606a83710152226442388970e8e003401340b781aa009c52640a9817203d492f80b701ea02a40e190c909a502de0e180f5015202dc03c40f5801a1c8c100800d0e46149c07380f4827f19d400440b7816e003439181910e0a0f0c063944f079a242205bc3c3016e02e600681aa816f02dc00687230a4e064438282470d524a0c33b842314021c5c1c2885e816f070c00687230a4e064438184bd015202e406a853b219202dc2a840b98e023d3c7c684e881031bfc46240578102445202ac0810ed901260408fb2808f061c697400b8be217f438c861906d2520c33a800b001a0b3cad793010c1e0f3416083c30092000496d92d7064a266c7648ebd1d9a4a941f687a50f5a1f4c41f866f134a54ec6e98dc7008e102a024c5f10cea183c00583c3059e56bc1e69301001a520c1428fa9064a266c1338ec900ae371c0248ecd027e15b4229404988c22c541d78bf880170b3c2f88675001618fca96400b8cea002c024948325ae3bbc77986470be202e421495af26023b7422e8055157902e633a800b0092520c96b8eef1de6191c211841d0be21bfc38c94ef1dba10e422e805312c226245c04049801619d438c93710cea3bcc2f8864d29064b5c33a8eef290617c4ad78edd1ef211749bb8c288017002c2f886751b0654b2005c6750016012434a94830842107432380011de6031c2fe83691dee10a476e8d8708a601040788eef15020fb422e87230816225c3f187e50e8e3ef43ab86390d8901262f880b90cea520c2fe87191dfe19349b88dab084210746c38ef3090656bc76e8f7908a601049bb80491ddd06666ca92e882ef48ec226415d8c2a501a0a6d6510f060b0a065cb3d17522a1c3868b528027004c0658bae8217017c55640cb975a032c085814d13ea06644c8414d975a032c08589f5057904f69318bea80d301a405d814082133fd42a485ad033d032e54b9416817f032c066898480272ebc543866b00262d9c19580bf16f2042406a81a716f22ebc2c29291072e026409e8b8911862e9cb06949a827b2e5c04c85331242152c7af8ed10bc616bc4ae410996ce1274a83949b0a6a14bc5c4800f172d02fe0098baf150e19ac05f81090e461cfc29a8b9721922e22084cb67150e057444d87d707ba2d9a05fc0130212503451f86b9261e4d2403c4013975e004c04c8a87017e0afc2c19257254222445cb88130a6604f451f924b01762e2209eca872872139c5d38af527d20b5a05fc0d5017e2e2409e810b82162e9a09ec66b0a761c8c44b885d1122204ca419439175228fc38289570e92492c370858f172e0f0c8218e3b167902fe38085871e722bd409e9091174d004e5d78a870cd62de404c801301aa14ec391889711321d1c42380270e2a1c440bb8b3d072602fc5d44013975e053400e854b1302004a0a6c14d0131054644c8847112e1d1c4b6414d96f22ebc543866b003a0f0c59e814d02920f043a58b52829b2ebc543866b171214e43918899108e225c3a388c3174e0da41c9814d172e1c4c01383c101aa2d4c2a480e72861053637f84ef02a205342ad8e4b0496153430689fe834f0ed451f40a781e6029c3b280b8830f16ac6564183aa1a050209ac37b1cc101ce03980a30f621cf409a417d99be0034189416f85c605bc1f38183237d05be0b7861901320b14745817d067e0f9a0bed0791bae3cf476e80511c3605f489b8ef70eba10a47fb8ef303423b9a0b7c09920f20b141ec81871d16375c1f3833f1e7a)))) (q (q (ReplayFast.packedGroup 6 0x6cc06f402d8e2a04aa015c02b0012017c0b2402b80564d24004402b85ae00240028711178e1c545a48baf170a243c5494025972a1c54008c0190021002638a802500120042013c5e70bd63182012c715004a059408f802702462f02013c68b15261c543888bc703662d2462c8001071e0d048b482d70d2a245a012c7150e222f1c5498b490cc200945808327004e21f406886c4804f2a4c5e3885b02d500965498711178e03545ca871317461c545a48025004e2d7c0168bc100562e1401b840d175e16444928033108900de01393be80671f34386402b804e00aa016c819170a00ae98793be804f0b5c5498711178e1c545a4807d08cd0096389815480330f0c1e08393001200642d885af00ce0094b06806504c6009c8ee83e70e621ccc60987af0be2540a00cc02b004e019c012960d001216040c780190726564402d8a6a8057009c00485ad0a921782013c02500ce00240c793490d1e08841e1802707823fd48fc80ae804f019c01280092c1a0f0c0328393031e16040a090770bb256440ab813280331784216839302dd0026033802d003204fc004842d0055006600c8067004a00cc0798263005a0f0434794071455006627c8067004a27d401b83c329b61c8444c8847112e1d1c448882f1026035404b808507820064013807f010228d45a88b4f16a6065c03d40818032019c01280d513ea025c04280370786536c39088970e8e2264423802700fe0f041ec93cd076230bc5038a3e80ff019c00c83d9035a50e45bb8b7529b2256201bc5270786019c01280c7068e00ae1e08067004a00dc07988e70d1e13ec04283c313ea1bfc01586f70bea28a403f8df0806f00b41e083c300ce009437f826304ca36ac163800908561ebc30484c906ce540401b402d810a0f041e18067004a021c044826304ca00b429380c700fe0d1c3d7407f867e0f1c1e28c130b7e027425a402d80ce00944fa8097010e019c012868f011200bc1f183df078200b403f81270332026203fc067005a50e427c87231132211c44b87471122204c04980850032035401380131b022dd2016c09300ce021c012808909f21a3c01783e307be02141e08019132e00b404a850b0c120202016c07f010e0f1c1e18025005a1c2414488c90b42304a016c067004a5834043833f011213e4049807f00321634347802f063626bc34a8471012200b203fc09300ce0094b0680190b1a021c04484f907821a3c017807f0025024e03386ff010e00944fa808909f21a3c017826507c60f7c18d80850782006401982c9001e265c0638723112e1d1c9ec93d1156628e404a850b0c12572a044c067004a021404383c70d1e13ec609809d01e610c4019854d010a021c01283c700ce1a3c27d8c13013a03cca1c89f50862149c01984f907c60f7c18d85bd0f1e1a540a08723112e1d1c04486c51b3102269f280d4810f0f040338025010e03cc0ae8df0810f0f0c52b8067004a098c1e0960d07c2021c0db940724c1021e1e0802500ce098c34783c7078a501c1798f59129101fe03f8470810b00640098067004a1c441e183c10e260f6427c80c70e462244447882f0f9202140d694390592035416b81ab0196574c4ac8b74810b019c01289f509f21c4c06387231132211c00c83c30e22223c3e48891105e004c1e093d927a20b5c0d589f1096e45645228a35073a537a03fc43b01aa05cc617402b81e603e4aa4402580ce0094a1c8a9a804b0f041e188f100fe019c07980250dfe006401585811536087c61980871e9e0212015c07f00320f0404480cd01ba00aa044c3c111e2019c03f805f01e6009437f8019172202244de89df145a161455c408980fe0f044788b91011216b44c38a2c8113019c2f883c1078603cc01286ff0032022203fc3c1145a0f0c03380f30782490c01280930c120ae40d3807e8113452404440938032019c07983c109f2452401286ff2982024c88285890c1a08a4450945f09c212f40638fb681270e4c00c806701e60f048a49243004a1bfc03f88a30113277c0c59278810b1bfc88285891246182c275927f24f101fe27c82010e46225c44c8747108e02dc04b4025878228b4012873111a100961e08a2d09f21c4c0338025021600641ec81ad2872065403f8c0505ae293404283af16a2281c5a9408595ea2bcc21e8172804b1c444fd8067078228b4a1c802480f7244c1734067878e0f0c03d806701122f5c042406781260f041e191f9010a086c1e2806712ee2fac4a49261016249ca033c0850786022404980a109f20f841e091f9043607fc03d80d306da1c8c44c88470162019c3c7819b01aa025c49e8b7c80cf3cbc2a68d2f2c422d045cd855b00cd02c627c83c3011201ec0ff8019001e026400980b117da2d542008c4e81633e6c5cd40a1818e003c0df409381120f0c03d8085003205dc05080cd0162024c055836d09f205442d0873701821c7a0a8c91d018e1c84060c8910ffa03545d3809705ae40dc5be40b1810a0f041e283c300f60064182858b01620f7c00e803508ae374c5be40b18e5249847e982f68143304c7a54089810a006492a8089078e23442d783c11de9022604292550032134c1e383c50782510446880a1201502161e083c3011100661e1808500f60f0400c93c8811301ec9e44019a79e02242dd85b90162304c00c8f4a811302c41e1807b0782) (q (ReplayFast.packedGroup 6 0x40c03e82228007008400b8002803700fc21385d700f634a46968d271a6213dc07883eb198a015c08393ae802f00bc01981ad0206005c03e83971b7a08ac26b8d3500ca324c40f9435006e34bc2138d291a5a03c4466800106123e1c00d896480cb0e5c0328d2f006f00dc04c40658b86109c2eb848d1a5a01b469340378e4e1c940bc817f198a4a5c0dd402f802e1c041f2802e8067005c380842d085641e404c803307ca24cc6974033872e57ec66496011a5d00863938701004200cc83c8a5c806704bc00b809900ce00da010c00300421c040a08033009f001c66f4033802e1c9c3808c69085a27e465a40218042026438081410e4e1c940198ca5037605d41c9837b194500ce37f8701062605c40bd803319b9008604c806f0e02050400b804f004215340aa8ce102f632d2027c12f25d1008600187270e0205042f184270bbe005c37f872503f658fc01b8031004244d41cb804f061a126c9448c1301fa08b400e8cdf00b5013e38081410dfe1bac37487250caa19ec00d8345015a08b400e8064806f3374393872518ee00dc0bd806b037500be10f89330c2d000e3808007005e01f41f1802f01321c9c37f87010006006c1348085156a013c6379071030a297466f8ca6809f335c1c987270e0205ec0438ca703e6057c0c14003805e01f404c80890006013c0b7806783f200da027c3df00f900be04c80890dfe00bc55a801b061603841a683e311f61bfc37586e91a6605bc66e8add18ee00dc2109045009d00be04486ff012a006c185834d005e0f948df8d32805f0c2c04c80170e4e1c0401785270bc6071a017c0950036026404480170e4e1bfc380872501c2025c017938d211e111ca65816700ce337c0404097802e1c9c37f870119ee33cc56e854d08422afc9d240958112005c39386ff0e0209a40018085286a0f9419e89f91daa2afc2a68cf28113005c37f80c9019a040408180fd012a0cfc044809701322ad466b8c6f010e05ec0358ca6812f1c9c39284790039025608181010192005c04c839719ba36f40bd803700d62362001c6ff0dd61ba456894bb069601a40018adc81271bfc59840918fe20152044c6ff2476304c13440878dfe1c040bd81751946046c65f4037806e3312042c6ff04d20462040cc6902ea3292027c7270e4a05ec0ba81bb0f52331200bc04f2be2005c040833f09bd020602786ff04d200ac55a83df19d501fe0038ab4809f013c03ecff9134d019e37f870119a205f4651404f8616019c00d94e11f0e5424b2686ff04d21c9c1cb8dbd286a337452a804f022d019e00b86ff00f23b1416284ef08460e5c6648d2d1a52369c69340178dfe005c33d806680f7109c6948d2d204a349a033c0170dfe2b7403383df1a6501a637f8aba80cf005c37f8add072e34ca01bcc7702ea3372015c701000d005e3808017000e250a00bc02b006e04043928017033d00ae01b81010056006c27787270dfe1ba438086ed0d9a09a4216842b0a4221bc0238fc9072e0b541f284d301b201965e38ab519be37da02dcab5194d005e01b86e90dda005c0fc842d2bf9005e06e80db006e1c9c37f87010e4a016c7b4900920f206ec00b817d1a65016e00d83df1f9500de01b801b0e4e1bfc13494351b7a0e5c08b8a55031a040c66e804f82ea06041058cc51a5e235428485de806f006c37f86ef068a09a400c8e89156a023ca8a895319cd00ae00d802b24560c2437f8701051e0a2c0118031028600dc6378c77022e0dec90d8c6b096631b201bc701000e006c37f8ab5013250d46758ca702f605c41f2803386f632f2015d06f26ad00a600881110321001e013801100560064556802b0402001c34583d300560064a6283cd0052064c56283d50686027c45b83da8053001c00c8397079a00cc34583d300565314012854d036a34bc971814d0052097432240299d8234bc34586b9058a1dd400080e5046e1b3477880cf0e6a3be42418493092e3bb40148472806700340158019038619e45694007879a00640038b2f27fe193c36d930f01e9001e0158019298a00949878b2f000e02e2015c019004a00140138585005600b4b068033009e004400680a907aa224444b80370e8e016c1e680bf07a603842d787350d2a125423b93ff10ca204c2589019165e0b5c327890901d61a041cd935080b70f5400283d30b8e0f344c2404f800a004a01bc52701ce031a019c58524e500b600883cd00322b92015c027002200ac1e983d5004a322402f858507b60e244b4801b042e0384619809f0e7100ae01590cd11e100ae02f802700321dac0638bfa804f00640274025805a1c540088711178e00ac01387130012001461c80250e061ba45a48bc1175e0b5c019816500b657cc5c2803700ca45a41a08695122e2a4a032cb85087a2c0443483c116bd00de16b843d17822e8c5a480270d1600da02dc0690d1227fa019c71500220b5c0158bc10e222f1c0048005175e2d2432c869700b60cdc58082a7152500b638a8011005600240028711178e1ba401686b917822ebc16b8b7302422b741d98b010066016eaf988b5170900ceb10809a805b002437480331e4600b2019c71500221c445e3802b004e1c4c0048005187200943818b4917462f045d795f302ca0b5c5c2843d006600de580886916be0264476852d102e043440093a7149500ce5e3868b071e) (ReplayFast.packedGroup 6 0x3fdc60540378dfe01c2011c5270dd21bb401181490a3e1c0439385db02a900be00180368047000c0178023006f4ee407b8c74805f1c9c29385db002e332c0178e91196500be08980030e4e1bfc3808725088e542c6968cf105aa0bdc1cb801d1569008e2938701005e32040118c6b0902171401b8c6902260504a858c79035a051c633403789aa31e2017c017006e00bc40487510e4e149c2ed80030dd21c04376815509de147c3568d17008e349c089844700820134675403780061c9c29385db0e4a1b5437487010dda348466781551a6213bc28d83930b5604d41b48161196e342c22380e319e900be2e2848120b2005a011cc7f18fa1c046408ebf0b8a2e2a00bc017000600bc30c804b006e008c63a8d1119fa4ee47f28fd70e9a000c37f8701222201dc6748039007a4e340a18caa804700dc025802f0c32005c00186ff0e4a00fc134938d058a401c011822f00c64ee40358d0705fa4a7c3d38fd70f821d3419783d900c901ae00193b90e4a1bfc1349007045e008c162938d1522186439387010d8201ac1ec806d00ee00f40a18ca915b204c40a58633196101b63a687551fae1f0c94f832f05f633ea035c72500061bfc1349007045e008c9c6861900ca1d347eb929f072e0002032c70100ee00f40a188d880c7012c39280030dfe00fc1349007045e00dc548802f0c32005c63e8c710d821afc03e929e806f012c017801700ba018c0328c7d18e231dc639803719060bf407b86ff04d20b1430c8dbd07260f641b492a50f5a1e9c3f887c106661afc642863300f5019639280030dfe09a4803822f0e020a9414c8d07000233ec032811b072e32a40bd83e119b1019617d8d0d058a186437f87011a0230f43a687570f661f9c40782b10342340c3198423084e343c68486bf276a37ac0638c4b18c614a462940638096000c00b805d005e347463a8d1119fa345c9dc80371a46346430c80030082018c68d81a10fde3ef425040638dfe4e3430c80030c66108c2138d251a3e120c0328ff10e9a3f5c03192a503ba0da40b6838f19860f840f08cda80cb000c37f870102fe046c655404b802e000c37f806504d2090481382c5226a00e402c804b00d6347463a8cfd1922346465593b9006e44642318d2311b6334c68d817f084e347a035c04b00ca090489a805900721bfc13482c5204e00bc00b800301d201ac15282991a0e323c6808ca91a1a4464231876111b6334c4078d0302fe4ed431984271aa101ae0018065204e03a40258241226a00e437f8269058a00bc00b8c7d18e2319c63c80372232118c641876111b6203c63d93b50c663212025c065204e090489a805900721bfc13482c5005e005c0018a9100d603a40258c7d18ce31e436086bf2232118c6418c8511b618cc63d404b80da341c64d82fd00ee012c3aa87c3267501b630c86c10d7e01b469c8d011a76052c3198d3680db186411d874d0e9e1f9c3ad81a12232327c6508633192d01ae0018d1d18ea324468c80c30475019600b8003007e347463a8ce919fa01ac0328d23058a09843008d1880d7000c01f8ce9002e33f463a93b900ba01ac16291110e9e1e74906403f802e0174548802f0c3201b401f8c7d18e21b0435f95ef00fb320c64287ad0c661fc403dcc7b034231e201fc02f002e0174548806d0c32000c9dc803f1a0e1b0435f8d0d1a1e18cc68191110e9a1f9c0d08d00807f00bc00b805d152201b401f8619107257ba036c619002e31bc6728cf102961b0435f8cef19ee18cc67c405d80da0174637829919c9017614f805c80db000c63a8ce9052a33f2035c02f0c321bfc0358657002e000c548806d18ea33a467e93b904fe444455a87090e9a26bc7eb92c680db186435f806d18de339467c814b0c6633ba035c017000631f46838d1d19e24ee414c807a80cb00bc30c80170006194c548806500d61b0463e8d0719e24ee403dc3f32bdd01ae37f80030e0201fc67440658e0201ea017c0170dfe19ec56e8c831a1a1bfc56e867b0006348c14c802180562a4a00bc0030dfe1c9413980210cf62b749168c831a46352c00b802f19ee0bc414f8ab514ee29d453986bf159100be00186ff0e4a08fc01740178dfe0b141348016804301ac032802100f901ee003806880cf0dec1c940218dfe020403d826900d610cc31a8067004218640378d431a7633e40d090650099020603580650c76191c6418d4b1aaa1afc548829f1a663f7467b407b80d6019403d807d990631f431a806f190901ee035806500f634f46a086351a861afc548829f1a523f74677407b80f618d4219407b858a01ac30c86ff00ce01ec69d804103421fa43f8875b0eae44640268ca1035e33e203dc06b00df1afc0b2406780ce34b2035c06500061c946918d1d18ea18ec0788d1b00d601bc178814f1a2d01be001806518ea348c31d8d1b1a3a03c40358ce900db1bfc380807e80d7000c37f907b035e09a468c803919220b140d8406580ca019e1bb839280cb000c68b865700ca1af43608d4d0c8e10ca032c065054a2a42032cc7d0d82000c39386ff0e4a2a441508c6f047e06bc134847918ce401c63c830f08c6003404940578dfe1bac374864b15b9013614f956e8043008463c804d18dd00de001829d053631d2019c6ff15b900be80382688043010401f8cec802f34541668cf6800757c4010800307c6))) (q (ReplayFast.packedGroup 6 0x136882800680730d54003804700a2154496083cd000e011c028855100a604e409d802d009a02a444b874711222194426800d00960b5c4c59265298a035438a89e302ca561c18089090d2a37f401c837f06a1014e003804700a2575c2a8405184a602a4448884d033901360548891109a011c00e82530339012e00c8a97008e03d2024c01d008f00840034037806e004a021c56f002501060f7895d1229006e179804303a500560c78585002a41e460395311ce201443514015843e3d2c4c0833f0672161410f801b05d6075c0239531180e0ba498785490a96251400a8393077605644684015843e026400a804114c5011e1b9856911a10106129801d2be62f0201ac4c10bee00d2000c001025100fe00087f6807b0004a3340398002198a01bc00125c500d600095e4806700044ff403180024c72017c00126b100868648037002600f401880bb006600bc0104033806200e2010c031007a008401a93be806321ec018955f007a1a4434680328063008401e80ab22161a34018403d800200f405d894c807b0084885868d0d2200e41aa8a428073442c3488dbe806f00848d5854b002240cc08f403586aa4f22019c0210063047c1aa8af8805f03540778c2e80571a4400d4021a06600042c390cf0002161c848802080470004a2f4021878601e200dc0010e55005e00093328007496c9ef40018036149c000801700061c9c37f87010e4a1bb401081850daa008c01584ef0ed216ac56e8ad880571c9400b90790e4e1c040c284790002000c36a801b0dfe27e4467815501fe04c40ad807909a6087c66f40238002000c3928727002e1c040c286d520f2008400d85270dfe1bac37486ed085619ec2908655119e36ac098888905ee16ac08b85331569008600b86eb0002008421586e90dfe000c39286d50cf619546d5872720f211e417b8079037a134c1bd808480431c9c00b8701030a000400187250da6006c37f802115ba35546918d4b1a662b6435f83971b32028c93888ce80431c9c00b8701030a41e400080030e4a1b4c00d86ff0dd61ba4a76864d29fa233c4dc8dab03b204c41bd8ceb05ee1bc200dc00100061c9436a801b0042000400b86ff0dd61ba4216842b0cf619540338d2e8037008400080030036354468f8d4f0d7a008c010801b1a9e000400b86ff0dd61ba46d596288037005c37f86eb0e4a00acad8801b04d100ae000802f00563552017c001002e10a402b402b802e000c6918d4b0d7e3f2467b8d391a96000c69187270e4a11e417b8c9f08c60b4c58c40218002000c39286d5000200846a880031a3e01bc6a3402399e60a8454840218042000400186ff0e4a008c01586d3274a00bc2e185d715ba00040018d5519a2348c6a58d4119c601840f082ff1bd603dc23f880f00a900be015802300024e9400b802100061c9436987010a9a13bc01780ff03e208ac01983e11a6500be00093a500061c9436986ff15ba00040018d5519a2348c6a58d411a72338c17f848300c203dc60581e1012100ae2168016804710a400b40218f8e000600b86ff0e4a00040298269226a006e1208a2a800300ac00b80030e4e1bfc3928001085a1b6483c82f708f201a455a8c8d0125000600d80210b5613bc093802b00021c0466f8155002e41e4a988396804300ac00b80030dfe1c946798ab520f20bda00dc0170e4e1c040c287250006006c17b802b0dfe016a00dd079002d000600b80031a2e000400d8d33004210a45578d2d0d8234cc0018d17002e1bfc37586e915ba2a4432882a11b5633aa010cd2f003634cc00b80030dfe1c04376815509de011cad281130ed22abc039401b802e1ba438086ed085610b4697815509de148402381132b4900066968017000234cc215842d1a5234bc693809926a641e464940018006345c696801b0b86005c37f86c1004210a46948d270ee200046d58ceb0c0213e463140218006345c69686c1118e006c00b87270bc6176c07f8075062e000414d8a908037005c0018aaf085a000c55780170e4e178c6ec85db01fe126c49a8d13004234a400d80010cee0472010c42b002d006e00b80ff0006345c69680f70d72170c23f84a9101a1f0c8478dd519d5005e00b80030e4a1b54399801b18ee006c01086ad18d5006e00d8023002e000c39286d5155e00bc0188035084e1ab4697403589de000c3568d291a4e345c1f5804108320a7c14c8ceb052e0002018c6ad1a5900be37486ed11f1006e0108023003634bc4298ccc803700bc01087270e0215342ef801b2056331200dc7010a9a005c0018aaf0cee1c9436a86ff1e5e4a5c9d7836900624e349cc805d013200d4096821f072e50d400d8000806b000c6538cab01c632a2017c02118d6214c63b40218292005c0018aaf0dd21bb447c802100562e8a010c003002e2abc39286d50dfe008401a803704d20b1414b80230cae1ae4380802f1a9232046908d3f1a160bf423f8299029655fc015862100722384566402f80c207a427b802e806f1264856402f802e1ae40018d3d1a3631ec681802f09020bf414c80488043005c00187250daa2abc37f8701006e008402e8635245a43ac178807f19ea13dc67740398dfe2a2a01bc01700062abc33b8701006e001c56a40378006005c03087250daa017491690eb05e200dc6378cf119ea33a46738cef19da4ee40f484811b26) (q (ReplayFast.packedGroup 6 0x170c0048155004e007c00c8003006e52d416b400380121a3c00191bf12020b5a000c0050022008401482d70066002c1e1801d20861a5400380250032002400a85c3003e00b4013800100b617ac0a2800c800300cc1e283c720861a5400283990b42304c0178001001e000caf1960d1fa64982007c405001d00061e1801700260002007c43d2a3246241ad400b800e006400480150b86007c013858f003612c416b8f1b1b9620cc02d88012ada00c4a8c4007801e00a40028047004e001c3e580390131001e01d80150066162404c8531000a0e640048865006a001c0b289250b1e0b5c01183c3001500ee04c88450f9a00e601980050786156400e4035905e00542c880b480230e6400840338066001200ac005002a00ce1cc8054802b008400a80d4804300cc002c00500420f0401f4005800a0082007c00f11ee0142019c39900a500c62028002803f035400f8164805f022c8004015802a0092011c0230085002e00580018e221cd402186b300010096002804c802715fc00940238af6004a00bc4c50025004600b8164800b00bc98782d70012059401380250006001406a849d0062008c34a8011002610f4019800f0052461c29880988067009c16b8013087a059424e8019009612c4a74803b2a3200a429387ff0ff6213c416898b0aae195c4b3401187820044a71803880230044014800501aa00940018027001205940198019009653a2019c03100461a541e08039097e1c44567886d29fe4b5c01a402380120594013800501aa127416b8025000617a4008835b10d6200c42388750096003c01488df00260f048d380230a4e45fc04c401180120594013800501aa127416b843b087a004c1e08023076a0044567939f079a538c256858f003a00a40d48098806300240b28027000a035424e82d7004a000c2f4805b15ba1a5c0a98a37282a012c009843b248e00ba002c0250006009c16b800902ca0014009803100b62b7434b8137055e21ac00c8835001e1604030805d273500c601382d7000a004c21e8025000600b41e080310e5200cc34a86b506b600e4433881525423914014852700ba517400c4033804a000c1e080310e52171c0138005002600b47fa928100520f3c1e8858f096e038403088310072205410b8fff024e242c26e8018806300cc01c402f878200e2012c0252ada016a012c027001a00240b282d70d2e17ac34783cd003a243c0a28013007a035200fc49d004d002e21d893100b5002600b80090015006e2da8012802f015403280528017018c00b8027000a004c16b843d0036009400587350b1e116c4698c8900be000c00f90210031007e2d8805f0cae231c55186d7067a007a005c00500260b5c00d8025087a04240248c8900be000c34a86b10d521ccc1ad805b10ce205401788c70cba37fc02784dd001500be21e805f00060d6c433884f08b6012c4c5401ba2121a2c00d803e803f09a402b83971d3d006e884868b003632247ba80c511f63f1a00dc73122d50026004806513c600e2004c68b0036007c178834305ea13ec022804100620f440048acb12a21cd456b94cf092e16340d280a50dce0eaa00fc0650072006c3458a3d008a094c16b801f0006004c01781890032009c2588606805f019401c801b005e0eac02c80a512d5016600f836304d9011698780448037016400d82dd05ae0e9c017801f000601140eb81d30b1215fc093801300ce009c1c6801880cf006c1a1808f0d16195c1e8819e80b30e9c0178fb10089006e00f82b7005e1a2c022806705c209b402c801a80cf011434582f7013e0f4403440418d1600cc022402f83de010419d8065005d0106032805500820116032803880831a2c020831107920114acc808d024601aa020d23f00ce07bc032868b04564ae407d804105e6094c15482d70106007c36a80ed000501ae0e290ec80d348fc3458de880cf1a2c087803080cb0b5c4fa800306821a2c03293b30daa195c34a806923a2019c08a406986821a2c36a86af027901968b483411e9607bc345834124c60194565406785520412032c21b01f60f04a0488e28007000c5e040638006047a01dc0030075018600180d680bb000c05e405b80062f1a02bc00315690156001919480a7000c3614051800636fa026c003277d012e00195f28093000c61c4047800636d201fc003285d00e60019418805b000c4a1402980062e8a013c0031709008e0018b728043000c5af401d80062d2200cc003172900460018a4a801b000c549400b80062b32000c00108a5001e25f80128007000c013800d0022001c05380070b121c5400c80d524be002c0c7839701661a0c011400d802202a444b8747000e006427c801d004200341e683ad030e2cba00ec003000e5844014400d800e00640088003001600841e68b2f002202a444b8747003213e45b78b611db62db2001c0110032049400c8355001a02a4448884d008e00742a88253000500761aa80a9112221340ce804704a600740038039005a1624024910709c2094c1b7831b01160d5486686fb009a1a2c3798047097e00fc25e80c70152225c3a38891109a003402582d7131617443638b2e809300e437d800704a600b4026868b0de6011c25f803f06aa02a44488865105e003400984ad009617f402482d70bd210f478f924903120e5c15483ab1dde09ac33d82511245) (ReplayFast.packedGroup 0 0x1080010056162c0124001800a011c002839900a6005400084ef000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38964 : (runProg 6 (evenMask 217) (s38964,get4 s38964 0) p38964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h84 h90 h95 h98 h100 h104 h117 h124 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z765,(R Z4869 u76 76),Z765,Z765⟩,⟨Z1718,Z5561,Z1718,Z1718⟩,⟨Z2576,Z7089,Z2576,Z2576⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨Z942,(R (R (R Z5077 u26 26) u84 84) u90 90),Z942,Z942⟩,⟨(R u7 Z1986 7),Z6018,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7446 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4261 u26 26) u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5206 u26 26) u90 90) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2217,(R Z6418 u98 98),Z2217,Z2217⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7801 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z564,(R Z4667 u124 124),Z564,Z564⟩,⟨(R u95 Z1379 95),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 Z2386 126),(R (R Z6843 u28 28) u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,(R Z4904 u84 84),Z804,Z804⟩,⟨(R u100 Z1797 100),(R Z5650 u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2629,(R (R Z7147 u98 98) u104 104),Z2629,Z2629⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨Z983,(R Z5108 u84 84),Z983,Z983⟩,⟨Z2050,Z6098,Z2050,Z2050⟩,⟨(R Z2847 u63 63),(R Z7527 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4284 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1189,Z5278,Z1189,Z1189⟩,⟨Z2239,Z6522,Z2239,Z2239⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z644,(R (R Z4749 u76 76) u124 124),Z644,Z644⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5387 u26 26) u90 90),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2427 u63 63),Z6895,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R (R Z4945 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R Z5772 u124 124),Z1888,Z1888⟩,⟨Z2655,(R Z7250 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),(R Z4038 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1074 u117 117),(R Z5149 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u121 Z2117 121),Z6182,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2897,(R Z7648 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4307 u26 26) u90 90) u124 124),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1223,(R (R Z5321 u26 26) u90 90),Z1223,Z1223⟩,⟨(R Z2267 u36 36),Z6646,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3323⟩,⟨⟨(R u30 Z669 30),(R (R (R Z4784 u26 26) u76 76) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R (R Z5406 u26 26) u90 90) u124 124),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2449,Z6957,Z2449,Z2449⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3800,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z887,(R Z4989 u124 124),Z887,Z887⟩,⟨Z1931,(R (R Z5858 u117 117) u124 124),Z1931,Z1931⟩,⟨Z2673,Z7301,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z333 71),(R Z4172 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,(R (R Z5183 u84 84) u117 117),Z1108,Z1108⟩,⟨Z2166,Z6334,Z2166,Z2166⟩,⟨(R u57 Z2945 57),(R (R Z7749 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,(R Z4548 u124 124),Z535,Z535⟩,⟨(R u121 Z1277 121),(R (R Z5341 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,Z6757,Z2323,Z2323⟩,Z3380⟩,⟨⟨(R u7 Z710 7),(R Z4828 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 Z1638 95),Z5473,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7039,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z776,(R (R Z4874 u76 76) u124 124),Z776,Z776⟩,⟨(R Z1734 u36 36),Z5611,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2590,(R Z7097 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3839,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z964 u84 84),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),Z6038,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2812 126),(R Z7450 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4270 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z5232,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2222,Z6434,Z2222,Z2222⟩,⟨(R u57 Z3022 57),(R Z7825 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4702 u124 124),Z599,Z599⟩,⟨Z1387,(R (R Z5374 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u126 Z2393 126),(R Z6847 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z808,(R Z4914 u84 84),Z808,Z808⟩,⟨(R u100 Z1853 100),(R (R Z5748 u117 117) u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2635,(R Z7165 u104 104),Z2635,Z2635⟩⟩,⟨⟨Z292,(R (R Z3978 u76 76) u84 84),Z292,Z292⟩,⟨Z1023,(R Z5112 u84 84),Z1023,Z1023⟩,⟨(R Z2055 u36 36),Z6118,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 Z2856 127),(R Z7578 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z444,(R (R Z4291 u26 26) u90 90),Z444,Z444⟩,⟨Z1197,Z5293,Z1197,Z1197⟩,⟨Z2243,(R Z6542 u28 28),Z2243,Z2243⟩,(R u126 Z3207 126)⟩,⟨⟨Z650,(R (R Z4759 u76 76) u84 84),Z650,Z650⟩,⟨Z1490,(R (R Z5392 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2431,Z6899,Z2431,Z2431⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R (R Z4949 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z5781 u124 124),Z1897,Z1897⟩,⟨Z2659,(R Z7254 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z4064,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1078 30),(R (R Z5153 u84 84) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2125 121),Z6206,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2905,(R (R Z7689 u28 28) u98 98),Z2905,Z2905⟩⟩,⟨⟨Z493,Z4352,Z493,Z493⟩,⟨(R Z1230 u84 84),(R (R (R Z5325 u26 26) u90 90) u124 124),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u100 Z2273 100),(R Z6678 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3337⟩,⟨⟨Z683,(R (R (R Z4789 u26 26) u76 76) u90 90),Z683,Z683⟩,⟨(R u95 Z1590 95),(R (R (R Z5412 u26 26) u90 90) u117 117),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨Z2463,(R Z6987 u104 104),Z2463,Z2463⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3806,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5040 u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5958,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2681,Z7332,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4184 u84 84) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1115,(R (R Z5193 u26 26) u90 90),Z1115,Z1115⟩,⟨(R Z2186 u98 98),Z6358,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u121 Z2949 121),(R Z7753 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4564,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1341,(R (R Z5345 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2334,Z6791,Z2334,Z2334⟩,Z3386⟩,⟨⟨(R u7 Z723 7),(R Z4852 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5481,Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R Z7058 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z782,(R Z4886 u76 76),Z782,Z782⟩,⟨Z1765,Z5619,Z1765,Z1765⟩,⟨Z2608,(R Z7130 u28 28),Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R (R (R Z5085 u26 26) u84 84) u90 90),Z969,Z969⟩,⟨(R u71 Z2016 71),Z6058,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2818 126),Z7490,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4275 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5244,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2226,Z6450,Z2226,Z2226⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z621,(R (R Z4733 u76 76) u84 84),Z621,Z621⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z5378 u26 26) u90 90) u117 117),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2402,Z6886,Z2402,Z2402⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4934,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),Z5755,(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨Z2644,(R Z7178 u28 28),Z2644,Z2644⟩⟩,⟨⟨Z296,(R (R (R Z3988 u26 26) u76 76) u90 90),Z296,Z296⟩,⟨Z1046,(R Z5120 u84 84),Z1046,Z1046⟩,⟨(R u57 Z2089 57),Z6142,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z2860 127),(R Z7591 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z458,(R (R Z4296 u26 26) u90 90),Z458,Z458⟩,⟨Z1205,(R Z5310 u124 124),Z1205,Z1205⟩,⟨Z2249,(R Z6558 u28 28),Z2249,Z2249⟩,(R u127 (R u95 Z3256 95) 127)⟩,⟨⟨Z654,(R (R Z4765 u76 76) u84 84),Z654,Z654⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5397 u26 26) u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u127 Z2437 127),Z6915,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3780,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,Z4957,Z859,Z859⟩,⟨Z1919,(R Z5800 u124 124),Z1919,Z1919⟩,⟨Z2663,Z7279,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1087 30),(R Z5158 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2136,Z6226,Z2136,Z2136⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7693 u28 28),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z503,(R Z4362 u124 124),Z503,Z503⟩,⟨Z1235,(R (R Z5331 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2306,Z6698,Z2306,Z2306⟩,Z3353⟩,⟨⟨Z696,(R (R (R Z4793 u26 26) u76 76) u90 90),Z696,Z696⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5434,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6995 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨Z153,Z3821,Z153,Z153⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5062 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5978,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2691 u36 36),(R Z7358 u28 28),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4192 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),(R (R Z5198 u26 26) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2194,(R Z6382 u104 104),Z2194,Z2194⟩,⟨(R u121 Z2955 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,(R Z4584 u124 124),Z548,Z548⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5349 u26 26) u90 90),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2344 u125 125),Z6804,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3413⟩,⟨⟨(R u71 Z740 71),(R Z4859 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),Z5496,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z7076,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z794,(R (R Z4892 u76 76) u124 124),Z794,Z794⟩,⟨Z1791,Z5627,Z1791,Z1791⟩,⟨Z2613,(R Z7134 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z269,Z3863,Z269,Z269⟩,⟨Z976,(R Z5104 u84 84),Z976,Z976⟩,⟨(R u71 Z2022 71),Z6078,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2828,(R Z7512 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4279 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5265,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2235,(R Z6502 u98 98),Z2235,Z2235⟩,(R u121 Z3059 121)⟩,⟨⟨Z631,(R Z4741 u76 76),Z631,Z631⟩,⟨Z1447,(R (R Z5383 u26 26) u90 90),Z1447,Z1447⟩,⟨(R Z2422 u63 63),Z6890,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3475⟩⟩,⟨⟨⟨Z35,Z3753,Z35,Z35⟩,⟨(R u1 Z825 1),(R (R Z4941 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u104 104),(R Z5766 u124 124),(R (R u100 (R Z1870 u98 98) 100) u104 104),(R (R u100 (R Z1870 u98 98) 100) u104 104)⟩,⟨Z2648,(R Z7217 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u7 Z306 7),(R Z4020 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1060,(R Z5138 u84 84),Z1060,Z1060⟩,⟨(R u57 Z2099 57),Z6162,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2878,(R Z7595 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z473,(R (R Z4301 u26 26) u90 90),Z473,Z473⟩,⟨Z1210,(R (R Z5317 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2258,(R Z6622 u98 98),Z2258,Z2258⟩,Z3318⟩,⟨⟨(R u30 Z660 30),(R Z4775 u76 76),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R (R (R Z5401 u26 26) u90 90) u124 124),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨(R u127 Z2441 127),Z6928,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z877,Z4971,Z877,Z877⟩,⟨(R Z1923 u117 117),Z5844,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2667,(R Z7286 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z329 71),(R Z4152 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1099 u54 54),(R Z5178 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6298,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z2930 u104 104) u128 128),(R (R Z7742 u28 28) u98 98),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z517,Z4440,Z517,Z517⟩,⟨(R u57 Z1254 57),(R (R Z5335 u26 26) u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6726 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3372⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z4797 u26 26) u76 76) u90 90) u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨Z2493,(R Z7000 u28 28),Z2493,Z2493⟩,Z3620⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3826,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z935,(R (R Z5071 u84 84) u124 124),Z935,Z935⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5998 u98 98),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u100 Z2704 100),(R Z7413 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4256 u26 26) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R (R Z5202 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2210,Z6398,Z2210,Z2210⟩,⟨(R u121 Z2962 121),(R Z7765 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z555,(R Z4616 u124 124),Z555,Z555⟩,⟨(R u95 Z1373 95),(R (R Z5365 u26 26) u90 90),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u126 Z2377 126),(R Z6829 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3424⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4863 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1701 65),(R Z5540 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z7084,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3677,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z770,(R Z4870 u76 76),Z770,Z770⟩,⟨Z1720,Z5572,Z1720,Z1720⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7090 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,(R (R (R Z5078 u26 26) u84 84) u90 90),Z943,Z943⟩,⟨(R u7 Z1987 7),Z6022,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7447 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4262 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z5216,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2219,Z6422,Z2219,Z2219⟩,⟨Z3018,(R Z7806 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R Z569 u28 28),(R Z4668 u124 124),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1381,(R (R Z5370 u26 26) u90 90),Z1381,Z1381⟩,⟨(R u126 Z2388 126),(R Z6844 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z805 u76 76),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1799 100),Z5717,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2630,(R Z7150 u98 98),Z2630,Z2630⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨Z986,(R Z5109 u84 84),Z986,Z986⟩,⟨(R Z2052 u36 36),Z6102,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2848,(R Z7529 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4286 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1191,Z5279,Z1191,Z1191⟩,⟨Z2240,Z6526,Z2240,Z2240⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z646,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),Z646,Z646⟩,⟨(R u95 Z1484 95),(R (R (R Z5388 u26 26) u90 90) u124 124),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2428,(R Z6896 u104 104),Z2428,Z2428⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z4946 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,Z5774,Z1893,Z1893⟩,⟨Z2656,(R Z7251 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4042 u76 76) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1075 u117 117),(R Z5150 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u121 Z2119 121),Z6190,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7650 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4308 u26 26) u90 90) u124 124),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1224,(R (R Z5322 u26 26) u90 90),Z1224,Z1224⟩,⟨(R Z2268 u36 36),Z6650,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3326⟩,⟨⟨Z679,(R (R (R Z4785 u26 26) u76 76) u90 90),Z679,Z679⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2454,(R Z6961 u28 28),Z2454,Z2454⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3801,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z5005,Z897,Z897⟩,⟨Z1937,(R Z5860 u124 124),Z1937,Z1937⟩,⟨Z2675,Z7303,Z2675,Z2675⟩⟩,⟨⟨Z334,(R (R Z4176 u84 84) u117 117),Z334,Z334⟩,⟨Z1109,(R Z5184 u84 84),Z1109,Z1109⟩,⟨Z2175,Z6342,Z2175,Z2175⟩,⟨(R u57 Z2946 57),(R Z7750 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z538,Z4554,Z538,Z538⟩,⟨(R u121 Z1279 121),(R (R Z5342 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,Z6762,Z2325,Z2325⟩,Z3382⟩,⟨⟨(R u7 Z714 7),(R Z4829 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u95 Z1640 95),Z5474,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7043 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z777,(R (R Z4881 u76 76) u124 124),Z777,Z777⟩,⟨(R Z1735 u36 36),(R Z5615 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2593,(R Z7108 u28 28),Z2593,Z2593⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z966 u84 84),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),Z6042,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z7451 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4271 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5240,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2223,Z6438,Z2223,Z2223⟩,⟨(R u57 Z3032 57),Z7840,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z609,(R Z4704 u124 124),Z609,Z609⟩,⟨Z1391,(R (R Z5375 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u126 Z2394 126),Z6879,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z809 u76 76),(R (R Z4919 u84 84) u124 124),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1854 100),(R Z5750 u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2640,Z7168,Z2640,Z2640⟩⟩,⟨⟨Z293,(R (R (R Z3985 u26 26) u76 76) u90 90),Z293,Z293⟩,⟨Z1032,(R Z5116 u84 84),Z1032,Z1032⟩,⟨(R Z2056 u36 36),Z6126,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2857,Z7586,Z2857,Z2857⟩⟩,⟨⟨Z447,(R (R Z4292 u26 26) u90 90),Z447,Z447⟩,⟨Z1200,(R Z5296 u124 124),Z1200,Z1200⟩,⟨Z2245,(R Z6546 u28 28),Z2245,Z2245⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z651,(R (R Z4761 u76 76) u84 84),Z651,Z651⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2432,Z6900,Z2432,Z2432⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4950 u26 26) u90 90) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R Z5786 u124 124),Z1898,Z1898⟩,⟨Z2660,(R Z7255 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z321 71),Z4078,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,(R Z5154 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z6214 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2908,(R Z7690 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z496,(R Z4356 u117 117),Z496,Z496⟩,⟨(R Z1231 u84 84),(R (R Z5327 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2279 100),(R Z6682 u104 104),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3339⟩,⟨⟨Z687,(R (R (R Z4790 u26 26) u76 76) u90 90),Z687,Z687⟩,⟨(R u95 Z1591 95),(R (R (R (R Z5413 u26 26) u90 90) u117 117) u124 124),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨Z2472,Z6990,Z2472,Z2472⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3808,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z913 u84 84),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1959,Z5962,Z1959,Z1959⟩,⟨Z2684,(R Z7333 u28 28),Z2684,Z2684⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4189 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,(R (R Z5194 u26 26) u90 90),Z1118,Z1118⟩,⟨(R Z2187 u98 98),(R Z6362 u28 28),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u121 Z2951 121),(R (R Z7754 u28 28) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z544 u76 76),Z4566,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1355,(R (R Z5346 u26 26) u90 90),Z1355,Z1355⟩,⟨Z2336,Z6793,Z2336,Z2336⟩,Z3388⟩,⟨⟨(R u71 Z733 71),(R Z4853 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z5483,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z7062,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z783,(R (R Z4887 u76 76) u124 124),Z783,Z783⟩,⟨(R Z1787 u36 36),(R Z5623 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2610 u98 98),(R Z7131 u28 28),(R Z2610 u98 98),(R Z2610 u98 98)⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z971,(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),Z971,Z971⟩,⟨(R u71 Z2018 71),(R Z6062 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2821 u117 117),(R Z7491 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4276 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z5245 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2230,(R Z6454 u28 28),Z2230,Z2230⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z625,(R Z4734 u76 76),Z625,Z625⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5379 u26 26) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2403,Z6887,Z2403,Z2403⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R Z4937 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),Z5756,(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨Z2645,(R Z7192 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z297,(R Z3990 u76 76),Z297,Z297⟩,⟨Z1049,(R Z5121 u84 84),Z1049,Z1049⟩,⟨(R u57 Z2091 57),(R Z6150 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 Z2868 127),(R (R Z7592 u28 28) u104 104),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1206,(R (R Z5313 u26 26) u90 90),Z1206,Z1206⟩,⟨Z2252,(R Z6562 u28 28),Z2252,Z2252⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u30 Z655 30),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5398 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2438,Z6920,Z2438,Z2438⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3782,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,Z4959,Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5814 u124 124),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2664,Z7281,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,(R (R Z5161 u84 84) u117 117),Z1088,Z1088⟩,⟨Z2145,Z6230,Z2145,Z2145⟩,⟨(R Z2926 u128 128),(R Z7695 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z506,(R Z4364 u124 124),Z506,Z506⟩,⟨(R u57 Z1248 57),(R (R Z5332 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6706,Z2310,Z2310⟩,Z3355⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4794 u26 26) u76 76) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5435,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2481,(R (R Z6996 u28 28) u104 104),Z2481,Z2481⟩,Z3603⟩⟩,⟨⟨⟨Z162,Z3823,Z162,Z162⟩,⟨Z917,(R Z5067 u84 84),Z917,Z917⟩,⟨(R (R Z1973 u98 98) u104 104),Z5982,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2693,(R Z7359 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u7 Z342 7),(R Z4248 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R (R Z5199 u26 26) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,Z6386,Z2196,Z2196⟩,⟨(R u121 Z2956 121),(R (R Z7761 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z550,Z4593,Z550,Z550⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R (R Z5350 u26 26) u90 90) u124 124),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2345 u125 125),Z6807,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3415⟩,⟨⟨(R u71 Z742 71),(R Z4860 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),Z5513,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),Z7078,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,(R Z4895 u76 76),Z798,Z798⟩,⟨(R u100 Z1793 100),(R Z5636 u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2619,(R Z7135 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨Z977,(R Z5105 u84 84),Z977,Z977⟩,⟨(R u71 Z2023 71),(R Z6082 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2829,Z7520,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4280 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5266 u124 124),Z1182,Z1182⟩,⟨Z2236,Z6506,Z2236,Z2236⟩,(R u121 Z3060 121)⟩,⟨⟨Z632,(R Z4742 u76 76),Z632,Z632⟩,⟨(R u30 Z1452 30),(R (R Z5384 u26 26) u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2423,(R Z6891 u28 28),Z2423,Z2423⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R (R Z4942 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,Z5768,Z1871,Z1871⟩,⟨Z2649,Z7225,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z308 7),(R Z4021 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1070,(R (R Z5144 u84 84) u117 117),Z1070,Z1070⟩,⟨(R u57 Z2102 57),Z6166,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2884,(R Z7596 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z484,(R (R Z4303 u26 26) u90 90),Z484,Z484⟩,⟨Z1212,(R (R Z5318 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2261,(R Z6626 u98 98),Z2261,Z2261⟩,Z3319⟩,⟨⟨Z663,(R Z4777 u76 76),Z663,Z663⟩,⟨(R u95 Z1580 95),(R (R Z5403 u26 26) u90 90),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u127 Z2443 127),(R Z6936 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3534⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3787,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z880,Z4983,Z880,Z880⟩,⟨Z1924,(R Z5850 u124 124),Z1924,Z1924⟩,⟨Z2668,Z7288,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),(R Z4160 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R (R Z5179 u84 84) u117 117),Z1103,Z1103⟩,⟨(R Z2160 u58 58),Z6306,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2939 57),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z518,Z4514,Z518,Z518⟩,⟨(R Z1256 u26 26),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6738 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R Z704 u94 94),(R Z4816 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u30 Z1620 30),(R Z5462 u124 124),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2501 u104 104) u128 128),Z7020,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3632⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3827,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z938,(R (R (R Z5073 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨Z1977,Z6002,Z1977,Z1977⟩,⟨(R (R Z2714 u84 84) u124 124),(R Z7418 u104 104),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4258 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z5203 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,Z6402,Z2212,Z2212⟩,⟨(R u121 Z2963 121),(R Z7766 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z557,(R Z4644 u124 124),Z557,Z557⟩,⟨Z1375,(R (R Z5366 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u126 Z2380 126),Z6837,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3425⟩,⟨⟨(R u71 Z749 71),(R Z4865 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5542,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),(R Z7085 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z771,(R Z4871 u76 76),Z771,Z771⟩,⟨Z1729,Z5602,Z1729,Z1729⟩,⟨(R (R Z2582 u54 54) u58 58),Z7092,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R (R (R Z5079 u26 26) u84 84) u90 90),Z958,Z958⟩,⟨(R u7 Z1990 7),Z6026,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7448 u28 28) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4263 u26 26) u90 90),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1148 7),Z5229,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2220,Z6426,Z2220,Z2220⟩,⟨(R u57 Z3020 57),(R Z7815 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4696 u117 117),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u95 Z1384 95),(R (R (R Z5371 u26 26) u90 90) u124 124),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u126 Z2390 126),(R Z6845 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3726,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z806 u76 76),(R Z4907 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1817,(R Z5730 u124 124),Z1817,Z1817⟩,⟨Z2632,Z7156,Z2632,Z2632⟩⟩,⟨⟨Z290,(R Z3903 u84 84),Z290,Z290⟩,⟨Z989,(R Z5110 u84 84),Z989,Z989⟩,⟨(R Z2053 u36 36),Z6110,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2849 u63 63),(R Z7530 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z436,(R (R Z4287 u26 26) u90 90),Z436,Z436⟩,⟨Z1193,(R Z5283 u124 124),Z1193,Z1193⟩,⟨Z2241,Z6530,Z2241,Z2241⟩,(R u126 Z3204 126)⟩,⟨⟨Z647,(R (R Z4755 u76 76) u84 84),Z647,Z647⟩,⟨(R u95 Z1485 95),(R (R Z5390 u26 26) u90 90),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2429,Z6897,Z2429,Z2429⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z4947 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,Z5776,Z1894,Z1894⟩,⟨Z2657,(R (R Z7252 u28 28) u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4058 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,(R Z5151 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2121 121),(R Z6194 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7651 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),Z4338,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1228,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1228,Z1228⟩,⟨Z2269,Z6670,Z2269,Z2269⟩,Z3328⟩,⟨⟨Z680,(R (R (R Z4786 u26 26) u76 76) u90 90),Z680,Z680⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5409 u26 26) u90 90),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2459,Z6980,Z2459,Z2459⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3803,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z5014,Z909,Z909⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5866 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2677,Z7320,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),(R Z4180 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1112,(R (R Z5185 u84 84) u124 124),Z1112,Z1112⟩,⟨(R Z2183 u98 98),Z6350,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u57 Z2947 57),(R Z7751 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4556,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1280 121),(R (R Z5343 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2330,Z6767,Z2330,Z2330⟩,Z3384⟩,⟨⟨(R u7 Z716 7),(R Z4832 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,Z5475,Z1649,Z1649⟩,⟨Z2507,Z7051,Z2507,Z2507⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z779,(R Z4883 u76 76),Z779,Z779⟩,⟨(R Z1736 u36 36),Z5617,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2599,(R Z7118 u28 28),Z2599,Z2599⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),Z6046,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),(R Z7479 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4272 u26 26) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1165 71),Z5241,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨(R u57 Z3033 57),(R Z7846 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,(R Z4712 u117 117),Z615,Z615⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5376 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2396,Z6884,Z2396,Z2396⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z810 u76 76),(R (R Z4921 u26 26) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1864 100),Z5753,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2642,Z7170,Z2642,Z2642⟩⟩,⟨⟨Z294,(R (R (R Z3986 u26 26) u76 76) u90 90),Z294,Z294⟩,⟨Z1034,(R Z5118 u84 84),Z1034,Z1034⟩,⟨Z2083,(R Z6130 u28 28),Z2083,Z2083⟩,⟨Z2858,(R (R Z7589 u28 28) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z453,(R (R Z4294 u26 26) u90 90),Z453,Z453⟩,⟨Z1201,Z5298,Z1201,Z1201⟩,⟨Z2246,(R (R Z6550 u28 28) u104 104),Z2246,Z2246⟩,(R u127 Z3254 127)⟩,⟨⟨Z652,(R (R Z4762 u76 76) u84 84),Z652,Z652⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5394 u26 26) u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u127 Z2433 127),(R Z6907 u28 28),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z4955,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R Z5794 u124 124),Z1899,Z1899⟩,⟨Z2661,(R Z7256 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),Z4086,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1081 30),(R (R Z5155 u84 84) u124 124),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2128 121),Z6218,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2911,(R Z7691 u28 28),Z2911,Z2911⟩⟩,⟨⟨Z497,Z4359,Z497,Z497⟩,⟨(R Z1233 u84 84),(R (R Z5329 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6686 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3351⟩,⟨⟨Z689,(R (R (R Z4791 u26 26) u76 76) u90 90),Z689,Z689⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R (R Z5415 u26 26) u90 90) u124 124),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6993 u28 28) u98 98),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5059 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1960,Z5970,Z1960,Z1960⟩,⟨(R Z2689 u36 36),Z7341,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4190 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,(R (R Z5195 u26 26) u90 90),Z1121,Z1121⟩,⟨(R Z2188 u98 98),(R Z6370 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R u121 Z2952 121),(R Z7755 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z545,Z4568,Z545,Z545⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5347 u26 26) u90 90),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2339,Z6795,Z2339,Z2339⟩,Z3390⟩,⟨⟨(R u71 Z736 71),(R Z4854 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z5488,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),Z7064,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,(R Z4889 u76 76),Z787,Z787⟩,⟨(R Z1788 u36 36),Z5625,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2611 u98 98),(R (R Z7132 u28 28) u104 104),(R Z2611 u98 98),(R Z2611 u98 98)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨Z973,(R Z5097 u84 84),Z973,Z973⟩,⟨(R u71 Z2019 71),(R Z6070 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,Z7499,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4277 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5262,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2232,Z6486,Z2232,Z2232⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z628,(R (R (R Z4735 u26 26) u76 76) u90 90),Z628,Z628⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5380 u26 26) u90 90) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2405,Z6888,Z2405,Z2405⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3739,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z819 1),(R (R Z4938 u26 26) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 (R Z1868 u98 98) 100),Z5758,(R u100 (R Z1868 u98 98) 100),(R u100 (R Z1868 u98 98) 100)⟩,⟨Z2646,Z7200,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z304 7),(R Z4010 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,(R (R Z5123 u84 84) u117 117),Z1051,Z1051⟩,⟨(R u57 Z2093 57),Z6154,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 Z2869 127),(R Z7593 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z462,(R (R (R Z4299 u26 26) u90 90) u117 117),Z462,Z462⟩,⟨Z1207,(R (R Z5314 u26 26) u90 90),Z1207,Z1207⟩,⟨Z2254,(R Z6566 u28 28),Z2254,Z2254⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z657,(R (R (R Z4768 u26 26) u76 76) u90 90),Z657,Z657⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u127 Z2439 127),(R Z6922 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z868,Z4961,Z868,Z868⟩,⟨(R Z1921 u117 117),(R Z5839 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2665,(R Z7283 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),(R Z4150 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1090 30),(R (R Z5163 u84 84) u124 124),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2151,(R Z6254 u28 28),Z2151,Z2151⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7696 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z514,(R Z4416 u124 124),Z514,Z514⟩,⟨(R u57 Z1250 57),(R (R Z5333 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2313,Z6710,Z2313,Z2313⟩,Z3357⟩,⟨⟨(R Z701 u94 94),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5436,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2484,(R Z6997 u28 28),Z2484,Z2484⟩,Z3613⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3824,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z919,(R Z5068 u84 84),Z919,Z919⟩,⟨(R Z1974 u104 104),Z5986,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u100 Z2695 100),(R Z7360 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4254 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),(R (R Z5200 u26 26) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2198,Z6390,Z2198,Z2198⟩,⟨(R u121 Z2957 121),(R Z7763 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z551,Z4596,Z551,Z551⟩,⟨(R u95 Z1368 95),(R (R Z5363 u26 26) u90 90),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2346 u125 125),(R Z6808 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3417⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4861 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1698 65),Z5515,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z7080,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,(R (R (R Z4899 u76 76) u117 117) u124 124),Z799,Z799⟩,⟨(R u100 Z1794 100),Z5638,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2620,(R Z7136 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z271,Z3866,Z271,Z271⟩,⟨Z980,(R Z5106 u84 84),Z980,Z980⟩,⟨Z2044,Z6090,Z2044,Z2044⟩,⟨Z2832,(R Z7524 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4282 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1183,Z5268,Z1183,Z1183⟩,⟨Z2237,(R Z6514 u104 104),Z2237,Z2237⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z635,(R Z4743 u76 76),Z635,Z635⟩,⟨(R u30 Z1453 30),(R (R Z5385 u26 26) u90 90),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R Z2425 u63 63),(R Z6893 u98 98),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z828 1),(R (R Z4943 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1879,Z5769,Z1879,Z1879⟩,⟨Z2651,(R Z7238 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),(R Z4027 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1072 u117 117),(R (R Z5146 u84 84) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2112 121),Z6174,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2885,(R Z7633 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4304 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1217,(R (R Z5319 u26 26) u90 90),Z1217,Z1217⟩,⟨(R Z2264 u36 36),(R Z6634 u104 104),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3321⟩,⟨⟨(R u30 Z664 30),(R Z4778 u76 76),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u95 Z1581 95),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u127 Z2444 127),Z6940,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3545⟩⟩,⟨⟨⟨Z88,Z3789,Z88,Z88⟩,⟨Z883,Z4984,Z883,Z883⟩,⟨Z1925,Z5854,Z1925,Z1925⟩,⟨Z2670,Z7295,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z331 71),(R Z4161 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R Z5180 u84 84),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6310 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2940 57),(R (R Z7746 u28 28) u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z519,Z4518,Z519,Z519⟩,⟨(R u121 Z1274 121),(R (R Z5337 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6746,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3375⟩,⟨⟨Z705,(R Z4817 u76 76),Z705,Z705⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5464,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2503 u128 128),Z7023,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3828,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z940,(R (R (R Z5074 u26 26) u84 84) u90 90),Z940,Z940⟩,⟨(R u7 Z1981 7),(R Z6010 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,(R Z7434 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4259 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,Z6406,Z2213,Z2213⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7767 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z559,Z4651,Z559,Z559⟩,⟨Z1377,(R (R Z5367 u26 26) u90 90),Z1377,Z1377⟩,⟨(R u126 Z2382 126),(R (R Z6840 u28 28) u98 98),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3427⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4866 u76 76) u124 124),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1704 65),Z5551,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,(R Z7087 u98 98),Z2560,Z2560⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z774,(R Z4873 u76 76),Z774,Z774⟩,⟨Z1732,Z5608,Z1732,Z1732⟩,⟨(R (R Z2585 u54 54) u58 58),Z7094,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,(R (R (R Z5080 u26 26) u84 84) u90 90),Z961,Z961⟩,⟨(R u7 Z1992 7),Z6030,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),(R Z7449 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z387,(R (R Z4264 u26 26) u90 90),Z387,Z387⟩,⟨(R u71 Z1158 71),Z5230,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2221,(R Z6430 u104 104),Z2221,Z2221⟩,⟨(R u57 Z3021 57),Z7821,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4700,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u95 Z1386 95),(R (R Z5373 u26 26) u90 90),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u126 Z2391 126),(R Z6846 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z807 u76 76),(R Z4908 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1852 100),(R Z5741 u124 124),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2634,(R Z7158 u104 104),Z2634,Z2634⟩⟩,⟨⟨Z291,(R (R Z3911 u26 26) u90 90),Z291,Z291⟩,⟨(R Z992 u28 28),(R (R Z5111 u84 84) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2054,Z6114,Z2054,Z2054⟩,⟨(R Z2850 u63 63),(R Z7568 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z440,(R (R Z4290 u26 26) u90 90),Z440,Z440⟩,⟨Z1195,Z5286,Z1195,Z1195⟩,⟨Z2242,(R (R Z6538 u28 28) u98 98),Z2242,Z2242⟩,(R u126 Z3205 126)⟩,⟨⟨Z649,(R (R Z4757 u76 76) u84 84),Z649,Z649⟩,⟨(R u95 Z1487 95),(R (R Z5391 u26 26) u90 90),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u127 Z2430 127),Z6898,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,(R Z5777 u124 124),Z1895,Z1895⟩,⟨Z2658,(R Z7253 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4060 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z5152 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2123 121),(R Z6202 u98 98),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7676,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4340,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1229 u84 84),(R (R Z5324 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u100 Z2270 100),(R Z6674 u104 104),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3335⟩,⟨⟨Z682,(R (R (R Z4788 u26 26) u76 76) u90 90),Z682,Z682⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R (R Z5410 u26 26) u90 90) u124 124),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2461,(R Z6982 u28 28),Z2461,Z2461⟩,Z3559⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3805,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z5037,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5954,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2679,(R Z7322 u28 28),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4182 u84 84) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1114,(R (R Z5190 u84 84) u124 124),Z1114,Z1114⟩,⟨Z2185,Z6354,Z2185,Z2185⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7752 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z541 u76 76),Z4560,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1282 u90 90),(R (R Z5344 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2332,(R Z6783 u28 28),Z2332,Z2332⟩,Z3385⟩,⟨⟨(R u7 Z720 7),(R (R Z4836 u76 76) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5476,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z7054,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z780,(R Z4884 u76 76),Z780,Z780⟩,⟨(R Z1738 u36 36),Z5618,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2607 u98 98),(R (R Z7129 u28 28) u98 98),(R Z2607 u98 98),(R Z2607 u98 98)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z968 u84 84),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),Z6050,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),(R Z7481 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4274 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z5242,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2225,Z6446,Z2225,Z2225⟩,(R u57 Z3034 57)⟩,⟨⟨Z620,(R (R Z4716 u117 117) u124 124),Z620,Z620⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5377 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2401,Z6885,Z2401,Z2401⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,Z4930,Z811,Z811⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u104 104),Z5754,(R (R u100 (R Z1865 u98 98) 100) u104 104),(R (R u100 (R Z1865 u98 98) 100) u104 104)⟩,⟨Z2643,Z7176,Z2643,Z2643⟩⟩,⟨⟨Z295,(R (R (R Z3987 u26 26) u76 76) u90 90),Z295,Z295⟩,⟨Z1044,(R Z5119 u84 84),Z1044,Z1044⟩,⟨(R u57 Z2086 57),(R Z6138 u98 98),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z2859 127),(R Z7590 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z455,(R (R Z4295 u26 26) u90 90),Z455,Z455⟩,⟨Z1203,(R Z5299 u117 117),Z1203,Z1203⟩,⟨Z2248,(R Z6554 u28 28),Z2248,Z2248⟩,(R u127 (R u95 Z3255 95) 127)⟩,⟨⟨Z653,(R (R Z4763 u76 76) u84 84),Z653,Z653⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5395 u26 26) u90 90) u124 124),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u127 Z2435 127),Z6913,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3778,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z4956,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,Z5796,Z1902,Z1902⟩,⟨Z2662,(R Z7270 u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5157 u84 84),Z1082,Z1082⟩,⟨Z2131,Z6222,Z2131,Z2131⟩,⟨Z2917,(R (R Z7692 u28 28) u104 104),Z2917,Z2917⟩⟩,⟨⟨Z499,Z4360,Z499,Z499⟩,⟨(R Z1234 u84 84),(R (R Z5330 u26 26) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2295,Z6694,Z2295,Z2295⟩,Z3352⟩,⟨⟨Z693,(R (R (R Z4792 u26 26) u76 76) u90 90),Z693,Z693⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5433,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6994 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨(R Z915 u90 90),(R Z5060 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5974,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z2690 u36 36),(R Z7343 u28 28),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4191 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R (R Z5197 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2189,Z6374,Z2189,Z2189⟩,⟨(R u121 Z2953 121),(R Z7757 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z547,(R Z4582 u124 124),Z547,Z547⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z5348 u26 26) u90 90) u117 117),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2342 u125 125),(R Z6796 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3412⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4857 u76 76) u124 124),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u1 Z1672 1),Z5494,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),(R Z7072 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z788,(R Z4891 u76 76),Z788,Z788⟩,⟨(R Z1790 u36 36),Z5626,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2612 u98 98),(R Z7133 u28 28),(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨Z268,Z3862,Z268,Z268⟩,⟨Z974,(R (R Z5100 u84 84) u124 124),Z974,Z974⟩,⟨(R u71 Z2021 71),Z6074,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2826,Z7510,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4278 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5263,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2233,(R Z6494 u28 28),Z2233,Z2233⟩,(R u121 Z3058 121)⟩,⟨⟨Z629,(R Z4740 u76 76),Z629,Z629⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5382 u26 26) u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2408,Z6889,Z2408,Z2408⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3750,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R Z4939 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5759 u124 124),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2647,(R Z7205 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z305 7),(R Z4014 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,(R (R Z5125 u84 84) u124 124),Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z6158,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2874 u117 117),(R Z7594 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1208,(R (R Z5316 u26 26) u90 90),Z1208,Z1208⟩,⟨Z2255,(R Z6602 u98 98),Z2255,Z2255⟩,Z3317⟩,⟨⟨(R u30 Z658 30),(R Z4774 u76 76),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5400 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2440,Z6926,Z2440,Z2440⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z871,(R Z4962 u117 117),Z871,Z871⟩,⟨(R Z1922 u117 117),(R Z5841 u124 124),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2666,(R Z7285 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z328 71),(R Z4151 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1093 30),(R (R Z5168 u84 84) u117 117),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6294,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z2929 u104 104) u128 128),(R (R Z7741 u28 28) u98 98),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z515,Z4438,Z515,Z515⟩,⟨(R u57 Z1251 57),(R (R Z5334 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6713,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3359⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4796 u26 26) u76 76) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u95 Z1600 95),Z5437,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2487,(R Z6999 u28 28),Z2487,Z2487⟩,Z3619⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3825,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z926,(R Z5070 u84 84),Z926,Z926⟩,⟨(R Z1975 u98 98),(R Z5990 u28 28),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u100 Z2698 100),(R Z7401 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4255 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R (R Z5201 u26 26) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2207,Z6394,Z2207,Z2207⟩,⟨(R u121 Z2961 121),(R Z7764 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z553,(R Z4614 u124 124),Z553,Z553⟩,⟨(R u95 Z1372 95),(R (R Z5364 u26 26) u90 90),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2347 u125 125),Z6816,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3422⟩,⟨⟨(R u71 Z746 71),(R Z4862 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5516,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7082,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,(R (R Z4901 u76 76) u124 124),Z800,Z800⟩,⟨(R u100 Z1796 100),(R Z5639 u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2623,(R Z7146 u98 98),Z2623,Z2623⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨Z982,(R Z5107 u84 84),Z982,Z982⟩,⟨Z2045,Z6094,Z2045,Z2045⟩,⟨Z2838,(R Z7525 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4283 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1184,Z5277,Z1184,Z1184⟩,⟨Z2238,Z6518,Z2238,Z2238⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z641,(R Z4744 u76 76),Z641,Z641⟩,⟨(R u30 Z1455 30),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2426 u63 63),Z6894,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R (R Z4944 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z5771,Z1885,Z1885⟩,⟨Z2652,(R (R Z7249 u28 28) u98 98),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),(R Z4030 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1073 u117 117),(R Z5148 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2115 121),Z6178,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2888,Z7641,Z2888,Z2888⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4306 u26 26) u90 90) u124 124),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1222,(R (R Z5320 u26 26) u90 90),Z1222,Z1222⟩,⟨(R Z2266 u36 36),Z6642,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3322⟩,⟨⟨(R u30 Z666 30),(R (R Z4782 u76 76) u124 124),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u95 Z1582 95),(R (R Z5405 u26 26) u90 90),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u127 Z2446 127),Z6942,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3799,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u26 26),Z4988,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1928,(R Z5855 u124 124),Z1928,Z1928⟩,⟨Z2671,(R Z7297 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z332 71),(R Z4170 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1106,(R (R Z5181 u84 84) u124 124),Z1106,Z1106⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6318 u98 98),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),(R (R Z7747 u28 28) u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z531,(R Z4546 u124 124),Z531,Z531⟩,⟨(R u121 Z1276 121),(R (R (R Z5338 u26 26) u90 90) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2321 u61 61),(R Z6754 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3376⟩,⟨⟨(R u7 Z707 7),(R Z4819 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1637 95),Z5466,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R Z2504 u104 104) u128 128),Z7034,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3829,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z941,(R (R (R Z5075 u26 26) u84 84) u90 90),Z941,Z941⟩,⟨(R u7 Z1984 7),Z6014,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7445 u28 28) u98 98),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4260 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),(R (R Z5205 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2216,(R Z6410 u28 28),Z2216,Z2216⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7768 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z561,(R Z4665 u124 124),Z561,Z561⟩,⟨(R u95 Z1378 95),(R (R Z5368 u26 26) u90 90),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u126 Z2384 126),(R Z6841 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3428⟩,⟨⟨Z758,(R Z4868 u76 76),Z758,Z758⟩,⟨(R Z1706 u98 98),Z5559,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2570,Z7088,Z2570,Z2570⟩,Z3674⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38964 ok38964)
