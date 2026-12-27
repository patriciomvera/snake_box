import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s26991 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14631207002) (lf 90117) (lf 90117)) (node (lf 90067113590792198824411146) (lf 8855491124144743727206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 48934106488855) (lf 25636552814)) (node (node (lf 1269899) (lf 1035926880811532316) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 1130496975696117792) (lf 12282388643) (lf 12282388643)) (lf 1008928926708973774) (lf 3309881)) (node (node (lf 10403111059) (lf 1008900880974118956) (lf 10403111059) (lf 10403111059)) (node (lf 14161600707) (lf 1130534363252768862) (lf 14161600707) (lf 14161600707)) (lf 9076870067985174806694) (lf 3244399)) (node (node (lf 6375596055) (lf 117659824586838) (lf 6375596055) (lf 6375596055)) (node (lf 114912724082829) (lf 7231844334202947633172) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367919587504) (lf 774711497837576199))) (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1130525561388253192) (lf 26941055082509) (lf 26941055082509)) (lf 135804653068439) (lf 3293449)) (node (node (lf 7527046280383705464964) (lf 7895981175048344272936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107986125593821334) (lf 138004682096676) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025113761) (lf 3490121)) (node (node (lf 10256632915856606773254) (lf 918834391621926966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1630279) (lf 7231871349203642138632) (lf 1630279) (lf 1630279)) (lf 131407411962027) (lf 3252619)) (node (node (lf 2886000675) (lf 128654940913764) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 936842186350477348) (lf 7449731147) (lf 7449731147)) (lf 2023651) (lf 1053936880133685292))) (node (node (node (lf 2483134469) (lf 126458467762266) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 1130525561656688652) (lf 7449468971) (lf 7449468971)) (lf 8120967257) (lf 3326231)) (node (node (lf 1695889) (lf 8633913988392851816488) (lf 1695889) (lf 1695889)) (node (lf 12550824091) (lf 138004279935018) (lf 12550824091) (lf 12550824091)) (lf 1053968771877191842) (lf 3359063)) (node (node (lf 85231410240267290920763402) (lf 1053944579466543162) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5436383241) (lf 1044957168468213768) (lf 5436383241) (lf 5436383241)) (lf 7584211051) (lf 3383707)) (node (node (lf 88859811120685952419553286) (lf 8634058113476532584506) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6510223437) (lf 7305793449980110340134) (lf 6510223437) (lf 6510223437)) (lf 2023543) (lf 1008908580441292858))) (node (node (node (lf 1368199) (lf 6862945485923151052828) (lf 1368199) (lf 1368199)) (node (lf 132504104607917) (lf 1130525562327777302) (lf 132504104607917) (lf 132504104607917)) (lf 1126021967331803290) (lf 3227943)) (node (node (lf 10805715085) (lf 963869287847215148) (lf 10805715085) (lf 10805715085)) (node (lf 1581121) (lf 1130517868967493702) (lf 1581121) (lf 1581121)) (lf 131407277777095) (lf 3391845)) (node (node (lf 33537319477269) (lf 1008918478797406284) (lf 33537319477269) (lf 33537319477269)) (node (lf 129207314784459) (lf 693631310845132812) (lf 129207314784459) (lf 129207314784459)) (lf 1974385) (lf 15033171975)) (node (node (lf 26940786647049) (lf 1053965465221333076) (lf 26940786647049) (lf 26940786647049)) (lf 1080987069898653840) (lf 2039929) (lf 131952670539816)))) (node (node (node (node (lf 286727) (lf 15704948842) (lf 286727) (lf 286727)) (node (lf 837764100167843978) (lf 138003608412254) (lf 837764100167843978) (lf 837764100167843978)) (lf 122610110882003) (lf 3195139)) (node (node (lf 42334217805837) (lf 8043618171436002656284) (lf 42334217805837) (lf 42334217805837)) (node (lf 16376045746) (lf 1130514567882424352) (lf 16376045746) (lf 16376045746)) (lf 122610177982670) (lf 3350935)) (node (node (lf 14161240211) (lf 9150548925446248644652) (lf 14161240211) (lf 14161240211)) (node (lf 8338874188302428700867) (lf 6272523563778688778248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 136905372803241) (lf 3375473)) (node (node (lf 10625756950164884652048) (lf 1008926175378800730) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1062963875027697860) (lf 8191291199919214952470) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 958547) (lf 819747500218302504))) (node (node (node (lf 1335435) (lf 128656551526476) (lf 1335435) (lf 1335435)) (node (lf 11068316686594672508940) (lf 1103463281961631756) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 9076798002144061571222) (lf 3162383)) (node (node (lf 385041) (lf 8633850937998068514856) (lf 385041) (lf 385041)) (node (lf 8120705065) (lf 1130512369261789222) (lf 8120705065) (lf 8120705065)) (lf 123709957996704) (lf 3342667)) (node (node (lf 84023517546408279781031942) (lf 1008906384169500726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 963883583311200390) (lf 7231916385199915925512) (lf 963883583311200390) (lf 963883583311200390)) (lf 9224444023324234498218) (lf 3449251)) (node (node (lf 12013887651) (lf 1080990366486626406) (lf 12013887651) (lf 12013887651)) (node (lf 14027448523) (lf 936845484885409828) (lf 14027448523) (lf 14027448523)) (lf 2056403) (lf 12080701524))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446957) (lf 1130491477332590612) (lf 62126769446957) (lf 62126769446957)) (lf 16644833497) (lf 3326235)) (node (node (lf 1187857) (lf 8265123222106065813544) (lf 1187857) (lf 1187857)) (node (lf 4094124077) (lf 1130512369932877872) (lf 4094124077) (lf 4094124077)) (lf 1603345245796859940) (lf 3440987)) (node (node (lf 120409073885339) (lf 105565196550208) (lf 120409073885339) (lf 120409073885339)) (node (lf 1477229061658411016) (lf 666609713080860684) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 61030076833839) (lf 3506559)) (node (node (lf 819747502366670982) (lf 918839883811356736) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 101553901350691461298487312) (lf 8781587024572645507120) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8121147447) (lf 1053962168901124186))) (node (node (node (lf 9740061023700435124228) (lf 8855193845887406506012) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 132503030800529) (lf 1130494776270176282) (lf 132503030800529) (lf 132503030800529)) (lf 53332690034775) (lf 3162411)) (node (node (lf 11879456905) (lf 1035926881885274156) (lf 11879456905) (lf 11879456905)) (node (lf 1441187618913386528) (lf 1130534361642156102) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 131407143526599) (lf 3539301)) (node (node (lf 88521223397525) (lf 1080976072835465292) (lf 88521223397525) (lf 88521223397525)) (node (lf 8634004080183119200394) (lf 6125039685380314759180) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 202317723467824) (lf 15436144742)) (node (node (lf 128104984289447) (lf 9150566962934502342742) (lf 128104984289447) (lf 128104984289447)) (lf 6107619411) (lf 136905708437720) (lf 119858310889516)))) (node (node (node (node (lf 286739) (lf 112162668904506) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 1130491476527284232) (lf 1417261) (lf 1417261)) (lf 122610110881943) (lf 3285391)) (node (node (lf 95118293082253) (lf 8633995046589074866204) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 137999849668644) (lf 1499191) (lf 1499191)) (lf 53332689952801) (lf 3162439)) (node (node (lf 46731190509573) (lf 8634058105779951190060) (lf 46731190509573) (lf 46731190509573)) (node (lf 6778626117) (lf 747672307484622856) (lf 6778626117) (lf 6778626117)) (lf 1925227) (lf 3482023)) (node (node (lf 123705863938193) (lf 1080983769416859738) (lf 123705863938193) (lf 123705863938193)) (node (lf 1062963875027648652) (lf 882790193923653658) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 811059) (lf 1035920280117379083))) (node (node (node (lf 1597603) (lf 15033172052) (lf 1597603) (lf 1597603)) (node (lf 129754184655018) (lf 1130491476795719692) (lf 129754184655018) (lf 129754184655018)) (lf 1777753) (lf 3293455)) (node (node (lf 253959) (lf 837768498012176424) (lf 253959) (lf 253959)) (node (lf 1531963) (lf 1130525563401519142) (lf 1531963) (lf 1531963)) (lf 6913040483) (lf 3490125)) (node (node (lf 117659959222406) (lf 864793395116638266) (lf 117659959222406) (lf 117659959222406)) (node (lf 8486466157489704943750) (lf 7674728314962298044424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175177963) (lf 3375485)) (node (node (lf 55528357437477) (lf 1117024661063794800) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198023) (lf 999906875724562468) (lf 13893198023) (lf 13893198023)) (lf 1728691) (lf 128654940913675))) (node (node (node (lf 13221666949) (lf 16107044964) (lf 13221666949) (lf 13221666949)) (node (lf 91882494582086001678942224) (lf 1130488178931875862) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1558297154224275482) (lf 3244321)) (node (node (lf 5435957261) (lf 8634112146776456478760) (lf 5435957261) (lf 5435957261)) (node (lf 4094009373) (lf 1130525564072607792) (lf 4094009373) (lf 4094009373)) (lf 65428391780391) (lf 3211615)) (node (node (lf 981886983751221386) (lf 105565196681280) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 58829979607107) (lf 7231790286609372577804) (lf 58829979607107) (lf 58829979607107)) (lf 132507192090855) (lf 1474695)) (node (node (lf 1384489) (lf 8634058116775067467840) (lf 1384489) (lf 1384489)) (node (lf 132506252353741) (lf 7969930296323065118788) (lf 132506252353741) (lf 132506252353741)) (lf 7986798679) (lf 10469670940))) (node (node (node (lf 92368171745412) (lf 837768497206870044) (lf 92368171745412) (lf 92368171745412)) (node (lf 1080961228892078224) (lf 1130512368456482842) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6510338135) (lf 3457325)) (node (node (lf 14027202705) (lf 8486340038001930223660) (lf 14027202705) (lf 14027202705)) (node (lf 4765294659) (lf 138004280197194) (lf 4765294659) (lf 4765294659)) (lf 135805726941351) (lf 3457383)) (node (node (lf 87971467575436) (lf 123157382692948) (lf 87971467575436) (lf 87971467575436)) (node (lf 1679437) (lf 127552744357900) (lf 1679437) (lf 1679437)) (lf 132507192074449) (lf 16644104312)) (node (node (lf 127555161366694) (lf 9150593986731289870426) (lf 127555161366694) (lf 127555161366694)) (lf 14430134419) (lf 2056411) (lf 131952938975276)))) (node (node (node (node (lf 1138821) (lf 131953878499386) (lf 1138821) (lf 1138821)) (node (lf 33538124898341) (lf 1130500272620437512) (lf 33538124898341) (lf 33538124898341)) (lf 122609976631495) (lf 3482023)) (node (node (lf 112710479093893) (lf 8855473069064303984668) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388631) (lf 138002265882660) (lf 12282388631) (lf 12282388631)) (lf 1585320401457250336) (lf 3293511)) (node (node (lf 98966516703378) (lf 8634112148975479734316) (lf 98966516703378) (lf 98966516703378)) (node (lf 112163408068740) (lf 891787497707962376) (lf 112163408068740) (lf 112163408068740)) (lf 1630363545429098538) (lf 3391859)) (node (node (lf 123158188531856) (lf 1053965470187470944) (lf 123158188531856) (lf 123158188531856)) (node (lf 6376005711) (lf 882796790993436708) (lf 6376005711) (lf 6376005711)) (lf 2007267) (lf 98967590363180))) (node (node (node (lf 1409359877) (lf 16107044948) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 1130500272888872972) (lf 3288719403) (lf 3288719403)) (lf 66526963769431) (lf 3211543)) (node (node (lf 647215) (lf 1008905283852566568) (lf 647215) (lf 647215)) (node (lf 1414163272303001626) (lf 1130512369530224682) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 15504007363) (lf 3391829)) (node (node (lf 50029725442067) (lf 981886985428484154) (lf 50029725442067) (lf 50029725442067)) (node (lf 5973352519) (lf 7969885227341442498568) (lf 5973352519) (lf 5973352519)) (lf 16175177901) (lf 3473789)) (node (node (lf 56628540153895) (lf 8043744288718243676218) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714439) (lf 1071965570347876388) (lf 16040714439) (lf 16040714439)) (lf 958565) (lf 136351522578552))) (node (node (node (lf 319495) (lf 136355146301546) (lf 319495) (lf 319495)) (node (lf 106114751766697) (lf 1130500273559961622) (lf 106114751766697) (lf 106114751766697)) (lf 122610245001371) (lf 3195173)) (node (node (lf 3288604689) (lf 837768498280611884) (lf 3288604689) (lf 3288604689)) (node (lf 12886425782) (lf 1130517868833275972) (lf 12886425782) (lf 12886425782)) (lf 131407277777123) (lf 3473761)) (node (node (lf 15944730714125) (lf 1116998272784728128) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385788735498) (lf 7969660049559096819724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1080995317913796814) (lf 12483387450)) (node (node (lf 3288670247) (lf 1117004865827668044) (lf 3288670247) (lf 3288670247)) (node (lf 1080987069898670284) (lf 8191291226307494019142) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16712130743) (lf 105564391079976))) (node (node (node (lf 221195) (lf 963869286773473308) (lf 221195) (lf 221195)) (node (lf 3691405331) (lf 138004279803930) (lf 3691405331) (lf 3691405331)) (lf 105784551419033653416149022) (lf 3244337)) (node (node (lf 1812111379) (lf 864785693166534700) (lf 1812111379) (lf 1812111379)) (node (lf 13624713411) (lf 138004280246352) (lf 13624713411) (lf 13624713411)) (lf 9076870068535266394278) (lf 3457387)) (node (node (lf 2214846487) (lf 131953475846228) (lf 2214846487) (lf 2214846487)) (node (lf 1495239061920104460) (lf 6125012668180596998164) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132507057856689) (lf 981870490002604060)) (node (node (lf 58826892337187) (lf 9150621008329054142554) (lf 58826892337187) (lf 58826892337187)) (lf 12544308436063486623764) (lf 2056429) (lf 12886376512))))) (node (node (node (node (node (lf 155653) (lf 15033860192) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 137999045009434) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 52232641372183) (lf 25636552798)) (node (node (lf 1400971) (lf 1053941279321047068) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 1130500274231050272) (lf 12282388627) (lf 12282388627)) (lf 123160269373654) (lf 3359035)) (node (node (lf 12013723795) (lf 94564711563308) (lf 12013723795) (lf 12013723795)) (node (lf 15235342531) (lf 138004683096174) (lf 15235342531) (lf 15235342531)) (lf 136905372803303) (lf 3285391)) (node (node (lf 1318945) (lf 1053959972629332054) (lf 1318945) (lf 1318945)) (node (lf 130306155323589) (lf 1044953870738587668) (lf 130306155323589) (lf 130306155323589)) (lf 1085498367919390896) (lf 774711497837576203))) (node (node (node (lf 1335431) (lf 13690896460) (lf 1335431) (lf 1335431)) (node (lf 33538124849165) (lf 138004279656456) (lf 33538124849165) (lf 33538124849165)) (lf 135804116066455) (lf 3178765)) (node (node (lf 7527046286980976582794) (lf 8043555127638289121320) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362526761) (lf 1130496976098770982) (lf 4362526761) (lf 4362526761)) (lf 123709622460577) (lf 3195211)) (node (node (lf 10256777031044682629126) (lf 100067638411318) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 6912925767) (lf 7674593206973476683784) (lf 6912925767) (lf 6912925767)) (lf 131407411765419) (lf 3375481)) (node (node (lf 11476983971) (lf 131953475846244) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 127554757672996) (lf 6375989319) (lf 6375989319)) (lf 2023635) (lf 1080958477897957420))) (node (node (node (lf 4630683653) (lf 128657491050586) (lf 4630683653) (lf 4630683653)) (node (lf 7449468967) (lf 1130534357749841932) (lf 7449468967) (lf 7449468967)) (lf 136904298930391) (lf 3195163)) (node (node (lf 1695883) (lf 918826688598081576) (lf 1695883) (lf 1695883)) (node (lf 12550758555) (lf 1130534359763107882) (lf 12550758555) (lf 12550758555)) (lf 1603345245797105732) (lf 3424599)) (node (node (lf 85232590831888008332066826) (lf 1080966177230815290) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5973254153) (lf 5534689831825006821388) (lf 5973254153) (lf 5973254153)) (lf 7584211047) (lf 3408255)) (node (node (lf 88859811120685952352403462) (lf 8634112156672061128762) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7583965261) (lf 8191246172719034187814) (lf 7583965261) (lf 7583965261)) (lf 991351) (lf 1008926172627337306))) (node (node (node (lf 1630343) (lf 7527028272577902870556) (lf 1630343) (lf 1630343)) (node (lf 132503030833297) (lf 1130534358420930582) (lf 132503030833297) (lf 132503030833297)) (lf 1126020317460381850) (lf 3260711)) (node (node (lf 11879456909) (lf 981883686356729900) (lf 11879456909) (lf 11879456909)) (node (lf 4362575921) (lf 1130522267014070342) (lf 4362575921) (lf 4362575921)) (lf 131407277777063) (lf 3424613)) (node (node (lf 33537319477261) (lf 112162266447948) (lf 33537319477261) (lf 33537319477261)) (node (lf 120410416439491) (lf 6125012663782550487052) (lf 120410416439491) (lf 120410416439491)) (lf 62129856716849) (lf 15033491552)) (node (node (lf 2751766537) (lf 136347495727188) (lf 2751766537) (lf 2751766537)) (lf 1728595) (lf 1693419988264583256) (lf 12081004588)))) (node (node (node (node (lf 155659) (lf 16107602032) (lf 155659) (lf 155659)) (node (lf 1053936882281627786) (lf 1130480481410842632) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 119311441748167) (lf 3219847)) (node (node (lf 80999653353768227677749252) (lf 8633913981795782049820) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134152566751380) (lf 1130517866417356832) (lf 134152566751380) (lf 134152566751380)) (lf 1843297) (lf 3408193)) (node (node (lf 7748434236364146507923) (lf 8265123224305089069100) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 6493884492663606050824) (lf 1613893) (lf 1613893)) (lf 136355549880550) (lf 3408241)) (node (node (lf 87046201075363972919820304) (lf 119858847842394) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 936861435992506508) (lf 720660605190799386) (lf 936861435992506508) (lf 936861435992506508)) (lf 974947) (lf 963862688294420520))) (node (node (node (lf 1597579) (lf 131955086458956) (lf 1597579) (lf 1597579)) (node (lf 11068316686594672459788) (lf 1130484879725854732) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 9076770979996205891734) (lf 3211535)) (node (node (lf 647185) (lf 8855211866882985787432) (lf 647185) (lf 647185)) (node (lf 171528109342760) (lf 1130514568285077542) (lf 171528109342760) (lf 171528109342760)) (lf 1013431976446263456) (lf 3391821)) (node (node (lf 118209782145171) (lf 100067638542390) (lf 118209782145171) (lf 118209782145171)) (node (lf 1035941177349128326) (lf 8191147077034557440008) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9224444023324234301610) (lf 3473785)) (node (node (lf 15235113123) (lf 1117019163505655910) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 127555160375332) (lf 14027448519) (lf 14027448519)) (lf 2056371) (lf 123157382692875))) (node (node (node (lf 13221568645) (lf 131956428636256) (lf 13221568645) (lf 13221568645)) (node (lf 62125695672337) (lf 1130500273425743892) (lf 62125695672337) (lf 62125695672337)) (lf 1794139) (lf 3391773)) (node (node (lf 1140957193) (lf 8486484150990983086120) (lf 1140957193) (lf 1140957193)) (node (lf 4094124061) (lf 1130514568956166192) (lf 4094124061) (lf 4094124061)) (lf 1892455) (lf 3473755)) (node (node (lf 837755303000948874) (lf 963875885453852736) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1663051) (lf 6124985642184786214924) (lf 1663051) (lf 1663051)) (lf 7449960527) (lf 10470121500)) (node (node (lf 1035920284480454790) (lf 981890277923520576) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 123709085573325) (lf 7674737355146901635140) (lf 123709085573325) (lf 123709085573325)) (lf 974951) (lf 1053968763756265479))) (node (node (node (lf 756683911430455428) (lf 810742501396021276) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 132504104607889) (lf 1130496975293464602) (lf 132504104607889) (lf 132504104607889)) (lf 6510338139) (lf 3195179)) (node (node (lf 14026940553) (lf 1053941280394788908) (lf 14026940553) (lf 14026940553)) (node (lf 12953460897) (lf 1130517869235929162) (lf 12953460897) (lf 12953460897)) (lf 131407143526567) (lf 3359079)) (node (node (lf 88521223397517) (lf 1117004869854494796) (lf 88521223397517) (lf 88521223397517)) (node (lf 8634058124478226456714) (lf 7231844329804901122060) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192107241) (lf 15435874315)) (node (node (lf 128104447402121) (lf 9150593984532266614870) (lf 128104447402121) (lf 128104447402121)) (lf 6107586579) (lf 1121531563521933528) (lf 123156845821996)))) (node (node (node (node (lf 548899) (lf 119859250413626) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 137997836386312) (lf 26941055131685) (lf 26941055131685)) (lf 135804250415303) (lf 3293443)) (node (node (lf 112710479126669) (lf 8486484144393913319452) (lf 112710479126669) (lf 112710479126669)) (node (lf 3691405335) (lf 138000118136868) (lf 3691405335) (lf 3691405335)) (lf 53332287299617) (lf 3211591)) (node (node (lf 1243008891726479364) (lf 9150566939844758159404) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 6778691653) (lf 765686706262540296) (lf 6778691653) (lf 6778691653)) (lf 61030076604459) (lf 3506545)) (node (node (lf 123708011454621) (lf 1117012566435889242) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695823) (lf 747685501624156192) (lf 1695823) (lf 1695823)) (lf 13651122103079349665842) (lf 98967589584903))) (node (node (node (lf 7158066364012550996100) (lf 819284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 137998104821772) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 53332287348821) (lf 3326223)) (node (node (lf 385031) (lf 864790095776448552) (lf 385031) (lf 385031)) (node (lf 33539064487963) (lf 138004279902246) (lf 33539064487963) (lf 33539064487963)) (lf 7181475939) (lf 3178833)) (node (node (lf 1269787) (lf 918836590645182522) (lf 1269787) (lf 1269787)) (node (lf 5436399685) (lf 7969876220142187741192) (lf 5436399685) (lf 5436399685)) (lf 15906726093) (lf 3391869)) (node (node (lf 55528088969221) (lf 8043744286519220420662) (lf 55528088969221) (lf 55528088969221)) (node (lf 14966972619) (lf 127556502716452) (lf 14966972619) (lf 14966972619)) (lf 9224480056518695862450) (lf 131953475846155))) (node (node (node (lf 882786900221427845) (lf 16643981412) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 91882494649641645491191824) (lf 1130491477466808342) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1558295504352788506) (lf 3277089)) (node (node (lf 2214731785) (lf 8855473075661373751336) (lf 2214731785) (lf 2214731785)) (node (lf 11658630518499585654812) (lf 138004279984176) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 61029808136231) (lf 3318163)) (node (node (lf 1286173) (lf 1035933479491911744) (lf 1286173) (lf 1286173)) (node (lf 99739700883462732043010058) (lf 7305577262904345001996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507192090831) (lf 1474571)) (node (node (lf 26940786663461) (lf 1053947873035321408) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709085556881) (lf 1044949475913236548) (lf 123709085556881) (lf 123709085556881)) (lf 7986798647) (lf 136349911810076))) (node (node (node (lf 92368641532038) (lf 864790094971142172) (lf 92368641532038) (lf 92368641532038)) (node (lf 1080969475564830864) (lf 1130514567479771162) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 6376087639) (lf 3522861)) (node (node (lf 7674638256168252833928) (lf 8633913990591875072044) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 5033730115) (lf 1130534361910591562) (lf 5033730115) (lf 5033730115)) (lf 131407143297191) (lf 3359083)) (node (node (lf 86321998758028) (lf 12080414804) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535388921925) (lf 1044928581433901068) (lf 44535388921925) (lf 44535388921925)) (lf 132507192074417) (lf 774704907143184412)) (node (node (lf 1044931881915957384) (lf 1053962166686482522) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14698569923) (lf 2056379) (lf 136350985551916)))) (node (node (node (node (lf 1204357) (lf 12885721152) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 1130512367248523272) (lf 24741897609229) (lf 24741897609229)) (lf 122609976631447) (lf 3178761)) (node (node (lf 112711552966797) (lf 8855491083462813499420) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282290327) (lf 138002668584996) (lf 12282290327) (lf 12282290327)) (lf 1585320401054597152) (lf 3342663)) (node (node (lf 98966046916740) (lf 8855473077860397006892) (lf 98966046916740) (lf 98966046916740)) (node (lf 112163408068740) (lf 936823494652755976) (lf 112163408068740) (lf 112163408068740)) (lf 1630363545428901930) (lf 3424627)) (node (node (lf 1335331) (lf 1080987067951743072) (lf 1335331) (lf 1335331)) (node (lf 7449747535) (lf 936839987327189028) (lf 7449747535) (lf 7449747535)) (lf 2007251) (lf 837764098019508268))) (node (node (node (lf 2483101701) (lf 16643981396) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 1130512367516958732) (lf 3288719399) (lf 3288719399)) (lf 6510288981) (lf 3227927)) (node (node (lf 81605370723245044590002182) (lf 1080962877890625576) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414163272302936090) (lf 1130514568553513002) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 15504007331) (lf 3424597)) (node (node (lf 50031738724379) (lf 1008908583192756282) (lf 50031738724379) (lf 50031738724379)) (node (lf 5436399625) (lf 8191246156226359771144) (lf 5436399625) (lf 5436399625)) (lf 15906480301) (lf 3506557)) (node (node (lf 88858040197222780681601030) (lf 8265105217603160948794) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 999910174259494948) (lf 16040845519) (lf 16040845519)) (lf 958549) (lf 963870384875814966))) (node (node (node (lf 581639) (lf 136355548954736) (lf 581639) (lf 581639)) (node (lf 97318390276241) (lf 1130512368188047382) (lf 97318390276241) (lf 97318390276241)) (lf 120410684874907) (lf 3227941)) (node (node (lf 5436088337) (lf 864790096044884012) (lf 5436088337) (lf 5436088337)) (node (lf 1573050) (lf 1130525565414785092) (lf 1573050) (lf 1573050)) (lf 128108608643271) (lf 3490145)) (node (node (lf 33537051025429) (lf 112162266316876) (lf 33537051025429) (lf 33537051025429)) (node (lf 120410416455883) (lf 8191020978444014092300) (lf 120410416455883) (lf 120410416455883)) (lf 131957436268750) (lf 1106004)) (node (node (lf 26940786663433) (lf 1117004865827799116) (lf 26940786663433) (lf 26940786663433)) (node (lf 1008921229322190992) (lf 1044957172628963398) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16577781975) (lf 11274977320))) (node (node (node (lf 352267) (lf 981883685282988060) (lf 352267) (lf 352267)) (node (lf 12282405043) (lf 1130534358689366042) (lf 12282405043) (lf 12282405043)) (lf 123710025195735) (lf 3309873)) (node (node (lf 1812127763) (lf 8633941012189639344172) (lf 1812127763) (lf 1812127763)) (node (lf 14161584323) (lf 1130534362313244752) (lf 14161584323) (lf 14161584323)) (lf 8781695141208057757862) (lf 3506539)) (node (node (lf 6375612447) (lf 136351522422868) (lf 6375612447) (lf 6375612447)) (node (lf 1495237412451287052) (lf 7231817312605183361044) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507057660081) (lf 1035913685531148316)) (node (node (lf 58827831877675) (lf 8855491117547673960538) (lf 58827831877675) (lf 58827831877675)) (lf 12544308434414017740820) (lf 2007277) (lf 13691682892))))) (node (node (node (node (node (lf 286725) (lf 1474660) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 137999850315814) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 103367511432038939215151174) (lf 25636487262)) (node (node (lf 1663115) (lf 1080962877085319196) (lf 1663115) (lf 1663115)) (node (lf 12550824099) (lf 1103489671583268896) (lf 12550824099) (lf 12550824099)) (lf 123160269373646) (lf 3522875)) (node (node (lf 14161207443) (lf 8265105209906579554348) (lf 14161207443) (lf 14161207443)) (node (lf 14161633475) (lf 5460866824533992112136) (lf 14161633475) (lf 14161633475)) (lf 132506789404841) (lf 3309935)) (node (node (lf 53330676293661) (lf 1080981570393604182) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724033677) (lf 882787994900398102) (lf 114912724033677) (lf 114912724033677)) (lf 1085498367650955440) (lf 774711504212951080))) (node (node (node (lf 1597575) (lf 123158993305676) (lf 1597575) (lf 1597575)) (node (lf 11068316686594672508964) (lf 1130534357481406472) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 9076798002144061571270) (lf 3195149)) (node (node (lf 7527046286980775231620) (lf 8264916056523206393896) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120705079) (lf 1130500274633703462) (lf 8120705079) (lf 8120705079)) (lf 123709958062288) (lf 3244363)) (node (node (lf 10256777044238822162438) (lf 963870387895713846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 98531217821735768159698950) (lf 8191102041038283653128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 129207851638955) (lf 3408249)) (node (node (lf 12013854883) (lf 136351522422884) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 882802288551657508) (lf 7449731143) (lf 7449731143)) (lf 2023603) (lf 105565196386315))) (node (node (node (lf 4630814725) (lf 131956025983066) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 1130485979774369812) (lf 1450033) (lf 1450033)) (lf 15034163414) (lf 3244315)) (node (node (lf 1695879) (lf 918826689671823400) (lf 1695879) (lf 1695879)) (node (lf 1126002723126591642) (lf 1103489672657010736) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1603345245797105700) (lf 3359067)) (node (node (lf 85232590957989897410068490) (lf 1116994974249844794) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5973352457) (lf 5682263784414951669772) (lf 5973352457) (lf 5973352457)) (lf 7584211023) (lf 3441023)) (node (node (lf 127005875314855) (lf 8855473085556978401338) (lf 127005875314855) (lf 127005875314855)) (node (lf 62128917192781) (lf 8191291208715307974694) (lf 62128917192781) (lf 62128917192781)) (lf 8121147495) (lf 1035947770391609434))) (node (node (node (lf 1122313) (lf 8043537106642709839900) (lf 1122313) (lf 1122313)) (node (lf 106114751733905) (lf 1130491477735243802) (lf 106114751733905) (lf 106114751733905)) (lf 9224371956382669815962) (lf 3309863)) (node (node (lf 14026940557) (lf 1008905284121002028) (lf 14026940557) (lf 14026940557)) (node (lf 4362575905) (lf 1130525565549002822) (lf 4362575905) (lf 4362575905)) (lf 135805324288199) (lf 3457381)) (node (node (lf 10478020867438799962124) (lf 1035940076561678412) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 129207314800843) (lf 7231817308207136849932) (lf 129207314800843) (lf 129207314800843)) (lf 202317723713616) (lf 15033171979)) (node (node (lf 3288670217) (lf 1053968763756265556) (lf 3288670217) (lf 3288670217)) (lf 5839167571) (lf 1121531563521933528) (lf 102266124582956)))) (node (node (node (node (lf 286731) (lf 16644472952) (lf 286731) (lf 286731)) (node (lf 1053944578930204810) (lf 1130485978969063432) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 119311441748119) (lf 3227907)) (node (node (lf 81000833945388945089052676) (lf 8265060165114212745244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134152566751380) (lf 1130525562998865952) (lf 134152566751380) (lf 134152566751380)) (lf 53332690018385) (lf 3522881)) (node (node (lf 1220629) (lf 981879283478380588) (lf 1220629) (lf 1220629)) (node (lf 46734412128323) (lf 8191029983444245594120) (lf 46734412128323) (lf 46734412128323)) (lf 131957033582760) (lf 3441009)) (node (node (lf 10625756967207516225552) (lf 1035947773143072858) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1062963875027697804) (lf 6125039693076896153626) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 974931) (lf 981877087072370728))) (node (node (node (lf 1335443) (lf 14362001492) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 1130485979237498892) (lf 97318390292621) (lf 97318390292621)) (lf 9076798002144061472918) (lf 3244303)) (node (node (lf 253963) (lf 9150359772062875484200) (lf 253963) (lf 253963)) (node (lf 171531867521078) (lf 1130517866820010022) (lf 171531867521078) (lf 171531867521078)) (lf 123709555343520) (lf 3440973)) (node (node (lf 100065692762246) (lf 1080963978207559734) (lf 100065692762246) (lf 100065692762246)) (node (lf 1035945575395639430) (lf 7305793433487435923464) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9224435015574619766954) (lf 3187075)) (node (node (lf 1017911383730471075) (lf 1080992565509881962) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 14966989007) (lf 891820483057057828) (lf 14966989007) (lf 14966989007)) (lf 1859795) (lf 12080414727))) (node (node (node (lf 10000375941) (lf 136354475212896) (lf 10000375941) (lf 10000375941)) (node (lf 91880723694654925561987088) (lf 1130514567077117972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 52232909840411) (lf 3522845)) (node (node (lf 2214731789) (lf 8634058103580927934504) (lf 2214731789) (lf 2214731789)) (node (lf 4362575917) (lf 1130517867491098672) (lf 4362575917) (lf 4362575917)) (lf 61029808365607) (lf 3490139)) (node (node (lf 981870491076804746) (lf 981890283963367488) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 50032947060803) (lf 6272559594774731063308) (lf 50032947060803) (lf 50032947060803)) (lf 7449960495) (lf 11275395112)) (node (node (lf 8486322021408760414342) (lf 105559827841088) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 132505178595533) (lf 7969885260326791331908) (lf 132505178595533) (lf 132505178595533)) (lf 974935) (lf 1080992560946429959))) (node (node (node (lf 79174032212100) (lf 8043555121041219354652) (lf 79174032212100) (lf 79174032212100)) (node (lf 864788446778294416) (lf 1130500273828397082) (lf 864788446778294416) (lf 864788446778294416)) (lf 53332690034719) (lf 3309867)) (node (node (lf 11879587985) (lf 1080962878159061036) (lf 11879587985) (lf 11879587985)) (node (lf 12953452704) (lf 1130522267282505802) (lf 12953452704) (lf 12953452704)) (lf 127008828350631) (lf 3408231)) (node (node (lf 88521223348365) (lf 117659824472148) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058123378647646346) (lf 882782497342259212) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507192107217) (lf 15704612970)) (node (node (lf 128104984289417) (lf 8634085152666482901082) (lf 128104984289417) (lf 128104984289417)) (lf 14698602707) (lf 136905574121688) (lf 11543543852)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157785346106) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350187) (lf 1130494775062216712) (lf 33538393350187) (lf 33538393350187)) (lf 119311441649815) (lf 3318163)) (node (node (lf 112711552868493) (lf 8634058096983858167836) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691307031) (lf 138000520839204) (lf 3691307031) (lf 3691307031)) (lf 1585320401457315920) (lf 3227975)) (node (node (lf 99516339626117) (lf 1035922479141126188) (lf 99516339626117) (lf 99516339626117)) (node (lf 55531042086981) (lf 792708304429416456) (lf 55531042086981) (lf 55531042086981)) (lf 58830516477995) (lf 3539313)) (node (node (lf 123708011454609) (lf 123157382725728) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436465227) (lf 882793492458536992) (lf 5436465227) (lf 5436465227)) (lf 2023669) (lf 98967590330412))) (node (node (node (lf 1089541) (lf 15435874388) (lf 1089541) (lf 1089541)) (node (lf 129753983303820) (lf 1130494775330652172) (lf 129753983303820) (lf 129753983303820)) (lf 5973401685) (lf 3227925)) (node (node (lf 385055) (lf 98967321477160) (lf 385055) (lf 385055)) (node (lf 33539064422427) (lf 1130534359494672422) (lf 33539064422427) (lf 33539064422427)) (lf 7181492323) (lf 3342673)) (node (node (lf 32437673631771) (lf 102266661666874) (lf 32437673631771) (lf 32437673631771)) (node (lf 5973270597) (lf 8781532959386884407304) (lf 5973270597) (lf 5973270597)) (lf 15906726061) (lf 3416479)) (node (node (lf 10773096719422698307588) (lf 8265060181606887161914) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16040714443) (lf 1071964470836232228) (lf 16040714443) (lf 16040714443)) (lf 2007157) (lf 136351522545784))) (node (node (node (lf 73735) (lf 131956831289446) (lf 73735) (lf 73735)) (node (lf 91882494649641645491159056) (lf 137998775910422) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 122610245066955) (lf 3293473)) (node (node (lf 3288473609) (lf 8855491090059883266088) (lf 3288473609) (lf 3288473609)) (node (lf 12953542839) (lf 1130534360165761072) (lf 12953542839) (lf 12953542839)) (lf 13208400242012121219142) (lf 3342687)) (node (node (lf 18143888236565) (lf 1053947878001426496) (lf 18143888236565) (lf 18143888236565)) (node (lf 99740291179273090748661770) (lf 7453151215494289850380) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411994831) (lf 1474699)) (node (node (lf 2751782949) (lf 8634112159970596012096) (lf 2751782949) (lf 2751782949)) (node (lf 132505178579089) (lf 8191327254005001420868) (lf 132505178579089) (lf 132505178579089)) (lf 16712130791) (lf 94569274638376))) (node (node (node (lf 92368641532036) (lf 918833290499686428) (lf 92368641532036) (lf 92368641532036)) (node (lf 1466419) (lf 1130517866014703642) (lf 1466419) (lf 1466419)) (lf 6376087631) (lf 3178801)) (node (node (lf 1204243) (lf 864785692092792876) (lf 1204243) (lf 1204243)) (node (lf 5033746499) (lf 1103503968455868496) (lf 5033746499) (lf 5033746499)) (lf 135805189808295) (lf 3391851)) (node (node (lf 87971467526284) (lf 126455917625428) (lf 87971467526284) (lf 87971467526284)) (node (lf 44535388921869) (lf 1044931879968833548) (lf 44535388921869) (lf 44535388921869)) (lf 132507191877809) (lf 98966515712011)) (node (node (lf 1400875) (lf 8634112174264247173210) (lf 1400875) (lf 1400875)) (lf 14698569875) (lf 958525) (lf 12215287862)))) (node (node (node (node (lf 1335429) (lf 128655746220096) (lf 1335429) (lf 1335429)) (node (lf 33538124898317) (lf 1130514566271811592) (lf 33538124898317) (lf 33538124898317)) (lf 135804653068487) (lf 3227913)) (node (node (lf 6346382602072256233604) (lf 810742502201327656) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16577388711) (lf 138003608223780) (lf 16577388711) (lf 16577388711)) (lf 123710025179345) (lf 3408201)) (node (node (lf 810733704834072708) (lf 8855491092258906521644) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13222035588) (lf 999873890375467016) (lf 13222035588) (lf 13222035588)) (lf 1630361895557480490) (lf 3473779)) (node (node (lf 2617548835) (lf 1117015864970772576) (lf 2617548835) (lf 2617548835)) (node (lf 5302214727) (lf 999890383049900068) (lf 5302214727) (lf 5302214727)) (lf 2007219) (lf 981879286095626284))) (node (node (node (lf 4630585349) (lf 119861129461846) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 1130514566540247052) (lf 7449485359) (lf 7449485359)) (lf 66526963769429) (lf 3277079)) (node (node (lf 1187979) (lf 8043618178033072422952) (lf 1187979) (lf 1187979)) (node (lf 11584825526706189451290) (lf 1130517867088445482) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 15772442819) (lf 3473749)) (node (node (lf 50031738740763) (lf 102266661797946) (lf 50031738740763) (lf 50031738740763)) (node (lf 5973270537) (lf 7969930263337716285448) (lf 5973270537) (lf 5973270537)) (lf 1080994218401956012) (lf 3539325)) (node (node (lf 88859811084653856798556166) (lf 8634040099078023069754) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 1071971067906097188) (lf 1712209) (lf 1712209)) (lf 2040053) (lf 1035927978913873974))) (node (node (node (lf 1122439) (lf 6346436651858344083484) (lf 1122439) (lf 1122439)) (node (lf 132503030833321) (lf 1130514567211335702) (lf 132503030833321) (lf 132503030833321)) (lf 1126021967331868874) (lf 3162407)) (node (node (lf 5436219409) (lf 918833291573428268) (lf 5436219409) (lf 5436219409)) (node (lf 1573046) (lf 1130534361507938372) (lf 1573046) (lf 1573046)) (lf 128108608643239) (lf 3514795)) (node (node (lf 33537051025421) (lf 963882482523619404) (lf 33537051025421) (lf 33537051025421)) (node (lf 129206509478091) (lf 1044916486805815308) (lf 129206509478091) (lf 129206509478091)) (lf 131957436235982) (lf 14362402902)) (node (node (lf 2751782921) (lf 981902372551442516) (lf 2751782921) (lf 2751782921)) (node (lf 1080978823360118928) (lf 8781650092559614853200) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16577781943) (lf 123156577386536))) (node (node (node (lf 614411) (lf 1008905283047260188) (lf 614411) (lf 614411)) (node (lf 12550840499) (lf 137999446999072) (lf 12550840499) (lf 12550840499)) (lf 123710025195727) (lf 3326257)) (node (node (lf 10134659219) (lf 8265060173910305767468) (lf 10134659219) (lf 10134659219)) (node (lf 15235326147) (lf 1130534362850115672) (lf 15235326147) (lf 15235326147)) (lf 9076843046387410583718) (lf 3539307)) (node (node (lf 2080595991) (lf 981902378591273046) (lf 2080595991) (lf 2080595991)) (node (lf 1495239061920055308) (lf 720657306655916052) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 132506789224625) (lf 1053928081825431559)) (node (node (lf 58827831894059) (lf 9150639022727563657306) (lf 58827831894059) (lf 58827831894059)) (lf 12544308436063486509076) (lf 16779215084) (lf 1474644))))) (node (node (node (node (node (lf 548869) (lf 15436513382) (lf 548869) (lf 548869)) (node (lf 129205167038635) (lf 138001997799494) (lf 129205167038635) (lf 129205167038635)) (lf 103367511432038939215151126) (lf 3187075)) (node (node (lf 1155085) (lf 1116991674104348700) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 1130512368859136032) (lf 12550824083) (lf 12550824083)) (lf 123160269340878) (lf 3309885)) (node (node (lf 12013756563) (lf 8634040091381441675308) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 630578717038575624) (lf 15235375299) (lf 15235375299)) (lf 136904835915945) (lf 3342703)) (node (node (lf 10625612834976808796176) (lf 1117010367412633686) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 130305886822541) (lf 8191246163922941165590) (lf 130305886822541) (lf 130305886822541)) (lf 1085497268139327664) (lf 98967321116683))) (node (node (node (lf 1204363) (lf 13691027532) (lf 1204363) (lf 1204363)) (node (lf 11068262641749675245580) (lf 666609718516678668) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 8191327264458147414166) (lf 3244301)) (node (node (lf 253969) (lf 8486276985408123666472) (lf 253969) (lf 253969)) (node (lf 8120623145) (lf 1130511269750145062) (lf 8120623145) (lf 8120623145)) (lf 123709958062240) (lf 3293515)) (node (node (lf 10256777044239291965446) (lf 981884786405228598) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 127008023109831) (lf 6494019600652427411464) (lf 127008023109831) (lf 127008023109831)) (lf 9224444023324234498250) (lf 3424633)) (node (node (lf 15235080355) (lf 1053968768722354278) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 891809487940616228) (lf 7449862223) (lf 7449862223)) (lf 2056419) (lf 112162266251275))) (node (node (node (lf 9463472261) (lf 15033204832) (lf 9463472261) (lf 9463472261)) (node (lf 62125695672361) (lf 1130488178797658132) (lf 62125695672361) (lf 62125695672361)) (lf 16644776150) (lf 3277083)) (node (node (lf 113259362467974) (lf 92365688307752) (lf 113259362467974) (lf 113259362467974)) (node (lf 4362575931) (lf 1130511270421233712) (lf 4362575931) (lf 4362575931)) (lf 13134604253569890156580) (lf 3391835)) (node (node (lf 102814874558611) (lf 918839889180065856) (lf 102814874558611) (lf 102814874558611)) (node (lf 1477229061658427460) (lf 5903624713299868942348) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 7449960551) (lf 3473791)) (node (node (lf 127005875298467) (lf 8855491099955487916090) (lf 127005875298467) (lf 127005875298467)) (node (lf 7584096337) (lf 1044931881982099498) (lf 7584096337) (lf 7584096337)) (lf 8121147479) (lf 1053962166686400519))) (node (node (node (lf 2751602697) (lf 8264898035527627112476) (lf 2751602697) (lf 2751602697)) (node (lf 132504104607913) (lf 137999044345882) (lf 132504104607913) (lf 132504104607913)) (lf 1826911) (lf 3326247)) (node (node (lf 10805715081) (lf 98967590043692) (lf 10805715081) (lf 10805715081)) (node (lf 4362477601) (lf 138004280164422) (lf 4362477601) (lf 4362477601)) (lf 128108608413863) (lf 3506533)) (node (node (lf 10478020865789331144716) (lf 1053954475071193164) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8043708269824413548682) (lf 720652908609404940) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 202317723713584) (lf 1106020)) (node (node (lf 97318121824393) (lf 8634058128869695373398) (lf 97318121824393) (lf 97318121824393)) (lf 6107603027) (lf 136905708437736) (lf 11543412780)))) (node (node (node (node (lf 548875) (lf 128655075131446) (lf 548875) (lf 548875)) (node (lf 1053944578863022218) (lf 1130488177992351752) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 122610110881991) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 8486421093999130017820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16376045716) (lf 1130534359092019232) (lf 16376045716) (lf 16376045716)) (lf 53332690018337) (lf 3547567)) (node (node (lf 46731190509587) (lf 8486484153190006341676) (lf 46731190509587) (lf 46731190509587)) (node (lf 5704884293) (lf 720650709586149384) (lf 5704884293) (lf 5704884293)) (lf 136355549880488) (lf 3457393)) (node (node (lf 106113677893777) (lf 1053962171652587610) (lf 106113677893777) (lf 106113677893777)) (node (lf 1062962225558880396) (lf 7231844337501482516506) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 811091) (lf 1035920282332479528))) (node (node (node (lf 1597587) (lf 14630469716) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 1130488178260787212) (lf 130304007577771) (lf 130304007577771)) (lf 9076798001593970114710) (lf 3260687)) (node (node (lf 385035) (lf 819754099502661672) (lf 385035) (lf 385035)) (node (lf 1405189058732671016) (lf 1130522264866586662) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 1859683) (lf 3457357)) (node (node (lf 117657878806662) (lf 1116992775226589238) (lf 117657878806662) (lf 117657878806662)) (node (lf 1035945575865442438) (lf 7453367386077380771848) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 9224444022773874507946) (lf 3219847)) (node (node (lf 55528088969251) (lf 1117021362528911466) (lf 55528088969251) (lf 55528088969251)) (node (lf 16040730831) (lf 936856480001851428) (lf 16040730831) (lf 16040730831)) (lf 1859763) (lf 12080414731))) (node (node (node (lf 13221601413) (lf 15704342628) (lf 13221601413) (lf 13221601413)) (node (lf 91882494649641645491191848) (lf 1130534358286712852) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 1558297154224275530) (lf 3178785)) (node (node (lf 3288473613) (lf 8855419032465845207080) (lf 3288473613) (lf 3288473613)) (node (lf 4362575901) (lf 1130522265537675312) (lf 4362575901) (lf 4362575901)) (lf 65428391780423) (lf 3162463)) (node (node (lf 981886983818403978) (lf 1008911881727639616) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 58829979623499) (lf 6493920523659648335884) (lf 58829979623499) (lf 58829979623499)) (lf 110620845065368920025317422) (lf 1474567)) (node (node (lf 1035927981061849222) (lf 981890278594658368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353743) (lf 8191246189211708604484) (lf 132506252353743) (lf 132506252353743)) (lf 974903) (lf 12080873500))) (node (node (node (lf 756683911430455428) (lf 8486276978811053899804) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1080969475564863656) (lf 1130511268944838682) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 53332690001999) (lf 3440941)) (node (node (lf 14027071633) (lf 1116991675178090540) (lf 14027071633) (lf 14027071633)) (node (lf 1597507) (lf 1130525565817438282) (lf 1597507) (lf 1597507)) (lf 135805726941383) (lf 3424615)) (node (node (lf 87971467575444) (lf 119858847760468) (lf 87971467575444) (lf 87971467575444)) (node (lf 8634058124478159274122) (lf 936825693676011532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192107185) (lf 16107233392)) (node (node (lf 96768366002312) (lf 8855446081551400173658) (lf 96768366002312) (lf 96768366002312)) (lf 14430134467) (lf 2056427) (lf 128654404042796)))) (node (node (node (node (lf 1106053) (lf 128655343566906) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 1130496974085505032) (lf 26941055131661) (lf 26941055131661)) (lf 135804250415255) (lf 3416479)) (node (node (lf 95118293049477) (lf 8634112140179386712092) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388647) (lf 138001997414436) (lf 12282388647) (lf 12282388647)) (lf 1585320401457315872) (lf 3260743)) (node (node (lf 85771907383428) (lf 1053936877919043628) (lf 85771907383428) (lf 85771907383428)) (node (lf 13691822274) (lf 882780298319003656) (lf 13691822274) (lf 13691822274)) (lf 1630363545429098570) (lf 3359091)) (node (node (lf 123156108116112) (lf 1035951071677956192) (lf 123156108116112) (lf 123156108116112)) (node (lf 5436465223) (lf 792724797103849508) (lf 5436465223) (lf 5436465223)) (lf 2056437) (lf 98967589584907))) (node (node (node (lf 872488965) (lf 15704342612) (lf 872488965) (lf 872488965)) (node (lf 129754184654988) (lf 1130496974353940492) (lf 129754184654988) (lf 129754184654988)) (lf 66526426882133) (lf 3162391)) (node (node (lf 647199) (lf 981883686088294440) (lf 647199) (lf 647199)) (node (lf 32439015923739) (lf 1130500274902138922) (lf 32439015923739) (lf 32439015923739)) (lf 15772475619) (lf 3375445)) (node (node (lf 50029859676187) (lf 963872586918969402) (lf 50029859676187) (lf 50029859676187)) (node (lf 4765294601) (lf 7674737322161552801800) (lf 4765294601) (lf 4765294601)) (lf 16175177933) (lf 3441021)) (node (node (lf 1368103) (lf 1008908577555513402) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 936857579513495588) (lf 14966972615) (lf 14966972615)) (lf 991349) (lf 136351522422795))) (node (node (node (lf 188423) (lf 131957099724906) (lf 188423) (lf 188423)) (node (lf 91882494649641645356941328) (lf 1130496975025029142) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 122610245066907) (lf 3178789)) (node (node (lf 5435957257) (lf 819754099771097132) (lf 5435957257) (lf 5435957257)) (node (lf 12886425782) (lf 1130512371275055172) (lf 12886425782) (lf 12886425782)) (lf 13208400242012121219110) (lf 3408225)) (node (node (lf 18143888236557) (lf 1080969475765698624) (lf 18143888236557) (lf 18143888236557)) (node (lf 99740291233317385855918090) (lf 7674512144379207122956) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131957436268774) (lf 12214919222)) (node (node (lf 22542605918217) (lf 1053954470104957004) (lf 22542605918217) (lf 22542605918217)) (node (lf 132506252353681) (lf 7969930297422576746566) (lf 132506252353681) (lf 132506252353681)) (lf 16712130775) (lf 12080971816))) (node (node (node (lf 106507) (lf 98966516170780) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 1130525562596212762) (lf 3959873587) (lf 3959873587)) (lf 6376087583) (lf 3211569)) (node (node (lf 1543675923) (lf 8043645201829859950636) (lf 1543675923) (lf 1543675923)) (node (lf 13356277955) (lf 1130525566220091472) (lf 13356277955) (lf 13356277955)) (lf 9076870068535266394310) (lf 3441003)) (node (node (lf 2214846491) (lf 128654940913748) (lf 2214846491) (lf 2214846491)) (node (lf 1495239061920104516) (lf 693635708891643924) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507057856721) (lf 837755301926486044)) (node (node (lf 58827026571307) (lf 8855473103149164445786) (lf 58827026571307) (lf 58827026571307)) (lf 12544308436063486623812) (lf 25502318652) (lf 12483723322)))) (node (node (node (node (lf 1597573) (lf 131954281152576) (lf 1597573) (lf 1597573)) (node (lf 33538393350181) (lf 1130517864806744072) (lf 33538393350181) (lf 33538393350181)) (lf 122609976533143) (lf 3260681)) (node (node (lf 7526974222789667537028) (lf 6862963506918730334248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577388695) (lf 16846225444) (lf 16577388695) (lf 16577388695)) (lf 123710025179297) (lf 3424585)) (node (node (lf 98966516703364) (lf 837769598329110582) (lf 98966516703364) (lf 98966516703364)) (node (lf 13691822212) (lf 6494001586253917896712) (lf 13691822212) (lf 13691822212)) (lf 131407411962059) (lf 3506547)) (node (node (lf 2885984291) (lf 126455917625444) (lf 2885984291) (lf 2885984291)) (node (lf 6375989323) (lf 882798990016725028) (lf 6375989323) (lf 6375989323)) (lf 2056439) (lf 1035922481624170540))) (node (node (node (lf 1409392645) (lf 14630551642) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 1130517865075179532) (lf 3154468903) (lf 3154468903)) (lf 8120901717) (lf 3293463)) (node (node (lf 1187975) (lf 8486340035802906968104) (lf 1187975) (lf 1187975)) (node (lf 12550824107) (lf 1130525563669954602) (lf 12550824107) (lf 12550824107)) (lf 15772442787) (lf 3490133)) (node (node (lf 50031738707987) (lf 1035930180957028410) (lf 50031738707987) (lf 50031738707987)) (node (lf 5973352517) (lf 8191327221019652587528) (lf 5973352517) (lf 5973352517)) (lf 1957999) (lf 3359103)) (node (node (lf 88859811120682653817520134) (lf 8265123232001670463546) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62128917192783) (lf 8191147093527231856678) (lf 62128917192783) (lf 62128917192783)) (lf 2007221) (lf 981886982677020730))) (node (node (node (lf 1237127) (lf 810740302372732956) (lf 1237127) (lf 1237127)) (node (lf 106114751766673) (lf 1130517865746268182) (lf 106114751766673) (lf 106114751766673)) (lf 1126021967331868826) (lf 3211559)) (node (node (lf 9731940489) (lf 98967589912620) (lf 9731940489) (lf 9731940489)) (node (lf 1523894) (lf 1130514570432561222) (lf 1523894) (lf 1523894)) (lf 135805726957799) (lf 3375461)) (node (node (lf 18143888187405) (lf 981896881033134156) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410282221763) (lf 8781316788803793485836) (lf 120410282221763) (lf 120410282221763)) (lf 131407344877774) (lf 14630838362)) (node (node (lf 3288670245) (lf 1053962166686400596) (lf 3288670245) (lf 3288670245)) (lf 1080987069898670224) (lf 16577650871) (lf 128654135607336))) (node (node (node (lf 1155211) (lf 98966516301852) (lf 1155211) (lf 1155211)) (node (lf 12550856883) (lf 1130494776672829472) (lf 12550856883) (lf 12550856883)) (lf 122610245099727) (lf 3178809)) (node (node (lf 10403094675) (lf 918828888695078956) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 138004280361054) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266164902) (lf 3211631)) (node (node (lf 6375596059) (lf 1008923976355545174) (lf 6375596059) (lf 6375596059)) (node (lf 114912724082885) (lf 6125039689778361270292) (lf 114912724082885) (lf 114912724082885)) (lf 1085498367919587536) (lf 1053928084040663068)) (node (node (lf 58827831861283) (lf 1053968763756265572) (lf 58827831861283) (lf 58827831861283)) (lf 1761367) (lf 210014640652382) (lf 14362771542))))))
set_option maxRecDepth 524288 in
private def p26991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x290c5478a7b02e2055c42f4cc38bf208da640c0b10bf217cc16d825f046e02c42f982db04be038417640b1994a2b0c6408cbd15aa02c41098aa0998302ec3218cbf8e5e18aa65ec5f319730bac16d4cb385220b7a0c4c6070c9e0622650c0d91971320654785f31942320463b4c91992218c2650cca5158631e4659829b156a08fc0d0805905222a3c64585f31942032416d82e105da061c074864f144a181c0ee865d037532866528ac301621ddc63c8cb305362ad411f8059151e322c656807b194232ea3bbc5f30bde01fc04081710efe07ec3bb4cbb8be60b6c06382e1072632e60c38cb7817632d6641864e99432a3c65680cd01a63282659cc7905222a3c6458cad0be616ac2cf8a6300ae0a8416d82e105da31c409086370c0e193c6408187019203340698a43144a079c658c04700dd32060a98caf14f632040ab80e3148532be2f985f1029f02040a74c819902055c03f8a42995b16ac2cf805f00c232ae1508c78995301640ed81210376329e31e87030cc5324e06a8b03824201a43ccc637055b1cb430d40b198ce0b8464981d101623294561807b0be617bc6538aa103c6077c3ca88d911d61e643c98a2516062b540fe80e905d60b7c0638271151e0a441c9857d15f6036c05d86290c0e193c33f818d055a124c63a4ca78b56165c1444c938be21fa46528c93158532962f985ef1947020c1064c9398ce324c6528b0100f60b8402f87d50be60b7c148829b156a01640d0823f0376197433086070c1e19d43168ca715aa328c1264ca7816209941758a8f194e031c1c983ad0176036c57d4ca7951e01fc0408a4302e229ec0ab8772994b01ec6338c9300be02c42f98c7d05be0a4414d8ab500b2068411f81bb0cc2183c31680bb0192328c1758a8f019a036c5218afb00fe03f40638a7b075211345794ca38192017c56a80cf01aa32865218a25193f011c0364c9d87020daa649c5f319260b6a638c0f501f631c2649c2e114c602c42f982df0522325c53d80fb1926326a60bc085182d326e02b812099270b846494c99987e031a64bc0570be617c4040815101ea32560908c938c6e181c33f82aa992306ec647c6150cc932260c984a895fb145c37ac7430c6b1cd437a428d8cca02ec30a863081fb17cc2f88c88816317cc05880b519162a3c31a8a7b02fa298c07e8c9105be0b6c33a829105360bac3038ab515aa19740dd8c8f15fa066c5618785041103f631a8a7b02fa298c02f80fd025a0a6c55a81d5154103f60be8a630be617c42d5859701fa0a34471813d11b118d66458a8f015a029c2f985f10102053c0a8816902a605ac07a8a4f148600fc04586270227183c31a81129923322c54780b5014e17cc16d82e105d6093456a4c8b8be617c40bb817914f6298c0408c8895fb17cc0e882db05c20b7c14880b5015a029c2f885ef048a093417686750cee181c305865d0c4a2bf4061820d19162b0c58083ad07662bec5798c8f156a0a6c531817d14f6053c0b4816b149e290c1ba803f011d323e05a80b1191b06840dd4afd8be2323453d817d02fe298c580848917fe104420f8afb15fa0ce45744c8d8be202046468c8b090a2c02646c5f30be2053c0a8819302022a3c0bc8a62991717cc2f8818102fe298c53d8c8982020542643c24d190b02ec33a8c838e5a18a2640c15302aa055c5278a4318ff013404e4c7d8be217bc1d1839f18f72ba46188af298f317cc16f407180ba01c2387c7470ace186630c870e98ef0bb416d4c758b8618045f2cbe50bc531ce0258c0098e329ec637c5f30be231b6040815098d70edc2444c698b56167c1504c678be60b6a632c5f90bde099c2c08587075e157a631c1a5034e16ca2e2c5c50bc531862e1860298bf178c2db86170e49317639885f68ba31ccc24a44058ba20c8c2024c5b8bb217a262cc4970e671b5c30bc6170e6617da2f2c5bd0bc9315e2e7860298ab125435c87350dad314e1de857e8bd316f42f4471b8e36164a628c3d50b051aee39486ba989f041c2d94c4d875a15f406380ef05d9312e2de85030baa179a624c6b70d8b1d043624c478d8a1d0439145e58a061792622c0ed04d91b063a086c0988709ac0634c418ad617f2260c02d005e130261fc18f012605c261ec5a70b3217f261dc53306c20e2261cc5ff0aca0f8639f87410e110f661ec80c107c130de2dd843507ca0fda61ac01b005e0c62619c41f0832042a216c2ff085930c604283b105fe0dba617c5bf051130b61288c2b8cba30a63968674858b17cc1624c278182065a612c69718471c0c31e44db80c60ec419584db09ca16ca610c27d0511307e06180c5006530762dc84c9183717dc37187290e6d306603183b10651305e1d9836e982b0174077806c98270eec0634c11872a0f22607c0e7032d30360738c0b80ba01b2604c44b17fe301a367c72d0d9d17b62de85ec894312841d683de885b02141d88366884f10b42d18426980f28742268a2097f7021417c8bfa980b0eac601c06305ee0caa600c05d01d601ba5ffc4a1075a12125fec05d01d601b25fdc37f07520d9a5fcc3ab06512fde2d48bf58b3617f25f9c5f70d8a2fc63a0873097df068c1044bed8e4a1b8639a86e08ce317dc33887110e712fae2d4859b17d314ec2fe4be789e62f825f2c72317c71d0439f4be18346073a5efc46907d2113a2f1c5b70bc5) (q (ReplayFast.packedGroup 6 0x313451f8bff01de290406383a9075628f451d842f0a26100c483400985c217c410b800907260e6c1d3879f018e03bc0ca848515ed1e7e2f787a10a8e1e7a645ca5903a2325c0e88c8a801301ec10b80cf001133c66188ae4915701ac5318cc3194a011455b8a3719ee3324067807703a217cc45582db05be0b8414d8cf1001133de5318cc3194a28dc55b80450bf217cc2f882db05be0a6c6648a57192a06046578abf03262ffc2428583157a0ecc2b1838d15760dd4415406b94c6330c6528061008a17cc0358ab7146e08f403b80cf19920b6c16f82910536295c0a188ab18ee32545218cf184422a4a63bc05719e122ae2f8839b074e2af45ff8abe828703d407d8c6f14d501ae2f98c77028601145318cc3194a01842f982db05be0a4414d806b145a22ac675c213146533a602b80d503ca02ec314862d0c0e183c30d863b18e301a400181209157015c170824100f622ac6268a3f01de31c42f787851152031c28983a9147931c60ef8a32989b03741cd8ce884a7094c05d48ab8bf217c40c08a4117fe160c51f85630fe101ae170824100f601842fc85f10bde085c067806b14aa1e1445488a318e2150423b88ab14c21604626858294ab077c52a4c718bde22a43c0854b190d01ae067821705c2090403d806100ae31c4099817d19ee079403580ef01ce33ac1cd8a1e80d7033c10b824100f617bc68180c7003202143d0851300d62872681c0fb02fa015c1c98cf098e3033c0308a4319ee31c45334cf785c217e42f78785115215042a588ab001216042c18c4d19b9290e1708c6f195e006c0a9818f00d6010450981e50fa9010606780411486022c12686250c871cbc33b4143808a298c66180610be628e466482db05be0a4414d86430286086c54a464394b2015c120807b0bf217c45ff8583159a03441cd864314da32c4525c0fb19e1190e6378caf0036063c0358a19152a078c67b414394b2090403d8ad1074e050c5368c6f195e006c0c7806b14322a540f187d48287060402b80fb0c8618ec0a1860f02b218b452580bb0192032c50c8d01809201aa321c1811935050e31c863b0c16183c321862d028602ec22680c901a22b2c5668cff810a0ea40634cfd99ea02ea678ccf1017533ee390863a99f30b9c5434cf78bde1f7c2a087e099eb18ec679c7210c5933c63178cef98460482676c1e5144533ae11e8c83143e33a605d856304a718c412986158c2a19ea673c1e5141d33960f28a0c99bb337453b818114a133760be817f14c1002611e85f10bde093464386750012015c02d860714ae296c3348c310406144c52e4c9380f201ec5354c8381ba035450f4a6380fe02c403080450bf217cc2d5859704620b6c16f829105360a2431e82ed018e334c5278a630bde227447581c51903151c4744a638bf208c4170807f1926322c6408583079a02846418a5514ce03ec5314c83842629ac6418a569927324c64a8213196329b40be8a58992b29ac0be8a56992729540be8a66990316ac2cb82891901322e5368a59190703ec6414c7f80fe05b463f4c8380ae325233fc6370cfd32062f788090a82202a531c057006a011c6498a128c6f1cb431b4a4f94c6011c5274c7183be29b256ec0690176320c30d4aa1880604a2323c7030c8d298e0e880610c7a01ac527ca43152a07945094a4383be078c50c463d8be6038463b46118be607ec2a388be816317cc2f78610808b17e42f985ef0162290c03f8ab5008a08c4308c1a3041d01162f982df19ba2ad465e8a8f19162a84148829b14c6015c63881210c6e181c30d804503ce289401d80d300d10116058821114862a841168ac3033e2ad466e82910536298c02b8cbd151e322c63881210c6e181c32b83850c72182c304807b00fe184457d80450c7a00ec6008a248c7b17c42f7801505de0db457982f306362b721c2c035036901160cf807b070a0e0456e8af3008a0bcc00a46118be6184417082da8c232ad465e8a8f19160a6c531829100ae31c409086370c0e193c06d8ce514f6290c640806119622b74027863d0c221a5c2d58597051217c40c68187091612440a981551602293c2428483076e0ecc08e839307fe2ba4579802d05ea072c265832499cb17cc65782db02a60b840c34cb199620d045124cdd956a01845508a43190207440f18cb114492ad65508ab503aa2a8455a819d00b202c410885f319ba029c05a8c8b151e32f456a82df05b6338614882e1199933765508ab5033a0164521807f190202c42f98cdd15aa08b4561807b047e338416f8291037619843908cad0c5a031c1c980ba99c302c45218cdd15aa32f454780d301b6289457d804719c1338e12c806e99c317cc16d8259180133765508ab5033a290c03f80b1042217e42f985ef048a08c4107801d005a31bc53d807919ba336c06c80dd01aa2a3c57d8c151449337e212812e99bb17cc2f78a4300fe083c0118c810726031a66dc23b00b217cc05d8c870c5a0b8430782d90cc20a440dd4cd9991a0b8414882d899af07440e4829102410ab6156865c99ab05f40904cd382d632ba668c03900d1333e173824c999b093461581ba99971cb432e4cc98be631da663c05d00d5290e05885f91486020c11a4a43816217e45218234998b1cbc3214a438be617bc107802d03462ad416d8c6f154202c46618cbd0b56165c12c828903aa) (ReplayFast.packedGroup 6 0x92428988f114d21f3455848f180f601640d087a10406197c437c72f0cd51f36022800903a200fc09a81ff0492144c0fa85f90be217bc22687cb84622442125c3ab018d092603d806b0bde17c4618804100be29cc5558aef02fe06841d38cdb019203540678a1d193e28f20ffc07b00d617bc2f88c31008208f40e8821303fe092c1248a7315562bbc0bf80590f420e9c146454599e61982124c5f10bde144c54e854500b209243e3454583a20e8454e807b120e1512380c19305d9151631680bb02fe299a0ffc06b008208f40e881ff0742144c2a787010c1e19842a28ab10dff01643d0454583a217e42f885ef0dfe160428287cb0a8a27d237fc5f10bde1f344fd85458f4209262268a6883ff084c2f785f118622a62035c3b700d504d60208045007e08f40e880090bf2169c2cf8501026a2b3c0ff8213042a09244378583123615142898a988a8b313403d8a190bde153c4ff86ff0e02182c30786a30cc21e845548aab05ea0d541888c1c8493084c03d8a19047a07442f885ef0ac6325c124824b03f627544fa88f10a8a243c05d813d08ee29dc500cbff05d9243e50c862d120f183c33087a1152123c603d8a19155a2b8453a87a1074a3054330486f8be617bc4838a0083ff17e409a81f5046207fa42acaab143a1e8406a8c2c83ff2b3c09a807b0012167c2d38501008200fc0e880450bf217cc2f885ef121e23c448c885503fe144c2a5858301ca246c5558a73027a04ec66d886f01b203546458c0915112b3e09a807b001228642cf85a70a020104022803f047a07446618acf19be33dc10b80cf19dd33de03d8a35145e28c43d080d902ee0a3266fc5f10bde0e4c1cd83a7074a313451d8ae115ca02141b58217090a0f4442a4acf807e01142f88cdf159e0e6c1d383a515c22ffc5724cdf8082017c2f885a90b3e032406e80d5019e28fc5058bff191601b4607801b0946337a567ccc3026a01ec0048a190b3e169c2808041008a00fc11e81d10be617c467b80c105b633bc0ca8217090a2b3a67bccc3026a00242cf85a70a02010401f81d1008a17e467b858310aa085c51d8a2f147e158c19d88991916282a42ac5ef1232150442a4cf780f62864020823d0be22ffc567821719dd2b3e03d8a35145e290456787a099df08f42f985f10bde243c47889190a8220a2664c17702ae02ec04686290e5a188a09ac135001207ba09ac05f0be617bc09a8083041a083c661801d18d3037c0364135801228642cf85a70a020104022803f047a07442fc8c93154629ac55c83a518d203ac645813504622a4c0ce81bd0cba181c33a8c9d146e033c1108250993b01fc023809c826b08f40e885f90be217bc1188a93033a06f4330860f0c5a325c09a8541112d04d609a813b0176092c4874c978be617bc2a089c2913317cc2f889f7138a04ec44c4c8b80be01b4023804902e531a60228ab9074a010464980091432167c2d38501007e08f40e885f90be617c42c18abd01ba158c4fb88291389246e1d4891a989b0e841d28ade982b183c09e8a4c959f19840bf8a638c1e293631680ba945b1c8434a4829808217cc16d82df05c20a4412a86750c0e18a432e80bb038220a250cc05900b62aa2414c13d14d11e860d081bc807f002401f87a1019220a402f8c9f03dd246e03f85f10bde3272414c7a1014e00fc0228009154a090c02c81d114b220a455b81a1123628640698a8319a60a5453681bb01f633bc331491b807e1e84064805d193d241e0fd89c4915717cc2d5859f05420bb416c485785ea100c192406b8be201aa3d0c009154a011401f8829156e068403f87a10c4a090c02c81d10be617c42f785ab0b4e167c16f8291195a18f415081bb018e01043308a6d0c1e18b405d817f15a20edc1d9850115922b2c2698513138604f44fa482980fe17cc2f7820f003a008c31e806d03dd1e862f985ef00f201ec5368ab718de1e7e016820e81fb334c541406b883e122201fcc790012011401f8acd154a330c6528ab70342090c0e88059052206ec330860f0c5a197c30586a3147201dc31285ab0b3e01ac05d80cd150603f415046258be217bc1d083a502d32b2c6188ac881fb0104536805f1986329455b8a3900ee17c45ff80ef15a20e9c05d80cb143203f40638019182903f61d383a907562b2c564851305ea11341ac406b8be231a40208a6d02fe05dc5688bff150500fe5528cc3194a2adc0d0824303a2016414881bb0cc2183c3168a3900ee03441cd80bb18d20104536817f02ee2b4401f8a828083020407e403f80ee0e6c32f860b0d4600fc1d983b715962b24289837505ea0d5201fc5f1090a122424f841f159e0ce45644009808a17e42f985f10bde298c661806b1156002416d82df05360714176803f147229646588181195e2b440c98bff090a2b341d98acb071a144c1ba8828807f0bb417080a7048201ec0e880610be21e8410b879f049a19d433b86070c1619a4312804117fe03bc66e80c7195e05a41d481530116001401f82030a262932020c5f90b0621542b18a5f15f205f40f58a75153632bc0a9804090ab17bc48d854712391e8617685f90be217bc516818114822ffc2c18a3f0ac621542a3885680130114455806b03a2298c6618ca500c217cc66482db05be0b84148829b038a322c0048ceb145a015c120807b0be217bc2d4859f0f3e))) (q (q (ReplayFast.packedGroup 6 0x33c65685f10bde227c45187850f0212342af855b018e132c2b080c9031e0654414885d090a11d409d8a76891b0e4c1da83af0776094c64380dd15ee2bac2268a7484a704f423b8a7683e717cc16d82df019e32b465285f10b3e17bc2d4829b03e6155c2af81cb0ac20e4c1dc83af077600b42178c6f1926337412988a31142229c239832315c9094e2f982df0536091416d82e114aa293c02b81df152628cc54d823901a2094a0f9c24505da14fc2cb859f09e6138c2f382b703e6295412282b715fe33b42d4859f085e165c2f3853f0be214541d7848d122611cc484448d95fe2b9c57c8c75080610c424684a51209145607385f90bde156c0638587003230020f9c8ad0b6e170c30087430e6a1b1c38c81f2856f17c42fc85ef17fe0eec2c3855a83e71e0c2f788a90be2228c2f9889f048a0bb42cf85a9085e22842398abf047207cc53b8cd3148629020f9c3e902760adc42e8593032614545ef88a483e303ec36840cf8be60b7c6528143048a00fc65685ab0b3e17bc2f9829105420b6c17082ed019e0ee42af84e103e1033e0208c93070a074450c81f3019202ac06780dd0f462a8406183b5075e0eec6418aad147e29d457b8aeb15c2323402380a105ea113433283710da61a9c1a94aa18b4e167c2f7855f0ab6141427e47a3946e2af403f865b875e031a1c2c23904762a8a0f9ca190082074412686790e42196c33081f30f46323407381d11522067c1c2806c8f4728640e88aa30376067454941f383a2093433c87210cc2286464982450bde07cc3d181c1191a132c50b8ab90aae15c4506c33b15791e8e50c85ef14d22aa450a87a30ac2156c1c983bb190e05fc55847a386762ab40778571075e1e8c0634257877612120a1c245007e07442f785f318ce0b8416f8291038a0a6c2ab855f0ac231942b883b9077607ac6418a0d04ae19e4390860d0c76050c11c8c0e8287015c55f8ab9028606045504c0f80ae17bc2af83bb07720ed403d8c0f19ba06046378ae514422a7457780f5033e00ec17a8014941b297c52d833b1419322e02480708f8f0e8c1cf87c698d303fc6374c2d985a31a45158155145d31a60af8157148d30b65248a6502b228c2607c5ef0aae157c2b0839304a51e8611d80590bde068466d83930abe156c2658561185a1e825f8ca8902f22972128c25114a205dc5294a09950205dc0bc8a6b0082295a479c72d0cd1183e4798ceb146d181e2f885ef157630c455c42d980b208f405d862d0c1e198431486070cea17cc16c87a0940f020c2f985ef041a083c108819b19b528160d084d3038527ce02c8c8d0382134c55c49df817627062a28c8c920f1c8433048f38442085c54947cd8ca21876390861c8f9717c42f783a1074a1f1e5558c3115511b4602b80bb19ea04a2335c67504a9190e06e80ba8c1703bc251819889a30be41c842b5834201642f982030cd219ac303860b0cea197c66c824c84a305e40be8a64849319ac3218250807f00fc00481ff8be616ac2cf82a105bd00fe00485f30bde1f3401f41359556134c56f403f826a01040228009192607fc15a82491556151c01f424f990a094201fc009007e13440228543049d134606e80cf155a246c51a424f808a002401f823d03a2093c12886750c0e1342127c213152109260228009008204d415a81ff192600fc0e885f10bde093c618824904262a6216cc9071919093e02284d30342016401f823d03a217cc56f86d10f8e080c334866b0c0e182c33a865f191a0a4416c82e1049e09342b180cf15c2246c51d47c78a8e0112368c04509a600fc1098a96899f0a4464644cd8be217bc5348a7309a630c453842b583fe01046498135007e00240228513056a29a4266821314cd13360d080590f950ad602281ff026a00fc00484cd0082324c28986d1156201ac55484cf140a144c2fc85f30bde306c10a82b5046223ca368c3a1099608f42fc85f10bde05fc226854313f6160c4f986d115523014553831313bd1b462f885ef0f8e0bd419183590d46182c31586d1017611e406480d901aa122c53f8a151916303a268c6690406067c54844cd808a07fc0208c93026a00fc26884d3099a270410a8c1b140e01ac50447178b2617dc5f88716983730243014c158b6e3184604c5f717e21cfa567cbe30dbd27f6570806b15ed27060d080590a261f2e11e81d10be6080c334866b0c0e182c33a865f191a0a4416c82e10a86093a266c135008a13340ff8513007e17e42f985f10bde11344e08543056a27ec2c0850913fa27cc2db87cb042627fe60d84c48e6f1cdc2fb41ff8082324c09a8045007e08f40e880090be617c42f78aa314d601642698ab9186201ac4ff8abb157e0e840bf844d017618a4315862d0c0e182c30786750d4619840ff81bb120f0a4416c82e10a8609520ffc5ef0be2134c55c8c3115760e84009854706b104d60208045007e08f40e880090be217bc09a8c3100d607fc4838aa3157e29ac55d83a713ab01f44ff805900d62afc2f9817f13aa02ec643862d05c2183c16c8661052207024ffc05f019203540678a17193e28da4eac06b157e05fc03e80590082084448780bb019203540678a17146e24466458c9c921f01642f9862d0c1e198465981c0920f17cc2f787cd810608340f78cc300be011c63441ff826a01ac0208045007e08f40e8800903fe) (ReplayFast.packedGroup 6 0x3ec5068cbd13be12a454484910f8128362f982df052217e42c38acb09c608e455581a11951277e6568c42937704fc430844d02fe01e42cf85f30b520e4c1dc83b515be322c57582df085e31c406b829101f6100c23586d1137608e425488a9997a2b2a430c44d02fe01e42f788610ab622a46418a0c915317bc2f98aeb15760b6c06b8399010602c41068aab04c22b2c0ed8a0690c301e409985ef0be6030c1c983b515d62aec16d80d7016208345558a9903ae281c565822d197a096451e8a8902e2055c430467b810a0dbc012863c81cb17bc2f98083041e008c072463d8be217bc0428c9d06d503962fc85ef0be6020c10680e5018d04fe09e813b027e18f44ef8a6100f217bc2f982df05b60a441708781151a07fc65e87a315a22afc06a81e5047222a467486d3072619ec2ad856104a9277e4ef83af0be217bc2ad8a9b010a0dac1b783d5196b00940634a9b93be0ebc2f7855b0ae2113457849df8bf217bc4ef80850be20ed41b5836f05f20e440128c8318621134063809501c6283465f833b153632d45664cbf952e2b2465ac21303e52836506860693bf113431e813f027604f403c85f318e22bac16f82db07320a441708781151207fc65e87a315962aec433c23919d118f609d813d00aa17bc2f9805f10ce0b7c16d829105360b8455881dd0c7a0ebc2ad855f0ac215d42658cb515a118f60ee85f305be0a4416d80550be217e42f78af701ae218c31e8aee90c72bdc03c839510c62afc11f89de90c72bdc1ca834b00f204cc2fc85ef0be6020c1068a0715a208b465e825914820e340b8837510c5219e2f885ef089a219c64f86a718622bc265ac0d504762912433c5f300be0b6c226813d00f217c42fc85ef10ce322c31ec085076a0dac1b780c70ab60be4135863d0721322e57583991969219e645844d027604f44338c4d0732320c5754c8b8642322c64fc3af0b4e167c2f785f30d4e0b7c2af829b09f9322e09e813b089a0c841d18c9f0bf217bc03c813d089a0e8c65a80850be20ed41b5836f05f20e4402f8c8a996b01542f98aeb01ae0b7c148829b155608fc648c1a103ba324405d4c9f80be17c42f78867075e31fc55d808506d6156c64ec3d5018d219e02f85f10bf217bc4338085076a0dac1b782f90722322e06380e30c79219e03c81330bf217bc2f98abb15d6020c058820d05b6035c1078aab0422066c0ee8cdb159608b41308cbd04b205c41c688690952219c1e2886281cb039411b4c838be6020c2f7820f006217c41da836e98ff0ebc2d3859f0bde020c058855b0abe15c427e4c7d8bde156c4788ac90aea2b8263dcabf146e2af4226891b157531e631980ba98e329842268a5c98cf181c1d08ac298cb17c42f78c7a989b181c2268abe953f0154091491980aa07440f48919153d11d62cb847514f530a6289835891e317bc4784c0f88061b42603cc4d15d20e745794c018c5202ea581cc9314d606841464aa195a613845644a7986762b3252ac1570922219a527ccf115dd291e03c8aa7146a00f40ab808c851b0a340de4a45838230ac12a47198e6a1c642c94a4381aa22b250cc57d04e5280e390863b0f05247602a81d7123300ec03449138c3a19e2484c0d303b608ec45649058922100c4dd48f189e6157a3e3c5f10bde1f1a456c05511521b4c33281bb0022001458148a980aa188431f8c70914b0e9c63e48a38a8a0702450c491113f02ec65a818c90bb005405d8cbf0c1119b6369866c9053017c208812e902f1a2434d422d80fe17bc2f9822d04191f3631580ba8f47020c05847858f9a061a155c5a70b3e17bc15546278c3a189a3c1c0fb0241080603d82008f0301540698179030e0484363ccfb0ca1165e2d580cf0b2e1e12067c0cf0f0229b467386c7148e033c0e88c8a8f031b1c52380cf03a21e0402e804901d201ba3c0c0cf141e078c533473f87fe120c53b4731867629c2393ccbd14d91b1e08686c70bde2022363c5970b560a2a35cc5750ab51a0e39a86c68cd31ca439342bb8c6202ea15aca5118d2291213bc7350d71033e06785ef0fbd050e3348c290499033e2f982db057609dc3418a6d028629a411d8059019e330c03f803f0bde17cc1708cad0c7a0b7c0638291076a0ebc5398a7500fa037415a824d14d619e41078721033619840dd4143819e330c03f80b102851a0e2fc85ef0be6020463782db005a0bb41078cd304661fba15dc2770b56167c2f785f30576010463c82db0542096413381c5123a155c3c08918857709dc2f78c6704b2099c652891d14d60aec0f48a78857717bc534823f11e2132c2a1855715690aae27c84fd0772156a13bc2770bde17cc40b42778f4609dc34187410e620b2415542b98b9a11c430142ab940617da13bc2c905720aec13b82ab0f46283c3408a2f0436299a340c04701be302a155c5f30f460b6c02a82e10e7e0bac53280d305561a04369862100d200ec533473f842229b410b8a2f0b2e16ac2f782ed0e7e1e0a3d1c5970b561e162f78c690f070a2c40447818a86011239fc0e118fd1a9e2f783af0ae2156a144c7410e7e31820f9c0cf03e60a2223aca6b0a2629ca144c5970b560a2444e41f3848a07cc00486a683e707cc23a86a783b2077c5484515980e283a246c3c5069e2baa23acca50b3e16ac2f982df03e60a840208c93070a091416d82ed05c2)) (q (ReplayFast.packedGroup 6 0x22e2f98135076e234416f8291077601141c9807900aa32f4543817701161e8c14d8ab915da296a045c135076e234465e8a8702ee17cc16f8291077601141d9839300f20154554824303ba022c05d854513e5234609a83bb008a0edc1d685a70b3e17e42f7833b15b62b342c18009007e2ab428084d303b623442a088d295b717cc09a83ad06760b7c14883bb008a0e4c03c8055197a2a2c0bb8adb0f460a6c55e8a5f15db09045254adb867604d41d68cbd151605dc1dd804507660e4c03c8055155a090c26981dd01160a340d08abc938f27142a189c6938b17cc64b89c4958f08f41218aa495870eb41db8ae0955f01840634a8f8be228fc5ff8a3084a70c842f885a70b3e17bc2f986570a022abc5ff8a89151e29fc2898252955f2bac57d851311812a0e2f88a8317fe2b32553c5f1153a2ffc540822d14612a7651f822d1579195e2d3859f0bde195a460c3210b4e167c2f785f311822ab254cc5f90bde0ef41cd8c65146728cc2ad4a97810a17c42f7836f05f200941b585f90d66031c071839094c727f452f4a55867a0cec576849d15d528ce2af84e30b0d195e2ad855f0ae613f2313c3ad07762bea047c627011d1826557849d155904e604186290e5a195c2f785f3041a083c108819b152200ec0f081b48117020c03c8055017604d42f785f3045a083410782110046066c045834d02722b7a1a6c5f1076e122424280c7081e03c407684ac827318ac39786090c521cb4311807900aa2a5c51d803b0699022e03c8055017618ac39786090c521cb43118139007628cc5558a3505ea022a519c05509a6075c14641398c561cbc30486290e5a188c03c8055153228cc17a8037011704e40454a3994722b7c55c839518fe2b8251cc321073a0e5c55d8c7f15d5270e2fc85ef0ab6157c27080e50b0d04fe5808241074a01e402a85f3017618b4390863b027e2ac416f829105360f263c18a60827f09041d2807900aa06844de84d313860a3209ac135079204fa4e1c1db15a10f262f785f118622b9419b833b15b62fec57b413f826a04fc06980d507912306280825389a6270a09fc13f026a2c0457783a100f204cc02a85f30f822afc120851304a62ac416f8291053633745258c7084a704fc09a8b010f822afc1208079026617bc2f989bd15a200fc0ed82d904a623024dec07900aa17cc65e82df151a0a440bb8c908f8301e402a85ef0be6020c0588ca51562083c16f82db0422090c0cd829105c22a740eb81bb0cca1974369872d0c6219d405d824d02ee0f265688cbd15190d3651c808b069a04e609c8014826b04fc09a87c10792034c06b889900110f2609f87c1001204fc452807902fe0f2409a87c1008a090402a80bb0c5a1c8431d86290e5a193c2f986b3137a0b7c148829b148f1e0c52f47c1826a1f044ddc0d301aa035c57888998d6632f454547c1879204fc02282410bde17c409a8c31010a22940bf807900aa02ec314862d0e5a1c8431186611376295419d889912362fec1d4836b06de0dc401280c70f8203bc2698a4714fd29560228aa9154e2b224ddc13f114a01e40bf83c9008a090402a80bb0c5a1c8433086290e5a193c2f785f1026a30c435989bb137b17bc2f88c310be611ac19d82db197a0b840c68a869377226457046b3810a17c42f786b29133090402a85f3155a068426982df0522070a359c3a901e232d41b743c98bde17c409a8c31027e22940bf80790b3e17cc2d4804507921e8c62682df05b60024563829105360b8465e8a57085e2a0407d84030f021b4409d854d13790f26531813f008a04d404281330be217bc2f98ac7041a083c018836f07520f2411e824305b62a945488aad04b208b465e8a35095205c453f81e314a90f262f885ef010a17cc107803106da0dc41b783a9041a08442cf8c310b4e1404452817f00f201542fc80bb0c521cb431186b3147226ec116809b0b0611ac44b889907922ab42698ae0912f17bc2a08543192e04ec44b4a638bde17c409a8c31027e22940bf807900aa2b0c5518243158e298c579c661048617cc16f829103ba27ca578c86112362b32563c0850bde17cc06480d50196035c63d820f0046031c1d48acd045a28fa51cc037011d26ee51f833b147504d609f844d15e604d455d8241114a05fc03c8055137602ec454c0d301aa22a454449bb827e11345798135157609040bf80550be618b4390863b0cc226ea09ac13f089a2bcc452817f00f22b1c51c8134958f03540658acb045a28f2553c1db05b104d602a85ef0be6020c058820f1556008c018819b04862a640eb828d09960cac09a49bb85be0a4455389bb15552a9e02a81dd191928e6061813f089a2bcc452817f00f201542f785f30162083c555819b04862a6405d81d70c5a1c843308cb30375283604283b50be217bc1b780250c7b18f42ad413f941a0ebc09f85ef0ab615c457f4a0d827e2bdc5068a389537076c12a8c2b191928e62f7855f027e0cec57284e115fd283609f8af707720cec57249bb85361e0c638486181aa032c51c47c180aa198419b8aa7158e06840ed81bc827f11342f7813f075e156c2b88af10cf717c42f7867a827f04fc2f885f90bde21844dd87c1010a30c41b5836f004a0be40638391012a038c65f833b066e2b623e0c5ef1376157c2ad813f10c211340bf80790be6322c57582db18e2) (ReplayFast.packedGroup 6 0x1ac2ba467b808a22941d283a113fa1acc603806b15dd04d61c983bd072e19ec09a408d995a00dc2f885ef011a22843e28aad01e21acc35c80c71556011404187c90a262a8a3e2c8a1011a17cc656859f0b560b7c1508cbd006e17c42d388bf008a234c0bb88ab1516122420f80f1150e140406384d30f89234e01b808d117e242c02248bf8be60b6c2f885ef117d228604685f305b632f401b85f10bde0ef433d84a9114229fc558849113da1f0c4ef855b13de150402248a1997a22ac2f982db006e17c42f788a1008a22fe2ad89df04ce07743c6408d997a2464046817711560eb4545408d923202340228079117e234c55683ab1551234e2f982df05222352460c05511a522fe48c808d008a030c2f982db197a00dc09985f10bde22fc5568a7f0d662aac17a88c104822a8c116820d152228d40b8825903c6055c43248bf811a22fc0224919818632b465e833b123205dc455834d150d246619d83bd011a01142cf85ab0be60b6c16f82a105c232f401b807900aa17c42f7890b155229fc03584a9156212444f6818d0a9a32da485c5f305be0a4403c88d580aa090c05d86290c5a1cb4390861b0cc2234e0ee8069000a06ea450c24300f2015405d862d0e42198446485f305b60b8445089bd0f831f0455f48c98be60b7c1488cbd00aa07740dd819d14f9228603c805504862282460ccbd14fe023402280c1018632b401b807900aa02ec65d862b02ae1cbc51a86a3045a30a455148bf8be60b7c148807900aa090c26981dd1145023606185f305be0a4416d8cbd006e01e409980550be217bc1dd83af115622fc5568a8b03ba0234451823f153a2af40438157041a05c412c88649147228c05d48bf997a0eec1d784a90772030c2f982db006e17c42f7833b15ca2aa4543849103ba26fc4f688c904b2083448581fb157122ae0bf817715191f6611f8c8c8eb32a043a5c49103191ae62f786b88d3717c41c98485180e2b845fd849d15ae0d0c5714575872617c42f786570ab630c42ba8af7073e2baa1b5c0f104c502362f784cb011a155a16cc693056f1cbc35142638106031a129c08506d504d62f885ef07320e54527408b84c6031a01bc135006e032406980d50196035c5418a8f197a01fc54583ad11a100de09a85ef0be6022c16c803700120b6c2af84e3056e0bb201bc2d904a600dc2f881350116121424481330be632f434d80f1155e01fc3ac817102761d2a34dcae1081e12b216cc253006e17c409a84670d3622fc16c8bff0fb201ac45547d98a7e00fc5548ac903b633e417687d885b301e42f885ef155a2b345708a6303b630c40be8aeb07420b645038abc917f00dc2f881350116122409985ab0b3e17cc65e867b01e20b7c65682a1018e107c03f8a87147605c40ab874a8d37094c01b85f1026a022c2428489008a1a6c4458aad159a08ec18c488b8be60b6c2f88a008d3717bc32b8cbd081e156c2ba84ac84a700dc04582530d2a002404581350be21224242803704a61a54022839b0f460ef41ff80790be60b7c65e829105361a440f8c4ad081e2ae452d824103e11a562f788f10abe138c5734253877a00dc09a808b04a6011433d803f0cfa01ac0ff467d877a17e42c185a70b3e17bc5548ac90a02076c2b188d28cf717c424284890b56167c2f98cbd05be12b420882a08c1302ec67a812284a70ef401b808b026a17e42f782530c12156c2af858709c22a8411d8aa88c1304d40458253077a00dc18cc0550bf217bc2f982db05be156c2af82e1052215842c384cb09c22a8455481db1489094e1de85f1090a122432b840f197a12b201bc08b006e094c00483210be204d424284890b3e17e42f785a90ab6157c2718587093a327c2154253867600dc190808b026a01e402a85f10b4e167c2f98253008a14041d28609158e1a54390862d017605dc09e8a83007e0c645ff8a7f09a6076c45f43198b3e0c842d385010bf22ab42c184d31389094e19d8037064217c409a808b090a17bc18c8253073a0cdc52a808506de0be42ad867b15b10c662d3859f0bde156c2af84fd0ae22ab411d8acc84a70cec01b8321026a17c4045848907fe01542d3859f0bde17cc16d855b0abe0b842b084cb09fa15c41298aad159a0c940ed869b04aa1a2433e425385de0bd45618aea806f0c842f8813501161214244807900aa167c2f985a9006e2a5c19d8cbd026e0114603862304821a4405d831904a62baa18cc51306311a4609985f304a20a6c16f431985ea01841ff80550c5218ac316872d0e5e1c8430d86a30d2a0d541928371066e132c48c81cb003a00a40188aaf01e20c6456c46238f4617c424284890b3e17cc2d48abd04a7127416f829b085504de2f7855b0aea02362b98af8806f0c84045813500f2015432b8045074a0cec46a86090d2a1c8431680bb02ee00dc65e8899151100de190808b0cae01141d280790676235402a81350c121a54390862d017604dc09e81770d221cb431181330be217bc2f9834b04a62a9c0438037011a0d3c460888b17fe05c2304c5f1090a182417782f514aa2b0e2f885ef13e702141b748d58482090c5518aad010603c4468ccad018d18261d285f109120ffc2428055064a0cf42698608811704d42d3859f0bf217bc1d683b7077601144688ac301162b242c18009007e158c554850103b6234e469854711a9)))) (q (q (ReplayFast.packedGroup 6 0x5a607180ed02e9019e01b8a6b01020ee419d806681cb0ebc35c4067806e17c42f785f314e2019c55c408d806e17c42f785f314e62aec033c79f02a100de2f885ef006e023406480d501ae05a44308acd00fe246c454820d008a00fc1e48ac90756039455b851300ce2332106c3af11a105a604680d70196034c05580a70152032401b807900aa17cc65e889905be2a2c5448a31052201fc1168cad018e2a041d583af150e01143e286a50e4218ec33088c914fe0a6c3c18a52827f134c4fa4139998a1a4a046c037011a04e41c980b9027e0114004803f041a15d41d287cb01ca319c0ed8384827f04e41c98319011a00dc03285f10bde17cc16d82df0abe156c17082910ac204fc0b486a7141a189403081c505da03bc5ff80c70c0e33b43c646258172222c30386230f8e2ac2311c0551535181e565839f15a105a60468319027204fc2f783930ab6157c05b803700f217c42fc85f3159a15342c38aad0a0a076c3d088bd03f6233209fc393027e05a40588a0d15760e7c4458abe8aeb04e445283190be217bc57d8af7074a0e8434d8c3115d508363128ad482d30e4c64189c3147104fe56680e5156d04e6046803702d204fc0228009007e083409c81e5070b015403285f10b4e167c2f785f3117a23342a381fb0a26150446588551862140209cc08d027e0024106803f008a05a418c803700f204cc02a85f10b4e167c2f780b10272039455181db119a151c46585010642181c4ea8c95121e02ea09cc31902d202c4046813f00120834022807900aa0eb409c80bb02fe1f0209cc5f305be0a4416d82e1063205a405883ab011a04fc004820d008a18b43908385027207c602a81db03e10e165798aa2827f05a418c808d006e01942f885ef0be60b6c16f83850472188c09f83af0d4e157c2ba8061038a0bb4676878d01de031a2bac08d063217cc16f8169070a08e4311813f0d4e2aca09fc29100f22ab414d854d14be04fc2ba80fb02fa303a311c169070a08e42f982df05220b6c170831900f201542f781db191a199432e86d30e5a18c433a80bb04aa05fc2b085750ab50e160b48319011a02c41d786a701ca2b02058c5f305be0a4416d82e100aa17bc55e8083016232941078aad0422066c0ed823b199905a618c808d006e17c42f78acd070a2b54004803f154a0f2456481690756039455b851303ba23321e4c009154a00fc56a85f10b4e167c19084d30a02232c0eb8a94870b0c640468acd0d4e2b4a18cc08d077a0e141c980b9072e0e6c1ca8c6515320c620b4c5f10bde05a21c2c3bd011a00dc2f885f9070a160c0048ab5007e0f2419d808d070a002455a803f0cfa08341de85f90b0601e40998055154a188c05d817f196201ac568462380aa17bc2f9862b0c5a1cbc39086a30cc2188c55b8083041e0b7c54a819b0522075c0dd46238bde17c46188acb006e01e42898357078627ea1c2c33b077a023403c81330be60b7c1488137070a1e8c2a6829b07760ee466e8a5b10ce2ae21c2c08d026e188c18c83850476270c55446238be60b7c148807900aa0eec1dc8aa915ca076c11d817f140e02ec4e08ab8826f2b241dc89c311e20c6409b8ab68a9b17e42f78a328a9717c42f789fb0a8e27da1e4c56303ca233a106cac7156907c606185ef0be6083c106819b0422333209bc23f1549023601b85f10bde09140468061026e0e4c0f8854d18fa01141d083c901e2031c2a587c88a9b07c41c98321073a0f2435986b9180d0f2654b8aea83e30e4c1cb839b072a31944788a9715bd04de04683c903e202343d18061048a00dc03c813300aa17c42f785f3026e32f416d82df05c20a4414d854d18fa01143118241017618b4390863b0ca203c435980c700fe1f240b885130ef22a240ab8a3c8c472af45408a5701e203ec063878100fe055c51b454d80f201542a68623048202ec31687210c7619441d5874a8ca301545234623827e2bec1d58ae88a9b2af41d58ab8827f0ebc1dc8ae0826f07c404687a3006e01e42f885f306420b7c148829b0ca204dc022869101f6153409f84890c460ffc12086d08ca302342f982df05360a4465e81f10f4600dc03c80550ca20114348854d027e0eb41d98abd15d6090433d454d8642167c2d48467085e1532348c08d0be60b7c14d81f10f4600dc03c805514be295c359824114ba19ee05d87c5056e18aa2a6c0790be217bc07d840313ce15343684651864201e42f8859f0bde16a41dd83af0aea12a42178abd14be19ec07d840313ce07f4368457587760ebc57b41f1811a07c41e4ccbd0d2107c62ba83bd011a1e8c03c85f10be632f416f829105360cec3288695008a0f24244848507fe07c21e4c07900aa2afc1e4824119f9194619d808d0be60b7c14d829105b60b8465e8575077a1e8c01b85f10bde119c32884a9008a23c42ad8a8713be12443e14575811a1e8c03c80550be632f416d82df0d220b84148829b0676228402286510aea090405d862d0e4218ec1e483b70e971e0c52d43c980aa0f22328c07900aa194412080bb0c5218b439687210c9e18ec3c1874a8ca301543ac8a5714061942450c05507760ee45728a5b150e12443c186c78d8e06323e2c2f5185104fe09f8abe8e971d2c529467b8be217cc4df8471137115d655f83b7157102362d5859f0be60b7c150808d026b0e4c09a867b0cae) (q (ReplayFast.packedGroup 6 0x1b62f982db195a32f401b85f1141e284450a806d010608b46528a1302e2282c125825904c2097c0ea8157018e219443485150a820eec512406d806e285402c8a0f197a28440bb85f305b632b4148807d142e08fc0c4824b00fe038c0f980c7008a0e4c04680fd069a01b450d80bb0a8a2812046c045006e285465e85f10b4e167c2f78515011a048450d8501027d023601b8a21142217c42f78a1f09520232125ccbd006e284450785f90bde05c4505824b02ae14543bf80fd143e0e341ba8890831300dc50b8a0f142205dc2f781890a2601fc0618a2502e2282c128c55b02ae09843bb8772849700dc50880cf0be217bc0b88a0b02ae22520c4c037142a285c11f851303e6289209bc0d900fa04dc24981890c5105a60b48abe841b020407e41ff8bde17cc10741fd81d2331a01cc5ef007107ce03e8059006e17bc2f980e5143e01b41ca80bb0c5a1c8433081f30386066c0d0820f142d07ce01b85ef0996155c2b98a2281a307cc54580d1146107ce06d80cd147d07c60258bfc82d3144c58041518c5e02ea09bc3950c8504d606f891080df0074037412181e2092a07ec0f101970eb406340b183a201ba047c1ed00dd023624889ec80eb15f4286406d806e284406d8a1e80cf012c0f680748083031c00c806c80730aac2ab40378be600e401b82db05be0b84148829b00ce023465e825100820ecc0b4408d80ce023c01b4067806e17cc16d87a300ce02341768cd3198602c430781f2816300dc046800900ce02040308caf0be60b6c16f82ed031e031c1dd829b007229640c08ad0811b019c01b85f305be0a6c14882db05c21e8c65e8169016201041dd804480cf00dc2f982df05361e8c01c85f104a233741e48cbd0a9900de0ff808d010a019c01c80a7016a00dc2f885ef0be629a453680cb14d60b6c16f820f05c20a4401881f106dd032e033803714da29a40ed85ef0be202346188a710696165c2d3859f0196011401f8501099a18444538cc312361892065c039014e02d42f785f3076a0b6c16f855b05c20a442b08622811b07fc04640b1807200dc2cb8a090a262fc2020c5f10be602040a880f5195e054c020803901621e040c08a8c8163294c0bd8a60811b019c01c80a7016a00dc02a85ef0be629a453681db011a020c652820f04220b6c16f819b19c1023601b8039014e02d42f785f3079229ac16d82df05c20a4431185610c0e156a033c039016a00dc2f885ab0b3e17cc65e806705be0a840208a6502f629dc0358a7100ca0c841ff833b06321222032c3bb0cad00e603289bb011a00e4047c62b001100e603289bb011a17cc16f829b05220b6c17087a3010a17c465e808f195e054401c816902a603d41da838504820112047c0650d6617bc2f88c31006e15d2046c1ff00ca019c2f785f1186200dc02a85a70b3e29a45388a6d03b608ec3138045007e14041d284d316061e4450340678bde17c461880370b56167c2f982df0d660a84020857480cb00dc2cb85f10be6023c3d182db05be0b84148829b00ca032c4548135010232bc0a880fd02a603d465e80e5070a144c0224065811e17cc16f829b05b61e8c0308065011a0204657812100120bb40c780c7041a04dc11c8067016104de53c8136824317c42f9808d0102054407a8caf02a631a416f829105b60b8401b8597197a05a41c28175048207f40fb804510261f9407283bb0136098425488111032123440a408d8be60b6c01b85970bde0f24535823903fa07dc5368cbd01ca02342ad89df04c21e6a046ca7514ca29442cf85f30b520eec1dc8a77085e12a44828a7080cb023c2f982db00c201542f88651010232bc0a880f500720bb40c780c70726019405d807b00fa0232032c5f305be0a4402a86290c5a1cb4390861b0c7604842f982df053600dc02a8065056a29646728cd0807317c42f9808102a203d40168caf02a631a416f829b05220b6c17087a300c2015465e8169070a03041c9807b197602ec5298a49007218c2328c08f0be60b7c14d82910f4600dc53983c9192629443288a6d19d20e4c1ce88f114e119462f982df05220b6c170803700aa17c465e80e514ca29d41ca80bb0c5218b439687210c9e18ec0c681270916124439f408f8b56167c0478135099f0104655413581aa034c01b872714c9023e2d5859f0be604d416f808f00820a82047c0af006e29cc534823b047e090c5368a6b14f608b465280e514ce28bc1088a75007624741ba808e826b04d40ffc04103fd04d609a803714da29cc53484cf073e0e5453b888b14e9133e0ed803714e601f402a85f30176281c3168a6b0e42198426782de826b00dc02a85ab0b3e17cc16f8291054201045398a6900fa194409a80ba8ca318a4316872d0e42186c33088c08a9b0eec5ff854c8c7b015405d863180aa18a4316872d0e42186c31d8cd700d118ae03085ef076a18f42a646278bde17c46188037076a2b0c01782f918de29bc19b8a7081fb034c06a80fd10c1189619d8a748c0f0ebc1dc85758e6229d2190c321180e00dc02a8a7b14d229cc26982f5064a299c34c819d03ae1b4c33281bc82d317c42f98168879300dc23a438594ae1e045404319818600dc2cb85f10bde17cc1d68627076629d457581510a2600b41078abc82d302046578151004203fc0b480c6819700dc06980cb01ae2a2c51f8cd314e9) (ReplayFast.packedGroup 6 0x1b5c24a472782920cc2390c26705d91c7e21e83f907ee043418581750722060c1de849a83230644063471d830612a238dc26105d91c46103836e8e0f09842c1470580fa01ec37847038cd21bda37cc18502c91bce1d683d7018d1bc6259851c8ddf14d42fe445387ce114a375c2c305bd1b9602c8699145a323c526800d03791b8e03e83a10c1d1b7603f80e1018d1b6e61f80c700fe05c2268c25309a227ca36ac0ef01951b4e02b84030c62309409446cd896e0aaa023c047013d1b0e23f86bf87da0ca2277c101029513a6060855d096e156a033c0e900cd12fe0a5814f02120ca2124c213033e092205dc4bf01750c0e27484ef0b650c0618183010b651ae60ee84628d6b0eac19042ad833a247415681ba8d670ee419046b184f630ba357c533065d19b600c8cc68ca708fc0d0807b00b2293415d89070cda194a355c57304e11aa602f80c68af715ec2fe46a78afa0f7a351c2dd04fe0b12350c55d0ab612dc197469f8aa6031a34dc3ff025d1a5629b85fc8d23017c32d468f89960c82346c06f0036302a344c3bb0ab91a1e17b81888d0b15c42ae4299853e0a642d9467d896e13f233dc531065d19ce14a84608ccb107c0c446618aee17f232ec2f7081e062232cc5bd0bf9195e20181288ca706ec102829105620b5a328c2b105bd193630684ce849308e412482028c970ac417082d68c8714d411940cf80f6084c0cf80ce85fb0a4416e42fb85fa0bec2d9463d80d21e64230461d8c3a01a231dc0610c79033e11c80ce851b0164146463380b2228a26dc2ff09b518c61cf8856811f018c047412180c60482317c179153d18b60bc890880d3015403444c78b72131a0a0c079028106ee02c81ba840701ec101414580f205121aac07d06a90c9602d8324837f01640df41c380b2070a0dec0590379070602c81c08253015c094412380ae048a092c0570249049e02b812686a701f41a9435780fa0d5a1fec5bb07f90fee2dd83fa87f316ec1fc420580f608121acc07d06b10fde2dd83f6899316e426444c38b72130a262c5b9098918ae394871a8c531ca437746278e521b0a312c7290d3d188e39486e28c271cd435546118e6a192a232c72108c9183e3968c008c1b1a3c34646078d1e1a122fcc68f0ce517de347864c8bd71b7436d45e78dba1b322f2c6dd0d7d16ae36e86b08b531b7435045978e221be22c9c7110de115d638886ae8a9b1c44372454b8e821bca2a2c7410dd514be34487068a5b1a2436a452b8d121ad2169c6d305a514a636987048a4f1c0c32945158e5e1962267c73d0bed133639d85f689431ce42fb448d8e3e164a23ac71d0b250b4e34382d2802b184c00a44658c1a0052066c0d300aa0332231c0590fb1118607d805719a9117e06f8047198d11760318bf8879303bc2504367810a0d9a052c07f0149028603f80a0870b01845f341c980c207221b4c08506d10db6042836c86df17bc29441cf80c2073a0e6c0610399072e03081ca841f020c107420981060822105c08304150d360418bee866317c422f432f8bde14b2196c5f108c10cae2f88462865317c422e432180c60caa098c05f026101ce02e8072813f01fc04f409d80fe0272051c07f014504be02f812e863317bc29542b58bde14ba155c5ef0a4d0a2e2df828a851f16fc14742518b7a179a125c5bd0bd50536040814c829702040a5422d8be211920ffc063065907ce031832e8313018c1944039869600e20b4c5d50bc9050e2df8c20827f0bfc60c413580963032096c06117c1039601b8a1c81a300dc50940cf8286080a066c78500d102ee25e8032811b14cc2fe406f80be04b2036c063066101ae0ed8a4280cb0a5445640398b56167c26785f305be17cc65682db00da03a401c8083194a07fc12c806e807301b42f9859f0b560a8416d8cad197a169c05d8171011a033c01c806b00ca140402280d104ce0332068c5f10bde034407285ef0276225c44d40e58bde17cc4e340cd81d201ca01cc0cf197a05c407485f305b632b42f780391a020334616877e807317c42d3859f0bde099c0f6803909f2011457f844d01a3152c2a189f4819b32f406788ab02e203a4656807d0be217bc6808c2d112a1df42268ab1151a2afc520823f019a32ea05dc59f0b560a84656813501d2011c2f98ce305b502362cf85ab054232b465e85f10b4e17e40b8808d00d60194280804508ea144c5518a81146e2ae40ab84d30ef6224c07e834f071a223a046ccbd02e201b407485f305b632b42fc808d14ca29dc5358475145e03941c68a75095212441ba89b5111a07ec61688fd04b23402046ccbd02e201b407485f305b632b42f885ef011a030c05d8a8d150211342898779156a30b42ad82671a0102ee0b880e90be217cc05d844d0ef21efc0ab8c2d146e34040fd82590f3902ee06185ef157e05a41288a40811b32f4455806d01d232b403e80c70726023453f8a8d150228c402c823f089a144c55a80e5077203445458a8701760dd417a863306a602c634486a8811b01b42f9859f05b632b414885a7011a02c413381ed007213e402285410a9502c6656806d01d232f40b885f10bf217cc0588d01185a22240fd823510d902c62f88aa3146e055c43281d51525023607480c7072632f445585f305b601f4226834f15622afc0b48a4100b208fc0728157019a332443180350161))) (q (q (ReplayFast.packedGroup 6 0x16ac38942278a6a1e5c03b807b0e2a08a41688775059a1e9429987a70f5e089c03e837b0d5a16ac33486230e26130c2b4858b09620ef41e2876b0f5619bc0c987b7095a10c42f147158a661e9c2fc8715078615a253ec4b113dd19be283890a844f1e1c11387b10a6a14cc53e87970f5e1e9c33781b10c460c44264422794fe1bf42fc8a7f0dee188c11387970a761ebc3d38a81896627ba113c78700ee01ec1134a7f8e0a1eba53ec07700f614d43cb82278f5e06c41134a7b852a29da53cc5b1054129de0ce81d5037528360d08a0c94eb0b1c3fc4a73862a131a538c2d111dd1f4e3e8843f0fa529be2ef841f054129b620c8c6a88af31d43b840df8212115a023c0df008d29ae25d803294d3170c5f285fe94cf0bdc22e4a65887a317a1a9c2f306e60d4a531c2c505bd298627086b294bf068c1054a5d81ce01ca52dc0d300d129661d984590909295e42f886b036221fa52ac2070461169e2d085990b4e16b40f48c630395294e027809c94a3012c6054a4f81d228ca510c4d3144115ae062856b0ab529261f383f689ff067427f47338e66126a523c459029929160bc80d90c11290e14882d6948330941924a3f8c9e1b3c23c4a398a86135251ac54310d128b606a81db0476183c304861b000601a2446c1a105191bfe11f86fe855b075c15645158a2a19da3ddc5390bf913fe0e98a2e81cb008400b85bf023500e601c80e482471a5c5168c23149a002c09144fb89fe168427d476986c20aaa3b1c53b01360e42353c17d1119109e213876304a21a9c3dd47678962130a3b1c767084e1d8c3a681dd0ed11d8e28487628ed3109c0318061004a005c19d8341063a2f023b3c42700c6018402e8025002e1d6c3b185090a061d343b4831d0ece0c4c5968b2103b2134c594857316691ef6012801706391eee031805d17b60cec5a047638ec60f1c3b7478f87ca0fda3c5c5d914751e26062806300be121c52284848d4f03142eb8486884f28e4031806100be017452184270d4e2cfc5868b2516760a542008c5b0f751a9e51c85e91472290c02f8063084e031405f85d50bb217b435387890a120f7c5208a350f791e263c587890f1e0c8c51f46a7818a02fc03081dd03ca2f143538bbe948b0fb42154a43818a1ddc24341298386329c0944a418996031405f806300c20f7c2ae8bc517b2134c5ee4a39886228e251ac06100be28d251fc06300c2017c5c38295178528f62ec8250822f045c1474a3b80c2017c13d82a094731d8c3b3875b146f277c3944a35978a0a545c44a3383da01ca518c1e7198e00740e44a2f84760a32512c415025d288e0ce8a21848606f250fc04b00e1287660f8320943712dc15a4a178182157a22bc45718d9285663181c8942711340a240fb82fa03ec0944a1181c205ac04e4a0f87de0c1c2d94a0d847e070a361c35b0d85282e0ca83d3095128260b8817501fe31b2503c3b50a3e0c1c1b44a0586960cb20c8c3d3032212a2501c4a10b2e145a500c061039600a406349fd8be617f24fdc5df0b6527de18989f58966130a4f7c31109851e8e23587a30b1e163428b86f50bfd1e8e23587a3137127b62e185e293bf10ec4eac3130ee5270616889c0938f05c40b7804d0141271625884c306ee270e2d586e6938302244dfc4a10aea0df24dec5df084926ee2a084b30ef71dec28b49b988d6113a119c53b013608ca4dac2450acd246e2a384d69233188c386491183621322487c3c30ac9242e2ea8250921309c417649058782125247ec4430eed23c65f1860091a3021403f802b003214cc46848d58bca0fda469c53f0c01234618e838e917f01fc0418261117d232e03f80811195233e5be81571691233626785f702cd232e0c98170919312cc26248c787ce0fe2461c08102e1136626c85b29183128430c8564917f14e411948bd8942153426148ab83621e6a454cc090c01229e2338c1488a311ac22848a5810a02041f6832a914718ac3a248a18ef20fda44dc1a30395226646383111185225e2a386170e8621a20d4c1a9035616ca44ac5b303560b12449cbdf087211a434186d7092d0b661ce82f5064a0b641ac4891893e121a447c3a105ea134c192488d81f61822445c11f13e5222603e839f0c1d21b6161814a90d3172c300486781da031a432c3b903e50a26144872290c70fb439344c78966131a430c263018e0204162485786ea0dcc5a848558ace206630c872a902b03bc0708b56902713cc0e7442d986210b4408c53306dd03de07b80fb1689182602b86088fcb12e42ee85b28fb303042ad47cb84be14ec3e4c09504651f1e06081cb003a331a3e2c56304a91f0e20783b703e51df61d8877c8f8305e467e812685af0b0c16b47bf858608223d1c5e70e921b2c2cb85410a2e162c2ff47a1813605d23cec79d05d91e7e1e38c388f3b03f4256479b896213123c1c3e50f051e46219878d88e20ae43c2c4970bd61d223c1c43305720fe435d8744823f0fb41984119823e006c08c47818a8218023bfc5310bf91df617f83208ef7130c18fc6230ded0c5e18b801f063d0e061c083d88ef3179426647778bae17a23b9c2770dc2130c2c783f68eb317c42fe474b8bde17f23a0c27d05151cfe0a481728a3731742a5851a8e7b177c217473b89421ce62cb851c8e6b081c162473188621292397c5410a351cb61b083288e53) (ReplayFast.packedGroup 6 0x2ace4fe859d0b2a1f2402f806115792a8e5558958953309841184a038966280a3e4c08b0f92031a549c2c315812a462ea85009513030459a4a838bb61402504c47318350ace37b862313e9011654c804501360acc5048c6d159605ca504c02d041d24f60c98a0892731a0c39447a1855222d23b1c13b129d11d60168c6c8567011454c8474804b0094159472f84b208da2c8c13308a5125e24b83f9030604343d0447583ea0d2c2c888090ec61cbc31a84750e1625cc49c89788e5f1474259872f13451d8e4c589910e5e24e42a5870888eb0f9c04d834b0dee1bec35d85e708a604cc0b9810d07f60c2c3b183a908e924e62a089bb0aca0c2c1de8762854b25ec4a482a5124524c655989508e3f046c0b945918be607d41a58659101216444b9896f12f612cc28e86f70b2e188c3a3871f12e20f443b1830b13e91c7e2358c608b2317cc32c834b0b220f443b184a5061610c4551872513da2b644d245918be6196404d834b0b221b2c09d88028d972694365899c8b2317cc32c834b1316264c4c484b3087a2c8223ac9f302e60af6017801f02350ace06289f282770f9c57586c90d061aec36b871e808b2a642c882bd0276181c49c8a7f0bea24f40fa834b15262a241f384b30a3a1bec2cb85e708a624c443882b308ea15042e180450cb22952498c34b127207d453f8a890966147437d85e708a61bdc35d83e702b62cfa09dc939150629fc49e81f506962a4c54484b30a3a1bec2f38453126204ec5488872926324c4548caeb0e0e0f44548493992720b2c43d4b418886175c2124b3f86260fea59dc1d509ad25062f286e6927b0ed459a42bd8b222a640fa834b152616ec62e86c512822a2c15e893d131604ec43f49419282263c441813b08a52cd6107803113e52be64b78af912ed2ca644082cf12a52bce579887a9587150c63a4a9d81de0f7a2c8caf1153a2a64618834b0b212ae644382cf12b116460fa85f30bfa16d42ca8beb15862ae42c88979167e25ea2c8cbeb16522cd44438b3b0b212cd65f58b35167f1cbc59dc5410b862ad259ac99307ce1cbc37b86fb0d76179c229844f02b611cc1fc8b0d130d2ca64c8888513460f9c259851d0dee1bec35d85e708a6113c0ad847307f22614586c43108492b0e4d7898f110625dc2e183e7164a2b0c2f1872504ee1a0c5864b25886210dc21289829643147437b86698cd227b2586c45302b60fe2365c6cb15d5283e50789f2960712c445e4b0197e62baa57fc70b0ac92bee1e3856495f325e43d1897095ef11ac62c4af3859e2532578c5bd13f92bbe2ea84f695db15042a389a8953b2a6454e4aeb87ce26e2574c94f12b22b6e1f389b9087a2b6a573c033050e2b961f885b292530a9c4944ae395b6114a568c98f133226bc1f3843d137231241fb4a9d95a20d2c0fa8a9c863f12cc18f84c295c30fc4095873c95b7170c56d4adf88d6061462c4adb988e178a54eca9d1012201456cc4b30a3a2b5e37b8ad58c4627da449c87712e225ec4b6818511252b4e15488b8953b2a7c54e473987a21342365c4b30e721b2a568c08504c22b344f9802505f22b4464e839095a309845668085012a031a566c3cd155b0ed42c14a99955a2a620c8c19104c52b2e107801d02352ab6565835b06be026c11b8acd0136098c10780f1003a2ab2566c023041d193632682e8863f0c7c28e4acb82922fac1984a698a8229a255cca8b1572146a564cbf506612b1e1898c3695332a645604ac38c2e2a92560c3310b361d6255fc54118e92af615082dc957722141678956957315044d14ab78572260a55ac5970e8e18020b0c94f10e6252c3c181610f212ace152892a956316dc2dd897a955b0c741c847c180ae1f02399c1850e652aae30b87038e4a27b2303c8850596250a15ec4cf0942181c2cb82bc8b8b1c0c2e24aa9863e1312553c2a70fe92a9639285e2954709dc31a83f70b1e1472550c951059e21fa54fc877059e252254ec97312ee2a6e2dc8a8a92ab220c167895495330b0c54a4a978346083a54ac20f005a052a548c93b132a21f45488998952725cc43b893512ee2a462dc84b305961cea547c80d151b1fe415287f4951712cc39d45918e5e221215ec51d0b2212cc15e893c951324f4165887e950f10f4219898695070b3c163887094ff2504165888294ab221c1658944947325644aa895113da12cc381851c942710f440649c58b9628e2032c1dd00c91f1618889c48f6f03743e247b381b2333a369c1810da501ae11d806a8f6314d452a47a38a821e8a3cbc17f142518c602d863086a70e541a9408f81d2023a2d3c4dd0b4d029629c85310a6e1dd405280c1014602843d3801f06d9029629c85310a6e1dd412983690f4e007c05247758f2e1dd23d7c4b50a391eae0a4832c8f4f05243d2c3310b620b123cbc0c1041600c41b4477581421dae00e820a8e0b12d439d465d876e1972113c3c5092901de113876b0f2e01dc3d385330f5e1ec42dc870509661bdc2a587a480ef1dac3cb87750f66089c3d7831100fa01dc1e183790d5a188c2d585b90992087c266476b80fa01dc29a853b0ed51e9631184c5043e31723bac07d00ee1dd2113c07d00ee089c3d987758a6214dc3b5c7b10f4e1ebc38286fb0e2b16ac188837a844f089c3d88a7f044e1ec431a870b0a82159a113c5330f4e1ebc18882268453)) (q (ReplayFast.packedGroup 6 0x14e41a5876b0222220c29b85391565059e27f8b4a8223043c29c85370ed60d2c0b381110b0a0c5418f85ab0de2087410c8ad88b570c5437b86fb0c4616ac539822306f516161a5845b0a6e21d4168885d189625aa088c96310fe0b4404485bb0221116e2c285b508b622040fb85970e8e28222dac5bb0a6e21d41688aca8b0b16ec4cf87ad10fd116e168831e85d30b3418f4167821e14e429b876b0696239c46e85b509660c54174860d0ef6043c29c834b0a6e21ac47384b30f4e236c2e7829108b614fc0b3445b8a72239c29b88dd0966183418a86110be60d2c27d8a5f0f4a116c3d48585077a0ddc56a86ac8f5314e4473853711ba0c542fd8267142a176c470843715dd1e9e47388dd059e2c323bdc90b11dd1dae3b587a68b6b14dc29c85fb0be60d2c47388dd11ae12cc18a827f05d2177430685b5076a281c1b483050b6516d616a85b48c1b0c5428188ef087e2bba2dac5dd0a6e184429c84f709f60c1c0e2836901820ea4136858485d314e447384b319021dea087c10f0c1a16d443b410f8c1a043c1ad8a990be6228432c83d1094a10c4254808506960ba43d48a8b12910ba616788df12ee25cc4bd84b305d227b439286e10c6a23240fb81b112ea141445a48a18be619641a58a99021e1834450835b010a237c3d4897712e6252455882d111a6280a450c2cf12e225ec558844115551e562388c1a8e3f177415046a38b762282306c60d0f2a16d435146fd933a0ae44c3460d8f2a17cc3068ac9110518363ca810f0e3e0f4425284310dfa183238fc5f31592183443e843d0dfb2b8c4fb460d8b6a21fa174c1830afe161c29f82450a2e1bf430682e88127024c38f4795821e2a643ca4a8b9416031a542c2670b0529c61e884a89387310c17647958be61e5447582d11357217455e48978bb207e23cac89709660d6c1a586f905a22c943ca8ad70a2d1e56042879511a7310c29f8c9d0b05225e2f988e705a219644d2885d8b762e223e4c54713551c1638286f98b761be21bcc54d13e9043e54987a7021e21dc087837912ed1c5638a84cc8f5b0b441864379821e2a641a587ad11be256c4b9897b05a202242dc8a03099a14fc2a385ab12ea0de42818c528f5b16dc46f895b12e60b44259871d95821cda087ca930f4e2a64087871c8eeb10c40b4471d90d60d2c2fb88828d472bc444345f790ea21fc18f887510fe0c5425987c9099f130c10e89c2863f0c542dd84cd0e6e2a2c2d5862306f6086c539410f9532043c2dd834b12ce23ac168808902210c36250859703ed07e6284825083ef12d42a3851682cb16ec0b284b30e3a0c540b182d114e2235c2e781670a7e151c3bc88e882cb2694473892b05a2225c2e78617133e1d0c469877882c712cc45e410f821e2a642f987050b760d2c26685ab0cb226944b588ef062a02241bd4111899a16ac187837a821f2a4c3088a9906960c7c35189fd0f4a04cc08784b30e3a0c5458685c302220dec1bb8163077a05940b3cafd0c01059629f858305d60c5c542411195be1ab2087c07b0b76258c47387ad0b860b440fb81f90112306c26784cd0c2e17dc2d5874302ca059c1bd83790c0205ec06d8111021e0c341cd885c8d471a8c3ba8b0d164b0b4416788da961b0c5425985bb11792b7e31184c28eeb1a8c38ec5bb11ba0b4437ccad50e6d1a8e0a985bb069625444b188e71542022426784cd0bee16ac1bc83bd0d4604cc08f8981086e2aaa351c6f902ca1c744ca431f93fa0c7c2cd859505a216ec3518b0d15551dae56f876b0eea2c92564c14915911c1632c8a708a37146c39d8a8b0a7e12bc382877913492ace47582d115650c7e473831f11b92c960a4871e956716ec5594adf805a082a559c8eb1342259c18a8089099a16ac1bd4a998be6196456f8977156616d456f8a9315322a7c558895b09421534540897295bf2a4c5598adf0b6a2a644aa8b870c2227f42ca85bb135e2c945554adf956616d45498b870c222b7c4fe8595110e2cd42188437084a21e24dec9bd05b92b7e5598a9315322e1c3088adf05ba256459f8431086e26f44a54adf95662a4c16785bb06962b7c5c4c43f15552e1e2d8845b05892b7e2dd89a512d6133418a85ab15be0dea59ac87f166a21d259fc951128e2cd62598b21862a2bbe2618ae397da27b256fc08704692b6653989c393860dea381c7730e052b2e4b189650a8e280a556c3a915592b0631189ee8f8b0f043e24abd8cb226ba551c3a906d128262a388688e0b2684382899e8ef3140c57743fd8ef20ff2449c3150f1d1f2643a887f063f0c5418f46a38b762a2c39d86171302162c39284370bc51a2e2f9827f0fc9184617f83b106d116d60a483310b3627f20c2c14d0d4505860228ab3153200942f98085069619640b083d1095212944fe8183086216d42ce82c502661f241da8583048a184454f81848c2318440c2464d988e114a0c2c64d154505860228161058a16744fe41618be619640228ab3153230c41a58133029a0b74570816112de224c4a44161808a0d2c2dd8161129e21f44ce898912fe0b3c2e18a0882c316ec5438231048a08d40438161030a184655c8ae315e5061634585c3030a21ec2358c1a830b061437c861105d11a2e4438adf132505862dd894d129611ac2e6816118351846308868a95670214022835b15322aca4ffc4b313fd) (ReplayFast.packedGroup 6 0x321a136c47308d627aa119c46b02c3170c0b0421d92a60b3447441f791ca0b344a7419184160b120c2cbed0bc5043e29b89fc808716dc5554025808600944bb40f98a6e1962012c02501f214dc57840f9804a010c0878c310696094c1b683b5060e1de407c41418b7a17cc13f85d90b6503e64b9895b12ea07dc18882b2813b25bc4b8814112e9009607c8537004a010c087834b156225ec4b98185013a237c4b884410dee2aaa0c2c53704c2061207cc0250086043c618834b04a60db41d483b500620c1c16a80f8828311ac0a640f982ba25bc558897b12e6170c259858510ee3224491897108d605344ba81410bb603e44b6415d8a721c1a0adc25d046d03e61f48045887203e2012c04312e6010c4bd810f02b601144a4834b032214dc25484a5086208744ba823302ba0092119c537008625241da857f0a0a1e8210ec5c503ed06462598043021e056c022897b12b61294218831115dd056e0218971021e25bc235897b0b862524558834b029a25d40ad815d11be05861668c1a82bb010c29c818504ba1e820adc10f008625bc23585f304a60db44ad83a9060a0a9413f87e507822bd20a6c1f70dea133209dc31306f1047646a86e682232c9443582cd10e503e62348bdf0d92189c31580a58526101a021c10f1862010c29b825306da0ed4182830705f2029407c8779168204444c789a1134e260c189847306462f3a088c10f0086029407c853704a60db41d48c31060e0ed43bc834b0a6e14e409d81111912116a07cc8090696043c61880430a7214dc129836d0062082c1d480a5094a17ec182802f01f2322416a814d00de0b142d2842f088d03e60ad813a814b010c087853704a60db418383b518620d2c0528779023a043c021853706da0c1c12983b5186202943bc83a9069603e2088c8e3022223a209dc5bb0c2204444a988e9133e0ba44b240a5821e010c29b834b014a2684568831512cd02961a5810f008614e4052853706da0be409d415b8d160b720a0c4f70a0214140e4413b827605044ce896b11de264c365846b062a0c7c10c8bb0828312cc0a0860d15b6258418a831f0b561bc410c821d16d905064728adb11c504ee4ca837b134904764d0899912ce1f144d3404380862022089c3130d4504462a385cb02ba1d0c300404395e2010a07cc0f902221b7c4fb41118d8a152c08840f9932a258c4c5899f08d60f042a38bdc813b0114644815a808b0ea428d4043808604ec08e810f18620d2c02283d109521294218802501820ed4556857f0b76027444388ef134a064c4ac826d059a14143e48a02813b03e44004025804a02144f984d1003e03844fe8a11013a16740c882c481f3170c2dd85f30b062aac4f687250bfa1a0c31a815d0b3a16542cc845302660b140fa8a5f05d628e43788501059a2452022c04302760474087834b04a60db406083a9005e007c050804501f2221c47789a512d612a4174819312b103e607c84a5023610c40b989ed0266193207cc5f710d5011643d8c890465010e09d811d021e01141a58253075212942188043134a264c4b583e70b21010e0b083e7056227b439282770d060fe41fb844f08a603e402184770282044c3224161931612cc39883fa808b01140b0809b0469057625a83e70b761a0c31a871908a605743d7430d929e239418689968c232534471898d061b0b3418644cd8a8e172c2ff442587ce1a8a09dc10f027610942664437862a1dca212c34b084a264c4ce8aeb08d6179c16a874918ae24ba212cc310696184437c86fb15b623945fb89fd0b2a1bdc2188437084a25fa37dc98911c610f437bc4b313da1c943708635098a086437846118696262c56d89948c1b26244af843d1641164618a837986f21af41fb44cd8276043c1a584cd15d216ec2c888ef133a0b34580459187ce16ec2e18adb132a239425982cd0e76317438b81f50d8a09d42c844cd8b7626244c9894d11c610f41668aaa892f0b342664233931625344af82e911c504ee087813b04c22ab4129818582c20114119413b821e0d2c0c281610276264c4ce83e715d611ac36486830d761b5c50984968277043c1a58161008a026c119825d0c1a04ec56987628c1b253415488b6830b30c41a5836d060a18344d2896b132626741f38185086226f4543460d900610f41bd84b315b60fee590895e86f72b6c4c54185862a0fdc35e85750b2e0dec378808703ea08d208ec185023a043c1fd81530b760d2c4c788eb15660b440ad8c5d13321b14575451b87a2094a1fdc11d0be6054c4aa89aa830b043c0a9816104a60ea41da8707023a25541a585bb131e259c4d083e7062a1cdc62e84a10d761b142ba83fb08a605641bd415d83ea05720adc3d102b612a41758acc82cb038404e415b93e6007c39c8a0b013904760a9810f0be6183408e81610e0a201208ec15318620d2c129836d07520ed4017801f060e04740ad870705aa05920adc15304a603041b6801f013e0be401785bb0696056c550836d005e30c41a5818503ea146a306c8050b6b0c4c21f87028b231644162415d826609d4162415b82b607d40c2415b82a61bc454d86fb15e60b3c2f38453128e056c0ae831516a104460fb898d15d6265a087c10f0a7214dc3b5811111be256c43b82d1011225cc2dc853712b60d2c38a4585896616e446f895b05a21c72088c10f0a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x8644414163802a20ea022c34f0089044e4788708802b00540a18802813b00b42344015802a02740a182d50be6044c0d740158286202408985b9028600542f984a10a9a05bc407836d02c60c4c4bc80f912b505be4fb896e822702740b78483002a02742f98143022615fc0d980f9101216e430b874304461334625898c844716e41b6879512b906ce16a85cd0b72185c3a185ff101216e42a084d0802b027416a85f302860a1c00a81af931611ac4d0892b035e268c07c8774835f173c2a0879e829b10ec3d24015850e050c00a80770ef21ff41bc822280ef11ac4004015850e02740a681430be603e42638015135a1ddc21887a512ed00560a185f301f2131c16a80150cde2bb40d780770ec6237a0d7c1af132101de2f684d7124500560a185f301f2131c2de89fd00ee0b541708153056200542e281b30a8217b421388ae836717cc07c81af86f225e200ac4b30bea238c3c982d311ae23b444e85cf0f461c5417483510e8606bc0d9801507d609e438c45ed8a821c543a38619042917164938991116e173c0d882e8898f11ac30089910a82135c4b744278362232448c8214850f02740a6816f8286175c2de8149114a218c1f6846708fe0cac3d78427050e32640b783688933283c1c5414d829a120e0a18804829b02740898483029a050c2e2880905aa11ac2e68499098e17b4301c7d70bcf06c43f1449988d6126401285e68bdb1c8428481830bda10c42fbc7850c05179e5dd834f0ff517160a18809029a050c04e85f301f20b5424c84c7898e150457688ed036219bc45d44c78b9a11ac2ff87430c6a220c10c87e2893311ac16a85cd10160ba62a085ff159e23220a6c113013a17cc0a1857f131e0ba44c880f911c6257c625898d099a05342a387430e921b8431a85eb1156220c45b82190e42131c0c18373093110ce4be896f12be10cc44944978572315c4d942e98afe150445987470c322bea089c09d029219340a185ad0b6218341628191004615d452f81f50292050c2f98c3f01f2098c1ad87ab08ce304c1db8a910226087e4c1897703331e44159878282272bb444186f50c0902760cc821f013a044c41f882705d216ec41942e986da213a089c77b02260b3447f89170d7a240a089c76b1399027610f81990b72050c174809d02260db4404411392ce16e408985f6813b02742e242e98332087c0a182e912bd044e1f3843b0225087e2f980f9043e214410f8199103620fc419884f0a82125c16687ec892f16ec398421f833217cc07c821f108a050c40f87a10fe211ac2dc82cd092e185c2f3874308a2315c099873904fe24b23d0c5f301f220e210fc143043e23ac3d0846b11b5203e2dc86170e861fa210fc7a10286087c2dc82cd0c2e1d0c3f4846b0c2e1d0c62b8c5d0d8a20dc22881330e7209fc40747e988d622823d0c1990fd2087c0cc85b9059a20bc250854d13ee210a398c46b0e61087e0cc87a1103a066446a846b0b72150410f87318c2e1d0c302421f8332235423585410e6208562598567042a087c554888291b715043988afa91ab27444e588d38a82135a459c2b913ce22862a08604912b16e40b145cd8b9a173c49244d198121342443cab5110712cc28c487f825e0a820ccc5bd0292066443f85d710c60fb423f832b0f5e0da413e828702df007c0b7487f8c9a16c44394199829216f40cc85d707da1ebc43dc27f05b91ebe2f98895032106660a487af0b62064400e83f502860662326c1490e4e193419548738292050c39c47958b9a1e5240cc78311c11ebe0a4832b0e4e0d6c24347ad83621f5a3d4c31314911e8647d87a111e91e9e48c85688ec723ac47183e70ec6239a3d2c3c7146d1e8647b837911f1135e1e389df15fd0de621d831307ce0de20dcc1b909ad1ce639c81908ef7273c166890c8ef3263c4b3873b12ed1dd64b989630e76262a111c313087616e4471895f0782125436b86e10c26185c539822306f91dae4e486bd13a516a637385a906911d8e21d813a8e0b0c0403646bb8b7227fa2c4c941099115d600e802d02dd109640c856887f30fbc2d9430d88d60f9c13e843d061a1d14630430d8d760fe4086828a85d315d44cc8971131207dc187834f0b763174212830d17c6152c21882e902d2266a2bac801013b0dc42ba8977069e17dc1e08af9013a16243ba87048aeb10ec2ba416f823605ba39dc30f078210ec62a8a4882e7013c0b94739803a00b40cc47318e122f8c3024729859a256238ac5410b9e17fa383c3b306d117de4ad88df0bee25222bac3e7061e0f042ba8a49069e09dc30087288e0b11ac49c89b88d7b0f9c1a7843b0aeb0c3c1e083f706ee15d435e416f82de05cc07080a088a30f9c22846fb80be018415046f792b20b3447746cb864e2a0a0ccc11b03311a2e220843f12e11a0e426843b107519361d984868c23008c063460d810200a40c8460188d6263a2fbc2cd06d9171646e82cd128d164647082cd129516162e485c7124915fe238846b12f90db61a7836c8a3722cc166889c89a30ae44c2447781c609c2234c14703210a1614282870065116e040807f02e506660b7817301c20662229c2f906d1101e02b8a4a85d30d3c17443fb8a8615921e8c4fd09f20dee1dc818886db3174362846b1372163460d42e98a82145c2c58600856704340c1816e854b0c8c4e24293847a) (q (ReplayFast.packedGroup 6 0x174c0dc46fd8a02285414b85b288ab103c09f4305860a11544f941fb859207ea37ac7731549101620280328de3078c0f286cb8f4e1322364c30f0e051b1e1f6830c8a2b14545dc839b176d14561cb83a5177906d606a8239033e00ec10981e1049a14540da418b8922062a2fac57b03c217d2362c22f04dd1af64fb843f03091ae61dd855a8d4f09a40e58369896e0da2340c5510d9919f60af815516c5196e1d581f28c2f16ec30b46578cae05640aa8b6a8caf2d940af8b8e8c5718ac5a5464d8ab619f42ae415796f6055c5c0462b96f2055c5bf462796a20cd45a9457b807615ea308c1db089d183616184be8c030cf45c145ff89c6072a2fac913049915ee0f08068870717f41c1857b01e20f72229c3a908a517b63a082de8b9f08f46428450819f2d3c5a480cf1699173629b85330fb117160bc86c71935170603d82390426321a2d5c23904a9168607580728b3714d432c4597834607222c2c101025d1606024811a8aff003c009828c892b0e9c1cd84948aeb1a040f745678a7208c2198c36106550c1e2d6833106560c1c38342258b7e08922a9c5ef0a6619622a5c5410126232228ec3c3062214662b28919098513e65568553055513c62c9874683eb165c0fa44d1852a1ae2065c0eb00ba032a267c101148d13360c08656898f148c2ad44b9896e116a24bccad0bf912362ef8a3a8907119c04e447f8c3226d223ac5af0b420a820fac88303ea08c2234c53904c2160222dc5350e21114611e87b680d70a54035424b8bae092a1b4c53106d1048e02b8122889f198c30f8069000a06f221cc0790d4d10ce12f80c68497110c125442b81e20bb2214c0ef0cb50e3e165861680ff01fc042838e884f04ac21582e90851101614482b287f3168c2d2810a87df064c39043eb89e216ca1f4c5dd09f90f4e0c782ec84f3014408d426d84da09e44f8437987de0c221b6c5df07f1087e406821f0ff1089613d87e483f707ec11243698aa20dba1a8c47504110be604282f8869f0eb4243419989f6066409f432787da27ea17cc2f900650c7e13082368407144c101430d860a0d9a174c3b706410b4e20186a6858b177414485b285730a8408285b28567177c572428985020a22154c417081a16ca144c28300650a1e1d683da84fb0164516427988e227a213ac5df07e20a0c2d9423387d211cc202421f85521f5a10cc46b0e7506ce29a874a835f10fc3f3410f804e043a0d5c4350ffd06662ed84f882c7052419541618a8221544f6410f8032046c22d40938dc22bfa03bc0c109110116188891080470f4c1e580c6802b00544238015004609f44024023802a20140118045035601da022c015100a011403bc01502c620fc1868832808b00540a4814312e606644c0402382c60054022809302c60054011807712a216dc4738233131501de03b810f0b6e0584235883e821f240c186890c804717cc0a483ed05ba008c0c882c50bbe16fc0d44093802a058c0a185b711ce25444c0847102c101de4e6830d139d011613f827d1261005600a809304fa200a00ac093002a09f4404401582c6110400a8163012609f403b809c802b00540b1886308ce110404e4015812616c4326816304fe09f42ce8275002a06cc2bf81af11c629a4022810f11d906be2bf8585043205bc022810f101501162c28045124624841a78ada808b12cc2dc804507ce06ba10cc4b30b7225bc4be816f07ca2644246810f0bca10ca052c4b914d5024e617880302c61104049816308d6027614489ec808b25b44ad83e90089024e0a18093013a06ac400409d8126058c0a1809d0afe0b544c784b312de25f41f282190b8616e449384970e861d1438c8627014902760b1814302920b140a481f5002a02740d9c439150e25b204ec21f13da1c94391863517c61bc4630834b08ce0cb2049c1b302862004011c09d02920fb44318191065611fc00e802300620da40498860843310e421e89dc8367050c4008163028605240d988e111be10e43c682b3103106ce0a482c503ea06cc2dc8617094230543a1859708ce2adc50286f083670b342c88199129106ae3068149035606420b1c01510a600540b181431339058e0a1801502c623ba0d7c8a318ad06ae0a4803110c60fb423f832b0c2230fc1b441638356058c0a181b304fe167413a85b1002a16e44d7892f0966173c0d7899307ce11ac31586c90e8a113c3f4834f1362043c4b541af802a26bc25981490c9a1c9c195847f069608644b58315035e0c7a10cc7b50f7232620d9c1ab02c6050c00a81b305aa0054497899308d6315c3a1827714261ea20d9c9af096605240c8860d0aea052416a892f058a07d461f861106b60cac3d5859b08ce043c0d989b0835700543f98219002a058c0a181ab04ea09fc4d789930b721ca41f384b30e2e173c49741ab802a216400a81430e52086413c896b002a058c0a182190e5216e462e86c5035604cc2288992835700540a18219013a1834162819114be06aa13cc5b906da264a0d5c4b30b721ca462e854b058a07d428c853f0c2e1d0c15c81ab003a2824049861104f211ac60d85c10dfa088c3e4427993f21b2c4f44223864e140210cc87b10e505be2a0816e842b0fbc3f241b38a821c5437a851882df16e40b7861718ba27fc385854b0ace084c44141af8b56133c28e416f842a1c2c37086351192) (ReplayFast.packedGroup 6 0x372065c19d144229dc0df8b5f04760ebc3ec8b4e817b03ec0758041168e05e405e8c73198e032c5a8801d16b60bc40e58403099606da1a7c041168e05e40e881d503be02f45ae8b4b169e019c0748a31198e2d443a58291003a0bc40e584cb026a2d5c0658b5b080606de5208126826b019c3d140dd96b612741a740a78802029a020cb5d01ba2d4c24f8b5f00820ebc3d48b5681cf1e945ab40dd81ba0106073805d008104a604280c681bb03745a581eb09ce1f1a06ec3b107560edc1c9805d01ce1a345af80dd0d322d3a06ec243169206740db805916aa01f45ad8b5703b203742b1813516a2215c09481bb0cbe199c48382b70a5629341a9846d18211a3653083b90056031a094c29101ce2d2c14a868d16850036005800d025113fe03d84ff1691210e6058b04907f0d14582483b82f2207e14d8b4283af067c11f81d70379192e06480e9160a03b45a3864b169605e401d80c1145628a441d8b53103e072c0e781d1052201a430d8637024e0a5c14e83ff0e0920ee0748b0501e220ce19d8b56903f00c406083208c9705e411f80648beb01bc5a142018472084c2fa864b04011a9e1d48b570c7f2d740f583048b5728ac514802d020e16ac2d982b30bb6073a2d5c0f5005e00b404083ff00c228ac51484eb0396073c0e88291103e2d34092863f0c2a1acc5a98ae118261a2450b80c90ac21a9c5a785ab105f2d1c413c7a51029207e14b81a30586083c2908327056631b240dc63710360a4440ec29b024e2d0a40dc12d1033138c5ae441d8a460cae195848886030b0c06f82df145628a414b829d060216cc27682e8826f0b0c06f8063076e098c0648a2b145204dc5a780e9160a1074407c065169510761a6825b0b2e226c2ee829709da16ca09bc2c301be0edc1318a2b145204dc5aa813f08b22a2420e8c6d0a4a313a09bc80f0586037c1db82630192015c5158a2900fa0e5463c80b1026e2d6432e840f16a2215c0c482f306aa00c416bc511041d04de0648057072a01f40a885270586020c2498137031a054c170886d152a0b5c00d802f096e0b12407c0570efa0ba43e18b55005e2d644368153026d1fb61ff82430fda29ec5a447ed8cc6308c14a81268fd300440de47e589ce1f1c19047d9899615742b98b5c8f93017407480c68f730a4414d846116851ede19d833d16ae12745ac40cf8a22033a1b5c23b047e2d3c1b58b4c8f6b0ebc24e84868f0b15ec5a445ab85ce16aa0b3c05b072a01f406d833306721eac5a88b5916b6019c5a785ff0b0a183c0b3458582f205dc5a18b45082216120b3c39500fa2d240b38b530f4a1e145a341678f86132c27381668f0b2d241ca807d0cea1e143d7ca1f0f451e162ff81d103d61e145a58b5f05ce13fc12a84cb0ac21a223d5c07d16ba0ccc5a88067169e17fc3d28b4701b60e5c02d817b0c1e1eac0608a508bff08e411d823d169a2d2c5af81a303d617fa3d5c7a5168e05ec03e833316a22d740338b4f0096036c1cb867500e207440f5878516922d2c5af819d05ce08ec5178255099615842ae47a981820ccc5288b508f1b0b9c0c640a783be029a3a5c3a30f1a2d6a053c0a716961d2c19e8b048e970ce45ab833516a231cc07dc1eb16b9029e11d829514ee198c6658c230c3603ec3a58125024e2d145a38003014e0604040806916b61e9458280cb16ad127e34c849f169d1a660f68a5c893f039c5288b51093e2d240e98b4b03d601ca0e9c1d309be134c34c8c8f14451e9e5278b4e893f0ffc24f8b4301ce04bc00d8bfd198e2d5c3c281ed169d127e1ff840108062d645ad849f08891e9619d8333160a04d45a847858f0a0c1619d8b04804b081c01283b306091e8e1998b508f4301ec446479f82f605e45ad8b43075a12742088486830f113c2938065030e2d0c0a9879f00f601e45a68b45020221b23cfc60f051a186c0028a5a8f2b01ec03e8b4d16aa0ea4131479383a62d22229c37f08a51e461d6805d01d6098c609808516ba15c435083dd0a66156a3c6c39d072e2d545ab808501950afe1bf8b50832308ec02c828d0576093c0cd81a10a5208445a6854f0f7e082428882bf032101ae0358b42899f060c0bc817716862d140ba84ce8f0b08f42b181d101ba07ac5a58b4909a6288c199890716a219e409a825505ce2d1a098c13100de104400d8b5906720cf45ab878397fa2c123bdc397074a2d5c5af8c13140e0f54274477983aa2d2226fc4d305e20e9419244d989be1362381c09102e91a0e3418b3306762f42341c333066e2cf2209c683087e1c0a205c413081616ca20cc419083a318a3bbc0d3030d1dd621185b28ed713cc432476394ea1fda3a5c1790802049a3a4c5bd0b7e087a399c2cf0e6516be2d7852114c51d16083814a8cf70214041867a8e830f1424d473b810a020c50d45a58b4a16bc27b4739919e2dda0accb67171605645be473182b22da2336c7310cda2c1c1098b0a8cdb085c10d8b14817b02f433641398c6204e43cb473196122c4c1108b268e5314e432c43f3805e0fcc0a5832a830b06144fa472787220e34185834b13750d6e1ad847d065112a623e84a88e470c544fa471986ba0aaa38bc1e30fad1c5649182a711691c4645c899503622392114c22906f91c260d888de8e0f10fc3fe44a78326129a381c4411061173e06e85ce8ba714d425b836e8373))) (q (q (ReplayFast.packedGroup 6 0x7240e88101168a01e4012808b014f079c56e408b804e00840638177168e0cec40a4025826a2d7c016808b004a20640e74025826a2d7c045881905060a4409a8b5f015e2d4c0128511011602e4054802f003600b45158a29039607443548b4f04722d34290852305360a742d98b551686042417a8b4504e62c145a487b9014e18e45ac82b7017a0c741aa885716ad09ce31e81e780762d2209ac025011600b429f8241047a2d345a781350416079c12fc6a90395079e36681c50a6214d436282d5041104d611e8b4f011600b4105802504822d34292823d169e14fc0578b53011602a40168a2b14520a44141829b053a16cc5a183f502122d140f384f704be2c14174813516ad097e19b8b5117f620ca0f3c1cb03a2079c5a48b05007618f2057c025011628ac51480af16aa09cc12f8b5e84e700bc016881309e6147c141827284bf009c01080af16aa0ec4063808b005a08f45a7825f0392099416e425f815e2d541d8802504822d34292802f145628a4141864a815f0094045802d069602bc141829b04be0acc5af8241047a2d345a782090a6a0aac2d38b5c85672d0c01784f3093e0fc42d5810a84e70acc24f425f856202bc148808b016a03d414d8b4304be2c1464d8639198a09cc1dc83b716be2d6c1208797169a0a2e1618b4484e7022c017802708722d7c279832084bf02bc045829b050600bc013825f16ae0d4c1d58b4d0586042c1f8818884bf02bc045829d050600bc12f8b5f09e61aca12fc08b047a0bec5a740af811600b43f681ce804b022c01680af16be08f45a7802504171aa40e44025811602bc5af8241169a2a5c1618b45005e009c010801b050a0ac407a829105362d0c08583f5004a2d4c5368c3116b62d543cb864519f61182012c02f004e008400d808b015e2d7c1208b4d152e0a14161829b02160fd416a823d169e297c145820b16aa27cc01280c10d4e09ca105c02f004e008400d808b015e2d7c1208b4d152e0a14161829b02160fc41fa8b4305222d1411e8b4f14be08bc07a834b04162d6c07e838d16ae0ccc61a8b508417113420186d30a92279a057c0af075e0ee41dd83b516ae2d4c09ccb5b16aa0cec20540af81160084013802d018e02bc1078b4d04722d3c40c855904d2072a057c0270042022c017801b145628a414280af0abe02ce27583ea815f00bc158808b01ea04141fa810907e22d0c4f98b4516aa157c26584f316a604e42448b5a81170084013802d1696090c11d823f16be2d3c5a680af0166082c045855a81672d2c11f8b4d01660b0c01780270042006c14280af04862d7c0168a2b1452148412f8b5b06d60fc4573842102150dae20e83f50911097e5a5823f169a090c5af852316aa144405982c3168a0ac411d8b4f004e02bc0108867168e0dac5ab80b9016a03d40178491089a1e5c32480b10a5a0d6423c82f507fe0dec5a940b3969608ec5a78027015e0084063823f169a00b4104825f05b502be0108b4b06d62d5c11f8b4d04762d3c1218b5f015203d40168a2b14520eec5ad80af05be32e416d820f05220a0c5a382e10a42124415c829f0b8a2d0a057c24316be0ed45aa83b916a60bd41dd8b5b00420dac5ab823f169a02cc05780f505620b0c5a287970c8a2d240ce84650076102e3d58b0486d7090c5af83af06d50d4e1a9823f1695069e1da851f111506963c88a2b145206940d3840b16b200c400e832101820d1458281eb198d1e4601881fe85fb2d1c0bc82fd19350bee5158a2906822d4417d833b068a2d4c5ae8b590b4e139c20581fe8b0b0d145ac42e981e228ca0cdcb4d0336080e1208202825301045a3816716aa0ecc0428129169e03a455785731696134c5af41298252093e0ef8b48825301045a38585169217fc2b084cb00822d1c0b38b55072e035c02d805d0252093c5a682e916be134c5a581eb11350ba62918a1682530ecc0944067811e2d4c0208b47075a03ac0338b590b0a12741ef8b5d0afa2d245a781df00822d1c2be8b4f01b215c45af823d074a2d242b080eb00b601741318b4d049f01ec109824e80cf2d740478b5305d22d3c033813685d32d2407583ad011e2d4c1748c7303a207ac5a5879100822d1c0ce805d1442241c33c866b8f46189e1318b4c85d3023c3134137866a2d42047c137003e2d745fe801f011e2d3c17f8b5500fa0bdc5a88b57072a0ba419f8b5885d317fc0208b4701b21f0c2c284e109ce2d7c5a5856300b2183c17381d90cd504de1748137108b2d2c3f6c4e716b910e611e8438826f0ba40208b470fda2d5c4228b5d09c22d7c1218779026d10e63e48b4e826f0ba426583b703120ffc20f8b4302f2035c3d08439169a04dc5a248458fda2d5c1cd87a916bd1fb61db8189083e1f643c8c79116bd1f660208b47168605e43f647a994c22d7206bc0d701b61ea23e3c4cb0ab91f061d18b53074e0e7c5af8b5505fe29823d9c0d901aa1ea65a3804116091e8e11c82130f651aa60f48b5c8d332d446028b5283e707cc5a9468d89ce072a343c1230f8201ec0078b4d064a132c44d464b85660622295c68716a1127e1dc806c88db09045af8239169e20643254353847209045a78b5f01e20ebc557434f83c62d220dfc0ed0d5106de19d8b5281bb300c1a08b5081972d740f48b4e817b0d3c0208b4702f202f45a580cb0cc6308c09383ff0806) (ReplayFast.packedGroup 6 0x2832098c0a916a602f45a584d300da2d0c0988295025504c60368b43017a2d2c14a80a916a60e94092412b81522d4c0368b4301ea008401380c901ae031c5ab83ad07522d6c3698b54817b00b405e812b0f66097c5a7412b80f201b45a1817d004a015c09980bd0256054461180a916a603d401681cf03960a44141863f0da213340858b5707fe10045ad83f516b20eb424e8480825702a45a9806d0042009c016839307462d6c0e780c70506042c1fa810587e201da05ec13301522d4c0368021004e00b405e810503920a44141810b07ea0fc409283930746031c03b8b5a824b01b45a1817d00f2009407a8c76820b04145a78133017a01b45a1817d00f202a45a98057004a20645af80fb074a2c1430781219692186c2bd4105805a082c03c806d168605f40128133017a015c0548b53020a2d5c1cb815118461ee2082c133017a01e40548b5300da2d0c0128021004e03c407e80c716b60e4c16940bd899602a45a9806d168603d40108027005a032406b87b3026a031c5ab8b4f017a0eb41d481e903922d6c5aa82910da502f61fc85a509ee16b408540a9817a02a4422410387562d5a080c06d052a2d0a054c06d16860a5405440bd81520a440368b43005a073c057c295169502a605483b716b601b45a1839303020eac5ab80d701ea00941d88b5500fa31da054c01b01522d5c3c180bd169e1ecc01783210996062401280af1846184442240bd81522d5c0138120815300bc0c480a916b6103c5ac808f107d02c65ad840f0b0902a606b802f0642132c0c483f107fe01b45a1802501ea28ac514818107321b4403c800d168a2d2c08380a8815f01b45a180f507fe0492045c3b707622d6c2268b5480db04045a2802f015e04c45a9806d02fe19945ad406d804e008405780c700da2d1c40a813916be06fc5a78563073602c4064808b169604045a2807902060642036c13916be02f4036410382622d4c057802f0d1d01b60808b4502ee02bc0988b53005e1a3c0458b4b00b204045a28079004a009c01080af018e03240a8864702622d4c0958b550162041408180f5005e28ac51486330f420a445a682df0562051422589f30a4a16cc2118b5d09ca01b2098c13916be02c40138021015e031c064808b169601640808b4500f2009407a84d3074a209c5a3817702a204c431986e5051a191c5ad829100260c942398651028904ae09c8b5f0742009c01080af018e03240458b4b00b204045a280790206009407a81a716a608b40958c3305be2d6c158817f19821e5a116c1a716a604e45af83a1069602c40138021015e031c064808b169604045a28105004a03d4017806d09960acc1958b5a834f04e45af808b1696134c16b41398162009c01080af018e03240458b4b00b204045a28079020a040c012802f145628a417d851106362d541818139034e16cc29085af169a0a4409581a108c6197c483886f056e2934102813d045904e605783030aba15845148a2b0202040c08282fb06362d5405880270042031c0648b45004a03d414f813905be0b7415882e118862d3c12a8677198a1e5c5ad842106d50c0e5148a2b0202040c08282fb06362d54265830305ae2d4a18dc51f0a4604e42d942fb815e04140818a2b1452157c26c8b5c85af02c40138021015e031c064808b169604045a2802501ea0e741598b5b026205dc417413180f218cc14881308567016403c817f0c660544148864705be0ac43cb422d8a2212dc1ac849f05ea2d4a058c027015e022c5a58793169e1f240584139853e298a057c08b16961de405740d982722d5a058c1dd160902be0458b4b01b202bc5a6839300b204045a28079004a08b45a983b707620ee45ad8b5516be05fc226851318f202c4159422d845a2d5c00d82d6845b03640578b4d072603040458b4b02022d14012802707561a441d68b5316be2d6c269817f0f4103660458101020a035c09a8b5707560eb41d48b53045a036458280d501a62d3c5a382eb0c160bce19e8b5881b32d1406b8b5707522d541d68b5b089a0eac5af8041168e03645a782f305d213ea179cb4b01ae2d5c1d58b5309a62102057c101168a02bc0bf817716b62d1c1db83ad01ce2d4a057c01b015e0ec41d48b5316ae0b5e06082f2815f04045a28079004a0e4c0458b4b00b205443238c79016202bc06080f5003600b45aa82d7041e0ac43cb8b5b076e0eb45a98b5705e70cec42142d796aa2d7c1c98079004a016463c80b1057614a428882b3089a2d6c1db83ad16a62d5c26982f50a9e0f0c1aa42b3872600bc00d835906ae0bcc1b8831b16a102be1c980f5005a0ee41dd83b516a62d6c5aa844d0f2e0bd405741a7945628a41598b5b07460e7c5a98b55093e069c3ba42b3945628a41598b53072e2d5c16b839d16a90b5e2ae83d507ae281c2d98421090d0ace20f849e826b008401380c901ae031c1d78b56817b040c080802f074e0e6c1d28b5b16ae2d4c619845c81170a6c04540b38f4a2d1a045c105020600b45158a29039e022c5a980a989da13d42d9408b820a040c01681cf039204045a28025011603ec58280b3015205fc5ad83ad106502ce06a80ca815f0d6415882d6815328a451580b301f62c145af83a500b6074403c80a6811700b40e4808b01f62c12045c0270042031c0648a2914560414081802d039e02cc5af83a500b6)) (q (ReplayFast.packedGroup 6 0x100c00e804b02462d4426f82f116960c940f584cb0d0e0a440e6405b81520ffc02d8b5700522d245af80f516b2105452785a103e22d4c5a781eb16a2074c5a540f580b62d5c075806716b603d45a48041168e0174247810107560ba45a781df01f6195430a866a8203016c5ab8b5317fa012c09b40fb8f661e3207ac041168e05ec0338b5a80b702a40208b4700b605ec5ad841f16a6059c2678b5480b7016c3d340a9801a04ba02dc0a90bfe01045a3805b16a60b9c5a380d7077a00340978415083e2d6c25583990eca1d8444f405b80822d1c0b38b55001a0ccc5a8805d00960be41cb805b01ae28ac51482e706722d6450f812f1692074420b840d0b8206a45a640a980822d1c0068491092602a2067cb5300822d1c0738b4b09a62d2451189070cf2033a073c0fb0f5d033e17384508197060440f40b996ba07a40d2868c81671f0c2c240ab969a2d3c11c807b10760a443d9829b168633a4173878507260a4430d861f0c6e149c093818d07fe122c237848716b502a65ac882916b501b619e83430d31017e3ec8b4a80b32d344368b44805300a45a78b5d0ae20ebc1de8059102a03ac58280a91696017c11d87b305220ab45a4405f969e2d1c5828b4b00be2d0c006806e80bf0a543164059969e15c41d7805900da031c0418b4d00be2d2c054c4e30ab901b65ac805d00c62c1419e8b5280bf07645ac8571075e02a403682e7168e010402f40a98f8e1bfa036c1d904761ecc4838679049a084c5a4405f960a0d0c19e8b5116a60bdc53040598ae20ebc1ef83dd169e12742518b5b168e1f040bd82e700da2d2c02c84cb00be156446880c680bf017402f806b80d62c12036cb4f0f6601842718a0104c615640e880ce80b30b9c3d980590476076427f8187169a2c14041805d018d00a65ae83af145628a401482e909c22c145a98337005b0e0c5a8402996ba0ebc3424027801a1a6a012c2eb1889004e6368b44801f2c1405580b70172004c00c80fd001d00660068029003200ac0428b5516ba0e745a984e11439004e030880e801f2d3c5a38b05001e2d2c1c98a2b1452004c243802514b22d541ce8b5309e6103c20c81cf039615745ac8897082500961c9848707fe02ac07b862f1846187c3c24013960a1274379868909e6138c3008b52801f02ac05b80b900c900360138021005e02a45a98013168a00341c983a3073a0e5c5ad8b5516ae11641b3802314b100360098b4500da2d0c01280f50042009c0068b5b019600b45af81050776031c0078b57102a08345a38a45169d003e0068b5b005a2d7c082800f019601b45a1802501ea02cc5a381790c1100b60068b5b00262d140548b53003600840738b4f041a2d5c01681d1067607f458240b381521e945a9402d801a2d6c0108013168a039c5a7820d16ae02a45a9802d1696134c00780cb00da2d0c01280bd02f202ca073c0a916a600b45a584d3001a2d6c00780cb00da2d0c0128021004e1e4c07380bc819700345ad800f01522d4c0368b43001a2d6c01080270196039e0bc8b470daa039a065c06d168600b45a5829500da2d0c1ff802501ea032c5af810518ed032e0168b4b01522d4c0368b4300ae009426980cb149a241c0e1819d1691032e0068b5b00262d14010802700fa2d541d9845900ee031a016c0cb160a004c5a28109005e006c0108027005a28ac51480fb0392072c16284dd16b9032e0548b53067600345ad800f00262d140548b5300da2d0c01280f50042009c0168b570daa0eb45a380c702f203ac58280cb07fe10045ac849d090211645aa807d03ce18ea065c00d16b6004c5a280a916a601b45a1802501ea182403e833716aa2d4422c8bfa801f008401380c901ae031c1d68b56801b00b40068b4b001e0a440e481010f66032a080c013168a003c14886eb169a01ec092400f801a2d2c0368b43030202a45a9840300262d140848107004a03d40168a2b14521334320881702021b4403d807d001e2d345aa83250586132c54b81cf0a4a0a742d94101805a1ecc0958b4f0996097a006c10101522d4c0948b5f09a601b45a181810806009407a812b001a1b42094c105026a04960368b43030202a45a98403004a03d43044105805a01ec03e8b4d16aa0414291820e8217134c3c980bc820b004c14540d98302019205ec6e50afe0c92009c0a916a601b45a18057004a01e40be80bd169605445a781290f66132c06c8b5b08060e8c63c8817064a004c178828d16a207440ed8a1f160903660138151169e008406c80c7025204c45af80bd169601b409983f901522d4c5a1802f003604141ce83970e962d545ab8815160a1dec5a384fd0c5a15c414884c7027104160138151169e00843d980d9018e01b45a1817d00f204cc02b802501ea00bc00d87cd198a049414882df05620a140a2810b08960412092c151169e1ecc092415182622d7c05e8b4b00da2d0c0be8025004e04d406c87c900ca2c1206cc13116be02a45a983b507760ebc06c412980da2d0c05e8b4b052a04a209cc2df050a298a094cb4f017a2d2c0548b5300da2d0c010802702520e4c1cb874b018e2054582862d168d04a65a787b302622d7c05e8b4b00da2d0c0be8079026602a45a98057004a03d4010802705761b4464783ff080610045ad8b590776304c3448a170f6a14c4448836b16ae03cc5a685870252) (ReplayFast.packedGroup 6 0x1c064800b160a01d405e4007801a001c5a9801100260edc5ad81811686006409740138032004c5ab800716a6002c58283410a550066008801316ae001c5a9800b160a00645a18181016100660098b57000e2d4c0058b05082a1612008c029169a00640038b5300c6009c0158b4b0476002c58287b300aa0044526807d16aa0ec4131401180522d340038b5300c6098c483800b160a015401387b3003200ac5a5823b000e2d4c1d88b5500fa1f3466281db076e2d6c444867500262d5c1dc8b5f0ac609541708029169a0b7416d829105620b0c0dd8b450022022c0a2402980262d5c00c800716a6009c0158b4b0476002c58281db0f66015403d87a109960d045a882f70efa1acc5aa8b5f0a26173c1708652802700a40038b5300162c14013802b1696076c3d98013099630145a8803d005a1874352402d800e2d4c1d5801309960c84177802d16aa2d7c0318263169a144c5ae8019145628a41aa83710cc20f72009c02d16aa2d7c0038b530756018c0258263169a144c0158b4b03420064013823b00162c140ed800d0dfe197c333886f056e14bc102854f056215841ee837106ae112c09e80128097001c5a983ab0032018c013802b169608ec0058b0503b61ecc02587a10c4d012e013802b169608ec3d9802d16aa01f40058b0500aa00640038b5303b6132c6028b51007a2b72016c00716a60bfc1d5801900c6002c582802700562d2c3d98263169a11743be84cb005a13fc5a8834316b2105422a8b4303022d6a00cc04b00322d5a025c05716b6001c5a9806307360e545af8b55010a304a00cc00716a6018c00c8b5f0742012a00cc05716b6001c5a980630032304a02bc00716a6018c1cc839f16ae012e67f8b54800f003400380b70095001e0068007052217d4003802b015d001e0158b4b00b62d5c033800b160a009c0ed823b0382332c30d8667102e015c3d9833d16b2003403480070f3e0c945a383ff025e2d0c0c08b5b075a224202bc00d0097012c34d805680cf134c02f405780ce0e741d18b5500ae2d6a033c05b16ae009c0158b4b04761ecc085805f80522d7a02bc05b16ae0eb40058b05066e1edc15f83da8097009c0158b4b001601aa016c0c306d2114a015c061004e002c582802d16ae33fc5aa802b16a60794025402b805a2d5c03083ab018e00ac5ae84e70d69012e0168b5700c2009c0258b5b075a098c5a6802916be144c02b83ad00162c143db83de80af2d343d9856104922d22025c02d16ae009c006802916be012c11e87b300162c1402a86e30241012e06581810be900b65ae805f004e002c582800d09ce02cc5ad8399005a2d7c0d2823d039e0d1414880cb16b21df45aa807d19d201ba016c4e70772019a013cb4f16ba009c0168b5700962d2c27380b88097002c58281dd169200b45ab8b4f004e018c02b800b160a012c30d8ccb03ae288c5a68b5f0772098a025c00b160a035c48e402d969e009c031805716ba002c5828a2b145200a42be83ab16be098c1ef8b4d048201cc5a581a1009607440de8b49199600ec30d8a5b168e128c5ac83430059012e5ae8027075601cc5a5804b143101ce0f484e71401012e5ae857d004e0eac5148a2b01b200a45af806304c62d34120805704e206840058b0503a206f45a48ccb0076186c52d804a804f015c5ae800b160a28ac5148b53004e01cc014857d16be033c5a5824301b209c45a481d1007606740de808f19962d1c30d8a5a81b32fa41ee40cf80e600a45af802716ba01840f48a01155e098c39d8085169a2d54289876c81870dfc1ee408f80162c1419e83df09462d62039c05f16ad009e0058b05069e009a038c00b069e2c12013cb5300162c14419805700e20e4c06280c316ba00a42be80fd07522d7c1388b5b16aa08442be8027169601cc5a4402785ea009c19286930d2e21bc611808f0522032c40e408f8392165c0cd40278806009a039c2111456288c0ce865f10de143c1018659045e2d32038c0c501862d740058b0503a207a45a48b4b00e22d7c5118667102e0cec5ab80fd07522d6c5aa8631111e009e0138b4280e3002c0398b0480af002c5828057169601c45a9807589a62d7c039c029106501c65ae84cb00e22d5c2be83ab0cb60f7c47e850a80e3002c58280571696132c06b8071076e0ee45ad8b5f04860d045a882f703fe0d145ac841501b22d0a038c00b160a132c06e406f944a2d0a033c063018e00ac190405789962d740f4805700ea2d5a02bc4cb16ba07a4500805700bf2d4c02dc00b0609015e05c810280970bac5a3400b80162d72020c00d053601ba005c041168e016c5a1805702f2012c5ab80d700be07440f681eb169e2d2c5a485ff05ce0a5453b8663120e323c61185270cf2326c07d825500160efc15d405f80be2d7c0338b5314c2007c038406780961ebc5ab405f80be2d3c0338b5300962d5c0738b4b0f26033a033c04b16ae0e6c02f8b4f0bfe035c0208b4700b62d0c0bc805705ce023c5ad849101f6195432786150c1e114403d800b03b22d342e28b4b0522165a02fc0e900e5012e3d3802916be016c5a18041168e03ac0338b5b074e2d240bc805700ba1ecc2ff804b00be07ac5a5829514ee241c3ca8a4c80bf00a45af805b01d6331c00f845d0fca017a025c5ff0f6600a45af805b168601045a3806716b60e9c0bc8b5317fa)))) (q (q (ReplayFast.packedGroup 6 0x1962fd85bf0046019c1c840498d1200b42cc85950b3a16f42fd806b00de01c40ba817101020eec032804914b2095c35081490dd60bb413284330a1e0d3453783e880cb1a2404083bb00ee11640a486a105da0994219850f069a1efc01883d0809317ec2df80ff077611ec63682c30d420af41b3402d80d601bc0b8807102ea03fc63480810776019416f81490582122412b802d13fa176c02485b3081210ac256406580d601bc0b8807102ea03fc6348081077614fc23382d501be31b422c802d0bfa17742e680490b660a5c13d89c305da099407480f1086601cc03388bb0fe225a44d18311036201945b640738c0a0f844da406b82e201c40ba8c69077614fc035807300f6095c243814905be177c03a878880f705d4072807102e205d4634806b00e602fc1dd853f092e31042b5853307ba12b403ac43108ad01ce05f85bd0cb200b42b5866f0a6a1aac176406b80c6018463483bb01ca00b4176806b0c9a176c2ee848902920b7a038c17107760b7416d827f029212242ef86fb00e100b61dd8689005a157a038c17105b6052412b83bb02ea0b0c0a3808100e21a242af86f3005a14c42df859904f20cbc15e839106cd01c603782dd077605c416d81490912177c0ba81470be609fc04080710bf6012403985b28093029427480490ada15bc079407382e2020416e82db0be605240a381750776122412b807104fe17ec10a85df083601cc01981150542138c0e2824b043d01ce0e382a080e305c416d814904ae0b741dd848902ea0b0c0a385f3010201c425b8551065e01cc011839100a20be40e385df0be609fc1dd82a114de193420d811b0b7e1362039c30d06ce089415e407182e20b6c0a482570be601bc1dd8175028e02042ad85fd0de616fc2c080f304d21d22037c8c3182501b60bc80cc80d715bc2fe40698b760ff2032c06516620dd4597406583c607745cc405b80b60194462406780a20af418e4065861e226202fc221042e2e7a02dc313113101662838a3c80af0384051404d81c2013404f404b8a661da2020c535040e08d201ec3c50ac900ee29c815a805b17bc3bf402b8a7209842c340298a7608da002c00516ea2dc41098b72804f1a0c1a08b38803312c428c4013881e0edc24340118a6a174c118853f1369003e12c82ec801b0b2449d400b8a6a081c197400786c21aba002c005178e086c5d540058442085c5d140038aae15741da832e8003004c1488005169601c40088b4300162c140018001000e03240068019169200ec2368069169a186c0d185970c6e003c13280f705f9006600580030002001c5a780f3047a017a009c005169600040088b43000e004c5a6846d1691004e0028b4b00e200445a1800b160a000c00380c9001a068c00782731689003e43687030f7d00160018001001a08fc5a68005168a05d4436400580222d0c14a800700e2002c58280c904e5000e003881500162c140768b4f036e000411c8b4d047a2d7c11d8b4b016a001c06480c100162c145158a2909e60e1414b829d0e0a0ffc3c2881b0c3500060088b43000e03240058b05000202dc016800300522052001c001001600ac00380f3001e2d545a3802716a600445a18b05000a2d2c001861b0c6e332c09f877d07fe132c3f4862e801f00445a1800b07420e7c0074003968e00145a580111686002c582802b000e03cc5a78001004e2d4c06480690032000c5a88c0514ce132c1ff8611184618ba002cb4900162c140158b4f0026001c064857b0c3623cc01e8005169900f60098001004e2d4c3f6812c805b00ac1278b4e8057000405b80111686001c064800b160a03c45ab80298052203a009c001004e2d4c1488013169600ac1cd839516be2d5417f87a8805700445a1800700162c145ab881501e22d1c3168b4e80270a440138b53016e00445a180070192002c5828b4900522d5c40a80f1168e2d3c2bd80130156186c07b8637024e0ffc015876b16bd00ae0138b53074e0c045ad4029804e2d4c0058b0507320e6c5ad8b5f09e602ca013c0111686001c0058397074a0e8c5ab8815001f2d7c0078b5a8003002c582834f00560002002c19f040100060008b4b000a001c064800b160a01540534005945628a403d8079169a2d140d182c30f7e1bbc54b40018ef200445a180070192002c5828055144e009c5a7802905c2000430d861f0c4200b42938615168e09340bc87770c1e0b4403c88cc80031de400380c900162c14034802b00020012016cccb0c6e00445a1800700162c14006818f09a219cc02c40298ef200a4002802b800e00445a18179168e20540c08b5b00162c141a08b510f4a0d145a9865d16b100160138b4f0ef200445a18007019203040058b0500aa293456e827d120e00141ff81bd0646132c0f9402980222d0c00380c900162c1403d8079015a2d345a28a431159009e0088b43000e03240058b0501da2d1c0bc80648033002c582803d000e032400580691609004e64d87990af50046003801101e22d5c054800b160a0d145ac8415036d0046054801116a610545ac8b4f00822d2c11d800b160a076c00380c9068a2d5c009806d0a4e132c2274013815200445a9841f16b610545ac8b4f000e03bc5a3817b091e03ea008c00b160a2d3c0208b4b01520ffc0088b5b08220bca008c23b00162c140ed8007074600440bd882e8023) (q (ReplayFast.packedGroup 6 0x1435888050ffa01ec3fd409f89620a92032c85d0ff9013616a8150800b001400ec027022d001601380051016201400e88090966170c0b98541033a1b8431a84c301d21fea00ec01d04b2013200ec0270e0e0072026c7b105bd00760e68042800b001413080b300561c6c023804d032a0a3c04f8117003a0192002c0050a7e009c0e680a0800b009c00281168267075402d4117954e1f5a002c027100a050c0138267039a10c440281af05da04cc02b8117000a229c2524005879e15dc0858004822f099c2c183bd022d050e013812b93da1c940e78042822f10fc2f085b702561f4c0bb89c1104500be0178116811312ec04440ab82be050a02ec05d0d9901e60be807880c302ac03041f18f9e0b2c3fb41ef90ea0e3c4994135919604d406341ed8e36309c070810a83d714d4103845b0252000a0f3c72303ce04c44b841e7933602944bc418b8ea61d3c405818b1005076e220890507820c44540846b08e20ddc16c8346839f27540e7401b803624f20b0c15f02c220220ecc193138d02261408088814316dc050403f84b200fa0ebc8dd059224ca006c00d11c90326064887883a721dc1c7893483a324a445c41cf91be0b4443b41738b8605ca0e6c7e305a21f3a0e4c2a9054107161ae80c683870b242e8415788760632000c65702ae00020e0c26d17a906fe233853f01f906f62788a34837706ec0de89e282f316e439b86bb183a188c1898178837b0c3c18989da83770c4418989d8811b17bc04641b9888a11242eb81f88117172c04541b781c2065a072c1a701c906b60d281a98352078c0ee8b9a83532c6c0ea8b22834f030413841998bb60664217412b835e1fca058c551016204ac1b441a5834a212c1e18824805700ac38d41a587820f1c415400380060dba032c50500c900ae45f802a834717f4011853c834307940f181dd172d067e58c8b1b06662c5a013c6b1004d06762a0806a83370304613890883331ae437e419186261624563418d8b7612842a683130986163c351414982920c1a0c5c3c5007a1d041138569092a08f40bd8ca0830f12d42a381b8830b15044874181802a26da0bfc2cd0fc505e64f28a7d13ad049629b8124814b10f405240db81b605ec0c5417786260c4441141738e861e020b6c8df059224d20b3c8df059a25220afc01512860b24476415182a221ac16488708077025c01d415b8c5619f43988b8c82b3217c168889c82ab247c16488d680db2e5458b806d1709054616882cb11b105164ab82cd11d9050e47682d1110904561848114822f0fc408b413f91d20b24168893f002a220208bc5df084d00ae2348117005504f61e680c68273130413a40a18b8622a200dc01b014104de45882c9113904d623e832906b632241b18365154502be057887e8147027439584670c32028c6444133832a099417641318a8200f2096c2590aea1cba095c5970331048e0c988cb0246129a094c555018d049e2dc88bc824b09ac628408384ca031a00bc017010503d600b80f48247005c3ce4121802e1a7a08ec01719fd045e00b84288047005c0114115802e0a22089c0171385042e00b82628213005c36e4107802e1b6a063c017018d00ce00b80328207111462d4101897e0cb2076c53b0cb1029618a80a50b16163408e84c2809f013c61d40c58b5a0d84003860d065902ee00b80ba8123024407640638a662fdc39640618586053a02ec4b70a6a0ad41a68a90802f005c3a8878b004f050c16f40218ad219a43864017802e112403080c50202040c13380e500c6017401340178ee21d6c00b87510042123408685ec802f1dc43ad843f00c2040408182670ede005c0c98245088e1d7425685c7077a10942f14021887e0184080810304ce1dbc00b8245091a1d5c2e485e30e4a1cac13b8619118e15a43af83bd08f6322200bc7510042005c08b406180c201740f7810382061d32013c7bd004d040e3b881030d621d42082c1e303ba2e72081c2a70ead020618984b1010100a604d802882031d440a182da81ff076458a40fd809616b4396405180a205ca07dc5b9160503de39c815902be05545b0407980f2101a07ac36d0809002e00583b508b503ce4a382cf10e903b610386428107020c60940eb97422dbc10b8ba881d30dcc28b40e786261f42072c0f107bd037e1c68a5307110376401843b0ff903661e2856881af185c36b85bb061e0f0421d80690936057c4df40cf97c621a2066c4dd0541032e20884ef023d03261658936818721f4165893a817f170c0c240758b9601d205ec35f07e502e629884f8816f17bc2cd40b584c2159a059c539063d01360b6804c816314c434040af85060ae2056c5f1064d02ae1618c6d06a203fc38140a988b2305a053c5a314f1009e0138683067a0ce419a8b30804f009c0538343067e2cda053cbcb068a2cb2013c0271799029618a843d0de9028e1de8568812709941e9408f93de0c442d4408b8a8601aa044c1c7035902060408ac6810b16e4258871c81032504261407d8baa17a203dc43f0d91009e0138bd6809f0c5c18e804f071901de13f874480eb12d448d407385a20224338822a80e316f42eb86c70b6501be2a0809313e901ae08985648033150c00c4065839e07ba024c2a30ff100b61dd8171010201c403589c3005a17ec035806f02e201c40ba80810092019452c842b0719) (ReplayFast.packedGroup 6 0x6940bb801b175d008e2068298804312dc28082b5081e047c216400f896e28f42ec85bd052e02b4007401d8fc61c5c336401b834a1eb40d487d4801f12dc2f784e309ce204415a86fd03360c32006c2750889002e51e850d0007011c013801500c2000c44b800b15721bdc007853904ba1fdc2f985fd005201fc18b8ac505c62082005c897004e0b54390809d14aa063c29c8193018e0034005812c801b14e41338aad0076007444b8121017205742d68063097a02ec0dc8413063a0a1c19481bb005e0702001c061004e005400680031572216c37b800f0fee006c42c80210a8212cc28e87fb013614ec011872680430054013800d0006018455c86f7001e1fdc00d885910b621342a084d712f5006e13f8735007a07ac12d8090801f0b1c4ac4003801a0184013800300b2006c007880a8037016401388fd0b7a06cc10e816701021642001c02710160184006800300b2003e01380210ff20b8c403870f10d1000e007800d00c2009c29a801b04fe1cd41038059000600f455d8b29009a28d43a3847f0f6100f60a380bb012e010200dc00d00c2009c3b1400f801a01840138145001e009c03581f6801f016410e400d80c2009c00a800d007a0054030800d001e009c47e82d5003629fc074809f0191006e2de801a801f009c007803d812a096416a870114a9003e013809305aa02dc0a8400d804e005400680a1101a096417080270cde316c2ab800f086200fc0c183d9101212cc045899b12d226a401085cb0782023c01e8bc9036a221a045c0ab132e25841e1808a81570f1c24d86d90c3200842b240a1804e0284052c0151019028605b800d80c20b8401380a118b610c400682d502a2054c2a981d702da275436b870b0315003603080a10cde009c16a813f01560034035c5cb0a860f1c03540a1804e005404ac2d50139006e050801a8127064c00785ef0aa6025201fc03f01d9020e0d28bae80cb03143964039855e19fc230401b91fa0b542ec8a3d0cde16f4380809304b207a45278083127a006c1e5809919120ecc1db80390bfa01941c380a508ea045415040a58b7a04bc2608298814317c4380825903460bac2548082812b23f451e870101260b540f4801b026a01962ec85bd0b5a16c405740618142225c03288fd00b2029404a883100c220e2052c84902ae20d2032c0a10bb201942f480a388620632032c0a1112e016441a882d00ca20e2050c015004e203204fc3e5086a04ea02ac31300a9027647782c9128901861e38060812b0c4c07d407f862625ea032c1bd013d01862dc8543118101561e3814d13be135c21d869d0dae1c2c24a8349093615a402a80d505ca05ec149404f975a2ebc19d819e80970f1c2a54047804e1d52021c0f1018e0f3c138402195da202200bc2cf1295005601385b50ff9002e54b80b4800f0d84299804e800b0014003800b0e02096408b400b80160014003811704b200a2003c005000e045c00a870102460fbc122843110161fec1e18020802b001c005c8030ffa02943fd4007800a001c0c981230862002c2418a7080170014003812308621c04122880b014627b2003c1170d16001c04a85c310121af43fe4007800a00540c780430016005c003400b800a0054087880b00861a2c0c78047001612dc025404793da1cac30c85930e4a1b842e184b10ece0fec2a1833309a9010e405868b157e202200ac015008e001400a880b021e010a00ac0150616202434580be802b00540238005002a14cc03f880b00871a2c63a8065158614fc00584b7009620440308c3e801726344ba800b132d0056002801500861c8404e4043800a1a2c176824502c2010a04ec1d10e2a170c5328137054e055203dc18908ba0edc64440638a6e30f2025c1290a66071415540178b5a14cc1b0872d066205ac1e4838c800f012c003801700c5011e2998c3d0cf6011c0608112808f19ec29980c702421c6200dc1d9003631b2002c0270009002e235843d013900165468005004e1c1a002c00b00f627b4392872b0016009c00288090086011c0e740958a6631d429f8125150a0f3408e810b0631002e16f8005004e002c383812a80f7009c4048abf004e20242e186bd12f1019663a81bf01390136088853f0a8612e4594400b8bde14ec46885fd0b32002a023c53b117e098405981f5012a14fc09e815c8017081c00587cb018d00f63cd80cf0dbd0076282802a800b00f44028005003a011c02686b101e5013600e86b1000a011c03d8a9e808f019401ec6b1003b00142f08027151d0016002801d0d622012002c01d0d621fec00e82d5003a00140a1804d01421ac40e680c30c0e0f1402382cb02be00f449f40478286007435880a1000a01340e680c30c0e0f140af8881007b00f4385870d0e261b8430986250bd6076a01ec607078a04c401e80d914fe14fc12281df03ca14d436682370702011c58d415f8b860fec2a1815e81d321dc165893481871ac416a80c2814300740a180a10d62217c16582d51161013600e86b102860014074804c82bf057c3864173896e02c20afc4b10c4618a459d879a803b028400e40e9816a07b405940a182be009c00280e9039a096434588050b86178c05087250e561ec437086191012079c3fd415f804e00140a181cd0e4206dc0594143804e03a6002868b008502862db85e30e4a074c21b81ee800b))) (q (q (ReplayFast.packedGroup 6 0x2e3fa80490fad002628180b0800f000454740038622243c48c84c88003009c4028027014a009c3aa86b10002001c00488fd0b7a1ff400185f10f76180c00640078006001c2ec85e904a20024009850d0ffa0c4c0058017016e16f42f88be90862007c00a83e30ec605240a04017800217642f482510026000c28680070ffa0c4c005843111fa16f43e78015002e06cc00d400b8006202c3f1826f0362091c4888ba50dc2287c385800b162a139c5d3833b0ad1001e00088fd000e02dc3fe87ff0037027c4044007800217642f482510006143416a8013001217c447e85bd000e17f40c9870104e2010c0718c8902e205d40168459057a019c03d838b00ba14f2003c00702a2028a003c70910721f442dc87e7048e05bc0398837104602f400340138d62006a003c065093a001a004c5d9000209442f488fd0012140c3588013003a10c418983f70d6e1b0440087ff0466201a009c6b10ff90026358800111fa002400987fd003a17642f48431016e007e09d8808803b0f9c1f2883c80271ac447e87e303621ff4006c1910ffd002635880010bb217a42188003001202dc40087db07ce04ec3ef40098bb217a42188003001200343ed851b0319003616a870108ee24f2004c0030bb217a42188159002500063588009001a176412885030002201c3fe85390b7a27f43b186f9010a20243fd85ef01f1006e00187d6801300042ec800d0bd20944281843110061c6c0c188070b9617dc23580091001004e0c687da801b0004401800318b610c4006880b18b610c400987fc802b1a8c2c7812680270c4c4ef83c7001f1a743788348801b1f7410888b511761e1c02a818c801317c439440018d6200043fc817f0ffa03740c64001804e316c2188a3d0b7a0a4400082d50012312c00682ed0226328c52785790ae60e4c3ac8445002a003c068813901f231b418b801302ee2e5458b8b9f176a2e445c280d3048201e200ac00318b628f41768a4f0af215f42de8759088a312c16a82e1002a0a4430180d1027203e4636831700b600bc5c8841500722e12006c009189600040018c5b08622974006800f01a203e4012831702ee0082009c431001e1054009857d005d004e14d800a801f06c40ea88e91012237c03a89d50dd9003662d800314ba060c62582d5086204dc00680d101f205e2006c809003617c407c805b11290026009815300020b540018a3d18b60b842de800905da091452781a70ab609c407880e3003a040c1ff850d003e0344011800d006a05d40838067057a31b41c5844b07da02a439e84e7001e06a4014839901b605ec2488a3e804703441ff81530862104420a81750536008c28a810d001e06a401484af01b605ec24884c50c9e1b9c37486cf0bca17e423c88c7120206040fd89e0803f1c440d888ed11be234c404401d800600c400e40098026000416a8003147a316c2de8a5d020614340198025006e328c005808909c6139c26e829b052e002413a819901ea31b4204803b003e00f41ec802e807b0264028866d0042079419b8ba680771c440d881df03c6238c2358b2a806f000c000801318b6040c21882d5030604dc019801b003900ce0c785bd0eb214f436180c6801b316c51e85d90b7a0a0c066800c803b1f843ee804b0fbd004e009801d147a15e40018603147a293c06886588027316c222801d0006069c51e850d149e009430180d100020b542ec85bd00660fb4065855b006e004c37e85a708e900de1f6811f02021cf43a284da806b0c5c0bb80828067000c301811902a2053c60e827101c603dc07340318006180a00ec01d05d9007e3f787f100961faa00ec00100062974613801f1896007400585e7039600c4190855f032e03bc092802e803b309c08480030002007c3ea82d5194629742de866d006e007434a831700b62e9402f8b6c803f000400f8c5b147a000c52e8c27088a0b54218800b0a1a060c2ad803b019611d438f8a9100ee103c08f401f98b61114001800105aa328c51e850d0112309c54e8a5d0bb216f427184e709ba00fc2f380d1007a034416a8c2702a217642de8c1d0616007c29e82970212126200fc2750232007c01a805304a60de4019403f85aa28f4001850d09c613742738c5b088a060c21885d90b7a00ec2f8803d87da1bf201dc15100361aec3ef40358722007e0b2805701c2007c4f980de80432e940f28b16803716e43888af7116d003e0828b1c800317bc00085310cb1002e0078020800317bc0018c5b147a0b842ec85bd0002054c2a983d9001612dc0068103007600f45278025004609c40718175023600d400d81ad062e016c036403d896e0bb40c781290446031a01dc103001612dc2a985ef05aa28f400184e309ce017401d81a7052e01c201dca3d0016139c2a983d900060bb452e8603005f0c5c0bb804e80532e4c0ee8b0e8043068407f8b10801f077c0ea81e3163d00062de8c5b0bde002c25b85d9020600bc00585bd18b617bc25b800d0002040c16a8003029628f452780e5034e1764104800f0042138401180a70e7a121419880288003002c25b85ef18b617642de8103000200be14081c70391000608181190b7a316c2f7800b096e003416a8003147a1764104814b001e00842aa84e10046029c39e848506620f64014845f14ba00043f181a501d5000618b8a57000204cc0ad4029862e) (ReplayFast.packedGroup 4 0x202407e88008007004c3fe87fb100a000c403800b0ffe2b1c4a08a7c80131ff4405880306e20f1418a8015100e141c18b83d917a5000e3fe88050002203428181690ff6000c22187ff0cde28f40b9801a80072014000880d02d210c42dc8803078200243e780d70e6607c40e687f9001a000a004c803000220340b4844500120864400400987820c54000880d02d210c42ea85b90be20fb439487e3002e0ddc008834b021a058c0048068802f1f8c000880d0d5a188c02281f90fad00461be8377010e0d2c39f86bf0fee119c0e1400b900a1ff418a8a7d0dce17942f5800b100603743e2890514920d2c23386bf1001002e00088fd1019002616487f6800b23f440140018bc20002001c0031016002c2f9801705aa002400e87290009000e3eb880506220f0c0378809000600140208207010e08a4008400387860c4400186cb0a7e091c25c87e2803b201400b82d50fea1f5c40488c90dbe1b842a2870b030e201c00e818510150076281880506e20c4418b8bb2800f2034000c001000d0016301880480030004002400b8002002a00bc001022e2032003c027000d004e29b80010fea004c00380490fae07e42cf865880270004009880d000b001440240138a6e16f44fe8012802b201400c880a8027000416f400d8a1200aa004c4b70011)) (q (ReplayFast.packedGroup 2 0xf0c00c880700022034003843108861dcc3ff869d0e16064433783490ad207843eb4007900a000440687fd000a1fec18a800310160f0c00c807d100d001600380050ffe1ff40d588050626002c37385e50f1d002e40287fd0b7a27dc0468808800b001c3fe8805000a000c40584d7029a14fc2a0846708d6) (ReplayFast.packedGroup 1 0x27100a000440687fd000a1fec18a800310160f0c003880301ba00244ef800f0fad001e3fe80050ff6201418a80031016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26991 : (runProg 6 (evenMask 217) (s26991,get4 s26991 0) p26991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h36 h46 h52 h54 h63 h64 h76 h79 h82 h87 h94 h95 h100 h106 h110 h114 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26991 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4791 u12 12) u26 26) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,Z5863,Z1044,Z1044⟩,Z2198,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4947 u26 26),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),Z6304,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2449 u79 79),Z3586⟩,⟨⟨(R u65 Z424 65),(R Z5270 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1700 65),Z6708,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2665,Z3821⟩,⟨⟨(R u7 Z723 7),(R (R Z5384 u26 26) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1954,Z7074,Z1954,Z1954⟩,(R Z2926 u128 128),Z4121⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4836 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z6020,Z1088,Z1088⟩,Z2234,Z3357⟩,⟨⟨Z296,Z5064,Z296,Z296⟩,⟨(R Z1391 u92 92),(R Z6400 u82 82),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2489,Z3658⟩,⟨⟨(R Z514 u12 12),(R Z5316 u26 26),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1765,Z6810,Z1765,Z1765⟩,Z2758,Z3854⟩,⟨⟨(R u1 Z823 1),(R (R Z5404 u26 26) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),(R Z7507 u82 82),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2955 121),Z4240⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4878 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),Z6092,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u36 Z2259 36),Z3430⟩,⟨⟨(R u71 Z322 71),Z5111,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 Z1485 95),(R Z6488 u52 52),(R u95 Z1485 95),(R u95 Z1485 95)⟩,(R Z2556 u114 114),Z3716⟩,⟨⟨Z620,(R Z5336 u26 26),Z620,Z620⟩,⟨(R u36 Z1831 36),(R Z6881 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u63 Z2827 63),Z3881⟩,⟨⟨Z942,Z5562,Z942,Z942⟩,⟨(R u36 Z2041 36),Z7605,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3018,Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4907,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1223,Z6224,Z1223,Z1223⟩,(R Z2345 u110 110),Z3501⟩,⟨⟨(R u71 Z362 71),(R Z5199 u26 26),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1606,Z6636,Z1606,Z1606⟩,Z2645,Z3776⟩,⟨⟨Z664,(R Z5366 u26 26),Z664,Z664⟩,⟨Z1905,(R Z6918 u82 82),Z1905,Z1905⟩,Z2878,(R (R Z4021 u12 12) u76 76)⟩,⟨⟨Z982,(R Z5770 u106 106),Z982,Z982⟩,(R Z2082 u100 100),Z3071,(R (R Z4765 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4795 u12 12) u26 26) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1070 u87 87),Z5942,(R Z1070 u87 87),(R Z1070 u87 87)⟩,Z2216,Z3319⟩,⟨⟨Z267,Z4971,Z267,Z267⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z6328,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,(R (R Z2453 u79 79) u127 127),Z3613⟩,⟨⟨(R u65 Z431 65),Z5283,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1706,Z6719,Z1706,Z1706⟩,Z2710,Z3826⟩,⟨⟨(R Z780 u12 12),(R Z5390 u26 26),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1971 u110 110),Z7284,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2936 57),Z4130⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4855 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1100 u54 54),Z6030,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2238,Z3382⟩,⟨⟨(R u7 Z305 7),Z5069,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1412 28),Z6424,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R (R Z2504 u110 110) u128 128),Z3670⟩,⟨⟨Z519,(R Z5320 u26 26),Z519,Z519⟩,⟨(R Z1813 u100 100),Z6831,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2767,Z3861⟩,⟨⟨(R u65 Z854 65),(R Z5409 u26 26),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2007 71),(R Z7517 u82 82),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2959 121),(R (R Z4274 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4884 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1197,Z6112,Z1197,Z1197⟩,(R (R (R Z2294 u76 76) u100 100) u106 106),Z3449⟩,⟨⟨Z334,Z5165,Z334,Z334⟩,⟨(R u62 Z1509 62),Z6508,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2586 u52 52) u54 54),Z3737⟩,⟨⟨Z635,(R (R Z5342 u26 26) u106 106),Z635,Z635⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z6887 u82 82),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,Z2838,Z3885⟩,⟨⟨(R Z964 u87 87),(R Z5602 u114 114),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z2054,Z7726,Z2054,Z2054⟩,(R u57 Z3022 57),Z4636⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4918,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1227,Z6244,Z1227,Z1227⟩,Z2402,Z3517⟩,⟨⟨(R u71 Z366 71),(R Z5203 u26 26),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1630 u31 31) u64 64),Z6652,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,Z2651,Z3783⟩,⟨⟨Z679,(R Z5370 u26 26),Z679,Z679⟩,⟨Z1920,Z6933,Z1920,Z1920⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z1003,Z5794,Z1003,Z1003⟩,(R u57 Z2095 57),(R (R Z3120 u92 92) u128 128),(R (R Z4776 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4815 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,Z5972,Z1076,Z1076⟩,Z2222,Z3324⟩,⟨⟨Z287,Z5008,Z287,Z287⟩,⟨Z1341,(R Z6352 u82 82),Z1341,Z1341⟩,Z2463,Z3642⟩,⟨⟨Z458,Z5288,Z458,Z458⟩,⟨(R u36 Z1724 36),(R Z6793 u82 82),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2719,Z3830⟩,⟨⟨Z799,(R Z5394 u26 26),Z799,Z799⟩,⟨(R Z1976 u110 110),(R Z7312 u82 82),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u57 Z2946 57),Z4171⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4861 u12 12) u76 76) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1124 u82 82) u94 94),Z6044,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,Z2242,Z3388⟩,⟨⟨(R u7 Z311 7),(R Z5074 u26 26),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1447,Z6440,Z1447,Z1447⟩,(R u57 Z2509 57),Z3677⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5327 u26 26),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1817,Z6858,Z1817,Z1817⟩,(R u126 Z2800 126),Z3873⟩,⟨⟨Z877,(R Z5415 u26 26),Z877,Z877⟩,⟨(R u71 Z2016 71),(R Z7543 u82 82),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2963 121),(R Z4299 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,Z6172,Z1205,Z1205⟩,(R (R Z2318 u46 46) u61 61),Z3471⟩,⟨⟨(R u7 Z338 7),Z5183,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1520 62),Z6524,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2631,Z3752⟩,⟨⟨(R Z651 u79 79),(R (R Z5346 u26 26) u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1888,Z6893,Z1888,Z1888⟩,Z2852,(R (R (R Z3986 u12 12) u26 26) u76 76)⟩,⟨⟨Z970,Z5628,Z970,Z970⟩,⟨Z2070,Z7808,Z2070,Z2070⟩,(R u57 Z3032 57),(R (R (R Z4741 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4938 u26 26),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1231 u87 87),Z6268,(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R u63 Z2407 63),Z3531⟩,⟨⟨(R u71 Z370 71),Z5230,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1663 1),(R Z6668 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2657,Z3789⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5375 u26 26) u106 106),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1924,(R (R Z6957 u52 52) u82 82),Z1924,Z1924⟩,Z2910,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z5821,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R u121 Z2125 121),(R u126 (R u121 Z3156 121) 126),(R (R Z4781 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4823 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1081,Z5988,Z1081,Z1081⟩,Z2226,Z3335⟩,⟨⟨Z291,Z5048,Z291,Z291⟩,⟨(R u95 Z1379 95),(R Z6380 u82 82),(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R (R Z2478 u46 46) u64 64),Z3649⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z5303,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6799 u82 82),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R (R Z2741 u54 54) u61 61),Z3835⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5399 u26 26),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R u7 Z1986 7),(R Z7493 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2951 121),(R Z4192 u26 26)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4865 u12 12) u76 76) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),Z6060,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2248,Z3424⟩,⟨⟨(R u7 Z316 7),(R Z5081 u26 26),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6468,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u121 Z2547 121),Z3708⟩,⟨⟨Z606,(R Z5332 u26 26),Z606,Z606⟩,⟨(R u36 Z1823 36),Z6865,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u126 Z2813 126),Z3877⟩,⟨⟨Z926,Z5551,Z926,Z926⟩,⟨(R u71 Z2022 71),(R Z7551 u82 82),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4308 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4899 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1219,Z6192,Z1219,Z1219⟩,Z2336,Z3489⟩,⟨⟨(R u7 Z342 7),(R Z5194 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u95 (R Z1602 u79 79) 95) u127 127),Z6612,(R (R u95 (R Z1602 u79 79) 95) u127 127),(R (R u95 (R Z1602 u79 79) 95) u127 127)⟩,Z2640,Z3761⟩,⟨⟨Z657,(R Z5350 u26 26),Z657,Z657⟩,⟨Z1897,Z6897,Z1897,Z1897⟩,(R Z2874 u87 87),(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u28 Z975 28),(R Z5715 u106 106),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2077 u100 100),Z7824,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z3048 121),(R (R Z4755 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4943 u26 26),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1251 57),(R Z6288 u52 52),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2423,Z3547⟩,⟨⟨(R u1 Z392 1),(R Z5241 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1692 65),(R Z6684 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2661,Z3806⟩,⟨⟨(R u7 Z710 7),(R (R Z5379 u26 26) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7055,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2917,Z4092⟩,⟨⟨Z1030,Z5830,Z1030,Z1030⟩,(R Z2159 u46 46),(R u126 Z3197 126),(R (R (R Z4786 u12 12) u26 26) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4792 u12 12) u26 26) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,Z5890,Z1046,Z1046⟩,Z2207,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4948 u26 26),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),Z6308,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2450 u79 79) u127 127),Z3589⟩,⟨⟨(R u65 Z427 65),(R (R Z5271 u106 106) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1701 65),(R Z6712 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2697,Z3823⟩,⟨⟨Z758,(R Z5386 u26 26),Z758,Z758⟩,⟨Z1962,(R Z7168 u52 52),Z1962,Z1962⟩,(R Z2928 u128 128),Z4123⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4849 u12 12) u76 76) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1093,(R Z6024 u52 52),Z1093,Z1093⟩,Z2235,Z3372⟩,⟨⟨Z297,Z5065,Z297,Z297⟩,⟨(R u28 Z1399 28),Z6404,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2498,Z3663⟩,⟨⟨(R Z515 u12 12),(R (R Z5317 u26 26) u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u36 Z1773 36),Z6813,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2761,Z3858⟩,⟨⟨(R u65 Z849 65),(R (R Z5405 u26 26) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),(R (R Z7510 u52 52) u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2956 121),Z4244⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4879 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1148 7),Z6100,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2274,Z3443⟩,⟨⟨(R u71 Z326 71),(R Z5138 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 Z1487 95),Z6492,(R u95 Z1487 95),(R u95 Z1487 95)⟩,(R (R Z2581 u52 52) u54 54),Z3719⟩,⟨⟨Z621,(R Z5337 u26 26),Z621,Z621⟩,⟨(R u36 Z1833 36),Z6884,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u63 Z2830 63),Z3882⟩,⟨⟨Z943,Z5577,Z943,Z943⟩,⟨(R u36 Z2042 36),Z7615,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u63 (R u57 Z3019 57) 63),Z4624⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1224,Z6232,Z1224,Z1224⟩,(R Z2346 u110 110),Z3503⟩,⟨⟨(R u71 Z363 71),(R Z5200 u26 26),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1617 28),Z6640,(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2646,Z3778⟩,⟨⟨Z666,(R (R Z5367 u26 26) u114 114),Z666,Z666⟩,⟨Z1908,Z6919,Z1908,Z1908⟩,Z2888,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),(R (R Z5777 u106 106) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,Z2083,(R (R Z3092 u52 52) u64 64),(R (R (R Z4768 u12 12) u26 26) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4796 u12 12) u26 26) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1072 u87 87),Z5956,(R Z1072 u87 87),(R Z1072 u87 87)⟩,Z2217,Z3320⟩,⟨⟨Z268,Z4975,Z268,Z268⟩,⟨(R (R Z1337 u92 92) u94 94),Z6332,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2454,Z3615⟩,⟨⟨Z436,Z5285,Z436,Z436⟩,⟨Z1712,Z6720,Z1712,Z1712⟩,(R (R Z2713 u100 100) u114 114),Z3827⟩,⟨⟨Z782,(R (R Z5391 u26 26) u114 114),Z782,Z782⟩,⟨(R Z1972 u110 110),(R Z7293 u82 82),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z2939 57),Z4154⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4856 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1102 u54 54),Z6032,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2239,Z3384⟩,⟨⟨(R u7 Z306 7),Z5070,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),Z6428,(R u28 (R (R Z1415 u12 12) u26 26) 28),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,(R Z2505 u128 128),Z3672⟩,⟨⟨Z535,(R (R Z5321 u26 26) u114 114),Z535,Z535⟩,⟨(R Z1814 u100 100),Z6836,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2769,Z3862⟩,⟨⟨(R u65 Z856 65),(R Z5410 u26 26),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),(R (R Z7520 u52 52) u82 82),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2960 121),(R Z4287 u26 26)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4886 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1198,Z6128,Z1198,Z1198⟩,Z2295,Z3452⟩,⟨⟨(R u7 Z335 7),Z5167,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1510 62),Z6512,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2613,Z3738⟩,⟨⟨(R Z646 u79 79),(R Z5343 u26 26),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1871,Z6888,Z1871,Z1871⟩,(R u63 Z2839 63),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z966 u87 87),(R Z5609 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2058,Z7798,Z2058,Z2058⟩,(R u63 (R u57 Z3029 57) 63),Z4693⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4921 u26 26),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1228,Z6248,Z1228,Z1228⟩,(R u63 Z2404 63),Z3519⟩,⟨⟨(R u71 Z367 71),(R Z5204 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 Z1640 95),Z6656,(R u95 Z1640 95),(R u95 Z1640 95)⟩,Z2652,Z3784⟩,⟨⟨Z680,(R Z5371 u26 26),Z680,Z680⟩,⟨Z1921,Z6938,Z1921,Z1921⟩,Z2905,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z1006,Z5800,Z1006,Z1006⟩,(R u57 Z2102 57),(R Z3121 u92 92),(R (R Z4777 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4818 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z5976 u82 82),Z1077,Z1077⟩,Z2223,Z3325⟩,⟨⟨Z288,Z5031,Z288,Z288⟩,⟨(R u28 Z1344 28),(R Z6356 u82 82),(R u28 Z1344 28),(R u28 Z1344 28)⟩,Z2472,Z3644⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5290,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u36 Z1726 36),(R Z6794 u82 82),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2735,Z3831⟩,⟨⟨Z800,(R Z5395 u26 26),Z800,Z800⟩,⟨Z1977,(R Z7398 u82 82),Z1977,Z1977⟩,(R (R u57 Z2948 57) u61 61),(R Z4189 u26 26)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4862 u12 12) u76 76) u106 106) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),(R Z6048 u82 82),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2243,Z3390⟩,⟨⟨(R u7 Z312 7),(R Z5075 u26 26),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1453,(R Z6444 u52 52),Z1453,Z1453⟩,(R u57 Z2512 57),Z3689⟩,⟨⟨Z599,(R Z5329 u26 26),Z599,Z599⟩,⟨(R u36 Z1819 36),Z6859,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u126 Z2806 126),Z3874⟩,⟨⟨Z880,Z5473,Z880,Z880⟩,⟨(R u71 Z2018 71),(R (R Z7544 u52 52) u82 82),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2964 121),(R Z4303 u26 26)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4892 u12 12) u76 76) u114 114),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1206,Z6176,Z1206,Z1206⟩,(R (R Z2320 u46 46) u61 61),Z3472⟩,⟨⟨(R u7 Z339 7),Z5184,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1521 u26 26),(R Z6528 u52 52),(R Z1521 u26 26),(R Z1521 u26 26)⟩,Z2632,Z3756⟩,⟨⟨Z652,(R Z5347 u26 26),Z652,Z652⟩,⟨Z1893,Z6894,Z1893,Z1893⟩,Z2854,(R (R (R Z3987 u12 12) u26 26) u76 76)⟩,⟨⟨Z971,(R Z5639 u114 114),Z971,Z971⟩,⟨Z2071,(R Z7810 u52 52),Z2071,Z2071⟩,(R u57 Z3033 57),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4939 u26 26),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1233 u87 87),Z6272,(R Z1233 u87 87),(R Z1233 u87 87)⟩,(R u63 Z2413 63),Z3534⟩,⟨⟨Z386,Z5231,Z386,Z386⟩,⟨(R u1 Z1666 1),Z6672,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2658,Z3801⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z5376 u26 26) u106 106) u114 114),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1925,(R Z6980 u52 52),Z1925,Z1925⟩,Z2911,Z4056⟩,⟨⟨(R Z1021 u92 92),(R Z5824 u114 114),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u121 Z2126 121),(R u126 (R u121 Z3157 121) 126),(R (R Z4782 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1082,Z6004,Z1082,Z1082⟩,Z2228,Z3351⟩,⟨⟨Z293,Z5051,Z293,Z293⟩,⟨(R u95 Z1384 95),(R Z6384 u82 82),(R u95 Z1384 95),(R u95 Z1384 95)⟩,(R (R Z2480 u46 46) u64 64),Z3651⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5304,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6801 u82 82),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R (R Z2743 u54 54) u61 61),Z3837⟩,⟨⟨Z811,(R Z5400 u26 26),Z811,Z811⟩,⟨(R u7 Z1987 7),(R Z7496 u82 82),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2952 121),Z4200⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4866 u12 12) u76 76) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),Z6076,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u36 Z2253 36),Z3425⟩,⟨⟨(R u7 Z317 7),(R Z5085 u26 26),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1471 u31 31) u61 61),Z6472,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u121 Z2548 121),Z3710⟩,⟨⟨Z609,(R Z5333 u26 26),Z609,Z609⟩,⟨(R u36 Z1825 36),Z6866,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 Z2818 126),Z3878⟩,⟨⟨Z938,Z5552,Z938,Z938⟩,⟨(R u71 Z2023 71),(R Z7554 u82 82),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2971 57) 62),Z4334⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4901 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1220,Z6208,Z1220,Z1220⟩,Z2339,Z3491⟩,⟨⟨(R u7 Z343 7),(R Z5195 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127),Z6620,(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1603 u79 79) u87 87) 95) u127 127)⟩,Z2642,Z3762⟩,⟨⟨Z658,(R (R Z5363 u26 26) u106 106),Z658,Z658⟩,⟨Z1899,Z6898,Z1899,Z1899⟩,(R (R Z2875 u87 87) u127 127),(R (R (R Z4010 u12 12) u76 76) u106 106)⟩,⟨⟨Z976,(R Z5741 u114 114),Z976,Z976⟩,⟨(R Z2078 u100 100),(R Z7830 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z3058 121),(R (R (R Z4758 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4944 u26 26),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1265 121),Z6292,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2428,Z3550⟩,⟨⟨(R u1 Z398 1),Z5243,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1694 65),Z6688,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2662,Z3808⟩,⟨⟨(R u7 Z714 7),(R (R Z5380 u26 26) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7060,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2920,Z4104⟩,⟨⟨Z1032,Z5832,Z1032,Z1032⟩,(R Z2161 u46 46),(R u126 Z3204 126),(R (R (R Z4788 u12 12) u26 26) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z4793 u12 12) u26 26) u76 76) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,Z5902,Z1049,Z1049⟩,Z2210,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4949 u26 26),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1279 121),Z6318,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2451 u79 79) u127 127),Z3596⟩,⟨⟨(R u65 Z428 65),Z5278,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1703 65),Z6713,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2699,Z3824⟩,⟨⟨Z774,(R Z5387 u26 26),Z774,Z774⟩,⟨Z1963,(R Z7207 u82 82),Z1963,Z1963⟩,(R Z2929 u128 128),Z4124⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4852 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u54 54),Z6028,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2236,Z3373⟩,⟨⟨Z298,Z5066,Z298,Z298⟩,⟨(R u28 Z1401 28),Z6408,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R (R Z2501 u110 110) u128 128),Z3665⟩,⟨⟨(R Z517 u12 12),(R Z5318 u26 26),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1791,Z6815,Z1791,Z1791⟩,Z2764,Z3859⟩,⟨⟨(R u65 Z851 65),(R (R Z5406 u26 26) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),(R Z7514 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2957 121),(R Z4263 u26 26)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4880 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z6104,Z1182,Z1182⟩,(R (R (R Z2290 u76 76) u100 100) u106 106),Z3445⟩,⟨⟨(R u71 Z329 71),(R Z5142 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1498 u94 94),Z6502,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R (R Z2582 u52 52) u54 54),Z3733⟩,⟨⟨Z625,(R Z5338 u26 26),Z625,Z625⟩,⟨(R u36 Z1836 36),Z6885,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u63 Z2833 63),Z3883⟩,⟨⟨Z952,Z5578,Z952,Z952⟩,⟨Z2044,Z7624,Z2044,Z2044⟩,(R u57 Z3020 57),Z4632⟩⟩,⟨⟨⟨Z141,Z4913,Z141,Z141⟩,⟨Z1225,Z6236,Z1225,Z1225⟩,Z2347,Z3505⟩,⟨⟨(R u71 Z364 71),(R Z5201 u26 26),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1618 28),Z6644,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2647,Z3780⟩,⟨⟨(R Z676 u46 46),(R Z5368 u26 26),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1911,Z6924,Z1911,Z1911⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),(R Z5779 u106 106),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u57 Z2086 57),(R Z3118 u128 128),(R (R Z4770 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4797 u12 12) u26 26) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1073 u87 87),Z5964,(R Z1073 u87 87),(R Z1073 u87 87)⟩,Z2219,Z3321⟩,⟨⟨Z269,Z5005,Z269,Z269⟩,⟨(R (R Z1339 u82 82) u94 94),Z6340,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,Z2459,Z3619⟩,⟨⟨Z440,(R Z5286 u114 114),Z440,Z440⟩,⟨Z1717,Z6761,Z1717,Z1717⟩,(R (R Z2715 u100 100) u114 114),Z3828⟩,⟨⟨(R Z783 u12 12),(R Z5392 u26 26),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1974 u110 110),Z7294,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z2940 57),Z4160⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4859 u12 12) u76 76) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z6036,Z1105,Z1105⟩,Z2240,Z3385⟩,⟨⟨(R u7 Z308 7),Z5071,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 (R (R Z1417 u12 12) u26 26) 28),Z6432,(R u28 (R (R Z1417 u12 12) u26 26) 28),(R u28 (R (R Z1417 u12 12) u26 26) 28)⟩,(R (R Z2506 u110 110) u128 128),Z3674⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5324 u26 26),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1815 u100 100),Z6856,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2770,Z3866⟩,⟨⟨(R Z859 u82 82),(R Z5412 u26 26),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u71 Z2012 71),(R Z7539 u82 82),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121),(R (R Z4289 u26 26) u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4887 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1203,Z6148,Z1203,Z1203⟩,Z2310,Z3458⟩,⟨⟨(R u7 Z336 7),Z5168,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1515 62),Z6516,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2626,Z3739⟩,⟨⟨(R Z647 u79 79),(R Z5344 u26 26),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1876,Z6889,Z1876,Z1876⟩,(R u63 Z2840 63),(R (R Z3978 u12 12) u76 76)⟩,⟨⟨Z967,(R (R Z5611 u106 106) u114 114),Z967,Z967⟩,⟨Z2059,Z7799,Z2059,Z2059⟩,(R u63 (R u57 Z3030 57) 63),Z4709⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4929,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1229 u87 87),Z6252,(R Z1229 u87 87),(R Z1229 u87 87)⟩,Z2405,Z3524⟩,⟨⟨(R u71 Z368 71),(R Z5205 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6660,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2655,Z3786⟩,⟨⟨Z689,(R (R Z5373 u26 26) u106 106),Z689,Z689⟩,⟨Z1922,(R Z6951 u82 82),Z1922,Z1922⟩,Z2907,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z1015,Z5819,Z1015,Z1015⟩,(R u121 Z2121 121),(R (R Z3123 u92 92) u128 128),(R (R (R Z4778 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4819 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1078,Z5980,Z1078,Z1078⟩,Z2224,Z3326⟩,⟨⟨Z289,Z5032,Z289,Z289⟩,⟨(R u28 Z1349 28),(R Z6360 u82 82),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2475 u46 46) u64 64),Z3645⟩,⟨⟨Z483,(R Z5298 u114 114),Z483,Z483⟩,⟨Z1729,(R Z6795 u82 82),Z1729,Z1729⟩,Z2738,Z3832⟩,⟨⟨Z804,(R (R Z5397 u26 26) u114 114),Z804,Z804⟩,⟨(R u7 Z1981 7),(R Z7403 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2949 121),(R Z4190 u26 26)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4863 u12 12) u76 76) u106 106),Z35,Z35⟩,⟨(R (R Z1127 u82 82) u94 94),Z6052,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,(R u36 Z2244 36),Z3415⟩,⟨⟨(R u7 Z314 7),(R (R Z5078 u26 26) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1455,Z6448,Z1455,Z1455⟩,(R u57 Z2518 57),Z3696⟩,⟨⟨Z602,(R (R Z5330 u26 26) u106 106),Z602,Z602⟩,⟨(R u36 Z1820 36),Z6862,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R u126 Z2807 126),Z3875⟩,⟨⟨(R Z885 u26 26),Z5535,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u71 Z2019 71),(R Z7545 u82 82),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2965,(R Z4306 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4895 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1207,(R Z6180 u82 82),Z1207,Z1207⟩,Z2332,Z3473⟩,⟨⟨(R u7 Z340 7),Z5187,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u95 Z1580 95),Z6532,(R u95 Z1580 95),(R u95 Z1580 95)⟩,(R Z2634 u52 52),Z3757⟩,⟨⟨Z653,(R Z5348 u26 26),Z653,Z653⟩,⟨Z1894,Z6895,Z1894,Z1894⟩,Z2863,(R (R (R Z3988 u12 12) u26 26) u76 76)⟩,⟨⟨(R u28 Z972 28),Z5643,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2072,Z7812,Z2072,Z2072⟩,(R u121 Z3046 121),(R (R Z4751 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4941 u26 26),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1235,Z6276,Z1235,Z1235⟩,(R u63 Z2415 63),Z3545⟩,⟨⟨Z387,(R Z5237 u106 106),Z387,Z387⟩,⟨(R u1 Z1672 1),Z6678,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2659,Z3803⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5377 u26 26) u106 106),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1928,(R Z6990 u52 52),Z1928,Z1928⟩,Z2914,(R Z4059 u26 26)⟩,⟨⟨Z1023,Z5828,Z1023,Z1023⟩,(R u121 Z2128 121),(R u62 Z3190 62),(R (R (R Z4784 u12 12) u26 26) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4834 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1084,Z6008,Z1084,Z1084⟩,Z2232,Z3353⟩,⟨⟨Z294,(R Z5057 u26 26),Z294,Z294⟩,⟨(R u95 Z1385 95),(R Z6392 u82 82),(R u95 Z1385 95),(R u95 Z1385 95)⟩,Z2485,Z3653⟩,⟨⟨(R Z491 u106 106),Z5307,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z6803 u82 82),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,(R (R Z2744 u54 54) u61 61),Z3839⟩,⟨⟨(R u1 Z814 1),(R Z5401 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1990 7),(R Z7498 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2953 121),Z4224⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4868 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),Z6080,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2254,Z3427⟩,⟨⟨(R u71 Z318 71),Z5107,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1472 u61 61),Z6476,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u121 Z2550 121),Z3712⟩,⟨⟨Z615,(R (R Z5334 u26 26) u114 114),Z615,Z615⟩,⟨(R u36 Z1827 36),Z6874,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R Z2821 u114 114),Z3879⟩,⟨⟨Z940,Z5555,Z940,Z940⟩,⟨Z2030,(R Z7560 u82 82),Z2030,Z2030⟩,(R u126 (R u121 Z2992 121) 126),Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4904,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1221,Z6212,Z1221,Z1221⟩,(R Z2342 u110 110),Z3498⟩,⟨⟨(R u7 Z344 7),(R Z5197 u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127),Z6628,(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1604 u79 79) u87 87) 95) u127 127)⟩,Z2643,Z3763⟩,⟨⟨Z660,(R Z5364 u26 26),Z660,Z660⟩,⟨Z1900,(R Z6899 u52 52),Z1900,Z1900⟩,(R (R Z2876 u87 87) u127 127),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u28 Z978 28),(R Z5753 u106 106),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2079 u100 100),Z7847,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z3059 121),(R (R Z4761 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4945 u26 26),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1268 121),(R Z6296 u82 82),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2429,Z3551⟩,⟨⟨(R u65 Z415 65),Z5261,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1695 65),Z6700,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2663,Z3809⟩,⟨⟨(R u7 Z716 7),(R Z5382 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7068 u82 82),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2923,Z4105⟩,⟨⟨Z1038,Z5833,Z1038,Z1038⟩,(R Z2162 u46 46),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R (R (R Z4789 u12 12) u26 26) u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4794 u12 12) u26 26) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1058,Z5926,Z1058,Z1058⟩,Z2212,Z3318⟩,⟨⟨Z247,(R Z4950 u26 26),Z247,Z247⟩,⟨(R u121 Z1280 121),Z6324,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2452 u79 79) u127 127),Z3603⟩,⟨⟨(R u65 Z430 65),Z5281,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),(R Z6717 u82 82),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2701,Z3825⟩,⟨⟨(R Z779 u12 12),(R Z5388 u26 26),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1969,Z7275,Z1969,Z1969⟩,(R Z2930 u128 128),(R Z4127 u26 26)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1099 u54 54),Z6029,(R Z1099 u54 54),(R Z1099 u54 54)⟩,Z2237,Z3375⟩,⟨⟨(R u7 Z304 7),Z5068,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1403 28),Z6420,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R Z2503 u110 110) u128 128),Z3668⟩,⟨⟨(R Z518 u12 12),(R Z5319 u26 26),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1808,Z6818,Z1808,Z1808⟩,Z2766,Z3860⟩,⟨⟨(R u65 Z853 65),(R Z5408 u26 26),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),(R Z7515 u82 82),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2958 121),(R Z4271 u26 26)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4883 u12 12) u76 76) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1195,Z6108,Z1195,Z1195⟩,(R (R (R Z2292 u76 76) u100 100) u106 106),Z3446⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z5151 u106 106) u114 114),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u62 Z1504 62),Z6504,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2585 u54 54),Z3735⟩,⟨⟨Z631,(R Z5341 u26 26),Z631,Z631⟩,⟨(R (R u36 Z1839 36) u52 52),Z6886,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R u63 Z2836 63),Z3884⟩,⟨⟨Z958,Z5581,Z958,Z958⟩,⟨(R u36 Z2047 36),(R Z7641 u52 52),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u57 Z3021 57),Z4633⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4914,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1226,(R Z6240 u82 82),Z1226,Z1226⟩,Z2401,Z3506⟩,⟨⟨(R u71 Z365 71),(R (R Z5202 u26 26) u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1623 28),(R Z6648 u52 52),(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2649,Z3782⟩,⟨⟨(R Z677 u46 46),(R Z5369 u26 26),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1919,(R Z6932 u82 82),Z1919,Z1919⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z4026 u12 12) u76 76) u114 114)⟩,⟨⟨Z1002,Z5792,Z1002,Z1002⟩,(R u57 Z2089 57),(R (R Z3119 u92 92) u128 128),(R (R (R Z4774 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4809 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1075 u87 87),Z5968,(R Z1075 u87 87),(R Z1075 u87 87)⟩,Z2220,Z3322⟩,⟨⟨Z270,Z5007,Z270,Z270⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z6348,(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,Z2461,Z3620⟩,⟨⟨Z447,Z5287,Z447,Z447⟩,⟨(R u36 Z1723 36),(R Z6779 u82 82),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2718 u100 100) u114 114),Z3829⟩,⟨⟨Z798,(R Z5393 u26 26),Z798,Z798⟩,⟨(R Z1975 u110 110),Z7299,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z2945 57),Z4170⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4860 u12 12) u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,Z6040,Z1106,Z1106⟩,Z2241,Z3386⟩,⟨⟨(R u7 Z309 7),(R Z5073 u26 26),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z6436,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,Z2507,Z3675⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z5325 u26 26),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1816 u100 100),Z6857,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2771,Z3868⟩,⟨⟨Z868,(R Z5413 u26 26),Z868,Z868⟩,⟨(R u71 Z2013 71),(R Z7541 u82 82),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2962 121),(R (R Z4291 u26 26) u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1204,Z6168,Z1204,Z1204⟩,(R (R Z2316 u46 46) u61 61),Z3469⟩,⟨⟨(R u7 Z337 7),Z5169,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1516 62),Z6520,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2630,Z3750⟩,⟨⟨(R Z649 u79 79),(R Z5345 u26 26),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1879,Z6890,Z1879,Z1879⟩,Z2848,(R (R (R Z3985 u12 12) u26 26) u76 76)⟩,⟨⟨(R Z969 u87 87),(R Z5626 u114 114),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2064,Z7800,Z2064,Z2064⟩,(R u63 (R u57 Z3031 57) 63),(R (R (R Z4735 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4932,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1230 u87 87),Z6264,(R Z1230 u87 87),(R Z1230 u87 87)⟩,Z2406,Z3530⟩,⟨⟨(R u71 Z369 71),(R Z5206 u26 26),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1659,Z6664,Z1659,Z1659⟩,Z2656,Z3787⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5374 u26 26) u106 106),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1923,(R Z6954 u82 82),Z1923,Z1923⟩,Z2908,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z5820,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R u121 Z2123 121),(R u126 (R u121 Z3155 121) 126),(R (R Z4780 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4822 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,Z5984,Z1079,Z1079⟩,Z2225,Z3331⟩,⟨⟨Z290,Z5047,Z290,Z290⟩,⟨(R u95 Z1378 95),(R Z6376 u82 82),(R u95 Z1378 95),(R u95 Z1378 95)⟩,(R (R Z2477 u46 46) u64 64),Z3647⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5299 u114 114),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z6798 u82 82),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,(R (R Z2740 u54 54) u61 61),Z3833⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5398 u26 26),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u7 Z1984 7),(R Z7490 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2950 121),(R Z4191 u26 26)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4864 u12 12) u76 76) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z6056,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,Z2245,Z3422⟩,⟨⟨(R u7 Z315 7),(R Z5080 u26 26),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1464,Z6452,Z1464,Z1464⟩,(R u121 Z2544 121),Z3707⟩,⟨⟨Z603,(R Z5331 u26 26),Z603,Z603⟩,⟨(R u36 Z1822 36),Z6864,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 Z2812 126),Z3876⟩,⟨⟨Z917,(R Z5544 u106 106),Z917,Z917⟩,⟨(R u71 Z2021 71),(R Z7547 u82 82),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4307 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4898 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1208,Z6188,Z1208,Z1208⟩,Z2334,Z3488⟩,⟨⟨(R u7 Z341 7),(R Z5193 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 (R (R Z1600 u79 79) u87 87) 95),Z6604,(R u95 (R (R Z1600 u79 79) u87 87) 95),(R u95 (R (R Z1600 u79 79) u87 87) 95)⟩,(R Z2635 u52 52),Z3759⟩,⟨⟨Z654,(R Z5349 u26 26),Z654,Z654⟩,⟨Z1895,Z6896,Z1895,Z1895⟩,(R (R Z2873 u87 87) u127 127),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z973,(R Z5713 u106 106),Z973,Z973⟩,⟨Z2076,Z7823,Z2076,Z2076⟩,(R u121 Z3047 121),(R (R (R Z4752 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4942 u26 26) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),Z6284,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u63 Z2417 63),Z3546⟩,⟨⟨(R u1 Z389 1),Z5239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1689 65),Z6680,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2660,Z3805⟩,⟨⟨(R u7 Z707 7),(R (R Z5378 u26 26) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7054 u82 82),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2916,Z4068⟩,⟨⟨Z1027,Z5829,Z1027,Z1027⟩,(R Z2157 u46 46),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z4785 u12 12) u26 26) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4835 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1087,Z6012,Z1087,Z1087⟩,Z2233,Z3355⟩,⟨⟨Z295,Z5059,Z295,Z295⟩,⟨(R u95 Z1386 95),(R (R Z6396 u52 52) u82 82),(R u95 Z1386 95),(R u95 Z1386 95)⟩,Z2487,Z3654⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z5313 u26 26),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),Z6807,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,Z2757,Z3840⟩,⟨⟨(R u1 Z817 1),(R (R Z5403 u26 26) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1992 7),(R Z7504 u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2954 121),Z4236⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4877 u12 12) u76 76) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),Z6084,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u36 Z2256 36),Z3428⟩,⟨⟨(R u71 Z319 71),Z5110,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 Z1484 95),Z6484,(R u95 Z1484 95),(R u95 Z1484 95)⟩,(R u121 Z2551 121),Z3713⟩,⟨⟨Z618,(R Z5335 u26 26),Z618,Z618⟩,⟨(R u36 Z1829 36),Z6878,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2825,Z3880⟩,⟨⟨Z941,Z5559,Z941,Z941⟩,⟨Z2038,Z7585,Z2038,Z2038⟩,(R u126 (R u121 Z2998 121) 126),Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4905 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1222,Z6216,Z1222,Z1222⟩,(R Z2344 u110 110),Z3500⟩,⟨⟨(R u71 Z361 71),(R (R Z5198 u26 26) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127),Z6632,(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127),(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127)⟩,Z2644,Z3775⟩,⟨⟨Z663,(R Z5365 u26 26),Z663,Z663⟩,⟨Z1902,Z6900,Z1902,Z1902⟩,(R (R Z2877 u87 87) u127 127),(R (R Z4018 u12 12) u76 76)⟩,⟨⟨(R u28 Z981 28),(R Z5764 u106 106),(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2081 u100 100),(R u121 Z3060 121),(R (R Z4764 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4946 u26 26) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1274 121),Z6300,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2438,Z3581⟩,⟨⟨(R u65 Z418 65),(R Z5262 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),(R Z6704 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2664,Z3820⟩,⟨⟨(R u7 Z720 7),(R Z5383 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1951,Z7069,Z1951,Z1951⟩,(R Z2925 u128 128),Z4108⟩,⟨⟨Z1041,(R Z5853 u114 114),Z1041,Z1041⟩,Z2189,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z4790 u12 12) u26 26) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26991 ok26991)
