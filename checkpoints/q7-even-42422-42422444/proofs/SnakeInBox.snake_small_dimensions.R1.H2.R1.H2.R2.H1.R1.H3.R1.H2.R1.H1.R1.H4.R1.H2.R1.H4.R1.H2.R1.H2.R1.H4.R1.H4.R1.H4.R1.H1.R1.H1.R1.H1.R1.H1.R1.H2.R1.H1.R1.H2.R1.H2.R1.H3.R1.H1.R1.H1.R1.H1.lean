import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36696 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 981879286095626284) (lf 891813891624452122) (lf 155653)) (node (lf 1335331) (lf 1008900880974020652) (lf 1335331) (lf 1335331)) (node (lf 125358017388738) (lf 125351037157460) (lf 125358017388738) (lf 125358017388738)) (node (lf 8781695141208057757862) (lf 5682263784414951669772) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1269899) (lf 105562176553024) (lf 7969759141945038684196) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 112157300195380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1103492969312894996) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 7453250294686092181516) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122309) (lf 126450683002891) (lf 972891879862108198) (lf 46732801122309)) (node (lf 4362477613) (lf 7114244150) (lf 4362477613) (lf 4362477613)) (node (lf 66526426865737) (lf 5682263782215928414216) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 7453223277486374420500) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 864776897476165660) (lf 114362766786634) (lf 18143888187405)) (node (lf 34638576148527) (lf 8265123235300205346880) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025113761) (lf 828753600028393480) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244399) (lf 828752501456273430) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1204363) (lf 9328820276) (lf 6493992592248802672672) (lf 1204363)) (node (lf 1351717) (lf 981879282807259180) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1117012562409111638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 6124994649384040972300) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 774704907278172292) (lf 123151745351691) (lf 7305793448880598712356) (lf 774704907278172292)) (node (lf 216197523944275980) (lf 1117012562409111604) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 6375989323) (lf 1103492970386636836) (lf 6375989323) (lf 6375989323)) (node (lf 7986667575) (lf 1044936278015803404) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805764233) (lf 1117015861950873696) (lf 7453367404769078444074) (lf 10805764233)) (node (lf 3959873587) (lf 9150449853951027707962) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 6272568599774962565128) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293463) (lf 7231916391796985692180) (lf 3293463) (lf 3293463))) (node (node (lf 121506572181645) (lf 1008892084881113116) (lf 936857587298123844) (lf 121506572181645)) (node (lf 4362584112) (lf 1026932871938015304) (lf 4362584112) (lf 4362584112)) (node (lf 7181459491) (lf 8560054936911655288840) (lf 7181459491) (lf 7181459491)) (node (lf 774704900767711243) (lf 7453277321781414592534) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 4630683653) (lf 9060286518) (lf 7305676353091263610912) (lf 4630683653)) (node (lf 125355869642884) (lf 105557411676212) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259970569) (lf 1117012562409242714) (lf 57729259970569) (lf 57729259970569)) (node (lf 60480320978986) (lf 7969687071156861091852) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1302663) (lf 112159514869836) (lf 7305703377987562766374) (lf 1302663)) (node (lf 130303739076749) (lf 918839882200645686) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329751244) (lf 134703463465030) (lf 123159329751244) (lf 123159329751244)) (node (lf 1121530463204868280) (lf 8560262104693537964044) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 828750302433935496) (lf 774704901304713244) (lf 936856486444302384) (lf 828750302433935496)) (node (lf 34638576050203) (lf 8412724206189379584058) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 7010456377123196321800) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 7969876226739257507860) (lf 3162411) (lf 3162411))) (node (node (lf 6375596055) (lf 918828887084269612) (lf 8191327255104513048646) (lf 6375596055)) (node (lf 869298094524989600) (lf 1008926169741606984) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 125909316706469) (lf 1044936277747367944) (lf 125909316706469) (lf 125909316706469)) (node (lf 85770967367708) (lf 936857584211116054) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 581639) (lf 102263641669690) (lf 8560172043696106668064) (lf 581639)) (node (lf 3288653833) (lf 1026926274868150324) (lf 3288653833) (lf 3288653833)) (node (lf 8043708269824413548682) (lf 1103489669972656136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449944113) (lf 936838891842076684) (lf 7449944113) (lf 7449944113))) (node (node (lf 1812127763) (lf 123154362794068) (lf 7969849215037097885734) (lf 1812127763)) (node (lf 7449468967) (lf 136347495497782) (lf 7449468967) (lf 7449468967)) (node (lf 48384216547348) (lf 5682227753418909384712) (lf 48384216547348) (lf 48384216547348)) (node (lf 135255903944894) (lf 936833394820726804) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 102815008792731) (lf 918820090991263772) (lf 8781623053369664536624) (lf 102815008792731)) (node (lf 855787295844155546) (lf 8412634137495366893632) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101321423) (lf 7969714090555602108424) (lf 15101321423) (lf 15101321423)) (node (lf 3260743) (lf 7231817313704694988822) (lf 3260743) (lf 3260743))) (node (node (lf 10625612834976808796176) (lf 837764093523214380) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 981896874993287244) (lf 1613893) (lf 1613893)) (node (lf 4353927054535982596166) (lf 8560181037701221892104) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 94567060127788) (lf 6493992588950267789338) (lf 94567060127788) (lf 94567060127788))))) (node (node (node (node (lf 286739) (lf 1035922481624170540) (lf 1044936278955327514) (lf 286739)) (node (lf 6644080675) (lf 1116987273641525292) (lf 6644080675) (lf 6644080675)) (node (lf 1026932878448541828) (lf 1026940568519524436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 6272559594774731063308) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 1026926274868150283) (lf 7231916400593078714404) (lf 24740957921293)) (node (lf 102815948431523) (lf 123151745450036) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 1103489670912180246) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7010555458514021908492) (lf 1859795) (lf 1859795))) (node (node (lf 10537312403) (lf 1008926172627337306) (lf 8560262118987189125158) (lf 10537312403)) (node (lf 532529) (lf 1035947767908483126) (lf 532529) (lf 532529)) (node (lf 12691900407449987498056) (lf 828743704423596040) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244303) (lf 6272640663966070390804) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397525) (lf 85767678918684) (lf 118761215950936) (lf 88521223397525)) (node (lf 11732417495893667069982) (lf 8412724209487914467392) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1013431976714764496) (lf 7453232278088559411208) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3187075) (lf 6494001593950499291158) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 123154631229492) (lf 8560027928508030550048) (lf 1597587)) (node (lf 3557138469) (lf 1116987273641639980) (lf 3557138469) (lf 3557138469)) (node (lf 1035941177349128326) (lf 1117015860944044118) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991337) (lf 7453160222693544607756) (lf 991337) (lf 991337))) (node (node (lf 7527046286980775231620) (lf 125351037042699) (lf 7969885242734605287460) (lf 7527046286980775231620)) (node (lf 26391299260428) (lf 1117015860944044084) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929))) (node (node (lf 14563860617) (lf 125351439925259) (lf 8191264189316566958122) (lf 14563860617)) (node (lf 12550824083) (lf 1008908577555415098) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 7231799291609604079624) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 7969786154746709934100) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615939724) (lf 8412697168098940895260) (lf 936859786321412164) (lf 8117414157133615939724)) (node (lf 106115691421881) (lf 119852807913544) (lf 106115691421881) (lf 106115691421881)) (node (lf 15504007331) (lf 7305703361494888349704) (lf 15504007331) (lf 15504007331)) (node (lf 85771235541020) (lf 891813891356016662) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 11074084997) (lf 9328820278) (lf 7305703374689027883040) (lf 11074084997)) (node (lf 6912663591) (lf 5771804724) (lf 6912663591) (lf 6912663591)) (node (lf 468422744657657864) (lf 1117015860944126048) (lf 468422744657657864) (lf 468422744657657864)) (node (lf 15906676909) (lf 6272613637970259607564) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 1026932871938015243) (lf 8560081975002093977638) (lf 1695903)) (node (lf 8707709976289488486540) (lf 1008911876090232886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15034097868) (lf 134704134651972) (lf 15034097868) (lf 15034097868)) (node (lf 1941725) (lf 7231799298206673846292) (lf 1941725) (lf 1941725))) (node (node (lf 972878685320429704) (lf 8264916049926136627228) (lf 7453376415266868084784) (lf 972878685320429704)) (node (lf 34088820228122) (lf 9150620990736868098106) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332690034767) (lf 7969687068957837836296) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309867) (lf 936857584076898324) (lf 3309867) (lf 3309867))) (node (node (lf 12819112095) (lf 1008900880973856812) (lf 8781695123058330501190) (lf 12819112095)) (node (lf 5033746499) (lf 1117012562409111624) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 936853185225015304) (lf 130307497435301) (lf 130307497435301)) (node (lf 981870490002604060) (lf 1044949472826425366) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1630343) (lf 102260219002891) (lf 8781695102167609573408) (lf 1630343)) (node (lf 7046832165) (lf 112155286896692) (lf 7046832165) (lf 7046832165)) (node (lf 1679437) (lf 1103500665089097736) (lf 1679437) (lf 1679437)) (node (lf 7382827056) (lf 828753600296828940) (lf 7382827056) (lf 7382827056))) (node (node (lf 12013707411) (lf 7114227723) (lf 7969876236634862157862) (lf 12013707411)) (node (lf 12819243183) (lf 1008918473160097846) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 6272523563778688778248) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 6125039689778361270292) (lf 3260675) (lf 3260675))) (node (node (lf 120409073885339) (lf 1008892084880850972) (lf 1044939579503476798) (lf 120409073885339)) (node (lf 12685107373) (lf 981890277923520576) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926708908190) (lf 6125057697579801018376) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244363) (lf 6125039690877872898070) (lf 3244363) (lf 3244363))) (node (node (lf 10625756967207516209168) (lf 864785692092792876) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55530505150531) (lf 112157300277324) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608643239) (lf 8560199052099731406856) (lf 128108608643239) (lf 128108608643239)) (node (lf 837764098019508268) (lf 6272640667264605274138) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1138821) (lf 9328574516) (lf 8560172040397571784730) (lf 1138821)) (node (lf 12013838499) (lf 8412634126500250615852) (lf 12013838499) (lf 12013838499)) (node (lf 47833655337027) (lf 1035951066443415636) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047274569) (lf 7231790286609372577804) (lf 7047274569) (lf 7047274569))) (node (node (lf 80999653353768227677749252) (lf 112159246352456) (lf 7969786163542802956324) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 119852807929908) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 130305886822541) (lf 1103492969715548186) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 7969786150348663422988) (lf 2040053) (lf 2040053))) (node (node (lf 10256777031044682629126) (lf 119856096428122) (lf 8781695105466144456742) (lf 10256777031044682629126)) (node (lf 105564995961004) (lf 123152416636982) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909840411) (lf 936830095480487944) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178773) (lf 7305658332095684329492) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 85769021095964) (lf 999917876880851032) (lf 103914386186389)) (node (lf 12953575611) (lf 1026926275271098432) (lf 12953575611) (lf 12953575611)) (node (lf 1013431976446263456) (lf 8560036922513145774088) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9060122635) (lf 7453232285785140805654) (lf 9060122635) (lf 9060122635)))) (node (node (node (lf 872488965) (lf 126453166161972) (lf 7231871362397781671968) (lf 872488965)) (node (lf 55528894341157) (lf 9150566939844758159404) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 136347495776342) (lf 48933166964805) (lf 48933166964805)) (node (lf 136355080093924) (lf 6125012663782550487052) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647185) (lf 9060565064) (lf 999913477492162596) (lf 647185)) (node (lf 95119232770189) (lf 1117019159478976564) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 1103509463195516966) (lf 16040730831) (lf 16040730831)) (node (lf 8121024600) (lf 936857583540027404) (lf 8121024600) (lf 8121024600))) (node (node (lf 14563942549) (lf 1117018061242564708) (lf 909828291610361904) (lf 14563942549)) (node (lf 29140413874196) (lf 918836585679126586) (lf 29140413874196) (lf 29140413874196)) (node (lf 999920078253801626) (lf 7969669054559328321544) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178785) (lf 114361558532116) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 8486511165991677591580) (lf 1044949475913433156) (lf 2214846491)) (node (lf 106115691323553) (lf 7114227784) (lf 106115691323553) (lf 106115691323553)) (node (lf 55531981545509) (lf 8560081958509419560968) (lf 55531981545509) (lf 55531981545509)) (node (lf 85766739034123) (lf 1044936278686892054) (lf 85766739034123) (lf 85766739034123)))) (node (node (node (lf 13221601413) (lf 123154362794038) (lf 909828290536620064) (lf 13221601413)) (node (lf 95668720124038) (lf 102259413696564) (lf 95668720124038) (lf 95668720124038)) (node (lf 58829979639883) (lf 1103458883646619656) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960551) (lf 7305631306099873546252) (lf 7449960551) (lf 7449960551))) (node (node (lf 2214731789) (lf 1117004865827602439) (lf 891813892429758502) (lf 2214731789)) (node (lf 3288719403) (lf 112155286896694) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 1103500669249847366) (lf 5704933443) (lf 5704933443)) (node (lf 16577847519) (lf 6051225691885624573972) (lf 16577847519) (lf 16577847519))) (node (node (lf 32437539397651) (lf 9150359765465805717532) (lf 936859784979234864) (lf 32437539397651)) (node (lf 105016045559963) (lf 105558888218688) (lf 105016045559963) (lf 105016045559963)) (node (lf 105784551419033653416149022) (lf 6272613635771236352008) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309887) (lf 8560199058696801173524) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 1116987273641361452) (lf 8781695136252470034526) (lf 14966579355)) (node (lf 13624713411) (lf 1117015860944044104) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 936856483759947784) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1035913685531148316) (lf 828750302701420570) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 9740205138888510980100) (lf 981886979388424203) (lf 7305658340891777351716) (lf 9740205138888510980100)) (node (lf 57177826181128) (lf 123151745351732) (lf 57177826181128) (lf 57177826181128)) (node (lf 42336164282380) (lf 1103466580496564236) (lf 42336164282380) (lf 42336164282380)) (node (lf 974899) (lf 7453232280287582666764) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 136347495596043) (lf 936857585284857894) (lf 14161207443)) (node (lf 16040452267) (lf 119852807913526) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 7231754255613330292744) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211529) (lf 7231844334202947633172) (lf 3211529) (lf 3211529))) (node (node (lf 8043492070650799079562) (lf 7527109337371195686940) (lf 999906881764573252) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 105560230494272) (lf 12684992669) (lf 12684992669)) (node (lf 53332622901280) (lf 7231862342004387381256) (lf 53332622901280) (lf 53332622901280)) (node (lf 3178841) (lf 7305631311597431685142) (lf 3178841) (lf 3178841))) (node (node (lf 12953329823) (lf 8412580083304722071596) (lf 12953329823) (lf 12953329823)) (node (lf 55531042054213) (lf 9150566957436944203852) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288199) (lf 1044949471886901256) (lf 135805324288199) (lf 135805324288199)) (node (lf 94567060275244) (lf 7453232287984164061210) (lf 94567060275244) (lf 94567060275244))))) (node (node (node (node (lf 1138823) (lf 9328721972) (lf 7969903251635556663322) (lf 1138823)) (node (lf 15235080355) (lf 1008900880974118956) (lf 15235080355) (lf 15235080355)) (node (lf 47834057990211) (lf 1117019159478976596) (lf 47834057990211) (lf 47834057990211)) (node (lf 7047274569) (lf 7969660049559096819724) (lf 7047274569) (lf 7047274569))) (node (node (lf 81000834017453136196747268) (lf 9060401224) (lf 909828290805055524) (lf 81000834017453136196747268)) (node (lf 26941055131685) (lf 136347495612468) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 1103509462792863776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147479) (lf 891813890684928012) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805764245) (lf 1035951068658057312) (lf 909828291207708714) (lf 10805764245)) (node (lf 12886352044) (lf 1117019159478976566) (lf 12886352044) (lf 12886352044)) (node (lf 51683154018330) (lf 5682272789415183171592) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162391) (lf 8191102047635353419796) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 981870486714220572) (lf 8191237178713918963774) (lf 88521223348365)) (node (lf 12819325087) (lf 112155823800392) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 7010528434717234380808) (lf 7181475939) (lf 7181475939)) (node (lf 9060384779) (lf 7453250300183650320406) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 1409392645) (lf 136348770959412) (lf 7969741125347505913888) (lf 1409392645)) (node (lf 125355869642914) (lf 9150593961442522431532) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 9150593986731289870426) (lf 48933166964745) (lf 48933166964745)) (node (lf 16644907238) (lf 7010456379322219577356) (lf 16644907238) (lf 16644907238))) (node (node (lf 81605370723245044590002182) (lf 136347495497739) (lf 6494019617145101828134) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 1008908577555300406) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 1103492971191943216) (lf 14966972615) (lf 14966972615)) (node (lf 1121531563521933528) (lf 8191264172823892541452) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416458889) (lf 1117019160754192486) (lf 1044936280431722544) (lf 12416458889)) (node (lf 531458844581576726) (lf 1008908577555529786) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14832853197) (lf 5903651732698609958920) (lf 14832853197) (lf 14832853197)) (node (lf 3211559) (lf 8560145015501272629268) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 9150620974244193681436) (lf 8560199086184591867974) (lf 2080595991)) (node (lf 106115288670369) (lf 125351037157448) (lf 106115288670369) (lf 106115288670369)) (node (lf 55531914428452) (lf 909828288926007304) (lf 55531914428452) (lf 55531914428452)) (node (lf 918820095219302428) (lf 936856484699471894) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1105927) (lf 9329000502) (lf 7305766425083811184672) (lf 1105927)) (node (lf 1035923583015338118) (lf 105558753935412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1103472077786349576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 6272631652368769122316) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288604689) (lf 5772050443) (lf 999900283486847014) (lf 3288604689)) (node (lf 3154468903) (lf 123151745351734) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1103509466550960216) (lf 14698569875) (lf 14698569875)) (node (lf 16510730462) (lf 7010456383720266088468) (lf 16510730462) (lf 16510730462))) (node (node (lf 85231410240267290920763402) (lf 85769020932124) (lf 972891880533196848) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 105560230395968) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913148743045081579550) (lf 7231844327605877866504) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227973) (lf 8560289130689348747284) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 94563637575724) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 126450951569480) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 7453376393276635529224) (lf 61029942616103) (lf 61029942616103)) (node (lf 1116978478823964700) (lf 7453205266386399789082) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 221195) (lf 1035930178205564986) (lf 8560036937906308562980) (lf 221195)) (node (lf 58827831877675) (lf 136347495497780) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 1103472078591655956) (lf 130306155323595) (lf 130306155323595)) (node (lf 64877763379250) (lf 8781397853597086302220) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1220629) (lf 123151745466379) (lf 936859784308146214) (lf 1220629)) (node (lf 1450033) (lf 7114227766) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 7969624018563054534664) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 7969714097152671875092) (lf 3178765) (lf 3178765))) (node (node (lf 1286173) (lf 864776895194464284) (lf 972886383511928902) (lf 1286173)) (node (lf 35738356244527) (lf 1026926274868330560) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025212113) (lf 7969732104954111623176) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244383) (lf 8560009908611962896406) (lf 3244383) (lf 3244383))) (node (node (lf 15100813469) (lf 918828887084433452) (lf 15100813469) (lf 15100813469)) (node (lf 97926681079912863791333380) (lf 9150621000632472748108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 8781623031379431981064) (lf 135805726941351) (lf 135805726941351)) (node (lf 94563637493771) (lf 936842191316533274) (lf 94563637493771) (lf 94563637493771)))))) (node (node (node (node (node (lf 155655) (lf 1008900883859898412) (lf 909828290133966874) (lf 155655)) (node (lf 2617548835) (lf 1026915279751938092) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 7114244180) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076843046387410583718) (lf 5903624713299868942348) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1400971) (lf 918839882200645643) (lf 8560054952304818077732) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 1117004865827602484) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130305886871693) (lf 1103500665894404116) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023651) (lf 936842190377009164) (lf 2023651) (lf 2023651))) (node (node (lf 10182836931262867980292) (lf 9329000534) (lf 999913477626380326) (lf 10182836931262867980292)) (node (lf 401453) (lf 136347495612470) (lf 401453) (lf 401453)) (node (lf 66526963769417) (lf 5903624711100845686792) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 936838892378947604) (lf 3326221) (lf 3326221))) (node (node (lf 17594132414484) (lf 9150449837458353291292) (lf 972888582535184458) (lf 17594132414484)) (node (lf 34638576148511) (lf 8412697187890150195264) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709890961617) (lf 7010510420318724866056) (lf 123709890961617) (lf 123709890961617)) (node (lf 3285391) (lf 7231862349700968775702) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 9060401204) (lf 7305649331493499338784) (lf 1335435)) (node (lf 3557072931) (lf 1008900880974135340) (lf 3557072931) (lf 3557072931)) (node (lf 98531217821732469624815622) (lf 1026943867054456918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032805) (lf 6272568601973985820684) (lf 8121032805) (lf 8121032805))) (node (node (lf 918820095354028164) (lf 123154631229512) (lf 936856485638996004) (lf 918820095354028164)) (node (lf 26391299309604) (lf 1026943867054456884) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731147) (lf 134704134389796) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 7305766414088694906892) (lf 2040055) (lf 2040055))) (node (node (lf 12416458903) (lf 1117015860944044043) (lf 8560172049193664806954) (lf 12416458903)) (node (lf 3959840803) (lf 918836583665827898) (lf 3959840803) (lf 3959840803)) (node (lf 121510733373595) (lf 6493929528659879837704) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 7305703368091958116372) (lf 3326231) (lf 3326231))) (node (node (lf 6936696433977169445004) (lf 1026906483659030556) (lf 7969885260326791331908) (lf 6936696433977169445004)) (node (lf 4362584096) (lf 112157300195400) (lf 4362584096) (lf 4362584096)) (node (lf 15504023779) (lf 828759097586614280) (lf 15504023779) (lf 15504023779)) (node (lf 774704907143184412) (lf 936845489583030294) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 4630814725) (lf 4832280587) (lf 7453250305681208459296) (lf 4630814725)) (node (lf 3154436131) (lf 4832280628) (lf 3154436131) (lf 3154436131)) (node (lf 57730333745161) (lf 8486529217773582450784) (lf 57730333745161) (lf 57730333745161)) (node (lf 60480320782378) (lf 8559982881516640485388) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1433735) (lf 981896878281670732) (lf 7453277330577507614758) (lf 1433735)) (node (lf 6936768500368374268044) (lf 105558753935414) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027440332) (lf 134705745166440) (lf 14027440332) (lf 14027440332)) (node (lf 2007277) (lf 8781695091172493295628) (lf 2007277) (lf 2007277))) (node (node (lf 972865490509791368) (lf 774704901438930972) (lf 7969876242132420296752) (lf 972865490509791368)) (node (lf 32439015923739) (lf 8486511182484352008250) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197264028) (lf 7305604282303086018568) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3195179) (lf 8191237155624174780436) (lf 3195179) (lf 3195179))) (node (node (lf 6375858207) (lf 94563637559340) (lf 8560262136579375169606) (lf 6375858207)) (node (lf 1597507) (lf 1026940568519524424) (lf 1597507) (lf 1597507)) (node (lf 130307766132933) (lf 7231979435594699227144) (lf 130307766132933) (lf 130307766132933)) (node (lf 85767678558219) (lf 8191246163922941165590) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 1122439) (lf 102259413696523) (lf 8560181050895361425440) (lf 1122439)) (node (lf 7046832167) (lf 1035933474257109044) (lf 7046832167) (lf 7046832167)) (node (lf 927853687049044106) (lf 1103490769484300296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 901224) (lf 7969732107153134878732) (lf 901224) (lf 901224))) (node (node (lf 5570256915) (lf 123154631229524) (lf 7305793449980110340134) (lf 5570256915)) (node (lf 7449600047) (lf 112155823800374) (lf 7449600047) (lf 7449600047)) (node (lf 48384216432660) (lf 5903588682303826657288) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162371) (lf 7969687075554907602964) (lf 3162371) (lf 3162371))) (node (node (lf 120407194837147) (lf 85767544553500) (lf 891817192172601406) (lf 120407194837147)) (node (lf 846779546229620890) (lf 8486421113790339317824) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321375) (lf 8191075019440519381000) (lf 15101321375) (lf 15101321375)) (node (lf 3342663) (lf 7453178242589612261398) (lf 3342663) (lf 3342663))) (node (node (lf 10625756950164884652048) (lf 9150422824656682041388) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336097181763) (lf 1008918473160163404) (lf 42336097181763) (lf 42336097181763)) (node (lf 4353927054535982596134) (lf 936859782294880264) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 94567328563244) (lf 7305649328194964455450) (lf 94567328563244) (lf 94567328563244))))) (node (node (node (node (lf 548883) (lf 94565113888779) (lf 7453340374375221149722) (lf 548883)) (node (lf 2886000675) (lf 918828887755554860) (lf 2886000675) (lf 2886000675)) (node (lf 125358017388676) (lf 1035947767908483156) (lf 125358017388676) (lf 125358017388676)) (node (lf 7047274597) (lf 6493920523659648335884) (lf 7047274597) (lf 7047274597))) (node (node (lf 24740957888517) (lf 1035933474257109003) (lf 7305703376888051138596) (lf 24740957888517)) (node (lf 102816082649251) (lf 125351037141044) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510062301325) (lf 1103509462121775126) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 7231916387398939181068) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 1026940568519524363) (lf 8781623047872106397734) (lf 10537312389)) (node (lf 401425) (lf 119853881704502) (lf 401425) (lf 401425)) (node (lf 16711950553) (lf 7231790284410349322248) (lf 16711950553) (lf 16711950553)) (node (lf 3260687) (lf 6494001592850987663380) (lf 3260687) (lf 3260687))) (node (node (lf 88521223397517) (lf 981870486714122268) (lf 122059750834270) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 8486511185782886891584) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8302034753247350751392) (lf 936839991085285384) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3219847) (lf 828753600967917590) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 125351036878859) (lf 6272640670563140157472) (lf 1597603)) (node (lf 6778363941) (lf 8265123224305089069100) (lf 6778363941) (lf 6778363941)) (node (lf 126457193447558) (lf 1035953265466703958) (lf 126457193447558) (lf 126457193447558)) (node (lf 860233) (lf 936831195260567564) (lf 860233) (lf 860233))) (node (node (lf 139275) (lf 125353654517832) (lf 8560181053094384680996) (lf 139275)) (node (lf 97318390292645) (lf 1035953265466703924) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 1103489671985922086) (lf 14027448523) (lf 14027448523)) (node (lf 66528373178456) (lf 936856484028383244) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 14564139159) (lf 125353654567012) (lf 8560199070791429079082) (lf 14564139159)) (node (lf 102266595197074) (lf 1026922976333332538) (lf 102266595197074) (lf 102266595197074)) (node (lf 120410684874907) (lf 7305586267904576503816) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 8560081965106489327636) (lf 3277083) (lf 3277083))) (node (node (lf 8117414155484147122316) (lf 8486484144393913319452) (lf 8560199085085080240196) (lf 8117414155484147122316)) (node (lf 106115691421857) (lf 123151745450056) (lf 106115691421857) (lf 106115691421857)) (node (lf 1035953273856082082) (lf 7453277314084833198088) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 837755296490422283) (lf 909828289865531414) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 13221568645) (lf 9060401206) (lf 7453277327278972731424) (lf 13221568645)) (node (lf 30239724199971) (lf 119852807667764) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 9150621013826612281444) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 828750301761896460) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695919) (lf 1035940071326973963) (lf 8781442903887011250214) (lf 1695919)) (node (lf 8707709974640019669132) (lf 1026926274868150326) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 1103500669115629636) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 7305586274501646270484) (lf 1941693) (lf 1941693))) (node (node (lf 972878685320413320) (lf 8412490002516081475612) (lf 936857585955946544) (lf 972878685320413320)) (node (lf 32438948806682) (lf 1116994970223198266) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690034719) (lf 8781343808202534502408) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326251) (lf 7969885233938512265236) (lf 3326251) (lf 3326251))) (node (node (lf 14966595743) (lf 1026915279751774252) (lf 999913480042299466) (lf 14966595743)) (node (lf 6644392003) (lf 1026943867054456904) (lf 6644392003) (lf 6644392003)) (node (lf 9003074085041039229124) (lf 8191210127429340741640) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 1008892084880637963) (lf 6051252716781923729434) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1122313) (lf 102263910203450) (lf 6272640672762163413028) (lf 1122313)) (node (lf 7046733833) (lf 5637734452) (lf 7046733833) (lf 7046733833)) (node (lf 42336231399437) (lf 1103503963624030216) (lf 42336231399437) (lf 42336231399437)) (node (lf 852016) (lf 7010510422517748121612) (lf 852016) (lf 852016))) (node (node (lf 14161191059) (lf 9329000532) (lf 8191237165519779430438) (lf 14161191059)) (node (lf 16040468655) (lf 1035940071326974006) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 6493884492663606050824) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 6272613642368306118676) (lf 3293443) (lf 3293443))) (node (node (lf 120409073901723) (lf 1026906483658768412) (lf 891820490707484740) (lf 120409073901723)) (node (lf 12685107357) (lf 1008911876090396736) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 6272631650169745866760) (lf 1843297) (lf 1843297)) (node (lf 3260747) (lf 6493974572352735019030) (lf 3260747) (lf 3260747))) (node (node (lf 10805829789) (lf 864785692227010604) (lf 10805829789) (lf 10805829789)) (node (lf 46734412161093) (lf 1117004865827684428) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726957799) (lf 8781559980984648679432) (lf 135805726957799) (lf 135805726957799)) (node (lf 864785690750451719) (lf 828753601236353050) (lf 864785690750451719) (lf 864785690750451719))))) (node (node (node (node (lf 1204357) (lf 102263909990452) (lf 7453376403172240179226) (lf 1204357)) (node (lf 15235063971) (lf 9150503889449974857772) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 123152416637012) (lf 47834058006599) (lf 47834058006599)) (node (lf 860263) (lf 7305577262904345001996) (lf 860263) (lf 860263))) (node (node (lf 81000833945388945089052676) (lf 112159514787912) (lf 8560081973902582349860) (lf 81000833945388945089052676)) (node (lf 837764100167843978) (lf 123151745466420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854109071898132676) (lf 1103472079396962336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007269) (lf 8191147079233580695564) (lf 2007269) (lf 2007269))) (node (node (lf 10256777044239291965446) (lf 1117012562409111559) (lf 7453277332776530870314) (lf 10256777044239291965446)) (node (lf 11879694508) (lf 1117015860944044086) (lf 11879694508) (lf 11879694508)) (node (lf 50033349713947) (lf 7969660047360073564168) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195157) (lf 7453232284685629177876) (lf 3195157) (lf 3195157))) (node (node (lf 121506572230805) (lf 1116978477548503068) (lf 1044953873154637912) (lf 121506572230805)) (node (lf 12953575599) (lf 9150611986836148224064) (lf 12953575599) (lf 12953575599)) (node (lf 1013430876934635680) (lf 8781397851398063046664) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 9328574471) (lf 936839992024809494) (lf 9328574471) (lf 9328574471)))) (node (node (node (lf 1409359877) (lf 7113965579) (lf 7305658338692754096160) (lf 1409359877)) (node (lf 55528894275589) (lf 8412724198492798189612) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259987013) (lf 8412724223781565628506) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093924) (lf 6272586616372495335436) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 385031) (lf 9329000520) (lf 1044949473765949476) (lf 385031)) (node (lf 130303739125901) (lf 136347495776308) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 1103492970789290026) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456473) (lf 7969885229540465754124) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416360585) (lf 126450951569419) (lf 114361558761520) (lf 12416360585)) (node (lf 3557064724) (lf 9150503897146556252218) (lf 3557064724) (lf 3557064724)) (node (lf 990912328639266970) (lf 8191029983444245594120) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211553) (lf 1044936278552674324) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 1008892085552283676) (lf 8191327254005001420868) (lf 2214846487)) (node (lf 106115557171377) (lf 136347495596104) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 855785093397463048) (lf 57731139018789) (lf 57731139018789)) (node (lf 85771235688476) (lf 7453340372176197894166) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 11074183301) (lf 123151745204235) (lf 114361558630432) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1116994970222805044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 1103463281693196296) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960495) (lf 7453205258689818394636) (lf 7449960495) (lf 7449960495))) (node (node (lf 3288473613) (lf 1117004865827602443) (lf 909828290939273254) (lf 3288473613)) (node (lf 3288719399) (lf 5637734454) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 1103509465343000646) (lf 5704933395) (lf 5704933395)) (node (lf 16577847487) (lf 6125012668180596998164) (lf 16577847487) (lf 16577847487))) (node (node (lf 50031738724379) (lf 85766739230748) (lf 7969903263730184568880) (lf 50031738724379)) (node (lf 103916399583387) (lf 981890277923422272) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913153249393756520478) (lf 6493974564656153624584) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3350935) (lf 972891878654148628) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 864785690750533676) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 1035953265466703944) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041038983332) (lf 7969876220142187741192) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 85771235967004) (lf 7010483408616565243930) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 9195012228) (lf 1026922976333217803) (lf 7453232293481722200100) (lf 9195012228)) (node (lf 1400875) (lf 125351037042740) (lf 1400875) (lf 1400875)) (node (lf 5167939596) (lf 1103472078054785036) (lf 5167939596) (lf 5167939596)) (node (lf 811091) (lf 936839991353720844) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 119855827861590) (lf 7969885243834116915238) (lf 12013756563)) (node (lf 12819226791) (lf 123151745450038) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 7305541231908302716936) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227913) (lf 7305631310497920057364) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539944263818) (lf 8412553052910864777244) (lf 1044942878038360132) (lf 8043618172539944263818)) (node (lf 864795044787617948) (lf 1116998268757901376) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 6510329888) (lf 7305649318299359805448) (lf 6510329888) (lf 6510329888)) (node (lf 3227993) (lf 7453205264187376533526) (lf 3227993) (lf 3227993))) (node (node (lf 15100813471) (lf 8486367059599694495788) (lf 15100813471) (lf 15100813471)) (node (lf 55531042086981) (lf 8412724216084984234060) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288167) (lf 1071971069651173384) (lf 135805324288167) (lf 135805324288167)) (node (lf 94567328710700) (lf 6494019610548032061466) (lf 94567328710700) (lf 94567328710700))))) (node (node (node (node (lf 1204359) (lf 112159514787892) (lf 8560199061995336056858) (lf 1204359)) (node (lf 12013887651) (lf 1026915279752036396) (lf 12013887651) (lf 12013887651)) (node (lf 56630151012419) (lf 136347495776340) (lf 56630151012419) (lf 56630151012419)) (node (lf 8121032805) (lf 8191020978444014092300) (lf 8121032805) (lf 8121032805))) (node (node (lf 95118293049477) (lf 9328836680) (lf 114361558663204) (lf 95118293049477)) (node (lf 26941055131661) (lf 1008926169741606964) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 1103478676735262756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147447) (lf 909828289194442764) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659209) (lf 1035951066443415563) (lf 114361558712362) (lf 10134659209)) (node (lf 1466419) (lf 136347495776310) (lf 1466419) (lf 1466419)) (node (lf 50033282596890) (lf 5903633718300100444168) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211543) (lf 8560036929110215540756) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638221) (lf 1008892084881096732) (lf 936857586895470654) (lf 103914654638221)) (node (lf 864796144299262110) (lf 112155958018120) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 7305676339897124077576) (lf 7181492323) (lf 7181492323)) (node (lf 9060401163) (lf 828759098526138390) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 2483134469) (lf 102263909990454) (lf 8560036935707285307424) (lf 2483134469)) (node (lf 1026915284114751620) (lf 9150611975841031946284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 1026940568922259546) (lf 57729259986953) (lf 57729259986953)) (node (lf 16644907236) (lf 7231817308207136849932) (lf 16644907236) (lf 16644907236))) (node (node (lf 1302667) (lf 136348770959432) (lf 828755801064947750) (lf 1302667)) (node (lf 103915728511117) (lf 102261695397942) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 134704134488112) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521933496) (lf 8781559983183671934988) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563942537) (lf 136348502524010) (lf 7453340386469849055280) (lf 14563942537)) (node (lf 16711688377) (lf 1116994970223034426) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 6125012661583527231496) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 7305793440084505690132) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 1116978477548781596) (lf 972891882009591878) (lf 4228112411)) (node (lf 869299194305118384) (lf 126450683002952) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57181383196708) (lf 114361558433800) (lf 57181383196708) (lf 57181383196708)) (node (lf 85770967351324) (lf 7969876227838769135638) (lf 85770967351324) (lf 85770967351324)))) (node (node (node (lf 73735) (lf 136348502523958) (lf 7453340377673756033056) (lf 73735)) (node (lf 3288653861) (lf 105558888153140) (lf 3288653861) (lf 3288653861)) (node (lf 120410416455883) (lf 1103473177297993736) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 6493992581253686394892) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 9328836692) (lf 1044936279760633894) (lf 1204243)) (node (lf 4228243499) (lf 125351037042742) (lf 4228243499) (lf 4228243499)) (node (lf 119860928987282) (lf 1103509466953613406) (lf 119860928987282) (lf 119860928987282)) (node (lf 16510730430) (lf 7231817312605183361044) (lf 16510730430) (lf 16510730430))) (node (node (lf 85232590831888008332066826) (lf 1116978477548339228) (lf 1044949474571255856) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 1116998268757803072) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195727) (lf 7305631303900850290696) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162439) (lf 5903651740395191353366) (lf 3162439) (lf 3162439))) (node (node (lf 53328528777233) (lf 981879282806997036) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 1117019159478976584) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 936857583271591944) (lf 57731273252903) (lf 57731273252903)) (node (lf 94567060111404) (lf 7969714100451206758426) (lf 94567060111404) (lf 94567060111404)))) (node (node (node (lf 352267) (lf 102263910383674) (lf 6494019616045590200356) (lf 352267)) (node (lf 58827831894059) (lf 112155823800372) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 1103478675661520916) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023669) (lf 828755799320117260) (lf 2023669) (lf 2023669))) (node (node (lf 29139004465171) (lf 123154631229526) (lf 7969903258232626429990) (lf 29139004465171)) (node (lf 3288719405) (lf 136347495596086) (lf 3288719405) (lf 3288719405)) (node (lf 66526426882121) (lf 8190984947447971807240) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 8560009907512451268628) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236565) (lf 8043645193033766928412) (lf 999907981276201030) (lf 18143888236565)) (node (lf 35738356244511) (lf 1035933474257289280) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025212065) (lf 8560027915313891016712) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277151) (lf 6125057705276382412822) (lf 3277151) (lf 3277151))) (node (node (lf 123708011454621) (lf 94563637723180) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115943859833552900) (lf 1117004865827848268) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143297191) (lf 8560289124092278980616) (lf 131407143297191) (lf 131407143297191)) (node (lf 94567328809004) (lf 828759098794573850) (lf 94567328809004) (lf 94567328809004)))))) (node (node (node (node (node (lf 155659) (lf 1026915279751708683) (lf 114361558581274) (lf 155659)) (node (lf 2885984291) (lf 1035922479140896812) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 136347495612500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 6051198665889813790732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1663115) (lf 105558753935371) (lf 828759099465662500) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 5772050484) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 1103509461987557396) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023635) (lf 7969759128750899150860) (lf 2023635) (lf 2023635))) (node (node (lf 10182981046450943836164) (lf 136348502523990) (lf 1044949473900167206) (lf 10182981046450943836164)) (node (lf 35737416605713) (lf 1008926169741606966) (lf 35737416605713) (lf 35737416605713)) (node (lf 12691792317210438565960) (lf 6124985639985762959368) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162383) (lf 7969732111551181389844) (lf 3162383) (lf 3162383))) (node (node (lf 17594132414476) (lf 918820090991411228) (lf 999910180299456586) (lf 17594132414476)) (node (lf 96111964126363120197550110) (lf 8486484164185122619456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709890896033) (lf 7231871349203642138632) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309935) (lf 7453223278585886048278) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597579) (lf 119852807651339) (lf 7453223284083444187168) (lf 1597579)) (node (lf 29140078338083) (lf 1026915279752052780) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 1035951066443415638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258185) (lf 6493929530858903093260) (lf 7047258185) (lf 7047258185))) (node (node (lf 918828891447050372) (lf 125351037042695) (lf 8560172045895129923620) (lf 918828891447050372)) (node (lf 26391299309580) (lf 1035951066443415604) (lf 26391299309580) (lf 26391299309580)) (node (lf 6375989319) (lf 1103500666968145956) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 7453340366678639755276) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942551) (lf 1035953265466703883) (lf 8560181056392919564330) (lf 14563942551)) (node (lf 3959840787) (lf 102260219117626) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066955) (lf 828744803935240200) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 7453277320681902964756) (lf 3162395) (lf 3162395))) (node (node (lf 8117288054694580748428) (lf 85769021210652) (lf 8191246189211708604484) (lf 8117288054694580748428)) (node (lf 35738289045536) (lf 1117004865827602504) (lf 35738289045536) (lf 35738289045536)) (node (lf 15369789635) (lf 7010555456314998652936) (lf 15369789635) (lf 15369789635)) (node (lf 85765396856843) (lf 7969786155846221561878) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 9463472261) (lf 112159514787894) (lf 828759099197227040) (lf 9463472261)) (node (lf 3691307043) (lf 112155286749236) (lf 3691307043) (lf 3691307043)) (node (lf 468422744657674308) (lf 9150612004428334268512) (lf 468422744657674308) (lf 468422744657674308)) (node (lf 58830449360938) (lf 6051252709085342334988) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695879) (lf 1008918476045942860) (lf 936845490656772134) (lf 1695879)) (node (lf 8707709976289488486564) (lf 105558888153142) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159329751244) (lf 1103492972131467326) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007261) (lf 6124994653782087483412) (lf 2007261) (lf 2007261))) (node (node (lf 972878685320429716) (lf 774704902646890524) (lf 8191237171017337569328) (lf 972878685320429716)) (node (lf 34088820293674) (lf 9150593969139103825978) (lf 34088820293674) (lf 34088820293674)) (node (lf 1826911) (lf 7453178234893030866952) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 8560172037099036901396) (lf 3244331) (lf 3244331))) (node (node (lf 10805829787) (lf 94563771777068) (lf 8560289158177139441734) (lf 10805829787)) (node (lf 4765294659) (lf 1035947767908483144) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 7305766411889671651336) (lf 130307766132901) (lf 130307766132901)) (node (lf 85771235803164) (lf 936859783234404374) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1237127) (lf 102263910105146) (lf 972891879459455008) (lf 1237127)) (node (lf 7046750217) (lf 105560230330420) (lf 7046750217) (lf 7046750217)) (node (lf 981897982156300426) (lf 1103492968507588616) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7382827056) (lf 8560027917512914272268) (lf 7382827056) (lf 7382827056))) (node (node (lf 10134659219) (lf 125353386082388) (lf 7453367402570055188518) (lf 10134659219)) (node (lf 11879702699) (lf 112155958018102) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 6051162634893771505672) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 8559982885914686996500) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 85767678771228) (lf 909831590682116158) (lf 102814874558611)) (node (lf 855786745484361882) (lf 9150503900445091135552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070927) (lf 8560009900915381501960) (lf 14967070927) (lf 14967070927)) (node (lf 3162443) (lf 936833394954944534) (lf 3162443) (lf 3162443))) (node (node (lf 10625756967207516225564) (lf 864785691287486508) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 46734143692867) (lf 1117004865827668044) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777123) (lf 7969903241739952013320) (lf 131407277777123) (lf 131407277777123)) (node (lf 837764097751072812) (lf 7453223280784909303834) (lf 837764097751072812) (lf 837764097751072812))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987273641295883) (lf 7453367395972985421850) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 8043699245025388494892) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 1117012562409111636) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 828743704692031500) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42333143932933) (lf 1116998269764829248) (lf 7453277329477995986980) (lf 42333143932933)) (node (lf 6862972516324592599178) (lf 7114227764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323533) (lf 1103475377529241626) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 7305703363693911605260) (lf 1728691) (lf 1728691))) (node (node (lf 85771907383428) (lf 1035947767908483083) (lf 8560289140584953397286) (lf 85771907383428)) (node (lf 4362477585) (lf 1117012562409111606) (lf 4362477585) (lf 4362477585)) (node (lf 16644833497) (lf 7305577260705321746440) (lf 16644833497) (lf 16644833497)) (node (lf 3293455) (lf 828753600833699860) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638235) (lf 1008892084880998428) (lf 127557308973160) (lf 103914654638235)) (node (lf 106115691405487) (lf 1008911876761583680) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013431976714764448) (lf 7969741112153366380552) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 85771235328007) (lf 7231871356900223533078) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 7158066364012550996100) (lf 125353654517812) (lf 6494001599448057430048) (lf 7158066364012550996100)) (node (lf 6778429477) (lf 8486484153190006341676) (lf 6778429477) (lf 6778429477)) (node (lf 126457663250566) (lf 1117018059967332438) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121032777) (lf 8559964867118130970636) (lf 8121032777) (lf 8121032777))) (node (node (lf 253969) (lf 126452897726536) (lf 936859784173928484) (lf 253969)) (node (lf 97318390292621) (lf 125351439925300) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1103490771497566246) (lf 14027448519) (lf 14027448519)) (node (lf 8121139304) (lf 8560172032700990390284) (lf 8121139304) (lf 8121139304))) (node (node (lf 10805747849) (lf 1117018059967332359) (lf 882806693846089776) (lf 10805747849)) (node (lf 3557179428) (lf 102261695512634) (lf 3557179428) (lf 3557179428)) (node (lf 999920078253867210) (lf 7453160220494521352200) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 891813891221798932) (lf 3293467) (lf 3293467))) (node (node (lf 8117414157133615890572) (lf 9150566931048665137180) (lf 972891881875374148) (lf 8117414157133615890572)) (node (lf 106115691389105) (lf 125351037141064) (lf 106115691389105) (lf 106115691389105)) (node (lf 1876069) (lf 936845488643506184) (lf 1876069) (lf 1876069)) (node (lf 864776894657298443) (lf 114361558548502) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 10000375941) (lf 9328836662) (lf 8560081971703559094304) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 125351036895284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 1117018059967381604) (lf 58829174317131) (lf 58829174317131)) (node (lf 130307430383788) (lf 7010483400919983849484) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 927837191354269830) (lf 112157300195339) (lf 855785095410728998) (lf 927837191354269830)) (node (lf 8707709976289488437388) (lf 105560230330422) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1103509465208782916) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 7453160227091591118868) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 8486276978811053899804) (lf 7969885249331675054128) (lf 1269787)) (node (lf 105016045559987) (lf 918839882200711232) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690001999) (lf 6051252706886319079432) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211583) (lf 8191246162823429537812) (lf 3211583) (lf 3211583))) (node (node (lf 10671579287) (lf 1035922479140732972) (lf 1044953874765250648) (lf 10671579287)) (node (lf 3615931174303144902723) (lf 1035951066443415624) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 9003074085041039229092) (lf 7305793433487435923464) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1008892087766876188) (lf 6125039693076896153626) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 4899020805) (lf 102260353220619) (lf 6494001601647080685604) (lf 4899020805)) (node (lf 7046832137) (lf 5771952180) (lf 7046832137) (lf 7046832137)) (node (lf 5167988804) (lf 1103509461182251016) (lf 5167988804) (lf 5167988804)) (node (lf 974947) (lf 7231871351402665394188) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 136347495596039) (lf 8560172046994641551398) (lf 10403111059)) (node (lf 11745452199) (lf 1117004865827602486) (lf 11745452199) (lf 11745452199)) (node (lf 4353854988144777773126) (lf 828739306377019400) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3318163) (lf 828750302298767380) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 1116978477548355612) (lf 114362364133444) (lf 120409073868947)) (node (lf 12953559213) (lf 1026926274868314176) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 6493992579054663139336) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293515) (lf 7010483406417541988374) (lf 3293515) (lf 3293515))) (node (node (lf 106113677910173) (lf 8043645201829859950636) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 8412697194487219961932) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 972891877848842248) (lf 131407277777095) (lf 131407277777095)) (node (lf 864785695515344940) (lf 7010510430214329516058) (lf 864785695515344940) (lf 864785695515344940))))) (node (node (node (node (lf 1335429) (lf 105557411659787) (lf 7969885237237047148570) (lf 1335429)) (node (lf 11476983971) (lf 94563772039212) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 1117015860944044116) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 7453151215494289850380) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 5637734407) (lf 882806693040783396) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 125351037157428) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8117504253868195217548) (lf 1103489671583268896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023543) (lf 8560081960708442816524) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 1117012562409111563) (lf 7969786166841337839658) (lf 84023517546408279781031942)) (node (lf 105564995961004) (lf 125351439925302) (lf 105564995961004) (lf 105564995961004)) (node (lf 51683154083914) (lf 8191020976244990836744) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227925) (lf 936839991890591764) (lf 3227925) (lf 3227925))) (node (node (lf 103914386186381) (lf 9150503880653881835548) (lf 1044957171689521246) (lf 103914386186381)) (node (lf 12953575583) (lf 9150620994035402981440) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 6494019600652427411464) (lf 1859683) (lf 1859683)) (node (lf 102263641554955) (lf 7969741119849947774998) (lf 102263641554955) (lf 102263641554955)))) (node (node (node (lf 2483101701) (lf 136348502523956) (lf 7453232291282698944544) (lf 2483101701)) (node (lf 125905692565667) (lf 8486511174787770613804) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 8486511200076538052698) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638249700) (lf 6493947545257412608012) (lf 15638249700) (lf 15638249700))) (node (node (lf 647199) (lf 136347495497735) (lf 8560262117887677497380) (lf 647199)) (node (lf 103915728511141) (lf 102259413696566) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 134702523875376) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456441) (lf 8560181039900245147660) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14563844233) (lf 1117019159478976519) (lf 972878686393663536) (lf 14563844233)) (node (lf 34638307581975) (lf 1008908577555513402) (lf 34638307581975) (lf 34638307581975)) (node (lf 999919527894007962) (lf 8559964864919107715080) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244321) (lf 7305766418486741418004) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 9150593952646429409308) (lf 8560262135479863541828) (lf 4228128799)) (node (lf 106115557171361) (lf 119852807929928) (lf 106115557171361) (lf 106115557171361)) (node (lf 57181383442500) (lf 882806691161735176) (lf 57181383442500) (lf 57181383442500)) (node (lf 918820094950866972) (lf 8191210135125922136086) (lf 918820094950866972) (lf 918820094950866972)))) (node (node (node (lf 13221666949) (lf 123154631229494) (lf 999900283084193824) (lf 13221666949)) (node (lf 126455045701766) (lf 105557948629044) (lf 126455045701766) (lf 126455045701766)) (node (lf 99739700883462732043010058) (lf 1103464381204840456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927727) (lf 7969714092754625363980) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731785) (lf 1117004867103031372) (lf 114361558679590) (lf 2214731785)) (node (lf 4228259887) (lf 5771952182) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 134705745363048) (lf 6107619411) (lf 6107619411)) (node (lf 16577716415) (lf 6272586620770541846548) (lf 16577716415) (lf 16577716415))) (node (node (lf 50031738740763) (lf 1026906483658752028) (lf 8560199074089963962416) (lf 50031738740763)) (node (lf 105015911276715) (lf 1026926274868215872) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 828750301493461000) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178821) (lf 1044949472692207636) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 94562832269356) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 125351439925320) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 8191237149027105013768) (lf 1892455) (lf 1892455)) (node (lf 1116978478555529244) (lf 7231844337501482516506) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1138699) (lf 1026922978950807610) (lf 936839992964333604) (lf 1138699)) (node (lf 25841543503907) (lf 126450682888244) (lf 25841543503907) (lf 25841543503907)) (node (lf 114912724082885) (lf 1103490769752735756) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 8191102043237306908684) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 119856096297046) (lf 8191246172719034187814) (lf 14161240211)) (node (lf 16040452263) (lf 125351037141046) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 7453115184498247565320) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260681) (lf 7453205263087864905748) (lf 3260681) (lf 3260681))) (node (node (lf 8043618171440365453450) (lf 837755299711893532) (lf 909835988728627270) (lf 8043618171440365453450)) (node (lf 1564735) (lf 981890277923536960) (lf 1564735) (lf 1564735)) (node (lf 6510280736) (lf 7453223270889304653832) (lf 6510280736) (lf 6510280736)) (node (lf 3277145) (lf 936836693489877014) (lf 3277145) (lf 3277145))) (node (node (lf 123708011454623) (lf 864785693569187884) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734412128261) (lf 9150593979034708475980) (lf 46734412128261) (lf 46734412128261)) (node (lf 128108608413863) (lf 8191327221019652587528) (lf 128108608413863) (lf 128108608413863)) (node (lf 918828887084204043) (lf 828755800259641370) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 1335431) (lf 9060384820) (lf 6125057710773940551712) (lf 1335431)) (node (lf 15235113123) (lf 94565114216492) (lf 15235113123) (lf 15235113123)) (node (lf 56630687948871) (lf 1035947767908483158) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047258185) (lf 8559955859918876213260) (lf 7047258185) (lf 7047258185))) (node (node (lf 112710479093893) (lf 123151745351687) (lf 1044936279626416164) (lf 112710479093893)) (node (lf 24741897609229) (lf 1026940568519524404) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 134702523777060) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 114361558466572) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376981) (lf 1035951068926492768) (lf 1044936280029069354) (lf 12416376981)) (node (lf 3691421747) (lf 8265006138411358617658) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350227) (lf 6051207670890045292552) (lf 122610379350227) (lf 122610379350227)) (node (lf 3227927) (lf 8781397857995132813332) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 1116978477548601372) (lf 936859785918758974) (lf 121506840682637)) (node (lf 1581121) (lf 981896874993221704) (lf 1581121) (lf 1581121)) (node (lf 6913024067) (lf 7453250292487068925960) (lf 6913024067) (lf 6913024067)) (node (lf 126452897726475) (lf 7231916392896497319958) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 4630618117) (lf 105557411676171) (lf 8781397864592202580000) (lf 4630618117)) (node (lf 125355399856260) (lf 9150620983040286703660) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745221) (lf 9150612001129799385178) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076604459) (lf 7305604284502109274124) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 112159246417996) (lf 7453250308979743342630) (lf 1433739)) (node (lf 130304007577741) (lf 1116994970222805046) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1103509463866605616) (lf 16040845519) (lf 16040845519)) (node (lf 1121531563521802424) (lf 972891878117277708) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139169) (lf 136347495776267) (lf 7305793455477668479024) (lf 14564139169)) (node (lf 16644571321) (lf 8412697184591615311930) (lf 16644571321) (lf 16644571321)) (node (lf 15101305037) (lf 6493947543058389352456) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 7453367392674450538516) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 864785690750517292) (lf 999913479773864006) (lf 6375596059)) (node (lf 869299194305118368) (lf 7114244168) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 130307766132963) (lf 972878683709308936) (lf 130307766132963) (lf 130307766132963)) (node (lf 85767544340491) (lf 8191237156723686408214) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 188423) (lf 136347495350283) (lf 7305793446681575456800) (lf 188423)) (node (lf 2617548809) (lf 981890277923356724) (lf 2617548809) (lf 2617548809)) (node (lf 120410282221763) (lf 1103478674856214536) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 7010501415318493364236) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 119852807913483) (lf 1071957877524906022) (lf 1543675923)) (node (lf 7449468971) (lf 126450682888246) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 5460866824533992112136) (lf 48933972254741) (lf 48933972254741)) (node (lf 16510599358) (lf 7305604288900155785236) (lf 16510599358) (lf 16510599358))) (node (node (lf 85232590957989897477251082) (lf 864776894657511452) (lf 8191327243009885143088) (lf 85232590957989897477251082)) (node (lf 855787295844221098) (lf 8043699256020504772672) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321435) (lf 7453205256490795139080) (lf 15101321435) (lf 15101321435)) (node (lf 3211591) (lf 6272586621870053474326) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 1008900880973873196) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 136347495776328) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 7969885227341442498568) (lf 65428391780423) (lf 65428391780423)) (node (lf 94561490010123) (lf 8560009910810986151962) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 614411) (lf 1116994970222805003) (lf 7010528450110397169700) (lf 614411)) (node (lf 58827831861283) (lf 1008918473160097844) (lf 58827831861283) (lf 58827831861283)) (node (lf 121509793849541) (lf 1103489670777962516) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007267) (lf 7010528436916257636364) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122323) (lf 125353654517846) (lf 8191264187117543702566) (lf 46732801122323)) (node (lf 35737416622125) (lf 119852807929910) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287332425) (lf 8781280757807751200776) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 6125057704176870785044) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236557) (lf 8265006121918684200988) (lf 1044943977549987910) (lf 18143888236557)) (node (lf 35738356211759) (lf 105560230510656) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025179345) (lf 6272640657369000624136) (lf 123710025179345) (lf 123710025179345)) (node (lf 3318163) (lf 6272631657866327261206) (lf 3318163) (lf 3318163))) (node (node (lf 15101075617) (lf 94563771940908) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311491) (lf 119852807929940) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 8781695088973470040072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 94567060389932) (lf 7453277323980437848090) (lf 94567060389932) (lf 94567060389932)))))) (node (node (node (node (node (lf 286731) (lf 1026915282369413164) (lf 999900282681540634) (lf 286731)) (node (lf 3422855203) (lf 94565114118188) (lf 3422855203) (lf 3422855203)) (node (lf 125357547602052) (lf 1008926169741606996) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155085) (lf 105562176667712) (lf 7010555471708161441828) (lf 1155085)) (node (lf 102816082665643) (lf 119852807913524) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 1103472078725873686) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023603) (lf 828759097855049740) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645083369476) (lf 1008926169741606923) (lf 8191327237512327004198) (lf 10182981059645083369476)) (node (lf 4362477613) (lf 1026940568519524406) (lf 4362477613) (lf 4362477613)) (node (lf 12691900403601495457864) (lf 6493920521460625080328) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3211535) (lf 8191093040436098662420) (lf 3211535) (lf 3211535))) (node (node (lf 15944663597068) (lf 85767544700956) (lf 1044946176573243466) (lf 15944663597068)) (node (lf 11732417495893935505438) (lf 9150566950839874437184) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709622460577) (lf 7305658325498614562824) (lf 123709622460577) (lf 123709622460577)) (node (lf 3252619) (lf 936838892513165334) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 119856096297012) (lf 936838893184253984) (lf 1335443)) (node (lf 55528894275619) (lf 94565114232876) (lf 55528894275619) (lf 55528894275619)) (node (lf 113263053914246) (lf 123152416637014) (lf 113263053914246) (lf 113263053914246)) (node (lf 8121032777) (lf 7231799293808627335180) (lf 8121032777) (lf 8121032777))) (node (node (lf 918828892453707914) (lf 125353386082376) (lf 936857585150640164) (lf 918828892453707914)) (node (lf 24741830492172) (lf 123152416636980) (lf 24741830492172) (lf 24741830492172)) (node (lf 7449731143) (lf 1103509463061299236) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 8191210129628363997196) (lf 2023655) (lf 2023655))) (node (node (lf 12416376969) (lf 1035953267949748324) (lf 936859784576581674) (lf 12416376969)) (node (lf 12550824099) (lf 102260353335354) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 7010438362724686807048) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 936845489448812564) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939732) (lf 1116978477548617756) (lf 8560181070686570725444) (lf 8117414157133615939732)) (node (lf 4362469408) (lf 5772050504) (lf 4362469408) (lf 4362469408)) (node (lf 15369789603) (lf 7231916385199915925512) (lf 15369789603) (lf 15369789603)) (node (lf 85771235524636) (lf 882806692101259286) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 10000343173) (lf 9060384822) (lf 7231916398394055458848) (lf 10000343173)) (node (lf 3691372583) (lf 5637586996) (lf 3691372583) (lf 3691372583)) (node (lf 468422744657674248) (lf 9150621011627589025888) (lf 468422744657674248) (lf 468422744657674248)) (node (lf 15906676941) (lf 6125039685380314759180) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433759) (lf 1026932874287022156) (lf 7969786164642314584102) (lf 1433759)) (node (lf 8707655931444491223180) (lf 981890277923356726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15034097870) (lf 1103490773510832196) (lf 15034097870) (lf 15034097870)) (node (lf 2007229) (lf 6493929535256949604372) (lf 2007229) (lf 2007229))) (node (node (lf 972878684649324680) (lf 7527046286976412385308) (lf 8560172052492199690288) (lf 972878684649324680)) (node (lf 34088820293658) (lf 9150611983537613340730) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332690034775) (lf 936833394015420424) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260715) (lf 7453376399873705295892) (lf 3260715) (lf 3260715))) (node (node (lf 10805829783) (lf 981879282806980652) (lf 8781650087062056714310) (lf 10805829783)) (node (lf 5033730115) (lf 119853881704520) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 7453340364479616499720) (lf 128108474179749) (lf 128108474179749)) (node (lf 981870486713761803) (lf 972891878788366358) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1368199) (lf 918836583665713163) (lf 1044949473497514016) (lf 1368199)) (node (lf 3288637449) (lf 1116998268757737524) (lf 3288637449) (lf 3288637449)) (node (lf 981897982089117834) (lf 134704134160392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 901168) (lf 6272640659568023879692) (lf 901168) (lf 901168))) (node (node (lf 10403094675) (lf 126450682986507) (lf 936856485773213734) (lf 10403094675)) (node (lf 11879702695) (lf 981896874993221686) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 6124949611188743929864) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 6051252713483388846100) (lf 3227907) (lf 3227907))) (node (node (lf 120407060603027) (lf 981870486713974812) (lf 114361961480254) (lf 120407060603027)) (node (lf 12953559227) (lf 105558888316992) (lf 12953559227) (lf 12953559227)) (node (lf 14967070879) (lf 8781370829800298774536) (lf 14967070879) (lf 14967070879)) (node (lf 3195211) (lf 8191048005539336503318) (lf 3195211) (lf 3195211))) (node (node (lf 10625756967207516225552) (lf 7527136367765052981292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 46734412128323) (lf 1008918473160179788) (lf 46734412128323) (lf 46734412128323)) (node (lf 128108608643271) (lf 8191264170624869285896) (lf 128108608643271) (lf 128108608643271)) (node (lf 837764092583575563) (lf 8560027925209495666714) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 1106053) (lf 1116987274916986924) (lf 936856484967907354) (lf 1106053)) (node (lf 11476967587) (lf 8265060173910305767468) (lf 11476967587) (lf 11476967587)) (node (lf 43435608825923) (lf 1026943867054456916) (lf 43435608825923) (lf 43435608825923)) (node (lf 8121032807) (lf 7010429357724455305228) (lf 8121032807) (lf 8121032807))) (node (node (lf 42334217805837) (lf 1116998270033264704) (lf 936845490522554404) (lf 42334217805837)) (node (lf 783720904639398026) (lf 136347495596084) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1103490770692259866) (lf 121509793800333) (lf 121509793800333)) (node (lf 1108019663920054450) (lf 7453277316283856453644) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10256632915856606773254) (lf 119853881704459) (lf 8781650069469870669862) (lf 10256632915856606773254)) (node (lf 106114751783085) (lf 1035951066443415606) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 7453151213295266594824) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 7231871355800711905300) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 1026906483658915868) (lf 130855843856494) (lf 86322065875085)) (node (lf 106115691405471) (lf 9150593972437638709312) (lf 106115691405471) (lf 106115691405471)) (node (lf 1013431976714698912) (lf 8191102041038283653128) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 94567060045835) (lf 7305658333195195957270) (lf 94567060045835) (lf 94567060045835)))) (node (node (node (lf 1089541) (lf 126450682724363) (lf 828753601639006240) (lf 1089541)) (node (lf 29140078338053) (lf 981879283881033772) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035941177349128326) (lf 1117019159478976598) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 6051225687487578062860) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385041) (lf 126453166161992) (lf 972891879727890468) (lf 385041)) (node (lf 130304007577771) (lf 1117018059967332404) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 1103492970520854566) (lf 14966989007) (lf 14966989007)) (node (lf 8121139288) (lf 7453376395475658784780) (lf 8121139288) (lf 8121139288))) (node (node (lf 12416458901) (lf 1117018059967332363) (lf 891813893100847152) (lf 12416458901)) (node (lf 3557179412) (lf 1116994970222919738) (lf 3557179412) (lf 3557179412)) (node (lf 999920078253867162) (lf 936831194992132104) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326235) (lf 909828289731313684) (lf 3326235) (lf 3326235))) (node (node (lf 1302559) (lf 8412724189696705167388) (lf 999913479639646276) (lf 1302559)) (node (lf 106115691389089) (lf 126450682986568) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731139264581) (lf 7969786148149640167432) (lf 57731139264581) (lf 57731139264581)) (node (lf 85770967253020) (lf 999900282413105174) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 11074117765) (lf 119856096297014) (lf 891813892027105312) (lf 11074117765)) (node (lf 127005338427555) (lf 136347495350324) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829979623499) (lf 1117019159479009382) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 7231844329804901122060) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 112159515033676) (lf 882806693175001126) (lf 1140957193)) (node (lf 1433647) (lf 1116998268757737526) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 134704134668358) (lf 6107603027) (lf 6107603027)) (node (lf 134156258083004) (lf 936831195797438484) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 32437673631771) (lf 774704904928591900) (lf 8560181059691454447664) (lf 32437673631771)) (node (lf 105016045559979) (lf 105558754000960) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909938767) (lf 6125039683181291503624) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277119) (lf 936859783100186644) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 94565113954348) (lf 1044957173300133982) (lf 12819095707)) (node (lf 13356277955) (lf 123152416637000) (lf 13356277955) (lf 13356277955)) (node (lf 9003056068993060733092) (lf 7453367386077380771848) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 1035913683047514123) (lf 6272613645666841002010) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 4899086345) (lf 102263910219834) (lf 828753601907441700) (lf 4899086345)) (node (lf 57177826181156) (lf 119852807815220) (lf 57177826181156) (lf 57177826181156)) (node (lf 5167988748) (lf 1103463281961631756) (lf 5167988748) (lf 5167988748)) (node (lf 974931) (lf 7305658327697637818380) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 136348502523988) (lf 7453376409769309945894) (lf 12013723795)) (node (lf 12819226795) (lf 5772050486) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 7010393326728413020168) (lf 1777753) (lf 1777753)) (node (lf 3178761) (lf 7010483405318030360596) (lf 3178761) (lf 3178761))) (node (node (lf 6862900449933387776138) (lf 837755297430192156) (lf 972885284000301124) (lf 6862900449933387776138)) (node (lf 12953559197) (lf 1035933474257272896) (lf 12953559197) (lf 12953559197)) (node (lf 6510329944) (lf 828752500516749320) (lf 6510329944) (lf 6510329944)) (node (lf 3342667) (lf 7231844335302459260950) (lf 3342667) (lf 3342667))) (node (node (lf 123705863954589) (lf 8265006130714777223212) (lf 123705863954589) (lf 123705863954589)) (node (lf 42336097181701) (lf 8486484170782192386124) (lf 42336097181701) (lf 42336097181701)) (node (lf 131407277777063) (lf 999913475613114376) (lf 131407277777063) (lf 131407277777063)) (node (lf 864785690750451723) (lf 7305658335394219212826) (lf 864785690750451723) (lf 864785690750451723))))) (node (node (node (node (lf 1597573) (lf 9060286516) (lf 936859783502839834) (lf 1597573)) (node (lf 12013854883) (lf 981879282807242796) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 1117018059967332436) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032807) (lf 936830095748923404) (lf 8121032807) (lf 8121032807))) (node (node (lf 81000834017453136398098442) (lf 9060384840) (lf 891813892295540772) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 7114244148) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1103492970118201376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8121147495) (lf 882806691430170636) (lf 8121147495) (lf 8121147495))) (node (node (lf 86871553228934) (lf 1117012563684425818) (lf 891813892698193962) (lf 86871553228934)) (node (lf 12886352046) (lf 1117018059967332406) (lf 12886352046) (lf 12886352046)) (node (lf 51683154083866) (lf 8559955857719852957704) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277077) (lf 7969741118750436147220) (lf 3277077) (lf 3277077))) (node (node (lf 121506572230797) (lf 85767679016988) (lf 1071984267011932264) (lf 121506572230797)) (node (lf 12819325103) (lf 1116998268758081600) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 828755799051681800) (lf 6913040483) (lf 6913040483)) (node (lf 112159246352395) (lf 828755799991205910) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 4630585349) (lf 136347495333899) (lf 936839992695898144) (lf 4630585349)) (node (lf 94569074278532) (lf 1008900881645305900) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745223) (lf 1008926170412744794) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093924) (lf 828747003226963980) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647215) (lf 136348502523976) (lf 8781695104366632828964) (lf 647215)) (node (lf 97318390243469) (lf 981886979388424246) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1103489672657010736) (lf 16040714443) (lf 16040714443)) (node (lf 136904835801273) (lf 936859782563315724) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14564139157) (lf 1117019159478976523) (lf 999900284157935664) (lf 14564139157)) (node (lf 531458844581576742) (lf 1116994970223018042) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15101305051) (lf 8781325793804024987656) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 7453340371076686266388) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 9150611967044938924060) (lf 8781695121958818873412) (lf 6375612447)) (node (lf 106115557105825) (lf 123151745466440) (lf 106115557105825) (lf 106115557105825)) (node (lf 57181383442468) (lf 891813890416492552) (lf 57181383442468) (lf 57181383442468)) (node (lf 918820090991050763) (lf 7453367393773962166294) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 13221798021) (lf 126453166161974) (lf 1044936279357980704) (lf 13221798021)) (node (lf 126455515504774) (lf 918839882200645684) (lf 126455515504774) (lf 126455515504774)) (node (lf 99740291179273090748661770) (lf 1103469878763061256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 8560009903114404757516) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473609) (lf 9060401236) (lf 972878685722574886) (lf 3288473609)) (node (lf 7449485359) (lf 119852807815222) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 134706148016238) (lf 14698569923) (lf 14698569923)) (node (lf 16040845503) (lf 828747003763834900) (lf 16040845503) (lf 16040845503))) (node (node (lf 50031738707987) (lf 1035913683047710748) (lf 8781560002974881234992) (lf 50031738707987)) (node (lf 105015911276699) (lf 1035933474257174592) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393488019486) (lf 7010483398720960593928) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195205) (lf 8560262109091584475156) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 918828887084285996) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1117018059967332424) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 8560172030501967134728) (lf 61029942616135) (lf 61029942616135)) (node (lf 1116978477548142603) (lf 7305631313796454940698) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 106507) (lf 1035930175722176523) (lf 7969741127546529169444) (lf 106507)) (node (lf 32438613270563) (lf 7114129460) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301387) (lf 1103509461450686476) (lf 121510062301387) (lf 121510062301387)) (node (lf 679987) (lf 8560036924712169029644) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 123154362794070) (lf 8560181054193896308774) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 126450682986550) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 936825697433911304) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 936836693355659284) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539877081226) (lf 9150422815860589019164) (lf 114362498351174) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 1008911876090413120) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212121) (lf 936838891573641224) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211615) (lf 8191075027137100775446) (lf 3211615) (lf 3211615))) (node (node (lf 12953329821) (lf 9150449846254446313516) (lf 12953329821) (lf 12953329821)) (node (lf 97926090784102505085681668) (lf 9150611993433217990732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 8560262102494514708488) (lf 131407143526567) (lf 131407143526567)) (node (lf 918828891312324652) (lf 7453250302382673575962) (lf 918828891312324652) (lf 918828891312324652))))) (node (node (node (node (lf 1597575) (lf 5637570571) (lf 6272631663363885400096) (lf 1597575)) (node (lf 8338730055520019054755) (lf 1116987273641623596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 119853881704534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 860261) (lf 8781316788803793485836) (lf 860261) (lf 860261))) (node (node (lf 112711552966797) (lf 123154362794056) (lf 7453340379872779288612) (lf 112711552966797)) (node (lf 26941055082509) (lf 1035947767908483124) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1103490771363348516) (lf 5302214727) (lf 5302214727)) (node (lf 7986798647) (lf 999900281742016524) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860629) (lf 123154631311456) (lf 7453340383171314171946) (lf 14563860629)) (node (lf 3959857203) (lf 8412580091001303466042) (lf 3959857203) (lf 3959857203)) (node (lf 122610379350219) (lf 6124994647185017716744) (lf 122610379350219) (lf 122610379350219)) (node (lf 3277079) (lf 7453250299084138692628) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 981870486714236956) (lf 972891881472720958) (lf 103914386137229)) (node (lf 35738356162593) (lf 1008918473160097864) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459523) (lf 936842190108573704) (lf 7181459523) (lf 7181459523)) (node (lf 136348770959367) (lf 7305703369191469744150) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 2483200005) (lf 4832280583) (lf 828755800662294560) (lf 2483200005)) (node (lf 1026915284114751620) (lf 1116987273641803820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 9150621008329054142554) (lf 48933166948361) (lf 48933166948361)) (node (lf 60480320979018) (lf 7453178237092054122508) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1695883) (lf 112159514853452) (lf 828759099599880230) (lf 1695883)) (node (lf 103915460010125) (lf 105557948629046) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085573325) (lf 134703329247300) (lf 123709085573325) (lf 123709085573325)) (node (lf 9187586568371679461560) (lf 1044949472155336716) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14564139145) (lf 136348770959466) (lf 7453367408067613327408) (lf 14564139145)) (node (lf 1531963) (lf 9150566947541339553850) (lf 1531963) (lf 1531963)) (node (lf 15101304989) (lf 828747002958528520) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 936856484565254164) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 94562832252972) (lf 1044949476047650886) (lf 4228112407)) (node (lf 869299194305052832) (lf 136347495612488) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108474425541) (lf 999900281473581064) (lf 128108474425541) (lf 128108474425541)) (node (lf 85771235786780) (lf 8560172038198548529174) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 319495) (lf 136348770959414) (lf 936856485370560544) (lf 319495)) (node (lf 7046750245) (lf 1008911876090232884) (lf 7046750245) (lf 7046750245)) (node (lf 120410416439491) (lf 134702523547656) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407076245678) (lf 7453223273088327909388) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1812111379) (lf 119856096297044) (lf 7453340380972290916390) (lf 1812111379)) (node (lf 4228243495) (lf 7114129462) (lf 4228243495) (lf 4228243495)) (node (lf 48384216547396) (lf 5534653800828964536328) (lf 48384216547396) (lf 48384216547396)) (node (lf 15973728446) (lf 7453178241490100633620) (lf 15973728446) (lf 15973728446))) (node (node (lf 85232590957989897410068490) (lf 85766739247132) (lf 8560262124484747264048) (lf 85232590957989897410068490)) (node (lf 855787295844221082) (lf 8265060184905422045248) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195679) (lf 936836692550352904) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 828747003898052630) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293649) (lf 1116987273641377836) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 112155958083660) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 8191246156226359771144) (lf 61029808136231) (lf 61029808136231)) (node (lf 94567328546860) (lf 6272631660065350516762) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 1155211) (lf 1116994971498381370) (lf 7453250307880231714852) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 1026932871938015284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1103490770289606676) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007251) (lf 7231889365801174908940) (lf 2007251) (lf 2007251))) (node (node (lf 46732801187861) (lf 126452897726550) (lf 8560199068592405823526) (lf 46732801187861)) (node (lf 4362477615) (lf 123151745466422) (lf 4362477615) (lf 4362477615)) (node (lf 66526963769429) (lf 5534689829625983565832) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 6493992585651732906004) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 8412580074508629049372) (lf 1071965575314260038) (lf 15944730714125)) (node (lf 35738356211743) (lf 1116998268757917760) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025179297) (lf 6494001586253917896712) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342687) (lf 6493992586751244533782) (lf 3342687) (lf 3342687))) (node (node (lf 1008911880453079196) (lf 981879282807144492) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840311429) (lf 123151745466452) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870068535266394278) (lf 5534689831825006821388) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 94567328825388) (lf 8560081968405024210970) (lf 94567328825388) (lf 94567328825388)))))))
set_option maxRecDepth 524288 in
private def p36696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5414282830402081414b823720e502e60bc850f01ae016c03d82d5253e1d0c3c5870726a202e487e849d243e160487c535181ae016c16a9282a53f01ec03f82850506081414b929f20e54a0e3a287430f0e1e2c38e870726b20442395c34100f60b5439587830e8e0a141418201040a0a5c9419072a6974d2c9a8535d80f205e40cc815901be3b329a8d35105be01e40dd935d26b6444a39dd3570e764d0c9a590c3217a36247f88e7105aa01ec1a080d700620a6c14187490efa1c04048935382fa05fc81a812f1e251cee9a9935700f206ec39d90c3217a36247c88e7105aa0d0402d829b05061d143c3871d25a91cee0dd807900be0b7c9af8dab22263e847478341041603840678031050a1d143a187870f161b9c39d8707001a093405c83c30836175424e9149085f01a4217535f85be06ec03c935b26bb0d0410582850e861e2c3a6838aa6b709846ce53598a9e02e29abd0df22764d561308dc6a6a73fc49a8cd4504c23ff29a7d2c305094d361b48360a5874b0c395534b866a3e841308d2c8ea31df43a853498d9a0eea9a3d131268b09846dc5343a1a60cd47d5476f8ea61dba392c7890e490946033802704a14d0606e810ea67f00a4204526980ce49a299ec20d26770bd493f5339838e033299bc02b08114cd6106823ca3df020c8f745138a2619e2999c4b90c0d4cc62b581e68e171c2c05c52e980be4ba2997c4ad01994cb626a91f0a657133433c5329895e033294bd29701294c9e17583168e2f1e0c38b5325873e0782991c07b25414c8619a9284a63f1d6c377531da4f21d7298dc0670bea10b298cc46909854be61e492f8a62f1d743b3c78b0ecd4c5604182e5019911960428464a50f02e4943811088cf0214233531380ce0b9c066530f837601e4987531181960c4a987c0e1066a4a82986c28500120562985c6a10cf14c2603385d504a94c16982846684af019c12b530780620252982c01f01994c0e2c384c6a6030adc94146eb80b600d410286eb05091c3e38780b8a5ff0a5c18952fd80b6044297dc0c706254be631e8458a5ef0ddc0f052f5818e030412847058e0a02e2979c3cf08054bc627881e28e9f1e0c3a752ef873a4bb614b8310a5d70adc18c52e981c206e403d8341066a056496a92e7a5121ca293bc00d017249dc37252e58efa1d22971c0cb098d1d663c38758a5c3083c16447638ea61d8a96fc3ad062d4a5e94b80b8a5bb013c158820f046d4b6e38380b8a5b3016c067809100e24b5e37986fca5ab0384087427f868209fa969c4d50a8e145a95ac06725694b460638316a59f01ec13f52cd85d20b12965c301074d4b261dc92bca58f016c06a81b303c2043c962d2890e694b0e3c18746884f01a425683cf084d4b063a4877d0e014afe15b8310a57b0b9c18b52bb80fe0adc94f46eb8e9200343be86eaa5730adc18952b785ce094295ac2e724d14ace94487448e1b1c3405c52b1863e0cba957c1fb077d1c4e389878b0de14ab618f8346a55712c406652a9863e0cb2953c281017249dc3a147418f121d02952c20b0bbe0932951c7870e751bce3c386f2a543017405c928702291bee3c586faa53f013c050529d8f161d0a94dc1b102fa4a6605c8093252f1c143c486f8a52b01fc02280a08e131c2405c475f8f0e1d7a949c3c909d61092948c04924014a3e042928d89560332945d28701714a1694280b8a5131e1c38e52878e3a1e1c38452858e1648bc0875283809e08da936c07f033249b238cc7890e3149be05c926f0ddd4a06179927f80ce094293ec7830e5549ee0dc810ea4f31e2c393475b8f121d6a93bc78b0e0d49d639587830ed549ce39881e2a4e30e7424e81e10e7b02e4937873082e702040b9471f8e3e1e0c39e473f8e661bb63c587128483020c12042918dda1cfa120c2ef052108e611c8015048105de04080ed02ed49be3c48704a4db0134050526b80ce0bcc934c20d04a1499e03483cf0855499600b802b046d498e0259200a4c302040bb525f8972162292ec21704321a3a30ac6970c2a1aaa92dc4cd09c1496634e841709d9495e108802ca4ab0c241d052538d461b6a928c35f06c20c9c147524f843a0bc4147524d86de1b3a925c2ef05194926176828ea48f13cc922c4cd09bd490e0098029080549061af83630106083c177828ea47f0e441af523d810a12cc1eb8466a47737b46f884371bb548e61b48362a46f12e40ea8568a46b0db4367523380d2109a918c761245f1e0c38f522d8bce17c4347522b83aa045a109c0bf018a00b2108c21104261a3a914c0690966109a913c4bd0199489607584daa44714f424b5221895e487e0e58568a43b00a4086521b8a7a126a90cc0c103fd485e32586cea42b1a4435186bca4271604908c4af098d483e18b80c703fd48361dc8316a4171a8c3538630a413161436752078af21b3a8fec08507a247f2902c4ad085301a41e78428a40712b4263520180c601ca8ffc063095a10a28fec475095611828fdc4ad084d47e6325867f23ef15041b886cea3eb19fc1b791f38a821b3a8f8c44f0a2947be1788290a3db113c32151eb8cfe47a632591e78a7a1b3a8f2c44f0a35478e34486850c0617f417a8250a3c31a6c35751df8d5e19c419651dd860e19aa8edc32106ee0d1212cc21505da09628ecc54723af135428a51d5860e0a8a8e9c24904dd) (ReplayFast.packedGroup 6 0x1bcc38a83c300e204141f290e50b8e101a276d0d320e60dd49c884ed1e2604747c8854f026e43ea2a7c1b1270a1bbc39881e30ad615b487c90fd095e4e2403880370a9d4e2621f854f8982122487244eda0e64e44869805b036201ec06f938921f604ac35b8f91272a4e6438c87250e0a49ec3c2815b0d42104c2a784d509d94e660d8873103c64e5e2b5850ca72b00cc0d880710dea1cdc0f0839d06794e2606f804f03624e543a0828104024e5c21f8439271243929cbc03301be01c437886ed047a04142e384dd21c94e5601986ef0e221cc4038810509fa078a9c8c17927214e4e013810ca7234e4487c53858e324e1493d5391809e32bc05080a305820afc24586cea5e34bc4869538f81c206c437c86ff0e4a1cdc0ac81e1067e0e741cd474985a20364738829b02fa4dd40d88f130e92037c01c80910dfa1c549c6d2a902054e2e2a48514a71343e487793878b8e12241e78404a70b038438c87410f0a0a0c3508343066d4e0e24480a4a703171c9bfc3cf080d4dde9728280a6eb00ec10292c181224b0414052f18362049c099813f1f223c4c87d80e102f64bc49489072a5e303641688299040a00fc14087450e8e1c549448737020a4bc4088522ba6ee39c414d80d326ea362401890d3024604bc09e8f911e2643ec0dc80e102fe024491586fd0e2a4a249bec10509e604429bdc3d507a61a3a9bcc04f058212440525377817232bc9ba8d8904ce41cc869812f027a4ddc0cd819d0d9e43ec789804f0582029424890e50606137450e5377875e013c0e480a1014607fc16082bf23cd4dd609c90d2a6cb05fc9875355899e4d061f584dea65f131c9ab84c2a61f037c983530d83624d92941c1c12505487600b921ca52f01dc94b529b81a24a6a375c07b0dd54c1e16d930c84ff01ec13f52f980fa4be297ec4a90ab14b6616f930ea54b0184952529389424a4a915c07725b11e2e304923a8f1306cc9a0407380d201ca3c3c069265d1e160d992fc8f0701dc983477f80a608da3bec065245501c602d807082b301e40ac409580ee025204cc07701310a0603d828082b701e40ad415f80f2057a211c061084510860308420812301dc048445780fa115a20fc061083d1096030842482bb01e40ae424d80be093208ac05d0229044602e811082270174089410f80ba043a22ac07d08a9024e03b8092812f01dc04b428580f60a1222cc07d08b10a0e03d82828dcf1e1c37347738f0e1dca38ac7870e291c163c487048dc71e2437147658f121d923a9c7530efd1dee3be87848eeb1e0c3bd47578f061dd239bc7830e6d1b963c586e48dd31e2c3ab400d8dd20032373c6e700191b96372800c8dc71b8c006531b868206ec16d8384a4f7038402e927aa44306c491052b7895a4c6a927c067256d492e041924ea493020c92452298106492a360c6910d8147ee03491fa88c3021423040a980fe02a2052c07f0149173634985cc88c70214231425580ce0952129c06704a50a560418294851b020c146428f81060a3a149c08305251ae634886b8822f019408b40a380fe028a050c07f0141029e03f80a68b971a4c2e545d38d26174a2e7c6930b9d174634985d08d771a4435d46bf8d221afa35ec6910d7905c6040817082df02040b74175810205d2215c069085510b6034842ca2770f5c914425980ce09620d2c2f7255502e605c81a521be44ec9aa812722c94dce0919164a6e3191c367536f852e08da9b6cd0f02fe33d23a4c07b1ce23c4c14d80df02fe0a0c9618158834b02e40d28ffd2186444c03c81bb06820b7c10582850e921df439691310246412c910811d1e49488603c80df02f605620d2c1a524424da69ad90bca6cf12242615221834a02e4910936d26d64da49b3811d268d4db616a8d891fe240d406b81bb06820e7c9b28f13023a434a9b5c2611a894da616a820b01be4c340bd82611ab94d9e1308d0ea6cb05ec9b1c72703c148860d280b92442048c9a25357891a4822910c0b90246434a0d2c0b9034a049c89841a5817248849ab93628347069436681a2a6c7049c88c535782424d5a9b0d36102fa05ec70a53619ca605fc77a5357a6ae4d7e0939002a6af082c16a9357261a037c9acc12702363cba9abc12702364d3e828817b1e5d4c3603d81bb06824d3c0ac5221824e434a393c07b0e6e1ccc3c1878b0e8e1c9c98651e986da47a205cc0b92442437c89d900b223e0b4c03c820b258a416c06c92d51d4a0a6c0be82810e921df4380809100724d2e79b813322c94b1609c9164a44348847fe90c322263e8403c834105be082c9ab5221a5aa4d2c9108ff71f323a04069929f20860e7c0be81bb0e764b140f0522185aa01ec10592211ec638a40dd834101a60a6c14287490efa1c043968fab02723dcc0be809100020562910c20b00f60b540df833526b238fc14d828124421d129acc20b00f60b541a09357850a4d463a2871d8f0e1c7439d534b85aa42f47f88f911ce201ec0dd834101c20a6c14187490efa1cb40ac817d02fe40d40968f12a5ab0114900529f82724462910c7872006017c38e93410e9b04cc76f47438272400a39dc1bb00be0cd496a472b8b02488205cc0b926ad1c1e2e3840481731cec9a590c3217a36247f88f9105aa01ec1a081bb01c21cac0af8159017240d41cf817b1e261c1c3a1878b0e9a0e1a383c04d00f6)) (q (ReplayFast.packedGroup 6 0x130c065849d06221c2c3a78f90a1cb4dd438880df26ca041410083eb046e015c87253959fe21bac738817d02fe40d4789812f21a54e1e2c081fe9f230e741dc931b02324d0a375c0b90dd632be17492df21a51bae7f890bd195e40d486f82db0dd64d6c6c480d50682454c1ce81b10e4e078c05c80791f224bac8394f918ad6016c1028285253a4b6c24e84c721f132be37580b9217a3fc465781991e263e4486f930185d243be1d883169f23037c98093068dd702e48699363017205e47f88caf206a05ec789804d01420a5c9ad8d8901aa06c495d907321a600d485e820500b601e486f82db068209fc3a2929d0de64b6c03886eb01c204747c846eb893a42f437583c3081e48cc8774caf8172434c65783b921f2483e90783190b0a0aec15e86cea6fb075c1cd537586820b6c392874126d600241425301840208149809072a6d70d040dd8158a6d30aec997535b9fe202e496a90d31ce242f49ad90df26c70eb49a2535ba6b604cc789535b82fe037c16d834103764d940ac8201040a1cb483992e500924dbc141534585d20c5a960c38f0199489e17481d7265145560eb8e8ea2a706c49b14277878a107a05cc0b904ee44c28a4c0e5022d44fe02b8402834b074c03281a4a1ff1754217508d805248ca825c1e301263ff637d873284ef02e413b91189f434dec2034f25897210ba747c2f7244d1d2625c842c858f1c5437e42778172400c13b820b05a61d2414d828125ca1c043a3873701a601ec02f80b9058e06c40be81e30e1a025c2b5849d08d232e626091808e9302e474d827701724b549a244ed879e106625c92328687046c7d540b981720dd4276874921863ff48898e8f05b2082c8a4904b036205f40689151211a10646d580310e9a0a5c1a18f2504ca08e48aa85c7026e44fc8a9843f1f4201c21a1c2d9041605f401880d122a206c403c805f06ea037c961834321fe1b8c38283c3093a3e84038840f19713e8606886f50e6e0e840f0441982663a3c86182d91ffa412c0be80d122a23c9401c90c305b206c410580df25860d0c03c805f21fe1c643718705083204440938fa0a2a30a749ba5149a2263ff474781391b5645240978f24a2930b640bf80df0062033c03c805f024604f47d09153037243f437e87090126127423484c322a143f6379871525124df4038474d8062033c960474989da02e413b90fd0e924dac1698ff71c7e082c3a680d9030200e48a4474984c21d228abc31f0689397e0938f988e931d246ce825b252241fa3a4c20b05a6096c8ab802f0e9248049ad474980be0b4c105825b036203643a48e5f053605f414087470e6e0c240f05157a2ae4e529adccf51a5a00e408e8d0e8e93038403c80d919ea0a6c0be87490501455e06c817d22930a6c96050fd84ee43f47ec813926d543f613b82c7208604e49ad42779fe209dc85e44ed817201fc96a936921863ff48898dab00be082c16c807909da412c0d880d522a20974132908d22aa452487e8fa100ca074c08e8f2501be05ec961834321fe1c14371849d0786033417b9157094e32e28a4c04f006e44fc24485c7080a00ac11e50fd81c203540d8807921fa01c437787190e0a1b8c0888419893a0f0c20c8cb8a1fb01e40d880e1211a035487e9153026e3c940bd92c3068643fc38286e3078647ec2079148a1ff1c441968102a1fb10fc21c913f2292013c9c34cb9a4664522276cffd22260b641058cb903920ebc0918fa1037203848a8825d211a013c27690ff02f24b0c19f90fd265d4e7e088922f00194e1625684c0a6d34b549b492d5017201ec168939f00be082c9d0825b04c235d46a2804f058e03649c293a906060a046a2811d1a5a03840278c65275602840bc8748a7570b0415f86cea753068424580a2a70b0b446a28d0f02f6037c06c807b0e924e129d3c5d50c714e961908346a7470f3c91953a1a73e4b541308de2a73f09dc7f8539d89d604529cdc70524e54e669488fe4a6af15f4263534789ba0412915c11125ce056a3a4c1b10e8e4a7493e873725b6056c0f1849d0a1e15242b58de703ae15a238bd22b07350c2e38b800c858f09dc10582d10172098418587491ca63574828829b01a60a04972870102660b1a3a4c26104b6082c3a4812d025e4d1a3a4c2d10e923a6c797829b01a605fc01c92c08e930b449ab828125ca1c043a480d3272b33d472fd2911cbd1d2609c8748a6af0a6c09c8cf48617098418592d51ab90c2e18592d5268d0c2e185812f075e0724130825b0416017c1688139024631946ba8d0f1a5a013c27680df0372378c87f817903f24d5c9c8d30d25854e2600e8236a6af072463284ed009e43fc0bc8d0f01be0b4403d80cb05ee37ac9ab938586060a029abc1b90e8e4a7493e92db02b612a4287921f1bcd4c3619f839aa5e31b3c3238238a58705649618284a4570bdc36c50ff81464d5c0ff50fd81960e6a87dc48d01490b1e7299361058e3bd23a4ccf526da343c163c03901210b0e16386cb0585153e2a0836f034d13b602782bf07cb066c0504277817248ac81a92f11b12434c06c82d106ea09dc7388749053605f4018811d01223e449c286f884ef4bc46c4826d21fe099c83980d9195e0b4402784ed052e0c0413b8f130efe08e401385c5021a067c0d086ce84ef016c0d8807b02f6037c019930d03c209dc39a87310dc6) (q (ReplayFast.packedGroup 6 0xa0287fd0031c7e00c476f90ff02463d8a87fc2d9041601ec02f833501ba043c38d8721245e1b94148870b0786103c126849d21fe404a648cc9104ba3f9487290029f670ecc3674f1380e238a696b8092879b0f340dd8f1326e63eca1e6c0e30dd6097416c820b00f6017c05c91531c5245947528031079a416c0be874d052e4bbc39987310df61c14049849d08d2130c8ce43cd87720f340bf874d1e7b0a5c18c4e2981721bac071825d22a60b64105807b00be0d0414287450e8e4a74972928924fa1cdc96d87010e76127496292eb1c523cf49b58001023a3a6c828809303c611a42b58cb89e7b047479e8e9a9c5312747148f73006205f40f180930ad611a42608fc4a5d74d849b5800101be385477a809303c611a42b584c11e9d4b1637582d904160d04142874525121cec05c80e304ba454c9538119025e3eaa953d2c502464a9c74d52c59c524d947665153a2a6331484f916521cb4aec15b804f014a150487292f0a2a70b64105807b00be0d0414287450e8e4a74944927d0e6e4b6c39d9339265e4d0c9b580df258a454c1ce92eb093a40940f1856b098e42b28a9c34122a6047482852c59dea3c040f082b725894d0e0bc92bb213240940bd811d1e014cbe9a1817903364dac06f8199093a32049978f4ea6874aec0919098a6730d047c292bb056e05e49ae8f7325df0784962c39d06314a9e9b28f2e879b04bc79b40e38dd602e407183cd05d249ce9398316a5074c047ec5273875a400a1e6c3cd22a149c66968db91d73047475c8d0f067e0a143a3927d2442048c6ae5151a6c636e2657c727025e4db220dc41b06210f361e6930105b2082c6578f3d22a24a4484c51838e3249ca79ec17d20a132be04382e9075a04cc1889361052e0a049728701012200e401e92631e7916760bf812d1e5d0f3616c820b0b3a32bc1e68e530362046c9b08e1501be4b0c19f8e9b1d73074c17483ad07350f360e9806305d20b64105807b00be01fc09380cd093a41440d883cd0e1a1c2c0bc92e50e6e07849778280995f0b64105805f254e32bc7148e9b01c20ba403d83ad06220a5c140813326c24b0c941833f26fa3ae2657d2a726c632bc7d5807f00c60ba416c820b00f6017c07092c3067e460c0eb918525064bfc140518385b201ec02f927120a132be9b192a705d20b64105805f02f232bc1e6829703ae0a043a2928923063eaa938c0cd24e20e6a8c1c0e1022241448c284e702f6460c09a8f2ea5071d1c93e80e12506056a953c1b103723dca2cec1210b3a05e439381391f551c9e0e483b105d20b6410581b901c24e422cec1c905d204e47d582d90416017c0dc83cd1d35106e14b8280879b018c03d807f252a033414b849d254d038e37580e3201635146f587271c7e1d0c7ec81b505b2082c03d805f066a057476f803903021e2406e871b0e4248bc00686fb0dda0a443858093020a09341f384d10b3a106c1e647279bd61d0c7ec9399066a1d3c0bc8727217b0b64105805f0f1200fc06e871b0dda4a74081822905011d3e16c820b252a0a5c140874525121d3c6f5d35f1ec51d3e02f83350f121c9e76f815d8266400a071c6eb05b2082c03d805f0e9e37ac7899073217a371c6ae8341260e1c9c14280e303c61d1c94e927d25b64e2c0ae50bd85b2454485e9291213d42f6105936525d242f2839c08705b2082c0be93611aba416c1a082850e8a4a2439d811b1ee537ae10590351bd6371c9b292e920e548de17583109bd737ac96250f985d60c4a6f5c20b26ca4ba46f55035810e0b64105817f1d6e371c9b68341050a1d14944873b023234b275bd2c505b2082c1a082850e8a4a2439d8deb824204b4766474f8dd60b64105807b00be02e43a78eb71e2640d46e38cf51aba0d04974807f0e4e0a1469681e30e8e4a74032856b24fa4b6c0ae849d0a1e15246f381d5246e03346ec82eb094e37aa81ac6eb04164b5481a50e587660c6285ed3591d9a04cc7d54eb78e9e1bac1058eb71b8e4c1c97480df20e734b408c8d0e9d6f1d3c375820b1d6e40d6752930725d2037c714811b1c293ade3a786eb027240d40cc8abba2ca082c98380df1e5d1d3e05c86eb05b2082c55d90bd20e60b641058eb7062e082c16c8179252a0a5c14087470e9e3c4c1ce90e520b605ec9a550e585b2437e1a08386a17b2aec0bc86eb05b2082c03d805f206a371c67a8341037601fc1428745253a4a2496d873b093a34b40329338a06b1bac16c820b206a3a941a082850e8a4a2439d81211c5140d616c820b252a0a5c14087452512048409c91650e763eaa7d9c1bb03723eca55dc1790dd60b641058abb206a41ce6e38d5d068205ec1428d0f0e8a4a2439d8d2d023a36e281ac2d904164b5475bceb71d493c4e0dd81b120b53ade9b0834102360a149a88e28995f05e494a80a11aba01340bd8d0e957702e47898abb01720bac06381ff0b021b7a55dc0b9233a378c75b8caf0682048409c82bb26860d8455d4f13861e0ee474d92951b7132be6f192951d6d1bae05c8caf26b636243758e71019e00c485e8ff10172437c16d834103764e549ba87270df20244049829708d243e4789903522a6078c1ce856b06223e4606584c09e274d6c6c490bd21be0b6c3758e71019e4e548a8907300623fc49ba86ef00e21be40498091052e439478990f908d206ec02d80790172) (ReplayFast.packedGroup 6 0xd241b386cf0d221a4c4738937124a240427f86990c361aaa465c07900fa3f644734349869241443e74349869206144454349a02e0d2443b83910dba1514465807900fa1462828c07900fa14ec4738fd912190d2680b807900fa01ec1a483750dba151428c88cb921a409429c88caa0870c7c1a55035a04a232c323893320362492812c07d00ee11ba80dc07d00f63ff280cc6dd0db60d7417884bd0cbd405e48086a3126e13e434a86aea01b1b541af418580f201dc0c2500b80f201dc1b587cf030b07740c24ffd8b3219127f2c4b70cbd3f66267851a9f5701fc0664f85802608da7b9c54106de033403f81a89e6f14e42994f0183c23ff40484ef580a2028a76fc05304793b360e593289d77017427592932462045275cc03900ba034475b87890e321be275bc18101213abe16a839f07093a96349823c9d370b541cf870d0ea20e12729c53f035937ae01b843508424c7c0384de79bb2453421f913c9bb310d421c9142998b3aec2ef8eae996701140514caf85d63286258865e992f0734076816e9923192c24c4c8185d20c4a55dc0911ffa078a3a7c1bf066a043a3a1c0e7038a06240b7472782de05cc07a852c8dd70c4c06584c2876f143c2b440e385d20c5205cc3db07b21a3a055c0b90dd6038c05583b71b3a03540679043224e3a04659825d20fe4aec027871d879a05721dbc0ab01c60edc82180d125aa3a021dbd29f0157038c37580b90156033c1db8c911c7d16762c384c8876f038c05580cf01aa02bc37580b9076e394c2ce812f1d3516762ce93011d4916761058341050a1d14944873b254d0ede07180ab01aa1bac05c83b704ba1c749368199056e426465090ad0772483a1dbc0e3015602e42ce83b68e3b325c81290e520a1167606a930126c6414220dd37b08050ede07180ab01aa1bac10580ad015e02e41db905b1dea0d0406f92c302f24aec12e9024876f02ac375820b01c602b405780b904ba0edc8b28f2f21320d0406f92bb02f24b0a1dbc3b701be106c66290e5213d106e1058341050a1d14944873b260e05e495d81231f090ede64090e51e0105760ce815d06870edc367415d8336482418b83190196027c262411d895a10ba055c0e30dd602e40558d45023a402c96a8e3f01a24a0a08ec15d023a38fc06887431fb1047676f87431fb21d3c0bc90191fca37ac19a90bc8157038c37580b9068602ac2ce841b19ea03446ae8db9023a32bc696441b826604b420d459d815645440269200879b0af487d40ab841602bc05583cd26da33d40688d5d0e4e49c21e6d363079a106e74d80d120a10f369b181211d3616743938faa81574b5468793011e6e36e405780ad0156037c10592c3067e0ba402f83ad1d724afc6968d75007e0e6c06481d71bce0f3494486e702220f0c27592331bb10f36057874508350d0e38e83cd0dd6038c05783431d6e36e21a1c13322ca4ba41a1471d8dd6038c1e68ecd1b7202bc07c8abb20e605e408d871c9d9b02bc0998eb7823a3dca55dceb7201a36e21e6c6eb0416038c05783cd1d9a2aec96a9016a033011495d82b7014a15040d3836f0631405e80b80df260e3a94068905aa02f3bd40688e1495771bac07180af079a2aec375820b01c602bc1e681391d9b371c9878d0e879b082c80b83cd06820a143a292890e763b3479b8127269d405e0bc9035201a1c740908db88e3b082c38e8f72a01b048c09c8f738416371c69683410e764acc142471d9d364a5414b82810e8a459438e8faa9e6f343c0bd8d5c9d9b3dcc0bd8ecc879b3cdc0bd905a81c702e407183cd26c644627ccc2e907620c4278fc23d1cbf00ac203474d8a8e078a1e6c0e32232038c7fb911f03761bac16f83cd00f232cc02f80b904ba099483f912b21ca3a043a68e5f1e3e1cec08e8f989e3f00c438d922f0df61c2c049849d08d2130c8934e5f82fa04bc821474d996641fc8728e811fee06ec16f805f1e3e037c0bf874d0e763e647fb8cb320fe43947408f1f02fe01e40919043201a0a5c977817f01be00c439a87330e2a49e472f500d8062024437c86ff0e0a1cdc24e81e3224e3d8e2b584c68e9b00c438d922f0df61bb437a809101260414038829707d608e42e39120879b038c7fb80b91b3a0f3488c82e9075a049c09992d506223e6478f8e8126020a5c0dc80e1007205fc82180910dfa1be437f938f25121c9439b81d70222056c0f1854722510f360718d9d0dd6447c88c8ff7037604cc96a8f1f1d02037c01c817f0e9a1bb493c83cd1cbf040c95481588e9b1c6c39d8e5e879b00e437d86ed012208a408140e38dd602e407183cd05d249cc16c820b1ec64d8c74d82e9062e0ba41d8905102fa4bfc3a6500380ca074c0664f6385d2097418b83ad257242621e6c3cd201640340da81bf1fb23d8c0919002a01b038c1e680b90dd6324480590ff1fb209747f28e3f00620b64105900d00e21bbc37a87410e6e0a0414b92ef02f2060476f901380a64e4c3bf500da006099480d825d1fca405c16c820b023a3d8c19a901305020a5c11c85c7201a04dc21f9018a0270b64105807b00be1d1494e928925464b6c089824d093a104c2ea842d2025405e7ec8e3f00620b64105807b00be3b7c0c0874d052e4bbc39987310df61c14049849d08d2130c80b50ffa016400c71f803105b2082c1dc812f21fe01c437787411e7a)))) (q (q (ReplayFast.packedGroup 6 0x1fc04180811cf638d471b48219052208442a47df889e44621c0c3810fbe3e5c2b588209fc3150424b4f978fbe1a6c7ef87be90430c8403f808106de07dc0d481a30a7603e419788208fbf15ac03f80810f520dbc9ba884903ee06a40d1853b01f24ee21c0c7df10921e8c41393a107013bb62b486de9cfb4d2404782f905490e0634d808500fe01d404180810d5e13e41c089028707023c71b4381864209e49ac8ff51f2e39ec88c8383070202240be930f094215ca3efc4ff23c213fc357869910991e8e41387e30ff639f43d1869b00fe008400880811fbe200c3ef810d01fe07f476bceed1dae05f47064f7d8a6e3b5273ec69b10523f7c401482786764ea44138e7d1efa1f8c7f083210ff61e8c9db87de9fc31f8c34d882910061fec7efc4ff0d5d3df67be82f9075a18a483586950cca193c36d4f7d86da3a2603f808305920b0c3248eee9cfb0cec9d48e599dd620ea711c31d065d209e4138e23107520a61b7807f010220a2711c8131a4308a4638482d9dce05f4702482786764ea49d08827105a008c14b8011046e348414b907b0102020c7ef80bd004649fc1d693391cb1348605e802324fe0a5c04182291c463a246908d7d04ce0c4c85c4d21817a01fc041825d1cfa348467483ad267236646a8833502fa1ea2744c139026639243d34e23852e02f403f808301023fcc719482d817a0a5c1898279105a1b3419d93a91c460efc1ba8e89274a2162744c8271c6b09e471a4e5d8d361a5c42b4e3590b2393434d85371fc1388e14b807f0022008c1d78e350682388c11b8e5c9c6b0a5c00880231c6920b69d0833b275241f441381fd105939f612e825b1b29388e14e82991d1120b61da83af077202f4011927f210e388c9c5882c9c474ec4408482d852e0044011823700fe020c7be882d0d261b3c323938f011e399c71183351cf941ee041830320f539667be8e590f514e2e13c938a91871ee40a988c2a717216434d8fe1a7161aba71ace35046e3f827f9c29f06263fca71ac07f01020a7414c8e34a10f0a5c0088023046e02f493f807f01061ea43d382291fc23df41a08e5d9cba0a6c84353bda7621e9a416c229045620b29c7c229103541f619d93a9104e4e3c83e8e4904f23bac42c507d9dd61ea280fc5990b6d3bae34d906a9dab0214040855d0a6139260418ed51c9205f40bf8eea9c933b5403f80831c1205ec7244e5980fe020c72c817d203d41ae31486ac9c9b39343e948298a7e07ec0d4482786de01fc04081f726e6068c0d480f90a764ac4410c82910424d7c4134f7da0fa3df419a906aa777187c2db53b989c2133c42753a9a75221fa9dbc0ff065d4ed622786449fc301fc04180811c5e3f7c14d8fe0a76707dc0d453a9a75220e49d8c22925514ebe0088023046d4ea69d4880ea75b088419653a986da01fc04188392552088411682cb0c9224c29d0c0bb0042045a2f2c5e50d1d4e6603f80811f9a3b4c0c08e30a6b73a941654fcf84f20d2a76ac07f010602047198fcf03023b527e9c0bd062d3bbe0088023047939360a989109c7301fc0408e3926b63bbc0bf8e4c9c7338e47e9539585720c4a9c9c07f01023f4471b81811dad4e462638496a71f0084008810ca71723ac27f891ea6eb212427f8854a6e701fc040853f26db07e40d4536581fe204a9b0c0bd06254d7e27f935d899e138276cc6cd078138e676c81811c714d6e0bd817d1c1d39560bf8e54a6b309e41a2421d8436087434753518d1e08741b1534f80f60b44386534b841a094a9a3c0a506e2028a22cc49f0792109498b8458a687017c10186e2a6730ee4188532f89460f242ef8424a61f03848a1530780fa1284382530181a6036467152ff8ada37ba978c04d25df0ab405252eb839e0d640b752e78392033296bc3b906314b160e580cca58712ec21652bf85ca0c4a95cc4ad09854ace0e482e907620e6a953c4cf0a2d4a7e30d85baa51716642dc48c7a2ca0334040836291234a2c44883f1118d4a2e1f983eb114d4a1e18383a0962b165c2cd8b14a507144422a52738bf6094a938c63d08ad49b693e86ff012548a60dc80e102b1483e174839aa33b01049a3516581060bbc0664713887e13743898070a2a703740708e008e271c4c082515181e649828a1c05d250d44f606e817f037205649738110a257015c2e3823ca253174432386490151449e168820505320a02890c0cb04a60054900511f839a03b408b440b8966102a87fc1b32516044a87dc1cf06b20bbc1cd50e586b248a285ec541013e06b2856c4c30b1d427e314861f155d42661e092270b2541fe2cb85b6a0e7133427884e0a0b7142c29f858ca0a3039c0b7503586761af2205c3d7085d100620080170815402e0288c8d89020f442014c71863a0cb249bc539013e24ce0b481aa924b07ec1de491b8a7624360b4852e9203169c01648e7861219aa465c66d0b69222e2d385a5005921de342852c905f0da436741ef83de03323cec30705490d26465890d11ce0d2448d855d0f39061e07f81868f3b01f403d89330f3a1b6434a86a3120224dc3e7c4f50d5d1e763278642869340d43ce807900ee01ec1a488cb121a2494445882f10ee402c367867f0d0206143e7816918e214bc646835f0ace15941778faaa02f04dc0d3482f80f201ec417492580f201ec4928877105f410c4174925a06a) (ReplayFast.packedGroup 6 0x14e428f852108064604802916d093e11ac0dc92969c9b01a40318db704ba425a71ac06900c636dc130912e9b3f031403384c721a9247e007801d047924762669258922f462c488c0c5098d148e062801f08ee148c23049098d8e4d6a481c1b51d5d23ee344868d043d23d61b4835e91d714ec0d648e3878a10c420f48df897610ba46dc5f5269523562939260919f497493f48c581420294461c36b23e52306288815e917f01ec03c8d9f06b2351a459c1b901c20452451c3df0d1d21ee16c824c90f303c408b486f837203840bd922a90cb0644828485983de204a42bc1531f9d21560328063109f07f40a1484d80ce094c01180cc90930d9c36748458d4e1b6241dc3f1106316642da48218cde1382409c53f0b1d204636592ae901f07248b248018ca2166c31f47ff86e2192c04f82c88fd3004c99f40ab904e1fa440080ab101e022442b87ff06da01fc041864905920be433240ab811202ac1b6807f010620444098649059620c440dc2212551203e351880e9023209c04487e9100202f4011927f06da02fc03f802501061a7c12488130c92204416586bb0b8e4a44217881b0bc719442cd85e2903722cc40ccd81219e10d48684813904e200440788118d462002407c6350d7520063f480bd104e02fc32f8800900742ec869863d21b9200605e802324fe200449c885f127e092432890dc9003397435647ff8ca221623fbc61312711fa63f4862b0c2622ba3f4c6a70c52209c30486bb015602241b6807f0106217c190861f1262192416593ad10711f7e35286ba815702241b6807f0106204c05582cb0c9221ec43a87c98c3e166411685b6815720ec0558eeb10fd02ae41380ab10ea02fc01287c910de08ec3178865098e48cc43c841722ed08ee35186ba8157004401185ad0479022604480ab1cb221fa055c0891076209c1c187c90d461aec05588790fd202fc05e808501060c4c1818249218642e443d865f0c7a432a055c7e9017e02f400880230c5e0c4c263887504760c0c115908e8113209c055832301111f2641383238d46022a044c0ab10520c8c0448827101e1f643e4853d0fbe3b5448b47df901e20a43ec832102a63f3c49f47c991aa023c3e48279127d1f2603f80831cf502ae04480ab101e209c49f80bf098e020c3fb47c58d3e166c33c47b98d2a0c961ba86da81570c9405587b906de23ec46d87c900fe02043e28571099e076447a853b03511f2641384ef24291f1603f80810ae207640d180f909c11ee619287c501560c9441387c9017e02ec04088f50ad21ee23e4c82700fe009400887ff11b6226c3c988c1011e0fac2018e968f2714e43c940ab864a02fc042807f004a00440408545015614c43df87ff0f8a236c29c84030982230444d808f07d63aaa055c325104e02ac48188f50ffe020c04082790f8a054c7fa40ab904e0e0c19193a1017e020c3ef8541098a02ac3e488010fef09e488d47c9817e131404287c90fee113c8c047c9864202140418279223209e4288834a815702f404280830046020448880ab0a221f223fdc2490bc51f7e1b788270d461aec2a287de8fc7165c33c47df8d221b3c05f80bd0fbe197c36c47df8c5e1e4c32647bf810a020429d8530864b0c941b78827017e02ec35187bf0ad21b640fb90f907811efe1b7807f010214ec9d943258d460c923dcc153200d0c9641383250d76182405f80bb0ad21b64329c64f0cc50e0e05e8381804649fa192c827010a020435186bd09de0e0429885330a8a132c192856f10050c9635d86bd0f2602fc03f808309820c943df88bf011e0e0c74143258f260c943294793817e021403f802500221e4c3d1c0bf010a01fc32393908ca713bc45186530f46496448e47a3817e021403f8025002218bc3c9c4c7080e1252329c8a3268223121c0c07f004a0044041853908060e0445188030f9a238c46283eb011e39fc13c891e870314e441386a30d7a13bc1c087fb0fee133426f83eb0fe50e0629c882700fe020c1c083250f7e23ac04782791cf50e0629c88bf070241ca1c1c27911d50e0629c87b901fe206a192c4cd09e241cc26f832501fe1ee41f587b2864b206c1f588188647209c042808106462154192884f109221341c090730a8a14c429d87a901fe20421c0c07f010213c4266857103b2138407c81a30f5205ec9c94325864a1ea41b7885500fe0204424884d070206ac07c90728703215442685471092133c2a0884523e22162192c15310aa4b4c42643238112217c413832310521ea40a987df0fc50c8e41380850102213c29b85330d0a022e28586bc81134e843d1838110420e0c3d4885501123df442740899092054c2678fd90a2e12840a9879300fe01d4041808110b209e42298e331eba0d2c044808b038219d419283230c821b9432992da8fbf020c0408ff504f221623e9c1fd02891f261908f5f068e0cd493f8fea87071e8c1c0882710420e0c9de87c90fa6238c13c83210696054c76a88de8fa709e4190807f01060d2c3e98e7b02fa07f481f47d38d361f3c47d47c991d61a6c357850111650e0e41387a3070220840428083121214dc29e838304f21f4c3e487df0f711f4e190827926b20d2c1ba8e7d11850e0e3d18381104e2084484853d0a6e1f4c03f8081119e39341c149098f9a38d429c890902a6247c1908fce9c6b209c3e688c5011e)) (q (ReplayFast.packedGroup 6 0x13a403e849f01a243fc6d28351069e34f46ca82d9261d4e2e68a92af090e238445e8dbf240e030c18b801d277e1224031801b001e04341b8828d0fca4e2c03193a9277a4f2a3f2c7e525621f6a9e5c06900ca018c67c8cf309d2337a9dec29b053e35aa9d4c887060e1ff29c5cceb1ada0a746ca52af803e003c34984069b7f01a40318df51b7e377c2188def1baa473e7ac919b803e003c8ccc48508053d66097858c9d3f121c26148bd91c234540318e9f117a15f409b8dbe91cb030c18948bd9d3e018c7ac8d149123224445e83ed11c93d6609b8dba9d3f238468a8f591d3d4616062847909853d6621a83e100d246142be8f58a30b01a409b935a9d3f238468a806900ce3a7c2be813722da45dc8b8d0d5087645168c6891f1ead415600f800f080e191c2014e9f9d3e04dc09890549d3f01a474f8f59826e45ea74fc43b1eb2160c74f5103a3324d8c8a24e9f9d3e04dc8b850b18986191c31d4e9f81aa019c0328059003e003c20384030d26191c234847509121b3c09b933f200e43647d791851d3e03840dc92ae9eb3019c8d79103239e247c12e90b091c348ac4704f5784ba426a470c6050a3e2484062806311c214049e586050a3e248447085011eae031421d8f5927520314033891f098e4f048804f59886a031426391ac9eaf181428f8921018a01a4470850124564ef2338c671065d3d3619a919a9e874efc78cc25d214d3c1e034806721e13c0e8dd8443237d345668a80691e063d22782c01f001e100a781c06300d234547a68065122215f42c081429a2b031468a843b08723c0c7ab8f5526ae3d62781cd152716345421a843900ce3c1c7828f151e063cfa782c57d1e82019c48f8f049e0f019c78c8f43123e097478353d3818a130a957c49f1faf05f47eb4d1580c634540328cff1a1218149578d03027a344c2748d110b0223da957c0631a2a01940ec8143245615f46884605818a018c2b58605255e4f462638d10a79b1d843af922f0e12001408852af8ad6147c95793cca79f10cc6e853cd8c0a031403193cd098e36ea9e6c1370c0a018c06293cb898e37b29e4c5a30b994f1e00d800f0a8204327facff51b214f1631d86390b4617429d9c0c30c761924189537580f24a6a302c605276604dc9ba53b98ece1ce29d9d3b9087210d49d98605018a019c00e84c7278744048d693bf2783097485753bf8b8e3b7a9dcc51f255e031403493bca76718149ba80c500d24ecc9dc8443026e4ef626391baa773147c9578069026e470a9d9c439087618149ba80c5026e4ea626391cc8c0b03149d4860508764e4e2638f548c0b031403493928c0318143418600a7530314034938b2727131c7a4538b886a244479f80671e2a3c0e48f825d1e0531f600f800f0d26101c63e5375818a4dd42638f30a6eb4e2c09880c526ea147c957538fa71e110c21c917ca71f45e421d9192a7170194031922b02914dd62639188a6b745dc9a5c43522d9397672c8e5ca67f006c00781910219247e2e3891e9faf01dc01880930dfa1be49448705048e043a163c181058d38f671e8fd702fe394271ec18102f638f299cc2bb062143fe19a82df21fd4abe28184f712094966325809f093548ae28f850ca3e70f2422a51d183724c3a8e3c0c1003605c44619260a38b133c26f515d845a4aa2680cd391a0633740be8d009a734574671817f1a7145760c0817b19c1456611885ba858f024c1638104a21f0c248a34f9786d63e5a3d7c89701fe1eba886c649246943d63158de0a18719243674f059e2e0974782507586764852838c309074d3dee2748f7a9bd70f146f5485180d2019c0318d87108f41c413390c08a3f211c351851f0d722144861491780ce018c6c5907504ce431244fc917113e13cc47b491789e213f444c48519096030c034806700c624446c590f1062e10e486283091101212e48b884b0c5e43d2425c85109ee212a48bc91721eb003c00e823d01860c5c87a825d04c2244484749178c5e245a87ac0c3062e018c007801d047a43d44888d76a1eb018c12d89111b59430e423851f2185432e12d825d1b5d425e6c6909720ed430e06280c300ce018c18b84c7217b37b485cd101216709848ac509784ce431a843c2611f4941f612e909092330c5c8ae451f8676147a428c8510492246247fc309110d212e47f8249109541ee126871f0229372e03280631a660cd46e5503fa07e443487a85d7221d40fe81f91c50bb2471a81fc5db0bbe47427fac25b1b6108fe007801d0c8e192c11f4ff386e242f27cbc53b02d2069a7aec06900ce10ec13290f09dab030c18b4eaf87223a5e1b383be9d0714ec3674e7f80ce018c73f8e8320ea09946bb4e8380ce018c12f826b1b1539fe03380631be239f6882825d216539ee12490f09cbb019c0318d81217e099c8374e5984c209748424917908209244564847908e147e28f8916908f1a8c27780c50186019c03186b70676211c26383171b16441413690c4923b19242e948479cb239741248841109624744234e59818a030c031800f003a396411e84c7062e39ec859908f04da35da73dc25f04ba37c272ec56f1231396603480671b3f168c301451f818a03042b486911b3e131c0318dbb00d245dc0328fad0186016400f800f04c20974899909b062e0c4c15582b7052e0db415c911b1d3a1b3c16c8031019e) (q (ReplayFast.packedGroup 6 0x8fc3cd834300020c34488843911fe341c1308f2891ff15140338f591e2d1e6e11f830d1222151403480670f363d64788479b847e0d0c18689110a8a01a43cd8f591e451e6e1308000861b00041a18067061a435c1309134861b01a403384391c6a4342000c343047e0314034806700ca018c47f8da31b6e36046928dbd094a139421882d3038236d448884c3091233b40a484690f3601640fe8887060e0c3494b8001228523fe488823f1a0e23fa76fc437087a3732683c5451eb123fe1a1823f0a8a01a403280631a0e34346848c5319fe344c27584311a163a7c47f80c5098e1b3c1da858c8687030c03480630686378476f8d0d18a6344c2188f431a153b7e1a18de101863b7c21a843918fa3d047a1c3171d3e48d41894edf818601a403280631e5a48340a14de180d218147a484391ea518160318d10868708fc302834320ee35826ecc56d1abd0d0e36386cb0a8a031406184c70b1a0d0c18b4605818a01a403280630c0a35846f08db71b7a317c2188db51bb2131a6f0cd61018a01a40328063098e37848bc8cc1087e37648b54de19ac201940318435087237848b78dd99d3e48240a44d6180d235848bb8439231122f60348063076648ea302c605047d1cf639e91a30886469a39ec43f0882470a302c545018a01a439e92af025e18142c684c71179238621a843b087246d245ecccf086a10e48d6473d8a8a1b3c097858d0e7a3b521d9c43907651cf64888063075a22f44708d1506764ecc39e4d1580c637b2470c4a500ce019402c843920ca44047e3919f01aa13ac3cd90fe917b244403488bd1e060cec9d948bd8a8a01a403280631ab6377497f8d2b09ce23da39ec437087237c21d9c43b239908fe0618d1511c222f411f873d086a10e476f8dd9076646249068592876710d421c8edf1bc2019403183b31d3e1b3c7a1814920ef030c6d843b39bc20314061916f062e0ecc2614edf9b7e46cc2bc91ac9bb322f411f873d087210d40338edf21d209846ec4edf917a08fc39e84390876019c76f910904c2457a76fcd15117a08fc39e843900ce007476f90c7277e41f276fcd15117a08fc39e843900ce007476f93bf04ce41da7a1c581025e464276fc261047d37869578cca8eff10e403390b88e7b345445e823f00d2007439e8f031e0e1dfc21f8f4323411dfe03491ba8e7b22f411f806900ce1cf4879877f04ca470a3bfc23f117a01a439e88e11a2a3784668806721e645e42bc80c3003a46f412e90a904c21dfc76f8de70c924c3e6d886cea37b22f4034873d1a2a08fc03390f3003a4efc12e90a88e7b238468a88bd047e37842c0806500c6052411f8443087e238468a88bd1bc215e403491bd234e334c74f86cf00d2019c87b825d0e7a42aa74fc0c51d3d46f611f843f11c2345445e8de10af203140618069098646f4663930f1bce485e18b83b38766485c189530f80d2019c96cc26121c546f606284c311c2345445e823f1bc215e400e92af277e121c8e091bc91df13ec27988eea39f006c007810ca3830be41308850a37b1b3c034806723820ecc8de51c180d2019c76a91bda182469612e908a9bc301a48e0917b087e46948e791bc847f22f44708d1500d2018c11f8ddb00c637b46b08063086237446df812f0b2536fe00f800f0a7a100a6b0c0631b7508fe68a88e1117a36fc03280630b020524062823f098531a66a187ed86d205ba3f2cde10862375a1a7c4311b5108fe4708d15117a36fc1a7823f0c0b01a40318c6918c610c4630423f847e11a42c08579018601a4032806300b200743028ddd1a6235846bc8dd30366010c3f286cf230a192c2468de506260a3c67c849f1b5e4e2c06893bd252d1f960318d7900ce36340618db104b636ba302c23f0af2030c03480630c0a35cc3f292070fda36a46d8c3b3062d1fb6033806900c6096c6c347e580c601a46b980671b0e030c32583130f1f096c6d446058186019c0318431086e36146b88dd70f1e1b3c32583130c091e3e0318d710d964f1403180671b0a030c19d83170c0b096c6d3423f8036003c00e823f0efe3a943029206869f238468a88bd1b7e121c9579207069e1cf600d800f003a1dfc302c37102190d3e3028d1511c222f46df846908ea122424392af069e1cf406187e5062e01a4031878e8fcb345447088bd1b7e121c95792070036003c3f2836b02191f9624487ed1a2a4abc24388e1117a36fc903801b001e04341b887e490cb1a8c35c473d8b0215e442488650e7a15e400e92350efd21960348063240e0ecc3c7cdb11b5210dc6d7434fa55e121c244847508d2238468a88bd1b7e16042bc8605018201a4033806500c600749df834f10921cf490383a9076621946d28da91afe36bc6a98d231b5633ac69e84e9093e034496c473d873a0be439e836d05991cf63f680632602030c034806500b20074146878f261e4e2c9e58d731a3a35346ba81b32752127c39e53cb80ce0194031803b012a1bfc39b825b1a9e347c9d4c1b303cd4e2e033806305a60b446be530f80c6019c672825b19cd1fb60618063003a0a5c14693bd19ca0a64674434f803a34549df92af090e122423a88e1117a36fc2c080c300d201940318317240e4e2c1b4834f0fda4ea49e5829f1ae634742748d788fdb0c243f6434f80d2019c032806300b236a46bf8daf1aa6348c6d58ceb0366) (ReplayFast.packedGroup 6 0x3740338d870186030462f81e30e6a1ccc94492790e9e37141d4839b067e0d449108d4298bf01a4031818119e6030403480630036003c0bc817b18d20282223c18120950c36186806900c643d2186c00100c6019411f830d01f2111c0a148ff8072034416344478c1213bc223430d80c601a40328d2b0b02161c6ef84e71bb908fe06284c711fd00060628001098e0c340318dbb061a08fa302c0631abd0d0e03480631bb64f3c6f8423f9b721812000c30d000208fc1a180631a22161c09b8d028eff15146874343847e0c3400080631aaa161c6dd423f998215ac1868343000208fc0348063036e1dfc62f8d091b6e36d42528dbb0b06341c6868ced1a2e067c8e74d0d8e0603140318059003601dc068803d0e1e0b7c16c84c31b66365c234809302f205f49758d3e9a0f018c0348db700ca349427584a51a0d1dfe186800100d2018c3bf81371a19345e3678d0b818a1234261477f847e15140ec800106860c346b0877f00c636e468584331a2e142c6874d0583b2018c02c8d050e1e4c040688cea9a0b0b4c6824dbd894a06dc2b58d069ac3160c6884c5380ca018c697477f86860c340008c530efe1b3a688c1370c09314e031813718a5343e3648d0f0b1d341616c8d9498ff01940318c551a5210cc6978d350b061adc63f477f8efe018c21981371a151dfe031877f1a0a1b3436386cb001e007435b8237246a0cf23bfc6cb0efe018c682c1371a2d3306186800100ce018c6c081371a091126031806718b631fa186c00100d2019c224830d21a204dc7884c7f9a1e1b3a186c449000201a41868d111ac2160c63f8f2d19821b3c8e7800f003a0dc411b8e4c98ff160c0618069026e378463f8fb31b79378618b8dbd84c23c8a6b0c9111a231124000806922ee04dc7a4477f8d6e4f12186c30d0efe00dc2248343000208fc06280c300d2019402c801d26b63ea48c28cff0382130c8ba904f08d2192c24684a101aa0a3c74c911705b24a5c14d8313225d0c363bf844108920c34061806904c209748a7939521550c36000844900d21adc9d9830d1a1f03148584cff8b0e244263ec5a30b951dfe1a1844900d200048b581371e75162e169929a889310ec21a823f0686000406280690b1611246b0935a889300041a1843508761124033813718fa3c3c7a2877f0d6e14f46ec82611e411dfe4888f3e8b1701947d381371d9111260008343086a112409b8343018a01a4261935a889303142618f3e8687007c00784030686000409b84488aaf019403181b70382346a224c469047e1dfc2528343255e00042a280c30182019c02c8dbd0a7a33fc0e084eb0892155c21d8f551e363a7c23a84890b0e3d4470e8efb0d9e01f4067858b04c243fc7728f2b1e720d447d983151fe61c9a2abc4eb038215ac252806700c601646888d051a2e11d42ed8d0f25261d843ba8556889300041f084ef0c12112400083431bc236f2762ce071c6b09847054de1a55e14f435b8dd90c76171c6f0806704c2099c77e4de180ce3c2c12e8efe9bb34ecc74d4cff8a7a4abc06180651d9e3a7c3678cff1b623b1a67fc06500c633fc03382611d8936f611f877f094a0d0c957800100ce01946de843b1bb224447678f150382378470b848f09223a6c1308f269bc34abc48886b71bc23c9c9d98e351d373ecc76a4e3580ce3c540328ecf08d2030402c801b0a8214e409e81711dee162c7704de180ce098478a4dd9818a4e4a6dec063018a4f423bfc0690efe3d241a18db9826e00023bfc343000208fc48881370b0601a49578e9f0d9e161c00f800f1de61dfc20148f38182006c930836b02e11dfe03180691a1a019476580d50382019c788856b0a8a030402c846908ea12247a38e1300fa1284018858b1dba1dfc393817920951dfe03180691a1a03540328ecb00ce3c440618059067e0d9c1b48351062a3cd479183351d35162e06a858a86874abc000823f018a01a4032801f001e0d0c3bf8e9f080611a423a848911e63cb47d491751d32070425084c700c601a46db80cf00ce43440328fa900b2161c82786cf267e162c80048f38efe007c007840308ea3a7c1a18063255e08fc2a280651b7a34246928db909d61b3c99f8d3f0a6214444794dbd847e1dfc00080c500ca10ec6de8fb11ac313ac6b084c69b7b10ec3bf8001047e019c032891f122235842758f8b04ba3e026b0c4ef0a16345635889048eff018c033877f22e236ea689c7231a0f1d4c2ab477f80d245da1a1c01f001e100c2a08485003604347984001803e003c00083430efe341c8cc806900c6344c6db843f22d5344e21c84311b69341e3bf8343000201a40318dbd22f2466c21a916e8eff000400f801b001e1dfc29e853f0806341c0868d129a0f006c007810d00d2018c6838d0d087e3cea683c4390862342a3bfc343000203140328063098212142a08d071a261dfc0a1833b2431344e03480631a263d2c21a8f409a0f00041a180c5278e1302477c1dd0ae91dfe44f88ef11ad162e0708fd6868708fc2a280691ac237841a1858b237601a4032889f1f82139c46b458b8a8a0d0c2c5889f09ca235a2c5c8bd00ce007468a843527850d0e0978590800308fc0318343000235846f0877f1bda23fc2a2806309ca162c47b812f1bb123fe03480631bb5162e097858a8eff01a43bf879b9e0e0c36130914a8003))))) (q (q (q (ReplayFast.packedGroup 6 0x98448c4753838212942758d1306190ed606284c7047e092c21c8435235a019c88088bd123e4f02125c23f00ce018c12584e9076a22f46c5875311ee140c12189050676212a3a9c23f049610c403183b51ba20004274824301f2030c6df859310aa221c184920d1b590ed6000824b047e13a41da891103f21f04274882301fe235a1dac0f90769092e00080f900ca018c0a180631bda08fc00080c5098e037406080630036003c2b585811bea070425284eb061a1c8c0fc87530f82154428781711a9205fc2888cf91bca11ec051424380c6090c6dd80c5193e131a087c03900ee03740d9889f01a21bf437c92890dce1c14125810e993f327c00080f900ca018c65fc587028d317e0629366848701bc121479b803e003c2478402848708fc21d806900ce090c9ad914521a9090e11f8435087203140618067048645bc65f90cf04ba098484a912d06260c5c15c84c70b0648d2121c2430e0e247c72e47079d3e4abc06280c3062e130c18984852469090e11f843b018a090c8c3838b88ea130a121c23f0876000403390db04c244e412e909d00ca3ec406e8069271e00cc02c807d093e0f24121871b19fe415c3c481b318be091c384424380ca3ec403390db018601643728c69048a090c88e9285055606cc0df831120ae0ec48b4430d838213ac088423f871601a411f830d018a4c0c8bb438b8002019411f806301f2051a11fc30d047e01a4383879b1a0e0e2c8a68443229e01a403390c104ba247c845438b9a0e1e6c186823f00d2019c1c58cc70886098487b4d0d803e003c685c47508050e2e383838a9a0f1e6c11f830d0e0e33fc683838b923e0e2a684c29f0121341e383806900ce3d7487b8261229d1e6e11f879b0619331e0348067198d1e6e383806900ce04f46f3879b198f0984879479b80d2019c21f92d88f07468422091be8e0f0ee476a470183361b3a1c2c441198d0c3611f800100d2019c186904f20661e6c824838511ca0adc383438580d2019c81980331ca2033c1c287010dfa024414b8cf30e0f0974811470180d201947b880dd00ce40cc944874f26c641621c2c0691ca201947b880dd00ce40cc01980c30182006c0bc8e3d02de0cfc3839059037e0b7c19a874f0e4209743a89023070a0e74188829705561c048204707803603040b7833f018601a41d692eb20824bb4380c06700d240cc10582d9019e01dc02c801f001e4b3c3a292e50dce1c0412e878304ca408c23483e320c61c1c82e479b847e0c34033806904c240ca186c30d1a0e1e6c11f4d079a0e0c3411f800100d2019c032917721e23f0406e8ed5073a0eb47a692c69a0f0c3411f800100d2019c0bc818121e23ac43cd92bb1e311e6e034879a90a33ecc4284cad818603041a8839a993f000407c806500c605023f6c0c10036003c0ca87ed01410c3618681b300ca01a40db8fc30002018c07c89110afa050a186c0c5061a131a62fd28901ba1e2412286e690a3030c99c438ba38201a4428430d847e000407c8069001e317c39a838b061a1b2c9a38489076a327c050850b05760afc31593c52382453a64fc0c300d2003c00e8ff3062608dc68343b580ca018c0a1430d861a0354019806900ce01941da8f8f195a037487e8c8f21e50ed603180f900ca09741da8143191f160c68b43b580d2003c00e8ea5193d0e2e00080f900ca018c1da8e530716050c277850b0f821f54316c6990c5a1aaa1dac23f0002035401987330df603141da8c8f2632024a683d1c110a346944284cf3801e4e22668c0c319833ecc1884c8f8d9a1b1c36580690186019c74c8e6f04c24c3c74643b5818603040348067003605e40c08e3d1cde05bc130836706d20ed262fc56b047e000406a80c3018201a400d81e303ce05e40c0839d061a38f40b7838b06d20d44751839f076b0c44746438b818205e400d8069000208fc1868e3d02e214dc0c08e9907163a7c754843f08823acc75a857d0d6e343a1c5c06918ea1b3a186c17b02f201a4060801b001e028c29e8489061a0e2c0b883b5198e345a1dac00f014611ec29e8069087e0ed433f8cd10afa14b21dac00f014614f468b438b80d2323c68b430d82f2003c050817b018201a4033801b057e0da40b78fe304ba3fba11fc06900c60004061806518c636dc69580dd061a0e2c6ee83b51ab606cc08892890e6a08fc6ed858318be034406c8cf31b52345c6858fb32671317e2c1856b00c601a40328d2b0366318c0f18c5f0302345c679489f8302227a634c07b04161b92490c039113f034404943b580d2018c1c5813d1bb90e2e03180690182007c00788d709fa13742808dcd0806227c1da838b0a7a07fc19d8920876b018c03284ef01f2050a1c5d05500c601a463186cf00c601a40328d2b01ba019c6c380c100360ed466081110e421d446838d4302de31a419f8dc505be0cd41c54d0780c601a40328d2b01ba044438d86fb003e003c20184691a12341c6794d09807244f40bf8099067e0a5c1b9489f91ae007c007806900c613746e6840309fa1504684889f00c601a467980f91ab606b40688c5e913f07e444f4d09803e003c201806900c6341e2448dda861b018c034830d1bb5340e01c817f020933b638a872898d3030400d8c689983018c03480651a56030400d81bf037237146a18c69831a0d440b74c5f80c601a40328d2b0366) (ReplayFast.packedGroup 6 0x4b746a6477f80820374033806300b206cc3bf8da51afe1d3c19a82df0e364a143728c6901a2080c6ca8ceb25ba35b23bfc1b308660374033806300b203643bf8d911b061adc1cf82d510aa4e5c0f3477f81b206cc06e80c500b20b4c942879109d64d5c6e5444980ce018c02c8d5d1b1236ac6e381b301b20b4c1cf885503ce15ac488428d847e092c123834306a61e24121813d00020374061806700c6016400e84491aba36246e78dab03660f1402080d905a6181493c86fb0dca31a41018d9d1aea1dfc872828d1a8a0cfc0bd92288eff0a5c1588eb719e91126121823f0496091c1a187890002030c060849f08920ea43bf839b0d8e1b2c007836911891dfe36686cb06a604f406e80c500ce018c24c84c10afa1dfc6c28da71baa0b4c2758d590f2306cc06c91428eff1b2c36684990182006c007801d11221dfc47983510a5a05bc3448371046e17423bfc0f900c634e40d187bb07d61ed2224c23f0486092c123834306a61e2409e80010f2224441a9813d00c6160c2be850b089206cc0e08d6288931e5436783c9093e030c031801d27a611a4648828f0f2e10cc2248d650efe358a224c06700c61e642248d908f330f2424f806300b2043c6828cfb09d636f23cbc06700c601646c28d59021e33c23cac0630d861a4c630849911211e4624f80dd00ce018c488857d191e31ac62b8c5b18ba148e0e084eb01b20b4c8a143538a460d4c03e80c500c61e4423d8c65191e131a3c8c353018a018c2608797191e1e641f58c608a470d4c03c807d00ee018c6288ce119ea148c8c286ce86a701e403b807b01860304031801b003a1e446708ce906a60a341b8816e8f2301e403e8063001e1fb49a3847b1a89181638d884b25b50d0e11f824700c61e246d6824b048600044378cf7110e1f04169813d0c0a03640d980dd0182018c00d83430e9e0cd439092890ea21cd448181e1067e05e40bd816f1a8d0d0e1a186b7027a18140d980dd00b218ec31c85a3117a078442a80631b9201e445f8791255a1e5245ec06318ce030400d800f02f205ec05080a32252351c9d5853902e1221e03182470f120c246d6486f847e091c3e080630f1236b4169824b048604f430280d90366000406e805900ee00e40c0885503c20e7c6e88dc9078a21bc382810f0e220fac082486f80c6129c2528df30dae37ba42ac7350e624a24382884b882604423c4c2470496090c09e823f0002018c3c48605068606cc35b93b311ca3b549e28297073a0adc67b803903021f560688f008f83019c0318d8a8f13018c3a987890f0b1d4c09e80c50986131c47285830afa142c32587848f1331b42198c608f0b030c060806300363ecc367831506e20aec1b4816f1a721f543e084eb0c4e37ea3a9c0c501861adc18b93b3098e18ec18985830d2648d2123c753048e08fc21d84350496090c09e80670f0a40ec818891f203a1c1c133902c8f0b1d4c123823f087610d41258243027a031406187850f12325483086b7062e4ecc26385831f651e269578e9f1e0a121474d47858ea6092c121823f0f0a04f4130843b209a097448f90208f0b1d4c11f84350496090c09e8261208d1d4e123824b018a1d4c2c184c68ea7091c11f843b086a00041258243018a1d4c13084c70366035401980dd0186007c007856b0afa1e243c2840308d2111c425830d0e9e3a9c9b18e929097035406192890e6a079c12e839d062e3a5448f8e5a8f0b06cc06e878525121cd40f181e703020e7418b8e8a8f1315ac0d980d50186003c62f878525121cd40f181e704ba05e41ce80a1062e32dc9d590888f0b0c343a791028ea706cc06a8247047e10ec21a80010066092c06e8067122215f428587530f0a0c3462f90ea8f0b15ac06a8067001e4a2439a81e302f2028c050848d091243b465593ab27891d4e125857d0ad606cc00080dd047e019c3a98e6d21d606048c1830c8ea7092c2be856b036613bc000823f00ce007c007840308d2111c73a84eb1a29091e11f843b086a00041258243027a019c443884b10de22f41238753220a439c35b8dd9123e245a3a9c435110e09843a98e7f0d6e097447b475384c210d4443843b0ea646c49bc915b056e33423a9c435110e1adc48f8dd904c24502123c435087621541238eab123e3afa123c43b086a019c12387532209091e0c0807701aa00cc02c800f003a091c38d86fb26de0242123c1b301aa00cc06e87890f0a091c1228411082649da42ac43b00ce215473e48f79bb2423a45ec4350876019c45e486f800208fc121824b109610ec21a813d00ce21bc45ed05f206e419c48f825d204d21be11f843b0496000406e886f0f3622f4186922a917b007c007840308d200cc033871b0df6227c7398ebf04ba247c730486f8496090c11f8435087646c442ac6b70a19212e21a813d018a030400f801b109614dc29e8dbf0a7e15dc0b8846120be46bc80791a909d61444437484b8a1610d421d884b10aa3b5403388bc90ab221c0338855117b456c8a090c5123e09748474887a55e332242acfb31bb241548d8484b887610d417c806704c2441448b8753923e439a1dac4db0d1d092e000823f01f2019c1258439076a1d4c88088551daa42ca3a9c00100c603e403287530285208e0c0817b1c811d4e00080f9076a21542c0856b047e092c06e8753047e10e40618067220e)) (q (ReplayFast.packedGroup 6 0x22262a09258910f0bac906488385ea49ca43dc1cb270d21be1b3923e858f0744163486790aa0292149c46508c600ac1ee890d0525215600a8017051e032c23148518d921b6436f868506b214ba425c6730a35211e0b4853090671b2c364882382d2202e297868d06c5201603c807b20851fd625e82f101991fb625b86d88f771a1c1ae42a5854a1e223ccc1fb10250a9681282a4869718bc2ff85fd05e612e49d192690b9d0a9603e807700f60d2c3248647119a1fd432188010c8a193c1a486750d4e1b6c1528375060e220c9ac879886971eec03b807b1192192c4028929054a0c1c444807900fa01ec32188010c8a193c1a486750d4e1b6c1a5839110e51eee3f687bb0c96406c46647ed80f601dc3e0c231054d1eee80d880a8f6b08b49dd479b83b20be41e047998722219a3c4c7890f321924415901b10651e6618187dc8f1320cc80d882b0c921e243ee47978cda41aa3c5c3910db51e2603b807b05491e1617382568eff009c009823c8ea70d7c1b2836924951c1e10682548c0b1a2c301458b896e0bc432f4557841621ea248c053021912061f9928a88fb208c72a8fda87530ea43c54437875237c21d9ca73175a03fc4c743a987663c0a1a1c62b0c522f5a163c0f511a9092e0318e8e848717b446f423f842a4922060c84704c2469205bc0b7128208b44a540b7845208ac4aa4059863a19e2000c0650002019c05b823f00b210e47ca8fc7086a3eec383908680b3019403180671a62347c21884371a5e34a469a87071a46247c12d8d1c8003019403180b7048608fc060800100b204f468d4059818a007c0078481086a0164032824b027a3dd2125c06519fe12147b74059818a131c21a83a908760194033824b1f263f2448f86b71bb23e1c12d8fa28003030403280b7048608fc0008067068600cc21a843b0752155c248805912223e4c7e486b71bb2181202cc4690752019403380590d9214e48e382c7090a11dc7c68fbf1c4e3d847db875300ee127c2c58f9c858f11a4033806504963e4c7e48e2b1eca11f448f8077113e037c7e282c71f0d12462ab84910f36122c1254491818a131c21a83a900ca019c1258f9309223a6c302c2611f45155e062801f001e120626084030495111e2a081ac8687018c05b806501822444697428d83023422060c0b7048608fc000828d068610d406083a90066160c2be85870ad6019406286cf191e3a7c7b78fbd1c4e03540db9319088d0ea603292af191103062be85870186030403284810aae06c40da81b71ece0ea47da455780ca030c0608f77037a070c7ad8f6d07530d441d4839a890310ec2c3806500ce12047b48f790ea609847b54481887610d403380650902155c7c68fbf0ea609847ce455780ca019c62f8e2d1c421d4c1308e2489030354019856b088e11a49e94343851a15f42c3806500c602dc121823f0002315468d8d330aae0d0c22486050902337a302c4a500ca018c0078c5f268e1fb4694846908f634641e28d2d01be05ec288845524ea056a240c06500c602dc146823f04860d0c2c3857d1a66155c68d85830ad6000401c80d10302120414b8aba8903018c05b806500ce347c62a8243018633cc68e825b1982348a1a1c6cb1d3e31fa146c065016e018c697823f016e092c032806708763f247c9891f04ba3e1a125c06518a610d47dc42478316028a087c039088d02de1258001048608fc123828d021e02da163c6f907924d0a05bc13d00ce018c02c801f001e0d0c1638d8b1abe02dc2348402858f0d0c95783e1027a3c142348785007213bc06e806700c612046a78d8901a2227c24f83c9058e1be43b291c508a91206043806300b202dc6a98d5d26020b4c24f83c9090207046b1857d2455120602c80b70072021c03b80dd00c6006c9428605066a1bec6348d57012635440bc92eb1a7102de01c807701ba06cc06880b7113d0d0e09e80dd018a0304033806300b20d0c62f8f0519ea338c673846900fa127c1e481b3090233ac06c82d30f221814275876719f61154291c57d076d12069578784868704f40318d5f19ee0d0c6d6879b255e415442886ce86871e6c0d980631bc6127c03e80671b164abc06e805901b20b4c3c88855250a13ac19a8dc9245615ac0f181e720aa05ec1ce86cf195a351a087c28d003e003c201828d255e090c23e847f1d360d0a05bc6fd0df64a243028111016e10440874343851a1204686824700c60d0c03b8cf686870a341258d0d048e090c09e80631abe0a3424084691a1a091c031834319ed0d4e2948170868706cc123800101ba08fc033806300b2060406889210df618146c582d31b590a36123824b0486000411f878906860a34488813d06a61dfc06e856b0afa1e5c1e2804127a606cc031846908f6148c05884a5088e33ea291c06700c601642918d7f021e33aa291c1b301ba019c03180d9088e339c2918cfa8f2f06cc03380631b0a369c6ea82d301b213ac25291428eff03740338063001e315c6a78d5305a61dfc488857d1ac6070425284eb22864c043cac47b268d1dfe8c280c50e9f131c224c5830d9d0a3611f824b048e0d0c1a98789048604f400080dd00ce018c02c828d0892127c1e4874f1b0a35646d38dc305a606cc06c93208e9f0374033806300b201043bf8d4f1aa6355c16981bf0e9e0cd4942871b26021b9463482031aa2) (q (ReplayFast.packedGroup 6 0xfbc1f1854b17922c346208913122a28c45f884fd07d6137c27192470aea15bc23684d109a604040db844d0ab2189c3bc454b82f2185448f84cf067e13848e280fd02020fac1f38ae1117222d45048bdd23e247942a581590e52189e373822518e118562678a1317f62e9457684fd063a47143e283e117f21a9c2d1856f0a8a39045b28c7123ba08846e543e389fe0f8c30a91e109fe2b5c1f584df0cde1aba30ac3e3099e13fc19f91c523c20fd41f583e7108620fc56f89d509c247948f880fd0a96056439491df044a1b9a1f1c4ff23c2275c568861515d61a9c31391dd0ade0f8c56043ef9c563c1c2808cf11d6e2e7c5e08a01113a2284227831d0d36133c7ec832f065a47c433c80df020208940de859f1e150f8e2a28e4086173c145718afb181a2ecc60d88ed143e23c45f2831d089e11b423783ef07c60cbc1968225053a191406f830b11e52b8e5718af715e237545d44af795ee140c5698bb1063a1a6c227832d0d5a08843048e2507c2173c2d188011dc12bde8f08ad313b218542b78af70a8a1a9c7208dd915852b8e5718dd517313c165f18c1515e62eac6038c130d36113c3578f050d593c2e0ac927d00193c1e8f08ae915b24d545824f05887a11b2781c0a5035538ae5fa8bd118920fac7154f01899e479277fc0150056100a5aecb5307d62d7277ec6390b953bde1fe85d09dc32ebc2818c109dab38845154ecf8a82191c00b809d07fe344a765c3030cd53b2618182a29d771a2c2d38dbc9d633aec53c8eb115513aee75d89190a0629aa75dca710a022a2275bcaf30a022b626fad2d50281355605d8df4995701fc04280bf2721247e6aa891f19563ada145c32706b9087e00e821f051603326aacec91aaa3aea764cbff182a13ec5d54ec7a466180275fc081004636f275dcbd109e630a275bcc0509ee2eca758c4f7153139b635183911c82494c25e8569017639b2754c4651d4f12d425b8d4e9d37053474d4ea38b3619443204a498d361a645244e9f86be0d8404183269d3715146924e998102020c1b04e9386d60c9c0168e8f82ca36f2715ce2b18710c9e193832900593a362d3821e9cbb0d841af80830d0e3972692cd251c8139fe1c883bc9cfb2c345818aed1636151c8f84e75889e4762689cd13093139ce172828e9cdb07446fa4e6193ba4a1c5644e5d8722396e92883611cab0bc436d4e51819615a2726c35d24961a3a39fc1050e7e078a720c3910db938b61e884629c5738945fa4e278a8e15ba35fc62f0d7d3896227846c9c4308a41964dfb8c0617fc25d92329beb031c0eb92509be71a4c32388c2922f1a6c48b4def842208da6f2c37503b20e926f1c31d1bc30cbc1d380f91bbf07640d34dd9860e189c3354dd58a0647826e7c64f0cc937360ec85749b9718242e74d6398e22c6a61dc61b0c4e2f524aac36712aa358a585ca2f187635345854dc9809a02826e1c4f90a062ef26dfca311a9a2c326dec36306be0bbc1474db9a1aa09846dd46718ce21aba6dbc6870c0536d626a8a149aa30be46a84db389aa30126d5d1d9150936a62668c209b3b065c1654d9787e60fc45d145af8b5e19e26c8c3f309bd35d693f86029acb1824428c231203d20ce33d867d0bf90a4e3648833052612dc4284d6387221eea6b0c25b1c0d357e00a924e9abb05ac1cc852f0d0a1b726adc31d0d3e19e26acc249082e4302480c5d30b9a0ffc4804d5798e22be267dccfb181d355627a8501176d354e04382a89a8b0dac0b48d449aa307641d34d4f8d461b62054c04f015135361188c709a930fcc7fe8471053a1202411c53b06d6208a451c3dd1145351e27a84ff18453516297867f0d9d34fe25b80cc9a731a142974d35809e028a699c4f9132d34c60ee83a297bf13e45ef4d2f85f20b12696c4ab0b1134ae2788bea9a53143486b416d89b205b42974d258d0e21ba68dc4ab08c533e667c8c448f771eec36e4d19829a14624d0c4f51341345e2cc863e9a2b12ac2634d1388ce12ac24d4d118c3618745ee4d0f86da31fa686c001116d22060008880916300044584d09a78a174a683c699122d341617282949a0705348214cff8c56198a67dc4f9180133e62788c2c99ef07ac0664cf587be119a425c4b705e233d2322c84b0c8933d614a802b08cd33ce27a8501177933c627f8ce389ea309a670c1cd01da05c266fc22107c217424aac39112a9334630d86b0998f19c43564cb78c5e168c65b4cc18b2e182c2da4c7d8c5e31f265bc6a50bf932b60f8833b077932ae27c8503174d327e07f8e22886f2aec2798a9287530ea421b4c95802e08f2647c67b0d9d322600e80c3052931fe34886ce98d7105c2f04c6981fe41ca632c3f1248d205e000881698bf0b9418b4c578002225a62ac61d1075314e27e84f116a12aee27e84f114d9255636f86dd0d4e162a49bc6a30db92486073810c923f13f427f84f1177d07fe0e281fe923313f427f8a78922f13e4357491187e2205a486c60b20fd24260688aba851b0364146410f81a2043a482c6c31211240e06a81e291ef070475d47538d161d4a125c07f049523ce06f8d0291c310ec9e7473d91c21cf2460c1bd118123960fc905a91ab0ba497348c980723ada462c36b126d09fe16d827e917f127c97c41c383864bf245ec2dd2549227e0309292908f14ec423435383a20d4a448c039113d) (ReplayFast.packedGroup 6 0x407c33282991b9d16c62cc8e5c864f0c9c4e585b1116a1f3c30a8a231a9a2bfa3e7c327139616c43e788b59396312451c8aa90c3e21422d8cc151e0a2ffa193cf01064e13fc66843279e02272c1b58327116a16c42788c31145208c494584dd066516c64e5836b116a36fc60391c50b3216c46b14c079b7e133c27080f9180e31c472e82311451301e5818ebb1cfa151c0a685411bbe15c245ac9d115322a8448c8ab30a8e35242b892a7150641cc0ec814d0a8222d2193cf0113963c0c19384819636353451f432793963c047818599064e08c45148e2b13bd0c9e4e581690a763c042408c7115da217c42d8c070d1a0c9c2994f03949e2a6448c8ab30d4213342cc84df0cf20fcc18d8c0715053c064e58f031e013c1630d86990d593c0e66884f9150a300c50a861b10a1301e0b48c069e03287c770ca8f1dab08c46388afa9d772c0c9698b0c973f0fcc1f88b9e9bab375468b4e9b8c3e407a747c36b004e3a3a736c93718a615a2730c09d088d1af635181ab035204bc09886bc93af021498243278a7605a41b5845d13ae0c9a72ec31d261538ae18e8de38d424caa6f0c14d034d376627e856e9a93113c6a44dd5a3aa18f44794dcf8b32190268cc22d18e127a69a88dbc93af042c04e81aa93970dac4eb830b139627a468c8aeb1406372e31588e69a332d544f88cf18c563b2a4f4c9e919e2346430e88e69a331f245034cf1860e33c430e866a99e31f245b149e99b9e27a24e5ccf114c22bac4e54cf199e2187c68c8dcb1385346630f8daa88a71144229927693d327d468c89e89b9f08c41968675063a16dc30e8abe9b97273c4df883b139536ae18392871aaf0dd46e792529a33279462a89f099ff0bc49294cf194aa29945308c5514b11fee2cd869f0ca21fea629d253097a24da603c54117d20dac75f8dbd06c60d7c00e82ef073203325f4c56508b614c25f3c4b50ad12f06118832c943b2a3450e82311aad2d8e56f8a071a9a29da5aec3f123892d4e1f88a68953719343674a5f87e6491252bcdbd06c6009c01584db0439271e1f991c490170fcc4184669860619a228cc2f5119d10de02b82368617146421b8a89086e0c2c28c8a851be6202c27b8a6a886f14644e38a57086e29c252bc9c70a322a4c6f984cd14fa137c1f58a70938f37cc18585191576202a185cdf30615270606484c087c7105c8e1430b8a320dac18583e3154e2a6c53e8a89099e39b44e48b5314bd0f8e73683e3139e2994183866b11e6210e304864f10ca353c277889c87c70f8c4218a8687c71a8c1f189c714ba23cc327865124a6353c54f834b8b460d2a1f1c3e314ae2bac4e043e3899e0f8c52a89bf16a723cc8f8864f0a8a353a588c0cb05e23bb2575c30715d52bde35386da95d723cc574c3a10c9e0dd49294ae386122792522c6ed0eb923ce18386668a330c2c28c836b13ad1466185836b0a3214ec0b488f30476291443248f391e637cc28c89e71016314c5a784f716cd279e30488e68a330c2c6f988f313ce219428c8ae295cb15141ba893695c713bc571856f0a8a29ee49b8a0b86ea495228ccdf315ca37cc53d814d0a324b4c5054a7b86d63aec53d831b065e0cb407c82210b9a173c3648f0300a206aa572c86509de2b948e28ae907d615bc2a38bbc95d313bc7138be895cb28741148d5695c72da45ae8b53248e2dd228cc44f23ca146433985450c7e193c6a74a0b941634845724ac586ea4a1a4f3c6090c5e2b144f38ae3170a28dc5a94ae38cc647743288a2c93cf239c4f3844f100219ac18189f293cf279c5608b6304520c0c8e94ac591ce3b2c4fa4a7b9d7636f492080150056100c2e74a378ca233fa507c0270056136a479c30b06d623cc4ebc85502d239b2479c30b06d623cc11d8865146e29ec6f988f310ca13bc1b58ac5063a0cb411089d7141e3b548e28f0107c2053475d85ce941f08a450749d794322f8c5b58c07060e113c1d0880106ea304449b85a30a8a34644eb4ac595e62ba45828e61099e0dd48f88545126d28de51b8d21162129ee29d8169148b04f480b48f38c1223cc33549d7863a31c41d3832f0442076407c85cd0d92069a17ec30505fa1c2a489c3010cc923ce1818671861227ba185cdf3061619c44798a8f1552246440548f3861637cc33888f3122613fc4054913948e245c54248f38ce2219e3e78a888ce30c2c0b4836b0ce221561c88e5c8ce337cc185836b02d214ec33888f3122621545bf84f1101521566f9836b061605a433888f30a76244c40584f114522154581480b82d214ec1b585750ade07642a281a91016219c2984913943e2dcc42a8afa91e719c418581690a760dac51c8b8f060e378c58948b9896a118a45ac0f9034d215618e83071bc119c61858df3123e215433891e115822b1455f88a187d6491a42ac67123c22b0a338c1690a760dac33880f91e06069c00a81d91b7a0e8c34683750a6621541b0489d8a8a15ba421ca7b089e36aa41fc64f0db11f3e30a8a928e8b08143738745259d19be1078e728c4f168c2e746158d321f3a2a5c4f517cd134606f8f0a861737cc1858eb109a22a0c53c8a8f26aa2a82268c30b1be63ac4268854b23c2292a2a5c54b26aa4784521454ba3c22912269c5151d36146a268c30b1d624784523430b9be60c2a1f7c5450a290f8e26784fd26810c2e19f81790616)))) (q (q (ReplayFast.packedGroup 6 0x1a044e186cf107e12346a281f90b1a06a42a289cc85270c142dc8d0d097e3b841b58ebf05261ff42d985a1107e05343ed8d450a8a145a2dcc30509de14fc2dc45b386be36f43f08362803f0c1410f84ef06d6219400f88b10b5723949b988350b6618d41cb865d24a5007e10f84ef060a2194304836b0a7e31fc2d5888d003e1a344e1885113b2133c0fc858d0b26151424681a9139b053428b488d902e00046a688408b57166410f84ef060a21943048c57003e1a3418d89c310a22734543401f8d461a441b58293003e16ac52b401f85263a3c1b58ebf060a1a1400f8a568fe300043f8485582d214ca3f0c01d22c916ce29f85a10b12164c2b081ee890312dc4eb421f99a2087a153c3f30fc1087e10f82a70d020c1429f836b15361a1c18d868d090216cc182836b138621547208545029a36fc6a285168b672a3c5598a99149e16646f1448186361a34182836b138622342d984809277353458d45b3911a285c6df8d4503f224ec52383070b66214250bced5143d22365508ab31532293c6a284838b324c2a153c2a709060c1434689c3143a285c50d84cf1119286e5178bc704620fc430e85ba942f2a5c266888c8907120c182831b0d1a270c50b8a1b1442291e2678599238a0fc44fe8e5d13a9288662a89be94372f04267859916ba29b49858a42942f285c62a89fe942f2f044eccc5514dd270e2ae891a89070c6c24185991386285c4888a15261627624edc65118d5270e2cc89c3178227365428a4709aa4c2a4e5cd4d15a5270e5788d4d150d120e182836b0a7e31fc34681690a66120c9b6493b98aa2d6a446c4df07e22d8a42dc22b1d3520fe5188aa1179208c41f8928a906b0dac0b08d54903b142c81a45ab86d61a443518a8b072e16ac34747fd86d60e640b0835e8fc30fc45d2423f87e608fa2d5c1610d220a4c1b58ebf060a2fa467a85ab002a101c4e545b983f2164a10fc21f0b720a9c3f08a1f138e284a3f0c5b9043e0a9c6a287fd0b321f8440e89c7180d20766a28c051cba2bea3fecc1b1b222fea3f0c5b9043e0a9c54789c7150516e610f8293054e30346108a5f17e10a9e1b583050a7e193463f423f87e22e7210fc293060a0dac75f823f043e1a8c5268d45054e07ec42a8391077e05841ae82e5051e00742d0883f0f310a9e3518695054e28fc4ef84958b320162153c2930d462934182836b1d7e08c4153814d02c2145c28d8545089616e41f087db092a353442d47db872e0d7417886de8b73137c9458c1a854f1a8c353830506d63afc1af8dbd06ea0e5c1cc86d5003a2bd210fc30506d63afc10f823f103a1f6c1538a1f238a0fc450442a79a8a0a4c1828e8f06d63afc11882a7029a058428b851b0a8a112c36e86d9072e193c2dc86c30fc234342d047e18a7e204c0c584968b73058400f868f0b2a16e41f084951276375444642a785260c141b58ebf06be36f41b18a57072e0e6400e827322ca1b0c2d082a70ac2021c36c84b724451f6e14983051d1e0dac75f869114ae007c34785950fb6244441a87fd1cba1f8241ac36b060a1a4475f8e8f0526295c00f868f0b2a058454583970fb624445f48cf50b56005441a4911899e36d241ac14d0a36112c20384948fb708c43ed85b6903b08fc1498dbf05260c14747836b1d7e1a4452b801f0d1e1654585881d13b6285c7158a20903b21443edc6090a16219211fc30506d63afc40e87db043f07ec42a83911c820efc0b0835d0db6158411f82e524960a3c107821e903b1a8c3538ab313a2286c55847db958a0c141b58ebf0a7e1f6c54789d1106a351453391c509c20f8407c8307103a05340b08fd90a2e112c2a28495072e1b7240ec36b06be37940d347db85260c14747836b1d7e1a4452b814d02c2007c545868f072e20744e789c30fb62fa467a89cd0c1620c44888fd8903b0dac18286911d7e3a3c1498a57003e2a2c1cb83750d1e20746a4491187c2112c24a481d903a24448e24d4982c20dac182869105263afc5f48cf5250e299450d8a6299eb0c140b085a106d616a4749809d1a9215840f78cf5088e015424a4d498db2204c32d81ee9a8b133c6d94af595ea16840ec881295eb0e8c57a4be9a6f60f7c24a4af5972e286c5ca4ac585262a4454384cd09be0fc45374a8b9c9a1b6a526c6a30d4e31045188c3f1437182c32887ce939712547538466803f05841b5868509b6007c9bd83dd092a211e1cb8e5506b9125629f85a1092a062c409883f8ac203322d0c4bf01990a4e182836b1d7e14fc0b4855d06be36f46ae88471a8a0e5c00e829317d20332238c0f91c45114e27c84ff14290df62a2883e864f1a6434d8afc8617021c2384305864e0c2c1be8305181e1854611437d860a0c9c185837d08a618545124453860a0c2c193837d09fe4784526822923bd0df65458af51a42286a182c32713960c2c1b58c45182e0c1442a814d02d230f49698c2c860b0c2c4e58aaf188a28ec6268305187a133c2d08b93125e24b44988b17063a31c43e2832f045e089462580fd0d4e0c1c94383a706fa0dfc0ef8ac5029a114c7ec4ac586d6396a2d0cac517250c165c9892f125a0dac0b4853b185a2c5c27884cd20e6397407c810101fa167c2d081a70dce07641d18571074e0df41bf854d060a1c222d9c4e109be03e42d98d53088d301e5418d4d15d922d63b286f88f9f) (ReplayFast.packedGroup 6 0x3f6e18f8fce9faf436c7d8833522d13f560e581c51a49377e1c88c53126e494c1b38ddf1b9d3f4607383529a5f0ddc8ed83a104e634ba7e4c37707413f1e79d860687bb0f7429284669f8b0e441dd43258c9e0c9241fc83f235935de6bb8439214d3f0e00a93369f830bcc4674fbf845a19b27dec6490b990d2e929834b1a9d377625e8ddc98d707446354ebb84923aea4edc61113b535ee7de8ff51af53ef67de826104ba424a7ded07904ce43227ddc05b01ae0b443854fb98d921b2c0d44fb78056008c00e801506d60a2a7dacd4f244e494a39fc0dd03661cfa7d4c5370a7e05c27d3c6c90d9a0b227d2c04501493e7602780a49df70fcc2da4e379f3a3bec71b45d38c8e174a075c0e701d614ba7d1c6c70d8a069a7cec1811c6d38c60c0817b1c613e568b185db21993e4e32f84bd0db93e3e17882949d231a7c1248e909f1b12b42164f879f0e427489c825b21b53e1e7c3826904be42fa7c3d08504c641ba7c2cdd50db9393e30d88309c7738ec0bf817b1c9d38ee71d81811fa93b4e7698e129c97392c703486ba6ca21aa77cd1fb1dd3005c9004ee39c323b8c0be8ef89dbb3b6c0be8ef09da73bcc0be8edc9c973b4c0be8ee89c6f392c0bd8e369f0300a408b4f77886213744c34efb82fe3f42772cefb1c3a05f47724f6d8c523db27bac18102fe3f727b8c22904562aba7b7c0491bdd3db630f861318950e061c080cc806b00d40384f6b9f4a348c21c8f9e9ed300c40484f6781c204427b2c0e102b53d861b781a89ebb08542f782529eb712ac26145e98bd21a3a7acc33502253d5601880709ea71a6c34c8ad49ea303242614f4d895638b27a5c1d102dd3d2603d80791c65272e015802913953d1e0be803b01253d0e024823d046e26c632485ca92d325a412489b09e83168c31785cc9e770854176927e9e730f4445c4f358a6e15742974f2d85ea095a696c55b1a5a14b2336c6ad0cda16da1efc6890a5e14cc1ef88b88aa315440ad92790eed08be11792a89e5711ec2624a1580d61f8450a4f298a223faa793c5df0bb245f2791c28706093c860e2808125191c060e2816e833b067438040978792127c030807d03721c3c96d876f253a1bec22a92cf02a6025a78dc64b06313c661e380430019364601980df02f603540ad8d9100e13c5e0e084e717d1238e25288e29e2b127c1e4841e9e27037c0d8815a9e1f10fc2358f12920715b40db89029e1703b41a94f078146005c231471380661c4a782c1c127393c0e2be8a20921b08b44864f0182d21a341af4ee18d0e1a140b4891b06d6403276ac16906d60d7a75fc15325a525564aa852c9d770c8419b4e9f886a46c274dd0d109d64362749c31f0cf13a461908377066d23962d1806900ce2392747c0c50186197a146c039051922c604f88b090ab14ec42a424b83ae092a464c0d111911fc629d87f09aab19246aa4e8580be43fa73fc05d2509396e02e93cc86971a941a54dd383662fa257cc30f01991abe29b8dd28c5b1a8c36c82f7126d0c8e1918acd0c5a1abc57c8b1b0d46494c35c864f0c121f6a580c6a70cba1b6a505c69920d51abe1918a0b159918b62858e5b16350c8e580832306761abc58d432395be0c8c58d8b0109f618b273eccaf0dbd398e96a82c29cb713bc56f862d1601396607f92b09cab01542014e4d81fe1382715c5630b1d2be658086af8d322be43574df78db60bc4423836101e605c26f2c3750745378e22d852c9bbf0eec6eec2eb258937561ca8393019920461c986db05d620426e9c55d0b1d373e1b38e7e95f32be427a8b009b7f0b34165830f052936f603f8085093136d604080850a652bd639e8dd315ea37da6d9c4a10a2247ca6d4c6850d0e03da6d1c5d30b9a16942014d91a4f21bc22fcc5f90d1d358e1b781fb1ca535562d382350b99354e0e481a29a9b00b40b28e9e9a9309e41514cf584e6455a679c08101060d8a59ac085166931ae0eb835e98af315c88a8e91053a424262bcc5705320a7c7424c579cc60a6c84047f182ce1fc2623c0c70621301e0e792609807009c7c24b3587a200b2281c5031652140459a450389fe140a5f4c0dd02212f061778294948f291c4e842818c7a0a025cec50d02852d8e533822913ed2d761798252961713ac8e84af588663772562c33d028d2a6e6a28da918192a2e0b1852e94af00cc03849cd939a35bc72c906e949b0c7c9ac45038a062c92523ca5304f22aca517c0512705286e5048a3909fa287a4e6ca1b1399288625784c0943b0bd41294a1b84ce096c6c041eb82c607ac0d34a179b82285689c826121b5276609a81a293af027c7f049cda17e39646d149cb86564dea49dc53f18fd03a607480eb0d1d03d607a868e91cb18bc35286028fc31f8485f82651b4522c62a08c90911b14ec296483f8d6e45b241ac249188d1fc626c852e8fc3098c1368d808fb70c2433246218612299a2dcc38d258116ce26b8462843f0bac36d401f803e087c2d985b90c42140427a8ad51a9a29b2310c7db0c4213ec4288a848fb7272c53545b98b72140427a89fc8b73285427d89fa8b6733cc5d884fb180516ae2d5850109ea2ed22d5cbfd09f62ea2149c4790d9d007e10f801f0526287c51484f314110a4e00f821f09de1fc4182886506d616aa00fc21f003e0a4c49d8ab285270c1427785b91dc214fc1b582930d1a)) (q (ReplayFast.packedGroup 6 0x1e0a00cc08d0032053a0a8c82d1da102ee7228fcb02fe3b9a00cc61902a21824132826b10ca101405e80bb0736006405f838100fe020409b813d034618143d48c710f4d181603f80810ef238e49cc8e4b068221aa202c60910ca099430c8019017602fc05e838102a201fc0418081026e04f40d1879f2472181420287b28f3f02f4008802306221e7a30cc019017602fc05e838102a2182405e861882a318240a888270fbe02aa3cfc2370ea70994136826b20d9053e05f80bd0176006404180810c12053c3a988290f3e21fc1829239070218143fb479f811a09ac95488388ea718240468019017602fc05e8752829f02340a7887f02a202fc05e80bb003218243a9c381067a186618b8a1482a30e44403414f927e023413280bd004649fc19f87d9011a016c05e80bb00fe01d4040861902a21d4c24f83c90ef209ec13e885f104e0e6c44783771cd63fb40678031029d1de603f808301023fa4733817d02fe40ac0978f088ea7021403f80811ce24d4c7f8415180fe02047378fef02fa05fc819812f1e21053e0a7815124ed186602d808500fe01d4041808121a639a47f590d12176033c018814f02a2127c1e4827b04fa49da202d3991c9605ec1c1c17f1c8d02361c18609115e02349b0840501560e4446044059fa6023604b808c86cb38f4769409780224802046c383011a0d94202809700fe020c324889a812f00440118237012e202430c87f2880b02f405d80ab07350d961c180bd0046182493f8778812f01fc0418ce9012e339414c8cea812f0a6c14e8d6c811b0e0c042807f00ea020c0408609124e1014655879f10be24fc44783650ea64e8443f88fd06ee35046cc8cef1b8e3694693827b04f209f4069849f079206e407080970e1649dc227927d011a056a3a9c0bd010602041b087530d961f421b2c383111e217c05e808300460204304893904a6339c43f836506c220e434586cb0b9a33ce1108c7099cf23f41bb85db1b0532ae1c180bd004618243518cab0b4635d2655d253017e02f432f48fd810602046cd8dc51a851f4693493c88f671f4430c87b2880b1824202892711fa223a493c07f0106201c044864906da0b2247ec85f0d2618241ce892710fe0ddc47e4927803202ec05f80bd0702020c040836511820cf434686871ede3e1a47ec39d003202ec05f80bd070218244578939067a3e52457c019017602fc05e83810ef3168c353860287071de41c1489b86d20b223c0c0bd01761e023bcc7791ad51e06044839a8c0b1a1c30247538c02020c04083650ea636da3bcc609080b219409f823a87070e0c7ee80bd0046094c0428083080a1de46be8d891956364c24f83c90bae0b7432c89270f021d7c30e8420880b10143bcc5db0ef110162028779924e18944574405804202ec05e802304a6101408b8d1e880b02f40118253010a362424f807f19ce020469d80831afa018405f80bb00ea03840dc84051b1e1b5c6c182db06821de42748d8d113615a4287815f24fa1c2c0698d7f195e362a44dc57d1b151de644d860d11f910160408d3b037202146c483c9093e009400884eb0a2215643bc87770ebe1d9c20f8455086611a42028d84995735f431e8d92925705f40f148078106020444f43839fba0e0c4038d6a9183020c040934c900f020c04086090476201c413889f86ce0d82403c93724a6182411d88650d4e02f418b8011004608f405f80bb003201fc01280810c120e0430181370a1604f420392110ea6068c47088071c921eca1c1c3830c1208ec6b543839fba35ac1c18391104d21d644f931d11810e0e30488650d4e0e0c301868b1955201e03f80830586187c495880704f221d2655c0bf017a02ec0128011073633cc36586cd0a1632ac20284c711c2187c4554d6b8c3e24c2674cce91ad60a7c6ca4dc5868237127eec0bd004649fc6c3801104be08f46b949018c8e24027e3c02b00520caa7dfc6470b9532262d18fc697ff135472e4b5385960b3464493148c47188c7df4aab88b6156c2964a93855a4a524d1c9a3151d2a1630d860f155529fe5a98a7e93470fcc541466d93461a443368a93150919b67ee866d09ba1a4c3488bff185a08b434986910b7630b25ffc9a309fe2ffa7fac529243d300606b8cba9347268c0fc8ff51fba3004820c69b15dd30064d181f91fea300428080ff1311300634890411509268e60089a30d22410654c850114d92a4e48c8a929f472abc11589d09e3f2a8c11589c8990f015c78f49a389de03e464381431346447c7d14a33845a08a451949a3980213747fa89a3045a4a7a81bc22d0b75322e33a832c98033f74336cc8b0d263004348866d1809321e7ee8c8709ba40c49318ccca0631a4c348863a99171a4c600822d1509321e6438c8a993b1d6c3b84c8b8d22247a643c56b1916321c9488c92990f4a4496a9201193a31cc017812701a2060439f8c86991715ac7ee86930d2200fc81892d50c76330c63b812701a2060439f8c8aa0631a4c348863b193140b698f8f14a04f11ec7ad502383f61632810c6fb112140760db810ea02f15ac262500f89123bd2806c0ff1505308e0df8be897ff1a4c3488bff1852308c26e8e4f184d3fd63488ff493471a4c4d18a94a00303fc4c94ff595321a4460280ff134d1a6e34d86ac9fc726d407f8c14934703fc4d14fdd8d261a44314861f1859) (q (ReplayFast.packedGroup 6 0x6c0108005019a076e2588e16838703b470081bb06ea094470380ef01b6006c0108027000a387c3a380cd1c2e12b425784ab1c26386c70a85110386139470c81db0ed622fc1478e0883b7385c2578e1b0956385428880b124fa1dd40ad855503b6049470141c3a65e08640e14d6f894e128c6b747479c3e03b470081bb06ea0944703805f01de009c1478e0904160d043a3827f1c1a0a5c0938cdd04ba300c702474780f217e406d8747253a49f496d815f094e128c2878e13247a3852147c29511ea0a3a2fcc2cf004e49fc6db45f78bee17e26dbce070036385c16cc2e11c3e001425882d891670b8427585df116536c670781bf1bfe06d46b6c1231c05025e0028063012e366c70f9201002e33ac7038d6d23f6384a6b6ccef1c06085c70d81b7127e37fc2758d6c9b370bac955438984b60e22672c3c5094e10c42ea84210ec61bdc01b8cad1c06339470387f71ac3339c7054ce5806e0f1425384310baa10843b186f719ca382c06b807099cb10c401b8cad2592380a656c0d500e11fde6778cdd18de381c12e8e0d1c0a483496b82b9056a032c39dd209098d0a0616e82808cc30bac32f421799ca12bc0318005042e387400c80cd0e76198417a825e8cc3382c70e86611c3d1cee2578291800a387400c931304bf097c7034217895e085c7098cef1c06018c00282911c16025c0669313244e0bac7038e0f1c3e06d449f8dff09d235b2148d263252212bc10b8e1300c6001470883c508620a4470a8085019a383422c8cef1c06036470281271bfe06cc274873b094e387c17a8d608e77396c20f4291842e384c708843108b233bc70180d900fa127c70681271bfe06cc27487f6842f3ba420c41138522155a002ce17042e381c0898cdd000a387412fc25f07134a44702424d84c6381a002c11319ba33bc70182171c0e31bc1018e0b05a6036400242038192031c1898317098e47a47a84005842e381c1c48e1b049a366c03c80051c0207340e78dff1c1e36dc19a820287130e240ea8dfe8713074470081d71c1e085c70383350e76080e38f8202849b12941c48e128407085c703811319ba4a447028203018e093412d85d51c1a382c6d88317195a18e26cdc11319ba085c703805f035e1c2c917893f1bfe366c70d81d703a2383c39d8e009b37044c66e8cef1c06085c7038db722a6073c7078d9b1d0936de0898cdd035e04446cdc4e719c9044e10b8e070226383c70693631c690e2625484a11c3e371470a41139b36387410b8e07035e032406382df022637fc0e681d5038e380470d8e0300f203546db8e0b1b82371c39883889b8f085c703805f035e4c1c3828e150952129470f8e131b8b0f5c1214dc1873a0c5a6dbc21704c2381a1c4cf6303cd044e10b8e07066a06bc06480c718de0e2439d81131c0207441308e1b04ba382c2738e0d1c0a0c4c6d88e1905721d3a1c4c2171c0e0cd416f81af018e1c843a882611c160c5c1ce83889b37085c1328e069b33087414a4d9381b2035c7018cef19b9085e063927f002a480466e80c724fe083470282671c160c5c66e8e0d04ce382c1dc82171c0508663ba8760842f364c70e8cdd01aa03240638c6f24d249fc12b8e0d1c0a00540158219042e17542fa85f30bde099c3478e131c3e382c2538deb1c22385c6d88403062647ac2634d9399ba4bd4135820d1c09363e0e981169b134ad47024d839dd247fa6bec2f7048612ec01280cc9af7175470b82ed1c120b9c70582f51c3e017416780cb269e35a43bd875f0cb2198431e8e1d1c2a17d47098425078a2a2e54584c2800f06fc02e8335000e1c2495092a300120932003c005000e41ea6bac2cf05ce0ba47038e0f04160cd4459c24d0e3e22ca6b7ce150816384a6a0c4eb1a8135b69318e1124024a446b68e051c26096c4938e0d1c161d849b1922f1eb2383a6b6c01723f6385a6b5c063019935a603d82db0e110b6616982d91c164c547044d5f87ae47ea6a1c6d71c3d116616782d105a60b5c7048e071eba387a10ac24f042e085410682c306d20d748778215041a0da4165864b0d92085c91c8e09049e175401580270046019c0d681710a1e385c9948d1b0702386c70a84b1022e387c6ff863d09d611626a0c1171bfd34ee70282691c15349e1dc8e0c99df04e47064ceb9abe48021eec4b507b933a63308e1c99cf096c1308e0525223372672ce19027e3832655c4751e992a2e23a8e10942f0dac2234a1584ce381249fc1271c19249e2ef83c5094e10922f5c2b7145d17962f585e491fb46b421a8dec915f38dc76b489b96e6260c07f8a66911f14ec54548839e9e11ac70b45fb897617ea43fc693266917ee44185fb005610ba435c04d0219217e02a810c8e9b06e4917927d0e6e04443a6815a905b13d45dc48098d220cf466147f7a286396c3f9c00b083d1f863f0909d21b609746e047e18fc2099412f8d6e8fc341bc1358d808fa3142c35c47b383e616323d4c7e1142d1e9e09f875281e703cc0b747539af61ea43a987a71af61ea43a98d6c8f5335ec134826b04be35fa3d3c2631ad11e7e5dc83b320e5056607086fd0df21bfc94487250e6e49ec97b81588f07005472f447d88fa3b8a3bcc53f0d9d006631480188c33192c8fb4019803202fc01292328c0b009421744058d0e1a2c2fe414f84f2476a044c36d06ce0222046c6090876) (ReplayFast.packedGroup 6 0x494c31c425f861e09341288e071c2e1754002815f1c3e177c70984ad0c0a1e1a128c5d50f09093600c8cdd04ca09ac6c48e06812f497412940198032097c705401984a2387c04b8e1d0032018c0028e170962093212fc2511c3e025c70e801900c600146cd8e16849b033417a824c84a3025c70e82510baa175c7098d831c2d094604b8e1d04be094404b8e1d0f0a1c1c69d425184a2384c25380971c3a498c7088433078a10843af80610c9e33bc7018007000a180414281171bfe4ad479d926b0366382c7048e0f1b2635a2142c64f012e09443008f3b05090a3e16b8708850b025c70e8e1724c638141288e13094e384421983c508421d7494e8019000a382469d820526260b9c2558e1506260a5c14042518e3e025c70e801900c6001c1288e0b04c609a47038e050092083401683cf07b63d0a128c0970521085e2fa91210859025e70b8217012e382a10bcef908b2364c304815f1c3e24fc6ff8cef1c06085c70d84a90366384c90084eb002a012c72d8e11124e0f147039309084907fe0b78e0083b738240da8d6882bf057c7058e1d0962001406d82f50bde21320e1c4b12605059e1e7824282bf12c463782eb0986044c08ad2171c19044e261853d098d03de0db930681e349a450a400780521cb470980f71c02001c24e84a5093e0e2470d40078386386c00381da81b7339c703400782be0944703872d1c2603c46ff85f901b6059c70f85df000e0a3c70740db8196057c1288e070386386c3968e1301e237fc06d80ad1b26385c705876b05d60b9408a8e1f1c121c842ef811282cf057c1288e0701e237fc2fc80db05ee0bc47078e09037e0cd4991415f84a2381c0e18e1b0e5a384c0788dff000a13a470c815f1b26076c70b8e0b019615f43b582eb05ca15a470f8e090bbe155c9dc828482bf1cb470980f11bfe13a470c81c31c3603dc700801b0042057c0d981bf1c06383c0b38ecd1c2d059e2bf80cb243e0e4c0b381fe82bf094470385e91c1e057c147c2e91ac1057e14780f11bfe094470385231c1a17a4707872d1c2613a470c80f71c0201742fc800525b64a74122815f1c160eb487d839b1c120cfc79e92ce82bf09840af45e981e237fc1288e07066a148e0788dff0bf2036c73f828f8386386c07b8e01005201f470a84b5051d0e2670a828f8a52119a128c1c31c361cb470980f11bfe01742fc800504a2032c17682f305ce0bd47048e0f1c16387c03d81bf1b261c3c3b78285051e380c1c484e90ad215fc70c43899ada03c46ff825105ce382c6c982f31c1e06fc6bd428f84a2070c70d82ed1c120bd470f807b0bf20b9c7058d9301e237fc02e82f31c1e06fc387876f050a1c1439880cb000a0e7c0df93310ad10a1607b8e010e5a384c2878529117e385210cc4b51fe9076e00d8021000a03342578e168387009c0e18e072502383c0e18e07050a382c6c980f11bfe07043968e1309d6009c12a8d7b24fd070e6738e0b0e5a384c0e18e1f0bbe076c3968e1301e237fc06d82e505d2382470783350bd23c120edc0f11bfe23dc19a87471c1d070e6738e0b05d6086207bc72d1c2603c46ff85f900f2070c7058d9301ee386c2528b0a81ef03dc70783891a85057e09f8cdc81ef070c70580f71c0e03c46ff833502bd070e1c48e1f0036008400282eb019a0e240ed8e1e82bf057c6c9828f0fed057e6c983891c3e03dc70380f11bfe06e43968e1301b600a406582f705e2383c70483350682070c3fb815f093e17ca1c4c0f71c0e03c46ff88750a46382c6c983891ade337419a87751c1d148e43a80cb0e5a384c07b8e070bbe03c46ff81b901b6001417282e91c12383c1058d7506820cd445984e9117a386c70c873924f2385c291815e90eb1cb470980f71c0e177c0788dff01b6006c01080051b52364c47b80cd1c2e382c19a84af0956383c7068e1b1c2a0eb498688749b5303dc7038d6101e237fc07b8e071ade383419a92df1c1d35be3968e13094e1fda47bc72d1c2603c46ff80db0036008400280cd1c2e12bc2558e1b11ee385207bc0f71adb009c12a45fd895e15f42b440f7804e4a042ea8e0f01ee38742f785fc8fef03c46ff80790372036c2fc8e7e8bfb1cb47098e1f094e03c46ff81b900f201742fc80db0052009c1428e0b1b2649fc79d92db0e1a032c70492790ef60d040af850f08ce385431e865881ef03c4396814d0c1203dc17a825081ef36a420285fd0d1203da3bac2e91c691dae0788dff0036008400292271c1e4c4c19a8e068e5b423438fc4ad1c2d17a638f8556850b0b9c12841c38e5a1d44972820b066a09fc180931a81e3070c0788e1f05d6382c17a8e0704c224fc66e40f18ed6070c0768e0100f203c407785f918de17a470582e71c0e0a143ba893f19ba099470e87f7245a384a3fbce0700be129c96d80d51c2e1fdc7014775850a070c2f48e0b05ce381c02f80ed1c021dac03c85f91ade4b6c49f8e0d19ba03546b6428581da38040e185e91c160ba470782e51c120d041738e0704161dac06585f901b600a494e9279050a057c31e85f38a1e119c70a45e999ce381c49f8cdd004e03bc0788c6f04da387412a85f30bd11dae0e180cb01da380400d8021036206ec7018e0f19de23541798ec519b9070e0e18e0f04a2381c6738e0b0e8f4d8c70641c38432070a147c0210036001424e80cc8433)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264c4d384cd12b60da44bb831f0d9626e43f189b7088a0f8477e85950cf1111620b861109e61112706c62b0cd5382e39686068eeb187c3ba4e0983a205ca703c61d0cc538167ba8e5702f6390a701c5a3049d38060ec83a29bff07243024df780fe0b0a6e0c6cd095a497a00dc00f0036018c6e04de182a6060a6dfcdbf0e69371e354833c9b8b015c9c04dc1821a051a6dfd289152d36de921885e9b63034404a4da986ee4e926c9c1dd0ae1364636686cb07be174216fc2df05b642ea6c4c6871b071a043468d989af703bc6c74d758e7214ca495c1b1125535be0d88d909adb01ec7dd4d6981a23d1a696c5371a59007e2d6801e95d3031c5744d61893e47ca1c4c53d07112aae29b8aaa9abb033c7aa4d5389563caa471c4e511c535360bd8f129a8701dc7a44177839a05da672c3971bed31be1b58d4c96230db46df4ae987262c420f5c53b03d52ace2b38d5c955b44ec2138496851f14a41474aa780a6495a495c0d112552a5e0dc8f66951b0a6c7b44a819d8e10ba53bc1cf22c923f653b88fd087210c46e84a77a376468421f8dda94cb0bcc12b49598c4a31bc559490183ba0e9a312ca77152e18945408a8d07d6240426f4625951a25645568a7707e22a5c26f86730c4a16d24e7c8c3060925664ac86470d22339453291f715d6273a4acc95919ca29945748aa71a8307748384a979a822a5a461c64b118535065748aa709e22a32672cc6f15661a8c54b8ae9154e0cec11d8ce51a7f182469dc66306fa15ba693c33b1bbd149e34686851c82149c4374cef8d3e3aea674c20f1f1d339e3528cb71b3e4cf49e44ce595d22a9c27784f9242a2aca574cce718de2acc40e8a6519ca0c245744ce599ca1f6c5324ce798de1a8c5594ce58c5629da66ec6a3103932460fc853f0a16164a142c53f06de42641424c8b82a6145a637ca0b152d2c2e267935d0a2e2a2e07c8de0942b14fc81149d78c9620ba49fc6932185249e31c8fbe924b12c410a4901899a2a5a47bc4c30b1122fe5ae825906b922f607f84e2830703fc0c148b3a4c6050a43ac4b1098d16a62d48294909b0b3416183691f1d1fee02a84068fef184c3fd4341a1760d0486647c182f615c239dc73b0db91dee1c8873b1c811dd611685b68ee70d9c7e245b7991616da3b8c4f114bd1db60d981e28ed717bc79647478d4e158432d86d88e770ef41dd8ddd0db51ce60b7817503a214b208ac4a302291cb605c92328e3f0bcc9be4717804e00ac77f8901080d14160288fa0816314143b887730eb61cd420f80b50162078a386c4a50ada139420f8c9d0a09196635386dc8c0b1c5c36e46018eba1bc420f80b100e117e606f87128be7128494145e9835201340d3455780a6013c0d5452384f23a8a24ec0e702e1116602680a2884305a47cb92f11ec10e2e2af888e871319ec0624331807a03440be926d02b50bb61ac82c685b30dc40d342b9810a019c17a8d3e856b12ac23d84648523021425a92c4851f07445f3428586de249213fc36f06ce05ba12fc64b0985094618f82311fb609e43e0817f0661093e32485d0849b13d452f42198c96275a10ac2f725cd082e06c828e83ff0dbc1df415f839e354a095c47b014a005c68d4115878e49c2078c2ad257d036e19e86b7028502fe2bf8218803313e427f8b66800f15f49084005800a036c70b800705ea387c0028ce900324adc70940198032337405f80050e0e285205fc00705ea387c1768e0900f60bcc70782cf0196001412780f11c2a0e2c70883c5017d03c670f8e0900f60f2405fc5d5094e364c00c8cdd00b6099c7028e0d2256384421a8ce5084238643af812b0e1206fc6ff4007800a00640788cdc800b385c7058005049a387400384ad022a381c05f811325723c6c18c801919ba097470282b51c1a31fc19e411585ce17d442640bf849a001c256815f1c3e001403493151c120b7408992b908d2094412f8479090e385470884a30c7a0f1c22b876d0ef61962003c251049a31bc70980071c2e057c70f80bf0986044c0ff811508d2129c00c8cdd05ca382412f8479090e3854708863d086a115c98b842083ff0f241e28a8b1c29076e2618113018b192c91a40bf817e385c0038e13003233740628e150716384421a8e13049a001c70b80c51c2a0e2c70883c502be387c25382510032337402d84210ebe1d1c0ff83171c1e380c17280d503b507fe70b800700323374637825d0632381415c82b50e750316709824d1c2e057c70f84a7000e094400c8cdd0792031406a8e0303fe10843ae929d062e0c6417282971c12082c14041ff8032337421c84c70b0e3862062c07d049a385c0af8e1f05c2384c253801919ba016c3a383170632383417282971b623824386863d04164dda05fd2bd1c0d001e70980cb03fe0c5c12682151c0e385c00c8cdd1a4e380c06a849d0196031405f805b000e00140af932909560b6470f8e1b1c2a06dc03e87090ebe35049974215a6221b343648f3b256a0b2a0ffce1301960c4c24e80cb0032337402d8007000a0a5c14286cb062e0abc15c8e091c0a01ec102825d1c0e383490683ad1c0606b470780d5036a0b6c3868785249e4b9410a827f03fd0a16065831704bf31bc7d98e0c84a3094470385d504be4c9c70f85df1c26102c70b92b9240a12b418c81131921097e2ea824d1c3a097c87c831305d2) (ReplayFast.packedGroup 6 0x6c45589330a9e2f0c5378e3713fd153e351881d206a13bc2a785b1067620b22d8c4cf067608ec30486a3206a13bc40e836f0a8207dc4c5831f131e276c2d88797177a151c58545b1976e16c45e749db93fa120c503498f93aa214456f498b94860c844c5454f899e2ee45e58547191613849538571131e03e40a681d90a9d262e4df879712b120b6351881d04761824267882d13b6257a416c321105a25143cb899092672cac4f08a51165a0cec6b2823a915716dc032869100360db430c89331156262c34886190c960db48f384cf13b6254c4c4895f1cba16644c848ab80021a8c5e188ab14e6263c18f8153068e0cec51149db905a322c56c854715a924ce348861912de29449db831d156916de2db88a7975a1dd453545b780ca006c2db89330c3e1a44453861916aa280c56d8377250d24ce30f8b2a8b6f019400d88171266276c57289e514aa08c42db4ae59b5645744df49db96aa280c5398913063e193c92983751c5d24ce34886191266262e5378e59131520b60a9882d191524ce3488619114e232c2678c8b11cb15143298d4e91971a4430c88a98eea254a453c3b314e6388c56d48a586ee34c2416cae52749205e595877514a11ee619083448f2f16643e793590cf2193c3dc43e580a20f92032c0650a932eb41facbb304fb188c535406580ca15245e140658686006c03281570b562f7480f883107c209f453c885114120fd426e832e87eb29e426784e101f20fd440b81f91fe51896325809f059516ae0ab859f19a213d4536459f8b3e232c356459f998e1374668415786862f5c0ab86b080cb019459545499792186c193c3270b561aaa1faca790462205c50488891a2a22c2032cb2f00ca334213ec32115c108fe3278d1682af20b45eb401b80362e8c5d0861f203e08b4534401b8036055c5d4823f178e09ee30f883082af006c3cb8157114e113c68b864f11ca353a0abc01b0f2e2ec46cb84cf02ab137c27788650c1216ec116862480371e5c4998bad17aa2f0c22784cf115222948f291f102a605540ab85451002263c6a78bd30c9e006c4ed863f04fa09ec5e5859f08da1524237884307ea034c93b4933965a2cac59288a78c3e202a3cbc797174a2e645d0861b114e1a645cd47978f2e2ea45d88bad089e20045d786a71a2e193c36c88e58a8a475c5d3479791ca24cc5da83f30f2e2f247278bc68f2f23944998bb507e61e5c7128c3a8f2f0fcc4188efb0f2e2f725dacbd517ae2f0c22784cf23ca47c40a681530a8a263c4ed8bcb09fe4d7c2ba846f01f2076404381a293b7000445586a7108a1d1c36e82f709862162499cb2d16562cbc30d880a91cb23941f98cc117b2393c5ed48e597862f545e988b7889e2002456c77514d1229e35584f5173522662888bb4912f0dac780885491031a3442a486186d63a0a153cbb3054e2f5a420c36b1265208e000855d1efa39fc3d74817a0022eca3d7c55d0db11a5e0008391100e349a320ce410d0a14dc4aa451f8aba1632032cb2709ea2c92031c88f0c090076000882312360a24763401b8d4e196436c83750c9e0d1433a8640801f191c90d4001801e007419d800f003a0194031801b0a3e151400089370722205c43092b101f21ebc0fb814083d3166c4ed41e583d202b40f2401b8a16006a290c5210f7516be12e8f8880d3183c03440c38a1e056a034c6970d59019e3288958801f00042d788b71082030c0338063001e01a418b875280d300044208cf3102d003e40b80011132003c35b80011102030c034806700ca0c5c1848c71045a229c4728897115934361b8809f0c960b3246bc0ad00e1225e1248f89218213a486345af9b8e003a27dc5af09bd006e032806300360522007c00f003b34340008841003a478200dc1f90035007600e850109f6235a00ec89909ea225a007c23b1b5e18bc061831700ce018c007801d1e3d36be35192151d1e1b642a2850b0a3d0d3e6d3834f1b5d3c7e11e89cc9e271944331477b86ce0e4474c877a9d3f375439d45199be23a7c8df44058d161a1c34686030a321012717cbd526b2280a6c4c2ef1b11288e1ba873a8b9b169c10685cc88a7114c51184f5143128ce22385410d96126a0a8ca331e3d02ee05d81509a234184808817b1e8930ee61d8d11189902ee05d818102f638ba788c53709b53c261a18cc29e0b3a7406991329dfb3a840c090569dcf480400a8ee68687187c1a14ee7a4fe032c9194ee38952128c8e54e3f80ee01f471f4e95a09a3a540be8ffe9daf0da41ae4ed38d1e3b1e26c8ec69da307e429f82d89d8f135c0164ec580ba01847cf4ebba0d2418c2ef903a9d0b4b8c18b48438cd6210c3334e7f8dba163449285889cdf124442f85d09cd7123c77a4e67809e08f272fc4b708c51fd604187f49cb7139c54b40f3839e0d5c0794e57819642b2724d0f90962076c9934e478192131a722c3911c870d9c1ae4e3da36e448c31e91aa9c7306dc0e08f789c6f08c49544e358212068a70fd1971e4e436a70ec5370ab614c270dc4a71bd5386636d8ddd0db923ae47581a29c2f068c0d6853b180d385618c913291d723ac0bb4e139ac24c5c78a4e11872207fa707c6870d1617fa222c371134e1114350896c888b0dc44ce89a7132613cc266844509be0dc44c9899d12b60da44bb831f07c20fc44db85a3275a093a222c371133a)) (q (ReplayFast.packedGroup 6 0x3cc36e408d811a23846ed4bab9b7610ec8bb4ba98d26191c8f34ba7930e058c2ae86049743272c2014b9f890e10025cdc0c71ca12e661b8893e91bf237c79286d887fb0ff47df4b77809e014c0d64b6b8b46367c1e78dfa96ab14fc92649a191ee14b22afc3bd0b1a0fd42c9454b8abe163a27ac4ff0a95006600c8b7709ea2daa4cdc9a113352cd669a82c8828f4a440a34b2d8a6e1b3a595c01301492c962f480a51ec12c2e1628e67059114162498505092d2be6009809b1c2d2b96364859295b712b4396482383ae03322adc5371045117e2ad852d15561e6422f8d1a95a312f40664abb8cba196c0664aa7899a393253dc53d0b2529de1b881a9813e15040d44a7383b20b6252fc1fb03fd288e29e8f50850b07ec414828514291ece2b187b294073e4c36d49db8d4e1dea46ac8d50db126465978b5b06ee2b824c7c6df03920e6a4c6cc810779262e1d888c693133a748c0846b22d91e063c08816930f301c93085630db926169308f6092ab158c06649538d4623546a7462586e2189218ac31505d20bac370415f8c0a057c36e4549862e0b121a3cfc70e59055e344868d1c15006e00d83470722055c403833b1159055e0ab85488feb149c4aa46418aba1902000c0010fe925160008e9e924b000476948f780023b1a3bdc0010ef523560008e7e9197000455348c780023862456c0011bbd22ae00089249153000453b428580020a1239dc0010e750a4600082908e2f000438b485980022162453c0011af92296000928e912700046cd421580020852445c001111521460008f84905b00047da428b80020a2a1c0c001070120860008af8902f00046ea480f80023c823cfc0011bb91e5e0008c6e8f27000467b472780022cd22dcc0010b71168600085a08cf30004407461580024c522dbc00122c916ce00088c68b57000446a459f80023eaa0f7c00103dd13ee0008ecc890700048aa43f58002489a066c001019900b6000802c876700048f14347914e0d1c5aa8a551a322afa1a3c3b3068e0fd44548d410eea29c21fac3b3068e16da1d9c1570d22006c1a389cf07ea187c1d98775157629c21d9c82d09f50d1e0ab850b13ce2192128cc711c46088407c8d0d1aa23fca0abc15704a218543ba8a7884fb275c00f4251977e186c2cf8a6c82ab157479a85b30a61018e43b87ae8037229c00d806302aa09f41a384830a72239440b85ab0476182433c83b30e4e1e4c4c48bbd04a229b23c9c4cd20e6262c07f885113211c9e4a289bf18d227f21d9c53911ca0eca33cc0630036055413e8347090616de3cf8bca8b57018c19d827c89070004031801b02aa09f41b783470d46205c19d823b0c121e4c39d8375072a0e4c0fb83c105f219943278d4f0aca3dcc0a692ad274a290a1d9ca01179e09e41158ec8868f3df4455427d868e205c13e89791cb2295213ec3b304fa205c03185ab090616da2d5c155102e018c13e83b3068e16ac33c89891cb229b233cd0730cf203fc465467992a6229452145ab94e239644c643b3868e205c53983b325610d1e0318155102e0d1c2d586910c32279471b8a548b57205c2d585b7a4aa0ddc56a45ab84fa018c0aa86910c320d1c241ca7b0a8a187c92a837524a6193c489866514020e7c2788570868f1a4430c8b5515d6280a13ec0630036055435185390a16208a0aac8a704fa0554031801b068e15142b285ab0676485411d84ef0c12120c5cd84cd0b6e261427080ff14d116de00088930d460dbc74f45ab97962ee4278856e8907202c4168bce868f05540318d4f0c9e0cec2d5823a84fb055466e8062849b1c9c298415580c6006c126855d04fa018c241801b049a15742a2834709de219430488ad07e63bec418867302a90d1e4568a5f0ade2eda126c063003609341a3827d969e09f45d5434780c6353c327834709de21942d5c6090cc513ee5cf8831179d0d1e00d881700c6120c27d8b9b126e0dd41f984df099619dc1a3814d0a6a112c23644fb94be22b2241c06300362d5412683f5979609f61848842849b142c1fa4063902e006c4c3824d04fa018c24185450aba19e45e8448389062b841908bb30a7216ac0628a09123e2efc26686a109f61e5c5ee45ab8a7219fc33d852d0db223dc5ee448380022b8419088bb0b6e16ac25f8f8503b61a145048f35029a3f3c5ee406396b6018c5e884830a8a19e648f856e89072b8429c83211b5205342978bbf0996120c5ee4063976614e403189930cf21a54411898f09de20824c7c0ff14f1018e5ad8ae106ee018c5048bdd0f7309e43dc40638aba18648fc867b00c519e65ad8ae1064236a40a68f3509962f742cc867891ef193c47b45ab83fa1aba13ec98704fa261c30d85aa91ef112c68b43f58a6e157447b424d930e09341fa48f7904623dc3428d2c849b261c126898f174a2f443b88bbe931f247c668424d930e093400d8537174a0a9c6608bdb0d4e208c2778a5f177d093630d869b15a2093456a498782ae2eb2499c0010d4e1d1c7c248e58c96343a455c0010a721a8c2ae862d126e0e547c285a11d4e38743cc8726905b23942b745b7800219ec33f855d15563e122d8c5971ab5153e1ba92ac80cb0a547c782ef0db5006e00d80650d221a8c2db854f17522c945d68a6b067620745d3823b175613542a386091916261c30c89fb10a22ec22a7c5b700ca) (q (ReplayFast.packedGroup 6 0x38ea4f5c30913d51c7e929871f1a9d369e6e38f850862369a7cfc0cb062d228e4518d1a929b09244a64dfd802637f27cac8a308c13e4e17492529f1310e46d64f858f1e422a7bcca651e5a494a7bac4b11bfd3dce3a492c30db13da62588d4e9ecf12f49994f63a1a2129486c4e3b8972163a6ffcdff1a9d28765ae8a1d24a511f671d847d08620d927b0c6490b4e08d42e848e58a7223927afc6910c312f6e5ed8c2f183222845fc4f5d85ea494a7acc54126e1025e1298a0f012d3d565908d49172d0e9617c83a49ea726ec07f8c1a8a9f05342a74f4f943e03fc4a84f4d81c20cc268acd1509913d260a992ac9e8f1b2c1e04f438c162ac279fc40101192c961b781f716492f7e26484010a1a2f7a79ec04f01413cae89d8aad09312f7e153891f235913d627a8bde9e4b105c8554eb5810601fc1644df78d0218626f1c081010601fc7dc82ca9b87004401284071b792aae29e8db515560332671c0831bed211e6e18ce288bf1a1422f47ed8aca378a148c2910fd91ff61b783910ffa211c7208ad10db539de25c84bb0dbd383e73b8e0f1ebd39de0dc81bd1f5d349e2b2865b1089325654588ca964b042c7304af9905207ec1b78799126612fc1c14a8b80563252524d2b115164ab24c2cb25130a4982311c20f00c9177e73b85df1d69186e30d86228437086c693488d86e22be2198c1b106611ab632f8f93096e12f4342888c8c47188c52486ac9a7334e436c4f2190420b121c5c8290a7e117c1c54f1f83ee07fa78ccfc711453c3e1b78e829ab70dc46ad49a18e4e2682409c6d91942204a6d7cdaf0b253c062668e92965703043c78d72930b2cac4c24b2583f614fc1b78b249df703a47374c3b8c723ef24c2c1fb0a7e30ec4c24ef38d06280a778c1fd077d3b7e36682cc9dbb07440664edb8a6e14ba769cbe5011e287a3f2ca0f24b91cf600d873d023a1f9400d4d87896212bc36f478f81821e3c6c34ebf86123afa766cbf7187a113c6264ec9968a2cdc2788b3a97af013c5eb421d843a0192763c39316013afe18189f6866f096c19b49998c3e2d1a4cbcebf132e13544cc4d2b9a562fd267cccf9182d3afe26784cd133d1a7e34f8b030d3a2c6234fc69f0d4230ba671cce318253ade6188c4909e2306a3a1c51f0e86156a74fcc45136e07745c94e8f8a6e1574357813d0b1139fe08b81429cfb26d44ce84f1134d399e1ca816e9ca30c843f14d658c3a3592727cc05181a3afc60a40e381c61b7a6ffc62d0cbd0fb66ff801a854f0fb41534d918d9636442e880811115392e6168c1720e6311270bce17189938ee71d8edd0009351e1298b5d1a8d38fe1bb89e2848347bc12086da9c6f0e6c501488f8ace223a6fcd10b1bf209848b043b5a6f60ed23a1c6850e863cd2717cbdd174a113c5e4438b8716033270ec4490afa11e42964e1989e626726e0cdc10859385e5a382791475345668a849887db0fb460b83eb07e22fda1f6c3ed07e22f92707c1c1200d36666cc82c29c174c442634dff8c622eaa19acfad22ce0cd486a4ddf895e130a57ac0bb1a011f966ff8ddf088610f46e8473d95ea1cf476f87e49c0f0d9468084351c760014703817d1db5220e4418f3e9c0f3bc421a8ef29bff377c8d8843f1be137f601484069bd3385c1df4ddfa35a37b422091cc9bb312ec36c4bc39bb22bd21c1c817178502ee05d825d070536166cd801a8bb3361c2188d848baf175c2ec85db22fd175e86885d721b937769279281077d35e684b90cb1af209848484dd58802366a14ed06f1cd20a7485d4d8b9b1610e48784d8d9baa36326ecd1fb23993756874843521e519be2d0864c85570aac33742138172084c396451981aa079a046c08d0a3136866f48da10c7a37f23f2c73d0fc9371e277843f0872379c13390a09b5f12bc2c64d9fa39246e431e912497572eac8c64d9ba2ee4d2c6dd4d97a31e460431e911a9b131d249618d4e82ab14dc0aa47df8c5e1f7a6bed17f21ba176c8cb4d6587e216d433984de86fb381c1be8dd89ab714ec49f46999dd618a4835869915de3d4c28086b09aa31a4c32483710ef1351e17a86da8a3f14dc28f4d33a5aa0b321efc53b02d20f7a698c08300fe0b2a68bd2d51b011f5601887d48e8b406c68b8ffd05ba1d12693c6871f1e0d5436d4be386ee49525efcbdf17c534162ae88448ba7191c9e285d293d70c0c4f54c5f9a1a317c3124cfb859634141664ce78492298a4dec22d045626f242cc0cf19cd1efe7be885883eb14dc0fa478187221e0200ec7bf003909f62a0827c951b033c546471780461c5a470c68711c1210629d884087fb16941fe4cf780f238fa1aac3551b11108629d84208e9b03843a6415983760562672c0c719c9339e01e8f0e8aa306f42a84cd18c5e339a38bc0150e2d1e9e3d38f86943701f478c499b88a6286a145ce99051507a634e81e889ff266c27f8d3282af1a140ab4cc7839e14c2470c68d11c23cd22d9c399072e16ca660cdff0db931be1c88a02987707ec29f8d6301ce3d825ecc36b035921662ae8747108a197442c4bd7856e02925eac6a70ab52f4e1c8865889f33adc27f84f915dd2f2e0fe814a978739f41df4bb7895e12c436c4bb58d1a1a1c4678e0e880b1a0420243839c9638c41c18fcc975f351c67d4bad8a722aca2a5c4cf23e107d60fa854a966b2cd416248e18aba) (ReplayFast.packedGroup 6 0x360401b8179031e1d36734874d01261bf4379869b1ab91d36234846b13823e4445290d28d3700b440c920321a900b601680e9a1ae485448f402d805a434434d90d508ea434c1e484891cd2121c2428469026a3604074805519521d3486c86cf021a05e40c88b511fd51d3690890d48d37132486a45c19b021224734847521a634d421d90db093e0f242e093a7084917066c080cf006211a402a875d0df6024c0bc817d12423faa074cdfd01ca3e2c01690d100aa32a434d90d70a1a04d435180e90b7e17043f0469b89d201a421c8e92805b0154654937f005a217c93385a301d21a9448f8d28805b01541e7840326fe15043d1810900aa4dfc1e78403005a1d3490083cb1116273483790d70626032c214869b133608a4758488b879e371493187a90626032c1758a808e9b01549bf83cf08060f2c0bc888b1fd613b409a811f026243647078d811f1640bc06a874d155a3714933850d0d4a2daa556c6ff01aa016c03c846920de1c5c6b4826702ce39a485f90dd0912402c1898ee3059e1c2a445c05526fe0f3c20186470102039c4458e6f00aa4dfc1e784030c8e15040c78aac8293498c0a44c9d993a141a749d2011b01384621c8d349b1710e42748d35a05a357268fc4e900d1340e21390d099d304b481746558caa437264aceef192932de2e389cc990b35bc7f54c4f9a3a436a625c0e102363e2a61fc17d0a1e12747f54c2f9f8a0fe260cc1191f152fe60c091831ba52f6e0948f8a972b10fc2218439219e436c0b390d096931b5c8664b1986b242ea558d11f1f1517362e6933a94e732143674a3d8d22273a4bcd2651806136a35ec08100fe1af20d5c1ab04e6340a49ac6b72299225e77f8f608f6b343467487fe8f1f08e418c90928d3f1a9435c437f8ca20dfa28ac5b709a3000436d448186d2111453c8bb31cb22cba1e5c6930c310dfe34c8b9716360ddc5a5420984121ed4558421998961e3c627420997b6225c5a48209060a08645ca8ab104a22c62104cab112f228f461f8375185e135429f889716920dac58c869f04120d7c0a6837f112e2d24627848123ca2fe21bfcb99189e1254625420992f208645ca8b1906fe0dd434f8a3d187e30bc26a889702f224d41a486870dba151418e8059065e14541e5832d0a2e082401f84d0947b0dd444b8b491daa1a344e14979843249545ca4897912e25e41b88219172a2c645588a3d0d924aa41108d2e947b08645ca8ab1112e25e458c837706e226e61d181d9149125e64dc8979156124e61ba86dd0db615143278573073e199a44bca3d27622ac2443c0f914e5086655882190f6b26e458c831d0f6908660fb888304320c3c4438e111691086660c88871692220c10c80c902c223d4343865f0db5086610c8c19110e2d245018ee1187e30bc26a84d2843330644438b49110624e42258897189e30fc2278bf90432361c0664c19910e0e445a448879562221c4dc897996320c843da48879562220c44381f712f20dd40ff82f9061e4aa433582210c123bcc7de49799632220c443864906da07dc3b98bf906424aa4197822101f24ab48ab814d04e6068c162808705f211bc333863d189d221e6258c4f18322ac4443869f0b323a4a443c4cd185d220e51e8ab11a422c623dad3b718311e3e2cc87b5156112066f9801f189504be06a939a8247162429e859110ca347429f8937242a04e41d783750c5a14dc36686c9242a048c43288871a460764097876b0f1e23f40348481110603023c7c8650ed648544438ef50802171c1668979018235dc3c789eb1f1235e24bcc0c100d1220e69a83a3169a29545a7888312f12efe68f896c818303046bc4bbd950608a4509488381fe220a5ddc55d0a7a19fc33d852f0f5e1b740e782f715550bf631d8f0884eb1bfc250807d01a2232438581e1044a09d417e82a296a300c40678b5097730f1c2358b518be62c9e45a8092904712bc4114ad59e862aba536cd8b220127f6288855091cb3d3c4e8460f9d9e183a3cbc7971ee228ea3cbc22d1f451dce1b786bf8d263d6234dc6a50d7d183e323888b1dee1e5a2bdc5a30c5e1a946fd926901960bd49198cb68a3b0cec3bd406994da2b540348d2113f901a67da8bbb00d22efc307869a80d33ed45dd877300d20dd46778b2680d32ef45a88fc5177201a449b86a306da24fc3248693077e348c2bd8e6d1ab6239428e821d16691dce5de8b51072234844fe80690ee63bac19d8bbe80d32ef45a88fb517760c3c50180690d462efa7e5c3011a913f1e3098662977b2ef47da8bbb0ca2184c3ed4fc58b5a006a7dacfb517721dd45364fbb860635227dacfb513fa2b546908a6c9f6b3eec3178fb49f772b542d18fbd044231c45364fb58d322efa6a4c2291a913ebe1a5801a9cfb0c2473e4d779aee42ba73ec30313e113fe27f8e7c9f5734ac5f24fa180c201f424f8708937b26f4530822913e13e163178fbc9eff1dac38f4cfb80ae014467d4f7b987e09245864af98aba2be243bc8770ab535ce31e8666868f0d1c9194d1f81fe2bea160c04f268e3e7416092069a3b17b496147f386ae45422d7c7190eb613ac25287f3061911de5078210852711dc14940c18b5e030468e825b0f1e13a468f4d1d9ae613a468e40c18182099c1308f7a9a4707240e589368b5f3e142748f7f0b5e348a76dc57f0e023b6a71dc72d15b6)))) (q (q (ReplayFast.packedGroup 6 0x1dc06892890e6e0a6c7f58d5f04050a6e0168f0d01be24ac19891d9152e2f6a101c20303a214a42fe420b9ba63e2a101d0d100c200b478690d91ec606dc02a92db17d20b3c7c581cd114905f60168f0d02f6037c86b817d233a36040c790ce833f00b4786846908f622447344199914a12ac0168f0d0e5248840cc90bf0c2a0ba41a04199805a3c3406f81b10e52056c28788a5033243740cf923d21a1067e0d8807900c2129c105419985d60bdc85f80e92199063e1e8804b1a1505f60168f0d21aa035448185f921b2433c27691fd21a2143c21c8d6e8293143c8fe411b83b200b427781448233357c86840e981b24c92072c02d1e1a037c25284e50aa2143c8fe90cf01c3238c522919c816b0374186405589ca13ac5ed90d6806b04ec6c0402da1aa00b486884ad246600d490e40438b02435201bc037195900b601a802d1cd2010c0748f8a8087010c86b8055219e10c468f402d8086435c02a90cf086202d4070802d00aa021c29e804321ae433c21880e50932191c00d40e18086435c02a90cf086200d422c8e6901c2434c23581491f16046c6c088591aba384437784e50eca046486c8d61205e075461f414981c2434c24f803508b239a402a90cf08d600f41e2804321ae10c4016856b09d209dc3ae87610dd21d5c1fc861b0a11038601a84591cd24354206804321ae00b42b580e51f1613a40708f630b0240bc08f8fd11fd5047e6df892a81cb010c86b8055219e10c401a811b1b023574377875b11c64364785874c81c3010c86b8055219e10c4016856b09d209dc3b087570d32142205acd1f1f15015602690d10086435c9318d810872010c86a92631b0200d48078e69009a434402a90d71aba1bbc38c810d01ca039c7c58feb09d22a5a026c42721a9010e0168043009a02d48678055079e4dfc72a853d0c8e3caa05ac0b5005a04d46c0804d1cd200c4067807700b6010c2b58ca921aa161c2be84ad205e43640db80e121a612841e3846b023e3fac040817d0a32063c3b7870302921c3a0c7c39d21a600d422a850f093a073c866839f188e42fa0bec0cf0062047c7f5808108d606dc02d8ca90e661cc437d9307029336c416782fb019a080c85f411f82fa2ee2070d13b008502d686a8297005a00d409a8d81009a39a401880430ad632a42c385830afa12b481790d904be06dc484882f02fa3fac89d91fb01ce0f6439c404d805a00d409a8d811952372422c864b009a41bc86a84490576099c85f404d805a00d422c8dc90c9632a415f844921a9010e86a90d1005a00d409a85870afa40bc86c8043219e047c2858f8b09d617046db4043805a161c817857d21b204d46c080d521a210d401b80710dde16bc08f8f8a806b435401a90cf016a39a40cc902f031e3fac0d8819f005a05e42b58ca90086360401b80d503c61cd43798071087e206486b84ad098612342244043816a39a40c78feb033e05e4016813521ae010c256811b1f16130c070856b195211ec24690d3240e436428884e709421542021c13521ae00d486780b51cd2063c7f5819f005a14fc65490d10862010c23d848d21a6481c86c853109ca2262021c035219e0f1409a90d700c202d47348199205e063c7f581b100f2067c0268179005a32a40528149079a0adc977920720de42ec86c8043040a238c3ae8c4b0dc905262b590bf01b2078c39a875f11c6377c86c4035816a39a40cc902f031e3fac0d8819f009a05e401690d5084e00d4088d2631b0100d6868856b195203540f187350e6e1bcc088906f006a099c21c90bf21ae0f342244111945e122465485eb05620b0485f90bb1ec635b205ad0d505363fac0c88149205e04446c080b5219e00b4654876d21ae112424384010b8617243f0476d8102033c0bc856b084e434421c8d5d0de21bd437d873703c6240c0da90d9219a12bc45483f5084742ec54690be8537052481781111b0200c406780b5219e00b429f81790ad624ac39a873325121bec049846921aa0a6c6ef858c853700b42be8e5521b2047c1e78f8b21a203841864149816a433c0bc802d03123fac60c81b921aa16042c390d921ae396c38d92791eca143c28891fd21a5044605a90cf026a046c0968148816b02d406780d119d2360205ac02d016a435c0888f8b026a00f41f081790ad6360486a8587205e1db439a87330de61bec6ae8093083e2062088c111016b02d47c5829b08461d367f5802d0ad610fc6ae86f50e6e24ac08c902e8847046c6c0429b956202d605a84e921a200b401e81790ad60a6c04986ff0e6e1db40fc902e853711ac86a8d5f21a502d601684ef050a00f40bc829b0ec21bfc05a809321a2435420fc46925710a6e0bc802d0ad648bc39b8a970eda3fac0c4902e816b0f14218803d0ad6238c211841f1e2a435486c85d5016a129c869858121ba40bc4848297246e42fc14d858b21751a6e6ae80cf1c51044608f90d681d30394435400b8eb61c6420f800b022100b6074802d026240ba016c69b01d204d46c080d5005a433c01b921d023e3e2c86a91fb21a220641e2807100d21bc427586e921b228842348c2e8d37435407481351b0203543d18feb0e9a1a6c3778765242213242638d5321b212b486990d108d236ca34dc02d219e03a409a8d81006e1a6c038474d805a433c07481351b0200dc0bc874c8f4700b486780e9026a) (ReplayFast.packedGroup 6 0x109c868926302363fac0ec8145006a434c9318d8101aa016c01b8003094206dc03e812f25b615ac3b38d6108d213220a2c0ed039a020401682cf019a12c486e82d705c60b7485f90cd21760c5c1ac92eb06de03c4475411b9b0203540168f0d00b600dc01a90d3000612840db807d0a22353493e87250e161cc4167811983c203961ce82ff062e42fa042c1291b0100de0168f0d02f206048078e6880074364042803521a6000c24f90d121aa00240ea8f8123f5002601681d90289000e00190dd010a435c0048b951b0200dc061d263219d00de00190dd010a435c0048431087a313c86840098006437400490cd036a021486b90d9006a434c03e802d1e1a030c6c0803301aa32b407286f10dea0b5416f86fb0e6e42fc000803703a239a47f582ad21aa05ec2fc8a2f219d030e00190dd0012433404290d903b200b408d814901860b7c08c80008293021486c806121a2435c0168f0d09da433c26e88948237436404281d9005a034406c90d51cd242fc03f8893023307540a240c38006437400490cd036a00d4869807d25b61c1437d8731017e00de0da802d1e1a060446480e903c20a5c85f839d246d000e00490cd036a00d4869807d005a3c341718003219e00dc734803901a2030c08880e580b60392061c003219e021486b90d90232360421c80c2823300dc734802d1e1a034400190cf0012433417181b521b200d4869807d09da434403092db0df64a4414e88c881cb49bc65640378006433c86c8ca921aa12bc517900f09120dc412f92070981000e00490cd05c606d404290d7006a434c03e802d1e1a137401b8d8101ca000c05f811588d623fa072c03521a601f404290d7001243340da82e3006e36040168f0d25aa39a4068846b20424b6a01bc05b087e03549378036801302140ec802d029600b4786808521ae002486784dd21b200d486980e521ba092c2418e69010211ac47f80df1fd503960168f0d0012433c02090d903ae435425785b72176076401a90d305ba03941fa808100fe3fac0d188af1cd21e34235937481cb00d486990bb0c7a433c85f929120de449c3a5876f26320452004c11121aa021486b80090872340a004c0d5005a3c3401990d903ae435425785b7217632b437886fb001239a40c08091151a0a5c64090be80131bc437686ef0e8200b4786803303ae12bc2db90bb006a434c03f8a2f201e120c41183f5052e05e486e8803059e42fc1408283224e00249c640c389da434205fd2d51cd1021604290d8815b034406a8d171cd1021686a84af098e15f486a4035a27602fc7348035205e00b4786818121aa02b48678041010a3d6c234819f1b02206434d40bf81863d6c86a4035810a00d473490d5095611ec14d4035815a021409d80352276206201ac02d010a02b478680351fd605fc09d8d81219e010434d8469056d00d603b8085005a3c340928f8b01ba02fc86c81c121aa203c167913b21a23d8c2759143019e00d2058c30d09d61c8c3b18276815b32ac86a4085810a39a40728045015a323486740ad823605e408c83d7096602c47f580ad21b206f40168f0d01be021473490d7233a1c44392815b0a1e030c230411b810a39a40728045023504660428e6901ca011408c811b8186028a08cc0ad21b2435c86880e5005a3c340588feb01be05e4070818e81cb02b486c80b11fd6021473490d71b024354255847b2276434421c811902f2405c072411989ca00b4786900f0d32433c26e8c9d11c502b60428e69015a030e23d90d4815b02b400b88b8815b3ce486784b5005a3c340588feb01be021473490d7014605e48ce87110e4a030c81784650a1e056c05681b90e263e2c0908d80818700b478690d701623fac06f919d0e2a43540a481d5023502c686a80851cd212ac23d80b102f23c1a058c0851cd211ec2558f07010a39a406190d908f612ac86b818b205e118c2b6802d1e1a0f0c1e883d7219e434426e843109ca02c2061c5290569021686b802d1e1a021c01c8085205e03440c0811921aa43640618feb0a5207448fe88a5219e13740be8f8b0e7e15ac147417d8a523c2c13a817706d6394c7c840c3810a40bc08c90d9005a3c340c090d521ae037c0d8811b03aa052438a919d02fa433c39991fd24f2030a0a4c7350331021686b8085005a3c342538d81019e44ec86884391aba0b047f5817f0bf206ec86a8149219d0b06253844b0582436429485098e564352253c4a707ae47ec86a44a7894e063e867818f21a9129e86890d702423e2c0168f0d0662108e86a83f9a42643621a0c1211f150cc678b923111c5046622582c1005a3c3486b80d1036e06042b690d503c6063c39a90cf0ebe0462160cd81019e434c16090d485f700b478681c7039a321481742c19b0232ac86b802d1e1a00cc867843f00e21bbc3ad811991c6046215fd02d00e10a7614b906f053e42fc04392bf053906ee0168f0d02fe037c37786f10e4a1bec0dd815a856f00b47868feb02fe360406790cf0bf2435486b84ab0537161c26241bb805a3c340bf81bd0376436486684b50cf216ac211427599c2285c0bb4203a70a288474d400d836600b478680dd00ba0604068803900fa374c5fc871b251248bc2b586fb0dda1cd4448810308d211ac867804b080628841e190d904ea00320cfc469089611d423d819f219e39a437e86ff0df6)) (q (ReplayFast.packedGroup 6 0x3824009802906ce0a2a038c2db073a06e486f404582f201c40228fea80e305e4001902f005a3c34040818b0f3e39a485f803901a6024a022c003205e072c00090bb005a3c3406e936b169100fe868803521a60f2424f8f8b00120114212800d0e361d9c22b859b1ac21c843a8800b005a3c3406e806100fa437440186570bba4a44837803f0dca081c03885131fd502160018099205d01c6030803521a601f40168f0d01ba0f2401f86e50402000c81781cb0ece35842878055219a06fc0388085013321ec86a4085805a3c3401f86ed0df6000c81781790316040c7348225013101c61ce8387067e07dc0b9405586b22f02006c03521a643447c580090792127c005802d1e1a03740308003205e01f46548be9061a2a5c61181af21b23fac866929120de00fc00684570ed21b9c100820521760bb487d867905de0d6487283b10aca1b540b98d9905660672006c081090600d4654800c808b00b478680dd006a434c1e4849f19521d743b08767245e115c1868a97184643647f590cd0102120c006c80305da0d6436a821c80173e2c868803521a600b47868d810066002c022800d1e290116005802d1e1a360401980091f16037401a90d321a20f2424f8061000640bc03e90d50872435c0e190dd008a43640e0830d273e1c6c39182010ece1d8c22b84251006195c8a180d7019e42fc73482ad1ce501160019213205d002e7c590d1000640bc2758422801300b47868f8b01ba00d486990d1093e000c817846921aa0024867846b1cd2002c40c80b1006e4362006c7610ec648bc37b88d717d1002e0168f0d01ba00d4869849f000640bc0228cb3048e04ec0bc8feb21ae06e421884e9233a002c38840099f16435423490d10012003473440378b022882006c111006a434c0068d8b21ad0036001859d205d00267c590d508d200d486990d1093e000c817802d1e1a32a4807818b1fd606e400490bf24c6360401980d7001a167486b400d887213a4038800b0ddd002680780510e39000e86a8009001a00dc8678003036e00d4869802d1e1a02bc02a8e6901a211ac448810f0dfa1be42a3928901ee374c02d80851f150156004800d006e000c0db803521a600b478680d521a202b47d080b32512015206ac0d5020a0022059c00d005a3c3401b90cf0082000c0db803521a602b47d0875f0de602ca057c0d5015e0024006803521a600dc86783c7005a3c340208003094206dc08c8e69020a43440568fa101c21d7c379876708aa0fac059c0711e2a02cc6c04105806a32a40824119878e11ac44888b508a904168fd83d9002e00a425680e52572122c3a781950e7220bc05040e5891a097c05240e1801a00d48698003094206dc03e8061015a4b6a06ac0af001200d48698037219e0f1c001802d1e1a3fac2888d4d0e521cbc944876f0be611a423583eb1cd235bc6c0812919663e947c58ed104062a5a057c02d1e1a00dc8678041000600d486980d51fd6037c0bd8511015e041206ac009006e433c00181b7006a434c0168f0d195203942b5810f1cd2046406a80d91b0242fc02283cd08920aec070411981ca002408c8f8b0252046a087c46b021d046e00485830ad600340168f0d006e433c020803521a6000c25081b70a8a01f46c0805b025e1c240bc86f319c201c4296881909ae47ea08cc00901ca160c2b5800d005a3c3401b90cf008200d48698003094206dc03e8ca901ba1cfc08a914302f239a427590d123f600a400b83d90e72028c4eb80a081cb0024006803521a600dc86783c7005a3c340208003094206dc03e84c9098e11a425690d100c202b438492890eb20fdc02ac8190252015410540e1832a4a52004d0d7006e433c01a90d3005a3c3400180e11fd6447c00440e181be05ec288919d015f33b46a6400d801a02bc6c080b31df24342059c055000502be0358037219e32a405784411032436c256842d0bda17c486e872d05c60b748668355217502be01b806b059e00b4867800303b202bc86884ad23f6009406680b3028102be05782cf006a434c2508deb0baa328432a40b3806a434c0e68f2905f50036057802d1e1a00dc8678041006a434c0068f8b0166360407090d110320afa070c2cf095a47ec2168069004a110480190db219a17b417190dc816700347c582cf006e433c0168f0d0166037c7f58081039a1e1c868806908620512059c00d1f164a4483780b3015e00dc8678003036e00d4869802d1e1a038485d82df05ba081486690dd1436069443a8737010201fc2b58e3103c503860068f8b01ca42fc1678037219e000c0168f0d0106046486e82e3219a074c3c390d1023603840a2c12921ad046e0168f0d02f206045498e68823300d48698003094200b4786889310ea07342b58feb02f627f2072c2d505a20b5c86690bb21ba020c0d2400d806a434c0168f0d1ba603946c0800d017d039691786f525121cd405782cf005a3c3401b90cf0082000c0db806b00e2206425684c70ad603940f34037800606dc0168f0d006e046c7c581451ba64a2439a8149059e02bc08c41498006046c7c58145005a3c3406e803521a612840db807d22860354088414589d6340a08dc037006a434c00184a1036e01f465492631b02016c08d8feb039a05142878ce102ee0524097856b139e13220a4c081059e033425890dd05c60b7458c90cc828b) (q (ReplayFast.packedGroup 6 0x66e34284d91cce1b720ccc36d0aba14dc79a85311a72135c8f58e5e831f297c6c388208317196435686de82fb388c5894177897237620b9c57b1e810576317869e82b714f44eb41519a9e3dd4091414b8d46052c3028a230b19052e2c08cc082933b4c047900c828b2f7420b8c30825f1b746bd868e82330464932811c824b2efc527411b8d9a0d741b083291f51046608e920507b61742088c5a50ba1043e1c78e96820f175c70f410592b626dc68c896c820702dc0a881dd1379039619e89cc81c322041b140d78db22614342838a81a70344069904c81ab077c2ba40cf8d264432061c367050e0e341b040bf84920002059c5a30b964e8c6684043a622010a058c54106e2027c0d58624815f2a1456a40ad908e3ada050cf410c5e0ff42bd409d8c92021663e8f4119a2015c979406195e602746078061143219240428c1315121fdc6388c1104423d0204ec7751511026619d8000810b30547758af280c32bcc6908a88808b08ac4e2402d805a186c73e804506320cf431d9138808b18a4016c3191d7e08e43cb833d210900665c78c4914722d147e58aa88007000c00c8541005a143c2348499008a159c29481a306321a6475f833d22920182022c541093600b40018319003236f42878469008a14bc34286dd0db2069434c833d1d7e01868968e87208a3e6c7a68ffa808b1fc42a0849908ba126c00180191b7a00b40bc846902c60334167804500663452022c3190d4e10bc34c833d022e3afc8968e871f36411489b912f1d8a01dc068803d0366129494c4003803215046de802d06e20f2c04f88b11ebe06a422e816902c614a45a980cd16ee08f4107820d0ffe0bac17486e10d4e10bc3198f6d0d320cf486d8003043100662a08dbd005a0764022868500e2021400c83711162317c292852b0aae007403040858a8236f433f819d0f261264292862c80e300cc0f74019805a0c1400c404583b200b42a080450d463b840388c8f031a3cd400c40718cf61862030c699079601841d183a706ea0be43da86e080c3299c3ba8b928033006475f83a714ce2c844fb8d49172d006631480190d610116016888f0a8236f4022836b03361814909849a80333ac400c8453108e3f2c2814045819a1afc7418691008a2c043198f6d1011011634885b705d20cf43ff8cb5006b1a6475f40338aba1ebc17b86dc805b07dc01a85411b7a00b401991f50fda0dbc0228781077d013631d8c6d194e099c65e40458a8236f41b78c8f00870c4c40b821e806b1dcc361864b15f200d44e786850d121a341208239008a4bec98893612626010a022c0450c961dcc01a86c315f2273c11c86850482136426b836f009a07dc1e08de9026604dc00d83430c76247c5e1404d8d0a01fc04e88f711f6013436e86db0ace159417a859e809b205c6938a64808b01147638d27009a018403881ed070101c61b7833b0781018602680451a4e0dbc2a0864b0d7a4bec989404d86de150401a864b0d862be44e786bd0ee608e434282410d1a1a24021404586de150401a864b0d862be44e786bd0ee608e434282410d1a1a247bc804391f62c94492403f84ae1a9c46740358a8236d43f6836f006a1a8c19d8944806b15043f6888f1b6a033440b8b010d8600d457c864b0ee618cc7b6802d007e1b6c34a8f1f05ca010c0229083216e013430d88830ca23ada026cbaf1c2d01167588797045a2eba021c0430d561e5a021c50d216900fe17a86610ea63e1c09c81fe806b270c4e740338c4a3434458888923f20b9444788a4805b1dcc1b785410472027c32588b123f237dc647845b111e1ff4410862305910036365898d1e8d002e18f885680130024001cf271af9000600090d5001a002c86780091b02000c817843f2606435a000d0d5000200349198017005a3c340048d81000640bc654803314ae357406b8e69217e03940ae9369014100ce01a90d3007e002c86783c7005a3c340048d8100661bc43748c2e807f435420f8000801b000425690d4801701340004009a1aa000c817813b24c6000c817834121ae433c948906f017e00b478680dd00ba00d486983c70082000c817807d00161b9438d8008801700d486983c708d600b478684dd008200341fd80dd000640bc113810700161c42006c02d1e1a000c817875500171c64004cf1707f10006001902f00020484001902f000243446c080090872049486b4009805a3c3401990d5001605e4004803521a643441e48061000640bc03e8ca91a6a3c543008e690ec61bb40c586f71fd6295c06f80d70dca040c85f822302ba41bc02783cc801743540048003205e000401a90d321a200b478681211b02049486b8e11087239a478a900f0ec2433c3ab84dd0d32141a004c003205e000486880090016435c27290d9001a4354395921509fe000c81781c7006a00b47868879022e447c0098feb1e6e05fc0518e68801b434400590d709ca43640018043205d002e001902f024a0002004c003205e000409290d1000640bc00081c7006a21e488f80090a7614ca004d0d709ca43640018509205d00068688003205e3e2c005800109d204ec86b400180163e2c868800121b2000c817802d1e1a04ec86b833101850006868803521a63e2c004800d0e361d9c6b0850f0e421d4437d9279000640bc0e5803f000242ec02280850dae43340388feb02e2) (ReplayFast.packedGroup 6 0x17345b585ca80c7202c030403d84620c1c154833303024b2a019c64905950026594862b0d322d144738b1d16722ca419d806100121f7c6328b4080132ae419d8b4304923de400040038d3200cc0048d050cba157432c87471efa000c79a81cf00c5000e0a380d70066000c0048d050aba19643a386a71efa14dc33f8071007a275c8f58445042a1abc30281cf0a6211ec457403d80660024682865d0aba19643a38f7d0a6e00f455980638b42018a01ec67f007a035c019855d0012196468287470d4e3df429b8373042a1abc3028293198d01c633f8033007a238400181470012341432e855d0cb22f5435380d71efa14dc09e8e8f027e38ec2d08ab3039e14c423d8cab05260dcc2408e070889018e10a86ae807b000c00486a71efa1d1c0388f970f7e035c2ae803d006611ec0af40338012341432e855d0cb21d1c7be803302a900f6004855d1efa14dc29880030d4e1d1c0388f9701ae1fc45d340038a6e15740048d050cba19643a38f7d000614c4019c1cf0199000e0048bd502621abc29b8f7d01ae157407581471a0a19743a386a7204e32ac019867f0d1a228c2d08bad052611e40018491021a0dcc00a8317109900ce0048d050cba157432c86a701ae3df479a81cf0c0a16844e1818c801300cc004855d0d5e018c6ff4033807a00243578063012a00f400486af0a6e018c06b855d01c600cc34286d30a5a3cd488f8639018d00ce7be80090d5e018c01980cc81c7002435780630d060622069c9df1c7e27da063c33d057242b465586991f7e006c7b68fd701c50256063865e807b15743d786850a6e14b46a780090d5e018c01e90ad204e32ac23c8002807b0024072855d0dbe035c3d786851e6a073c88f85370a5a102c6a786af0a1e06641cd816f241e0bcc0098029031e006c0b180950f2a00f204ac5370aba1a1433d86af0a3e387472b403d8ad60dcc14b86991a36082423486311eda40fc75d8e39025a1ddc37d819b01a6232404a803d1e89066e2ef8ec2831f002429b855d0f5e1a1429686831a9e1abc031818f215906662ae80090dbe1ebc3428f35039e14dc29686af072e2292096c5550aa6104c25491c880c7157429b84ab0962018a072c12d00121abc28f855d0a6e066425f81890d0a19ec79a8e1d01ca1b7c0e7835120a1039600486af033214dc2ae84bf1bfe147c096813501d6035c657865f05ea12440724199825a002435781990f5e12c40c441998d5e157429b86850a5a063690e8d1a831300cc32f87ae825b002428f86af0aba14dc09686850cf614b479a84ab03223874261418398da05b66698435199904b600480330aba204a004cf7d0aba14dc004812d03123cd4298868500660a44038412d8a6e157400480eb01ae04b466087430d0a3b6a096c009028e14dc2ae80eb025a05b434286830a5a3cd40c18589101e0e5c36f858b0f7632ac365921d1cde18cc39e4183826200220b6c0090262156a0a3c5370aba3df42858952801f2e8c59189f91f7629a2004c00f01ae157429b8009126e1b7436f86850c9e14b479a844b223e071415c81471eda1a64104816d0c663f5a0b6c323162a18fa0a3c9370679038e104832303d22c0a004c00f1efa157429b8009042a22ac25d85890a163a3c09d83ec8013072400780e305e60e5c3d786851e6a447c29b855d0a5a102c6a7800f01ae07e4380814702721a6410486310011051e0a385871589058e23a87e8828f006c3188dfd0119038e29b855d0f5e1a14296840b1a9e3df40668aab114a34b409d801b0c623cfa007c0d70aba14dc00780e3127e0da495986df05d6035c2ae853703f207cc7f2814681c748dc07141478a6214b412686850dba0c541a8893e801f1a4c0ec80d70aba14dc00788770a6214b42c3814d038a1a1434684d70dba181446f816906a22cb45d486990a1604f409d81831dfe170c45f87a8801f035c2ae8537001e353c3d786df08161a1479a911f0d32051c0b1898f101e0d44747893f02d9060e6cd8bb314f2060c4c9416d84123afc12b86390bae44e20b1c1f90d32032c1cb87010052118c5d48373067a32fc0b1414783f204ec2c4880f072e1c040099200801f12dc32f80d70aba14dc31680330d0a1a0c34c840b1e6a447c007893f067a058c2c38cab028e093a0b1c5890276120431c8baa801f12dc01986851e6a157431686830d0e0bd417b858b001e118c716802902c61eec0fc870082c7005c01492651b21003e06b855d0a6e2ea4323818d06e605b40b1800f031f32ac493400f8aba14dc2c48e8f0276003a0b1cf3d07ca1742007cf7d0aba14dc00783ff13423a342e387a881af07f406b81630aba063c3c086de831f063c28f80d702c615747be89330f02214449b83bf0d0a3cd40cc80c705ea09fc31c8c030f4d06662ae80d71efa24cc32f418f82c643e206bc1630aba190429b80cb0192063c35784ab097e12c406b824c831f349c06480cb02c61574320853703f6093425584b70522162436f86851db60ebc1d8802716ba04ec60189cc82c71574320853706da24fc0cc81630336067c296818f019212ac25b816f0d5e1b7c0138013048e0ec45e0877f0585063e0b18f7d033e06720b1c1990aba3df43cc8163031e0e4c066853708be2eda0cfc537177603120cec5370aba19040cc819b0a5a0db4231802902de1c040fa89330705))))) (q (q (q (ReplayFast.packedGroup 6 0x284581812520e62bea083c6990411031e1de81fd0d4e07cc00086a30d2a031c83582091ef602842a38184818f1a9c35181f30002065c1de81d9020e1a540ca80c70492293c4ef8229149e0ccc0fb8124832f0ef40ec86a703e6041c34a86a3032a031c30b800104921a5427c86aa818f1a8c353820903ce065c68380c683cf341c58741978d4e1a8c10489171a4228d20cac1f3032a079c1044195800206141248aff1fbe2bba0c2c0bf1605041e35381970c36041c0ca8185185506560ec86a7032a079e61281e70ae1065632486a30d4e0652083c1970c361a9c6838107030a310a083c1971a0e018c35186a70d06192431c8fbd020e08846388b0e832f1a8c3538209030a19240cac639020f000435386830b96065c73b81070da206520cbd21f085206568ca85db22f5061635186a71eda18cc0c291951cee487a0c3c6a30d4e1a0c61d41858d461a9c7b68633232a1b4408341559d8e349c066412b900e02aa072ca8701631dd4604409f895e3b72047c003188900ce1b6803280fb4aa433182690ccd01ee18d80e480f303e405840779506256c04789d080eb105420e806880ab1a6402a824d102a20f403c8d210fdd015603c80750fba01d402a807904ee1fe203ac07500ee0884114822b00fa1e244158f41069220044ac4077860201dc03d82a080ab01e402a824d0f42097c3d64079813e015403c807702561f1c412818711b904ae03c807d1fb2146c26a88d8813f027c02a824d00061e9440a818500c5027e126807900ee027c0958187110904ae04f81850256027c0018c9f00c104ae0018853013e09340c2883c813f015403a809f0f561a443de82a5105e14e43db87c311421ec204fc055013e20143d2409f813e000c4028062813f06141268805102901d6478805504fe1f5a02ac05510ba015441b80551a42203402a807d00f624f47fe892f079640944694055849a09d402a830500f201ec04f805500ea05546a1812b1ff105563518240813f01d414789370c5a073c1cd407580aa1a8c03c807d00f601d41208ff680eb015403a8691032a065c14040758d4601f403b807b04823a0202ac07d00ee01ec03a809f00aa092c0aa8e8119ee24dc3168c07004e0a520aacea70496027c03a869104a6350c3518f5f126e05547ca42538496015404f884b1a9d092e02a809f00ea01e403b807b049607440eb8cf71c66212c929424b813e015403a8be70d461a4467b926122a20b1c013868f0ad201dc03e807b1d02032c25e84b90b52092c1a44055947a01d403b807d04a601ec740828919ee01540b0809f1cd9094e04f8ea8849733141298e70813f0dc4348824a80eb0dc4348824b00ea01e403d809f050621c48218824850701e403e8fd8813f01e403d88692086207a03ac283013e1a4403a807900fa01ec1488ea91fee0ac4142816306923a8c81288cc850b01d43488283052201e403e807b050a242c32289288523026c1b8853b1566218400e82b30aca0d84145c39701990a1603c807d00f63ff44748fd9121d0a0e0cb83710d220a0615286ce84eb0a041b8827485030934140881504be1f72140c50b04ea0dac141880510d2218c43684f305021a940ae86b910e618241f89158850720143f3428186d6218c436807900ee0d246e084171d66065480a425f80ee01ec3ce424d849a337412f4275854a24ea12fc27504be1f5a13fc83704ef01e403b818684eb20dc13b824d0a7e0dbc03a82a5191e1de434087fc849b01e403e824d04ea09fc48a8fd911e109fe03a833b04fe2094456880510e109fe03c807d1fb2476446c4275849a241c47c84d500f201f428d424d849a097441b827504ef201443e427586ce0e44293825f0fae05a4770891b111e13441b0425f906e01e403b818711e1097683a84ef0d460cec69f86ba849b01e403b892300c609343e5818700c10936348836f04970a9474142478a720312118c79b0cd505f60be8062844f35dc536825b04ba36b2112d2e1059907fe75f81ff07422d8a0ffcebf07423d544fb41ed83da07fa111c1cb15a1086679d87850589078e1168229142101160f180451529078e11681e2842b3a64413420f890e1322105c4f324b5081e6c685d9087e10e4871420388c635d20fac0bf03e729943c283ba83df28dc4ac41e98b56231a0f3ca0b0c524104280806883c708a451241df861225fa0eec5ed03a710646a741c985d63e4a0e3d27f25022c020e2c5b31dad07061818ae2837f3d5c6dd41bd84b635c20ddc96512c222844b141b99b12366a0d8d2a9001106ae956817b256106a649c83a0833f0dc43648d9c81c305a4070419d9bce0d3a0cdc4f71a75066607f822d066504360868f40831f0e8495482f9044233d4162418d8a82069c223911f1be9055e33f815681d306d407441898006261a0b1c5a31f09057e1b88de282ab073c3f941478abe0f02098c33b0a160a12096c62f0c4d0436317857b07fa027493240eb96b60c1c50440e586d60d72050c8351625025619d823a80e30cec3ef406381c62a9406386a701ca01c45518959012a29f430f8062812b02540508aa312b2018441d8a708143031c32580e3154a1a640508aa881c7184c07140e58d322aa2071cf1312b1035e18c914c818f0254331895910ce2aa44e4864f0ca22a941a5885b154502563158a7080e3168c1a5862f0c92) (ReplayFast.packedGroup 6 0x2142140cf1908cd05ae2b3816b1a4909fe34e8f0081e703cc1ad852081472cd47c7801501460892137c4fd1819093e12e824f16f508c6118857484bb041c83a825d0a163092127cdcb00d1066e0cd8b6f049e2d3a0cdc19b0d322dca0cdc19b16da296468c8ac283371a945a7862b04de01840cd8b6684df18bc35287d0843b15ac10e886514b22d3c3ba8b6d0c5e2dbc127ca3716e108762778061169e1a8c3158d3a84370cbc33b84e0836b339c52040e9836a0b54074873704dd075629e80ce81e31a4c77d403f83aa00fc07841d58c920db434092350d16093c343868d0d2e0754247821d059507569218eff065503c63458c3a807f1924763836d1a621a1c340868d007e09fc140821b06aa390407882231d2d03c60b1868b0c92093c140821b13b60d6c19486871c821a343408ec7007e09fc32d836d24c634c41ce80f11316208472481d50ac60a0c42f8b9c850706bc14b8179034604dc48f8ded1d7a1f5483242818c921a2c127868d0d023b1c01f827f0cb60db493181631a6248d434382c50066262c4108e6b10a207542b181a1173909fe1b68d310d161a1c36d86070db20d541ca84b91e41015602a939e84ef015493b427580aa1e42138c0550dc509be02a870a84bf01543824253a2da171c84d42198ac21452105c707043107c61ac88ea83c3498c26192910ba5061e0e781d1126d035e35b8d9a816b1a8c69185630b221adc3e8408b8116056466e80e51b962e0a045ccdd0a1605746c48f7903c207c404580b501ae05646ac8a2d1a422a7a06bccdd011602d4285815d02b22c2420b825301ad022e35187d10c12142c0ae808b02b2082c5638b090612105c0c3825389e62bc2105c1590a1605747bc820b170a092420b90f309e62da2105cd510a1605747bc81590396105c1248309218107c657e8c1d0fee307a0f0c50b02ba362466e831925a235447e981e117fa2a4457e8c9f133d07860f08f7902b207c427981cb15e2105c73d41f18a163de40ac81cb082e43cc0ac824914962bc44b380ff04150786449882c83972a7c58489ab193e302a0c3c935229d03962d680e50eea056462a8958816302c43518159150e29741be881d00c502c60ac861d0b5a02c411683f10b7505fe7ea8eae82b3037c3148326828b15cc0ec866705f23aba06fc0df179104ae309866882431fdc4ac40df94de006c56b80df178a18bc1a5865b0166348432489fe81bf1fdc5e340b586060c244f6404786d624ea017c05525aa3a84900929124c6011c84e91731e6600bc8ca80df22fa129405a86fd0e6a04848c9812902763ec471c90571dfa037427580d1051a23240f0914322720a5c1ce82cf062104861e284dd08620cc43868fb10242415a06fd201002e47ec8c6402fa402005c017841922f900be94892d524c648040098017008e037c0178f3322e64274661918d0256464c09d8f030afa068c2a08e61139e074436592610a521262095c4dd086229ac11489fb123a006a06fcf3322e63a840bc8efd02fe04ec09081cb2012464c7d8817106a6143c8c3846b083245f421884e91c2500be9008017025600bc919917c805f48040238f3324c645cc017801325aa3a841e2814520ae034406f900903a205c41a9850f230e127c2358b2708a9037e02a92d51d42480400a926322e6011c799918d028a415c06883c52522427401780df030e464c0948f031f6211a404986f902b24d0c8b492810001061e27784310d821a644c9414582763ddc8c9412b895e463205ac75f2512238c8c98129016a3ec205dc959045a313204fc6a70d460824309824906da094c07380a10d0e23d472180bb0da231ac0a2809f093a0ee4156895b00ce40f473c81811e3902ee3438e43050e0db412986a70dbe197c6c386a30d4e18e4882409f849a0db412986a301ce1a9c09582090492184c34386df04be05140f880bb11ea027c0c38633220902ee126836d0d4e1a8c1048249028a039c05082530772184c0f8826f055e0ab417c86df0d06382448682710fee2c444dd8c4d004e39bc05d426f8d4e1a8c1048683121a1fdc62680cf049e39ac01941f185f20884137414586da039c35182530d4e082430983bf03fa07c47768e770c72444487b86510289097e1b6830f1de22e6a129c0e70d4e19ec3428785007e3cb41df80cb0dbe07f490f424d8d4e1a8c10486130d0e0cf405f8a651e763cb476b863922d20dfc8cb424b92da34844a8422b960634845144203961a34845184197a5a605341af818b93c6348455e40c78d461a9c1048a9b031625b42d889b7030e0884063418b8d4615ac0c58e4f166d062e6348e591675039e35180030a1a1a1411585650dbe12dc29a911f0cf6032c01f8d8704961b240cb818b04061a8c34c80a10006091c341824d01ce498c00186a317be4a4468440e78286039c7378bde849b04e41dc90bc8457092c364867b032e091c0c582030142000c353812b04560efc59a8139027a130412c90bc84971a6433d8197048e000c35180cf17bd08ae187865f019a159c36f418b8d4e04ac3428f1f111e0c3c41085650315080e00181f38d46247a0d8c1b100c5065e34c86a70d4608240cb8fc683cf1fdc5274197841219440cacb1b12b2348451f40c798e2049419940a1818e000c35381f3077a1a8c0fb80010d32082412480a0830b499460182028143)) (q (ReplayFast.packedGroup 6 0x65e01f884300c5059601f801b02ca3eec7e380711409059600d803f0c9e19441a58a051f7629d2075c649003501ee36586c9007e006c49f8697156a294469089e0807f1a6453c801b032e264c01f8b5b00f60dc432480eb165e26440c740eb807e2d6c03d8165174a2f740758e2f100208242d1846d11ce0f8430489b081d7065c4c9807b0a7605a40758bd115c2247c71188870ae903ae0cb89931aa201ee01f80eb141208a40cb8993007e2d6c954928705462cbc1ba827300f60cb20b2c197132600fc5ad88bb03722cbc00d83cb141203ac94392cb06ea07640b280f904520cca0b2c36b0a8206b40d38f97010e05943ce82a904e608847db860e8373065c4c9801b0796070a021c2731d4500fe5708a79007e264c64f8bb2807f006c01f8b2f00860c141e581d5008600fc5978305037214ec3fa41d5807e2cbc5e48e2f09a6133c5d9403f86de29e40e18bdd00361a4c1e5864900fa4aa43288221041200fc70186a70b463a0c92183b483874ec4504404397ba010c597853f14f2006c0678fbb1411010e1c8853f1176297c00d80cf0016010a0dcc1c30d1a22ec0dc816910aa030c25a816b0199070e0dc816910dd06e653c8993032f065c07f8bb2832f29e47118ae0831741d40aac4ef1a75034e04a86090d4641d42778d3b00c102ee3ba8958814f0da480c409f80c6455c00440679222145a02cc24912ad002e03380590d461a6435382090016034c04f80031536055434a801b24163db40538389017612fc7c68781032e105c0c5857d0dbe193c2f04197960630c424a8c2c831713cc1f140bb813e016405383890a7a1a9c34c800b0d463db4905801b00ce082405d87490f2e08e4792822a817707f42c740a78d32002c00d86a30d4e08240698155054e029c30685b4814f491c61640678d461a6405340598d32002c04f80030d462a6c35382090d2a19ec02c8a4f155e25645338067015e244c4e8818b0a7a192c41780ba8317268c41840598d320824069818b00b22c5a0c5c6990412062c18e87e28317182c78983228017027c35186a70412002c0c5819703ce027c5d486a30d4e08243fb89df1aa20da45df92b11579065e3518323147e0e24126418b8016027c351815503160c8c4ac8a3f063a35449db89ba83171a8c04f86a704121fdc0018b0d116e2bb2005c6a30d4e08240058121149d002e04f80030d461a9c1048d2106462c3432888b715da2ea40058acf12261844570400b8d461dcc1b3896d00162af20aac6a302aa061634c8a8f15f6348450f41558d32027c0aa80030d4e1a8c1048c0d030a07545f288b718350616351824d15f505563518699151e2bec68c8c16813f1a6404f40e3806e3aba06bc0371b9d034e2cb859b1899031e2a392a70f82496a05dce5114a5027e04f86a3014f1a9c0718208813f1a8c353820903e6029c05d80c718522c4c6908a3901a6002404f8c491dc2166c5ff8c3881a71a8c6148b131a4228e432484cd0d064aa466f84de818f02ec35186a7041207cc063822b099a393412580d3031609fc2cd819481a71a8c1158687067e3b841b582030a8e034c19e8ebf0632065c36a913681a70cfc351822b0d0e0e440cb40c781761a8c353820903e6031c309821b1e263d4a063c0a7018e02ec35186a7041207cc0558d5b0d462fec3518c311c4e22840ac40c78176029c35186a7041207cc063822b099a393412583050ee607fc069837f0255031e05d80a703e61a8c33d83cb01ae0934123809f018d035e5818aa712d902ee35186a70412306c055c6511f8d029e3ba80a701561a8c58b867b1a4228ec4e7809f849a0e4404f40ab8d462f7a053c6a30d4e082458b8695168e092430985e301764aa2051c4f51f5502863f28d46806f008434c83911faa201c01b81550412028436d864f1f8d02861c8803706ce039a01bc391100e0d9c0fb81fd1faa008434c80370d0e1a9c722820915d2033473b8d87014204f409c80a307522f74717880081471a9c31c40378722201c1b38e410db6339411140218d46147483a813b03ee035c01080ab0d46095c065894506da029c4c58393269241d4051857f173608ec01b87490372070c2e381851b360f7414a4257804202ac83a80a30afe07dc06b823b0372348c3518691140603341d585650a861b3c2e281c38d463de4055898b1399035e83a86b70129023606b808c8373006c051803720ea00843a4833b0521028e010828d014624dc1d790750276353c0e181b90035028e6a780211bfe12ec7538937075e0a3411d9075027618b412b81c325660eac34880a30d9e17144e640a38d9207dc05180a71b360a564c4800e851b24dc1d7823b20ea04ec010862d04ae4acc65b86348043348c76380211a9e24dc32d83ab25660a32149cdb92265008676386a320ea008493f802309f60a4c36d834b075e08ec2fa813b1f5e3f0c6cd42939d8e008493f80231a462aea010d0750afe348c149925318a6130455d86a320ea1a4401180110042209c195823b0fbe106c2f6813b1b090a4e83a857f1d8e348c35183ab25660ebc1468f670476179c3ef801b20ea1324148c13b1ba90a360668e890f0103d671a915101e907b636e84bd0db5076e0fd853f105203241ca81ed1c560a0c33d81da850f1d1c763839117a6201c4aa428385062082142c7471d8e1a9c2d082838ac6) (q (ReplayFast.packedGroup 6 0x3ce00293aa81cb001491a40d3800a084205fc005240d02860029208813300143674095800a1a3a045c539004501ae002861880470264035802301162e02011c09900d6066c007856b09fa02842648e470ade15ac04c8095004615143518a3d0c090286002800f013201ac04a8ac716ea02fc5c284170d463dcc0508e7a817f02fc04a809900d62b1c0118a5d1a4227b41e5809c817f026403580e517050266079809501a6026405f412189d645da05fc0bf001e228457e4099829e048404a802306de0cec04c87df04b9048605f800f07d611a404a8401067604820a7c0bf02572284007412181e602fc23484c922d90436706800e81e702540988022817f02540118131004602fc3b9809500460dbc0728a9d160e07dc19d8471031903ae6cd800e817f003c04a907509de2f846b28bed09922b9c3158cf1141a192444b808504aa2fbc05f82490d6e4412058c611001d022e04580958d32056404a8bf1181a22846104095953630845868005012a2cfc011861914622a8435080b1170e1dcc61e8495188102c60a78c40812b0014011827d1be630f2011c1590d32025461089ad0046303454d84f31c99008e34c802301162a8204ac08b0045020e1f8800e80470254058802301060394619408380c631c469082211456058c61b87f71869008e04a8083004601ac52e821d01fe41cc5ba40b18106008c5638d411609025601180830d322e1c61c815904de23ba041c02312f601ae6e58158809b00140ad402380461a645508b0d135a327c606403f80161dea011d0750a16003c1ce833b004602c454e87df03de2a7a011c33b0d461dec07280d300461f7c4d48e591679008e0e580050d46028419d86a30ef6034c05f89671cb22ada002c03f00461b1c361804d1a660012026d291007d001601f92d5007e0134099813f00d6003c34c86c50d8e1a440d68083000a03cc6498c73194a060470c866c800b008c63c8c7b053e0012041c00f0d22287c4728c8309e628a2035c04d027200fa026c6930d220bf201fc03f0d261a44086804d18b6025431d8c6c809b1a4c348826d04c218ec658403f80461a4c348803f0c663db412c8c6d197a01ac01186930d8e1b0c1068082807f03ac026803f0bea3352075c03f18ce00fc667804d007e03ac2f78cd481d704342ea803f01d6008c6008cd71c363322075c0eb04ce328a086c03f004632ea079c6930d22006a026c023009a00fc65d404d84da0132075c05710fd0136633803f81d600fc026802304da09ac64d40eb809a008c62e803f04d23162026c03f00461a4c348804c81bf0a5c016406b84ce329a01fc03f00d50256011826504c63172041cb0b047101ae007903101d61a4c2568a8b246500fe02b80230d261b1c361823915163a9420484890449008e04186930d2218ec011803f19d631b2011c03f0cfa19ec01190311bf63ba4636402380d6008c349867b0d2218dc66a8893096221d4968828325f501ae01f800f0d261a4403586371eda31b49319201199a005c2158cd30862336409f8cc280d740c401f86930cfa19ec34885ff106601ac1a18c6c80d7480400b8ee6807f01ac04a84ad098601ac04a90310d22003c213810d01e614347c68023050a00fa04ad0310d261a441a18cd480d701ac667806b001e1a4c348843b0c763352035c06b001e1b1434986c70d221b0c81880df0802122423480950106334c661843919b214342be85870ad604dc66d8c99203a29ca06fc06b01be05b2086c443087e3332079cccb08823362075c18301bf037c1c28c6281bf10cc21d8c60812b31dc63a843b18a1020e34986910685008e0088083004601fc482936080e32ebc67c403f8cf60c5c174821e8043139c19c401b8d321e5a007c00f004200fc06f86a300362d5c3e883090c1201a401f401b801e337401f400f807e006c351800f00e231f4668834b0c5e17ec5b54071804201c45ab830900422f34421803e80e300fc010907509de037c5e6833b012a01c4304836d0461037e01f801b001e0432038c03f003600840388a7515ba348450240998baa07d203dc047060901a66ab83a08043008401f806900f62afc4ea928706ea494c327812a80f70084034803f00f6184c04c8dab137d02663fb816480f701ec52a40698042006c03483cb1aa2356c0ac80df013200fc35183090fee06a45e740df807e1a8c55f8ad9014f0c240d44099969a22dc5ac40698baa008403480990fee2d6204cc03f0d46175400786910fee3a44090925506ea494c5d88099193e25ba04cc82f06d2280c05382f119ca03cc1b04069807e1a8c5218abf15a6257c184806915b2000c72c8ab506d233941d08375140501a64af8d41157d008601f90750a1601a4007803f06de31fc00d8773004217547bc833b00023b6412482f910862b62034c03f0baa3de40348a4304920262034c03f0d2e175401f8f790676034c05f895f1cb22ad2007c06912b201a436586c9007e006c49f800f0c9e19441a58a74801f01a40078a5511e626fa034c00f00d2006c36586c9127e2afc03dcd2113c901a601f8aeb0d961b2400d893f001e00fc0e08a070c8e27e435483a110860dd4500893700061514034932d01bd003e075800f00f62b7c0b2cd21140d01ee4ac800f80f60cfc364803f0036033c323800f02ca26fc1818197000601c40ac88b714e9) (ReplayFast.packedGroup 6 0x1a8c2b5800f00a63de402b80591922498c51793630c6a16fc2e1807b01ea2e9c120811700ce315c8ee825709e6066a033cb2b0182047c1278651144d01660029215009e004401392531a9e158c00780531ef2015c43290750d460164033863480b3001490a804f0022009c9298d4f001e014c7bc80570a7a15e4201804b00b1019e2df85c301e202644598373069a21e404a40599a9e158c013820280af04e42c08f99044d014e008815d1bfa003c3fd801124c6353c2b18117000a41d40ae9253004e013c45981d90b0235dc6f289bc804f00444328167079e074a008c011009e219483a8005001e009c92992370ed634740de402780a6009c432800500ae016436b85ed0b1a18d4364811880b312b400286a31a9e3dcc8fd8231044a158c0ae8025069a0e5c33780be80af003c90a9363009e004400186a300ae06f493f8a0f0305015e0078011242a4d8c02782f30379014e013800f0022013c4329215000a1a8c69192d70b021b746a7876b114e06f2013c01110ca485435180b5024609f42b08419044a3474012828b24a5004643286a300223dcc0ee801700e5004690a8139242a000c01392010266003c96a81270022004c00b805300ae068c002800300ce36bc3d984c300fe2ea405b805880ff1b2c68940678af23da40894059800a41d4007804f10ca182435189531b5e14542618ba900b2252c3ba894080b30c6462b91dd011a066c1f8897e80af000c35181871f5206245ec817080a705e423e818702e1009e027807f242a21940029075004e26f42c98a7b0a7e16442a280570006014c7d28609004604cc04b814d1b56019a013ca7b0b2614fc2c8854500ae000c0298027000a3e9490a802302ba2874007813304c6025c0a6806710ca182483a82291b5606d2029c027000a000c0118997014202dc0ae8a1d001e014c131822900b206ea050c04f00fd015e0028ae50b2614fc53d8fa5242a02d40278fa90266015c04b8111016e01fe03f800e812f11f4007408d863242248508f8309d227aa02bc0030b26164426d8a7b242a02d47d485450a7e1b340028fa515ca013c007813308fa015c05b807fa15e428c21890a680af000c4cb800f000a013c01186a302ba174434585a702ca2874131828100a606ec19082491c42255a029c94f23e2251a027c865242a00143518c0324ca08e42e3804f045609f409c818d1e22164a027c04f000a219411c800f20ea0c642e385c502ba499460180030d464a4408e819d00a602fc0fa80a112761b747a88171202649ac7038207060625344a14053a52200149328c03275e000c35186cd12a6158c3958117028648940f7404f800a000c351804f12f20932002c08d0a1641d490a886500ae001403f809701e50016046850b10ca00143bf81511a9e494c0eb800300ae1cac351826f24d6158408b80d300a6050a069c23d01a6055c31a400580ae05446a785790ac2142c432808d00061a8c32485c702b600140a880571a9e1584261415180ae02342858865000605442bc81b90c92171c0ad84b10d46130c002c005093106e6046877f1516000c35181b9244a088a0dcc08d0a16485443281510ac61dfc08b828d04de41d406d41518a160a342c68865242a1a8c36e9363011a0544545877f1f4e18d41aa8f1103710546285815d02a10a362858057096202342c085850c5a254c777824382ba197a02bc0570a160234432822b151610641218d4e845705746c440578a1609bc13e808d00ae142c43285c7047a000c351822a850325c48f8897484fb23f4007426fa5220232131d10121ce10c48784219822e036a101c00f14f623f49218db71cfd023604681c90a1641d418b41a584963bfc67d408d8d46338c04682c304c2058c28588d482c7158c10c408d811a219490a907504c61b2436682c519c6025c05a81630ac2048a0b1c0cd0b6e33fa04bc53f0a7a32cc351858508b215e436e8d4f034a036a046c2630a7e14f436485770b0618b40b1800f1966000c3518f73012e0234028840104de368a0b1c2630b0614fc29e8cb300061d1c0b184010405098e285826284df1adc4e64203801e1a8c046820304de0892101c00f011a362435181c304fa080c35b85f5139909f632f85ed0bf61d4a131cce30d46254c2b185610a2a098c31284c31921098e67180030d46254c2b18561019a09bc131800e84df0da46724263a5aa338c4a9856110ca41d43518f7f044a098c807822684c7338c35189530ac2089443290751efe4b540dec2071af22cac6d38dc7086206f2130c6c91dbd048e0918d4e823f37e421c8d671a6e352c67e84e9023d095e52d82570eea2de212bcb7d04ae0976315800e84af095c331864f0ca20d2c1274079a5524ac4110807884af1a645bf42558006008a002c005050103d600280f4849b00146f7424b800a2e82123c005048d04be002812e8463001456d422b800a11da112c005068d025e00280968447001464a421f800a3c3a10ec0050a09084e002922c842300141094209800a1de2101c005176907fe0028b5483eb00148f340c5800a03120f9c005124907be00288ca83cf00144e741d5800a275a0e5c0051185070e002872c838300142fb41b9800a17920cbc005139506360028f6e830700147e0416d800a106a0b2c00513d1056e002882e82b300147d9414f800a212205cc0050171)))) (q (q (ReplayFast.packedGroup 6 0x47405780e19a8202d2057c369000607ac02c8113118a03e40b38eb124b501660118369000607ac03181671d62389a001c003023600740a181cb08d9000e05786a70286000c031807d06d20644225844f00463ac402c811d11de02d41ef88550a760384346815b05660a240f9810b108102be03e811b020e02bc7894003823600740a1807d000602bc40581128007050c03e80030046113c08d801d047e01f40a18003004621140b385452659046e10f81070236193c353878b032b0654086411b843e041c324814300fa0da411180630006026414387470046119408e8195089e47b419e925504e644c41ba92d10235088e10f81070d4e088c0a2ce410a8a0512111c1950ccd04ae0a181670256044a10fc0ab00f908666d48116841f01f4107864f0ca2041c35386db022e0dd43dc420f8606199a103ceb10add08160be81e900c5080e6a0819c82d7388c0a8405986ce05ac1c8805883eb03fc0ab41ef863e0c7406c41eb8c9607d20f4c6991fc5007634c801c80ef1a6403b41258d3204920bec69902f9052634c814880331a6400c41e58d322392082c6990209077634c8bbe83b71a645de41d78d32291a0e9c6991e9d072e34c89a2837b1a644cc41bb8d323b220dcc6991a55067634c889a832f1a646a241958d3218820c8c6991071063634c87d883131a6460241838d322c0a0bfc699167505c634c8c2882cf1a6454c41658d322c820b1c699171d055e34c8be482a31a64576414b8d32284a0a1c699150504e634c8bea82671a645b241318d322fd2097c69911a1049e34c899482471a644da411f8d32254208ec69914cd046634c8a52822f1a6452741138d322a3a088c699159d03f634c8afa81eb1a6450f40ef8d3228e2074c69913ed039e34c8b1281bf1a6459940db8d32278a06cc6991579035634c8b3681a71a644ef40c38d32260a060c69912ed02fe34c8a2881771a644e840b58d32256a056c699134d028634c896c812f1a644ce40958d3223b200fc699003e37cc00e407d8d32256403e89bb1636327c60d407d8d32002c04a8c4912b2025c5a5807d0c9e1b642a280ad0add025e04b80958142354404a40a18d32065204bc6990016312404b8b970722390436d85450c9e051204bc6991892002c05340958d3202ec00e408f81b203a2046c303061227ca03fc30913a501ce10f802280e3112c02bc52d0045014e1f5800e806304c4029806b006200ee34c82a68063014c0358401026207ec29f856b052e05e41ce83430c7641840f280e50e661bec02b8ead01a2024401d8031214a4a446eb4057a5aa03cc15e8dd7214a099c8a340538a7e033a027c4f3001d00b63648939031d0076616801d17ee04ac60b401d803a01ac039401d803a013c4db8053168e0134016401d80ae01c400e89b7155e305c033c0ff0435015e0278aaf1726015c033830504a22c5a033caaf136e305c07f8e4a80af008c0278aaf168e015c4db8e9f1bc2305a02bcb47155e01e4039404f80e624c41b6804f0722015c123816b00b300dc0338eae80af013c0118aaf182e133c2698ecd03962c5c64f89b6809f2d1c0278c4500fe26dc029caaf1cb2305a027cb47155e15ac005807d0c9e013c36c401d803a2d1c0298b9300ae0dec0478003185a2abc0bc8c1700e24ac407c80d51b9a016202bc53b00a62e4c557801d168e0c7c1d092a9074607641a28a4905320dc451d401d80a62e4c001853b02d20dac182808d06ea015c00e8e010bd1015e0468399072e24c402b408d92620dac00181691daa0d843468f231236223c02bc5650199014e0398053011a07dc7f98aaf00ae2d1a046c16903ee29da029caaf126207dc0468095168e05a448d8855018612d42dc80cd00a605fa04ac53b03ee0dbc005807d064a2922046c07f188a0dbc4988685182e30b4038856f24b6151407c8d3b0db207ac55d8f6c80ff24c41b7800b041201fc408856112a901fe3cc836f001608245db881103b6033203dcf97004501ce5578a3b1a422c5a033c82101ce07b202ccaaf2562040407e84cd0a762e4c18f892d01be28ec2228ff305b22fdc0a6856f13720cb426f90430a9a0de410283e704ed015e07c92b080a705a4210889e809f01c444e40479a0e3a7c2ba40298c9614f40724027841e0262012c051049500460cb8406800b142c3519075242a2194008800500520f4c1ea802724c60094023853f0af2217c09780da808f00944328011004e498c00286a3032e00a43d981170286217c02385c3173d00960138005004a16042c28952804f003c0088005004a48540298139016a009c3518197009e2194091856103d203341cb92530ed6089a029c0050052005c90a9075002202d408b8c9110ca217c90080da800b009c008921500ae324405a800514f6100c0258202800b014c02b800520ea485400788650ed60c64013804f0272089a02bc05300221a8c25880570b021614261862d11aa121c1218dc280af004443286a300ae158c02c811710f203bc6fe85bf0129016602980570dae0044432800524c6003c3b590750632009c02786a302861fec72a85bf0b862ea4078819102c605e46bc8b2b018227ac21c8f6b1afe365469e92e91b49015e008926310ca485483a86a30dba052c2c683990a7a490c72a821880a7353c2b19253004e004402788650c12485483a80050006) (q (ReplayFast.packedGroup 6 0x49a078c6d90cb62142072c025256103863538106817f083c05d402f82263ac4017409581c2047201ec029029200f40a1811d0502065c2a28104807b052400580290d9200f400e80bf00fa04cc0ce844f1002041c2d1874701e2072c19e8f2e807b0c74014803d012a4edc0934095807a0fcc0a48e2500f900f618e814900521b343648097033602540ab803d18e20cbc0f28221046603ec03e8d2f0b32113c9da874504e60fa418582ca817f31c411080291c461b2403e80bf02ae113c40081070183279c9e440bf81fe049c0298e24814f048c2a2809f89fe15ba016c0c101fe0352014c53f001600a40cd80a700c100a60ad802d013e00a2016c53f0d9203942a086cd0286037c0998131001600b42a081430d92039406f81db255102f602980bc813f151400586dd06ea14fc0ad86c901ca1b3404f80bf0a8e058c004818f00c502fe36480e50d9a059c0bf818f04ad027e05f854702c6027c0d880ef05320e8205fc257250e02fa082d1f100f9007e040801e81cb02041b58209060902060018081019b1dd400e40bd842a471204dc44f0c7e47b4339867504e64794196814d04420d8496685488103192404080e502b6002c0828e4081030cf405e836b024a0414040864900fa03340648f9f058a0b34139809b021e3a8c083410f87961a9c7018abb25e63222066c649024a041405e810f0796072c1b5808104121314066816102370a448c0410f86d608247918397058a046c17586870dc102f6092836b0c9208241e5807d000602f406581cb04420cf46388151089e32e205ec2350c920f2c1b58209062e0cf493f84c925220a4a040c649010202f475a8d25062d04161b58649020a0f84104807d079638940ab81b9238904161e5836b021e0e440718037001623040f680a9104219840828e02821f01f4087844f028e0566043846e828f043c1e582a106d61924104833d028d043e1e5807d021e04cc32881070b46279c4d8414793122704145412586d6056c49f410f84ba0f2c3ed813301c60be43354105871e074408782ab06c1006e00e801b020e2434044401b803a041c7b6801b20fd02a600586da814b013c92d40898062098a03bc1ef065d01660508f4901b100a62a5807c804b029466e8077004a02a401481f504c5009601284ef014a337404481e5020a044c02c8166820b3484092408999ba01dc052826301fe06241b6825d03fa19ac17c83bf024a0dd418e86a1066e31c203bc0a519ba02d401284ef00ee049c01481e501124ec406040cf84e21be2044ccdd06ce2ea40824077812e02b402cc4cd005f014c26f4025814a337412e80f900b2063405a802f024a033c04480c122ba007403b800b0a7a00941d681ed05050096679800b0d9234240128260811307f404480ed80160a1c7578391061e280a067c0a519ba016404480cf0209022602c80a519ba02d40928d2103c901de06093b103c900be66e81fd179600bc31d80770d9a36bc0f0859280ef051c94892630d924f1202cc0a503fa03e402c87d317964b54457808101da325c0e683671f52051a02cc1fb014a33740fe80f900b218e403b808901520db40678e0324c6052477f8ddd050e490c0ba8ef515e902a60528cdd04ba08b2044ccdd00b218e40fd81fd175229ec044828480ef01640fd81fd01f2171c03b853d00524a442c68c030efa213a03bc221014a33740928159030203fc131814300ee02a40298eab0dd63a2a0c0c0a5024a31c40894159814a0c0c0ac81e480b3029466e812503fe01640accc7104c501660ff8181014a337409281fb04ba07f40f28c0324ca0c0c0ac8059015244fc7568d211d82137408941598a7a2ea4323858d02b20d9c79e8f4b1d2907fe0528cdd03f6097411081ff045b3b2c0f241ff80fa029401480cf04c63ef40a480ff0b46055c45b810683f7029466e801d03f6006c1168262805f00bc5e541fb814a337400e863b024a060411c8d1904c5060612e81fd01f240a40bd81811fce399496a829a814b03e414e803103f614fc1b78d630b1e28540ff800d091a04fc0528f9d002a0a5435b86eb1bba1d4a14ac53f03f60a7407c8d6306de069c29f81fb0b1e00c40ff848d014a005c00a8f9d142a0dbc006813f145e409c37584c323f6297c25890e50c9a0a542e788450c710a7614f829c854312d40e5429f80620a8214ac295053d0a862b08780853b00c40fd836f077e0c4c14e81fe8453044c11480f4853f193403e85bd1b3e36841218e3c853b002c408429ba23e213a006c3c101320af4006429581620d0c2d181068523462c2889004851b34041188364851712bc1db428184c602ec943837504df002c36e4263843204aa103c25500c6151410342198006046405a8219018a022c089800b02a64a9c2a286dd022e0dd49d24219843202d40318d41023908660018119016a0954014815304320472007c411001d092e209800e848f103c0074243886a003a036c06d001d01be037800e846310ec007422b8866003a113c441001d088e20b800e843f13dc007421589fa003a0f9c50f0a8507ae28784da8397143c23241758a1e05d2011c5330045071629a80228323159c011416982d2008a0adc53b0045052629b802282370da40e240b381120852057c0051479017635b80b280b30a5c0a4405580ba0152001c369000607ac0318059048e) (ReplayFast.packedGroup 6 0xdbc1de810b1b1e0502023c00306de01ac1e092fb077a0ba435f931126c235ac66e8e0b03ce2c943518225002203aa021c749104603aa01dd2d513b100de66e8002806b000c83a8005067608ec30480630d460552014c029005a46c2014c029005f089c1158dda805b46fc1218df080533744132826b04da439c85192b5228100963ef80028043000c93f87df0f05007e00186a5017207ac109401d92d2000200dc0630eea26ba00cc22322ed000e0128021022602ec0018019001602fc08c878b003e193c0b380b50036018c75880c70116053c323807d003a427c3e740258042000c00c80c50a820862010c021004a00a40168076804b0094014802f00c2048c64f80e6805f000c03e800b0722015c0a2402580060094010801b01aa02940bf4021863e00841978029000600940f44021805200bc2a2800300320084093856b032e322c04f402180520082017c0030052002c0178021863e0cfc0108229276e010c08f402f8dba0dd49568019067e049c0a98059031a33bc07881068053000c00c87730199000e0ca801900fa000c2cc801d0c8e166c083867500520cb411080c08007000c0178097006a00dc1018060806f00bc12a81970312397407e40358006025c014801906664ac406a82291a820134030402f805e19dc266832f000603fc056402f800600bc07f80ad1cba0772017ce23014a060a014c003023a030c0cd80290cea4eda014c19b04ae04742668e5d0221000e014833f000500a60148019005e00d401b807901d100de01793b1005100d6014802f00fa00d45f18fcb01a500d600c83cb003a1dd4014402f8052059406c802f1a42036a017c251003100a601481190052000e00f80028053047408b8377274a05348ed82730052006453b87ff03b20e92014c11d022e0ddc94380ba80434aa401683328037006429e814f050e191c00d40198256000c9588019000600dc01085450ae607640178097005205ec95683750152193c33382f9077e0db40c24021807600dc01780970032000c01a831f00161b7407e83750d424e94958817b004215ca01dc037005e025c00c8003001615bc2ba85450dba0dd40d5402f8032000c2b58035006e00ec18f800b09e213343b88e4d003a029c36c86dd0c9e0dd403e802f26b2047a01dc157014603ec92d4037807600a40fb8003003200dc1b780350016061427884cd09c2389c2b780f902b615140d3854f0db900ee00c8003006e00d40058113123202ec08b8e270642081c36e807d06ea4d6201bc07d003200d401480370286044c73a80730c92007484f880a806f006401a856b0eea00745cc815b0a8e4cb40518e26806b0064001818902ce04e401b807c805f1924014800306da002c19f86630cce182417c8d5500ca206c1624029803215ac01a8143012a044c0178029017a014c265820700e211b201ac07d006a007401d827a806b000c00c856b00fa00d401b891f063e0cbc07c819b0aea23bc0ec80970052011c07a83710c920b640d6818f029a021c1cf90431ae611ba023d2a9052e08a201bc0bd042a014c2ba856f09c622f42368473248a137c0db80d10a8a0404225844d0ab2132c3bb81c50df605347ed8090806b00f40994019803200dc01a8047006e0064001807d0102041c0b8859b00c209fc01a40818032020401b86a7026219241b6806100060cfc26480530a1a247c0d291ac8103006401b80cd006900de00c803700fa020400e808901360952044c7c9028502060018d510102050c07d92b08103354412a800300fa020408382630b46192440d85d107c23892040c8b704a900de01e81628033000c19f80370032000c03e80810112052c95880f904aa113c0cb81d323ca07e40a6815903450226040825500fa000c13c9043149a0dd402b91ed0c8604bc099845106f21e74965822f26e9020608e825500fa050c2278003067e075c05d8643250e0dd402b403780fa000c01b80631f7603ba02bc64f0ca2038436d4037806e0c0c12a807d008e050c227800304f20cfc29191ed020e193c353874715ee09040e59119075a444a023c0e5000500de0128003256202ea01ac08900c5000e0018035006d010e69080a0806b043417c80e3006900de00180db0232348406c4003800600dc0b2803d8612043201bc003023200dc0128076806f01f400180df006e0db401e80d5003a06f4405403d82fe002449f8e7502b500de08c80d5005a06ec10d400380fa00f4071830f006e000c0838c6f0d0e010c72240038006020406b839101661a9c078878b0c9e2aec0e88191113e09cc8f680fa806f00f400180371c4603f40c180ed20e605f201ec081000601f401e8255028e0814023844b02920204101846d00a6025a023c08104aa0814001800b02a2080c0ce81dd014e31c4110804700ae05840e2404780060c74040809709961f1405684ff020e1dc4922804707c2380a0b0c3690d9206a436e82f906b20b120a8c003029305248398e230305052671180fc807b00f4040800303e60da40a4893f003905262d680cc807b0204001807d007a192400e81470137113c04d414781f605aa04dc23f028d00f61b4807d013200f4227800306d2051c327809a828f002c36c819707dd00f601e8150824f022c0624125a276480c249410fa31a08c46dd41058c96022c24b403d8a7a00f207dc15701fe))) (q (ReplayFast.packedGroup 6 0x28c1614015812200741f080910042035c06a807b002e01ac00a40918016008406b80d500f6017411280d9000a016e2638028802b002c02e8225007e0084277802b002a1c5c029c24d0996137a015c02101b2007c21b8752803f006405284050766070200bc017003a0014264802101b200a41f084ef248a007a011d245001d006e92289a4802f008406b80d5001602840488225274648cc0e1807b0056005c18d80230126151400d80b9013a08da00dc005004213bc00e801b00a6020c45e856f00c5014e9db806311de012a011c02101ae035400580a10122089403d923307b244ec2778005038a008c2a286c90002007400d80c500a6016c0418d9317e50316050809100424e8c06b80d504ba344200dc005004213bc2b7801a804f00142428026812709bc0058357018a026a020c28b0081017606580c900aa024a000c05d0001036609f800081af04f40004087810e000206ac137000100ee01d8000810b02141fe80ba8123196c25c809081a7088c8794029800209f401d80288113024425880b0808312c40484013851a004a018cc9f1a820102003cd41009500060188089000221d400380908113022401840d18c12194c048406181360324058402f809e087c030402d805e00b2067c06d00b7020c029805a801b003408140038392000a04ec09d00050336006867080ff003403f406980d2000a063c00d036903160c38002818700344f540c182ba000a05fc00d03bd02ee0b98002817304b4001405d80ba000a042c085000502be0578002816b00343c740b3801a4d12058cdff000502b600692d0814f003471b40a5801a1c7c00140a3801a3a12050cd890005027e41f80028137003430240978696000a04ac00d1e35024e62980028123353c001408d801a0dca044c50b0005021e35a8002810300344ae407d801a25f203cc00d171501de0068b9080e700345664071801a2b02037c00d0fd501b6006819a80bf00345af405b801a2d8202cc00d12fd015e0068b8880ab00341cd404d801a298a025c00d14c101260068b8c808f00344c040458c5e000a021c00d13a501060068aca807f003418c403b8d6e000a01cc00d13e100de00689ee806b00344fa4033801a2b22012c00d163d0086432800280333de4001400f801a095a000c0030002003c8bb84b90976353a007c019252236ec110840d021e090c0758253190d000600c8035004a10b48bb800101d6171c08740018062008401a8025085a45dc000805f025204d496a813b00663eb47988e9d1e0a414c89980dd007206cc169803b006e091c0078274807700c40948fad0276414c09a8f3125aa3a7400c8049004200041008237052e091475c403784ee092c02a40358042000402f80190062321c545823922da48cc14b917701d60f14094813525aa04ec0248fad1e623a74829823d01ba01044648201019d00860018019041a49fc9408f5c803300648998033037e00840004033801a0c6414b92d500663a72010c00300421f7c00c878522650066001800d006a00843ef909b04d2096c1338037231a00046dd808d042e006201bc00300421f7c84d82f904b6099c0008dbb04b2398a01ac00300421f7c12780b1001a239c12b4021801a426c01080351b76099c70a403580060034018850b025204d496a813b1f5a3cc482980dd020600ec01a8401008a00dc147913b0242462a01bd16d1d3a46044c4811503c629fa01aca33088e012c6fe87830d961c9c7f04021a1360084899803505863cec12d8000806b4b541338dba804300340108e9d25aa06fc95e800080430a5c84d80331b7609ac0df918d000218d42fa82e7004203aa019c00d006204a409a813b062e4af47d68f3120a60ba419a8eb880634854001401f801a00f412b4005800a000a00ec00d007a066a006c00306760032009ce051dc90036001800d0476182400186a3031500360018005001a004c00f89b28027000c009836d000a1a8c00680350f92007c4d787cd0fbe1cec532801c803f000c002803f001200d472c80608027000c002803f001200d40068061002639644a4401380060034002803500c241d4277801313662a9c61340138006001401f80091f7600d2006c1f7008e00dc264803706de0f0400692911b7601b4037805b008e2f5c74e9053077a0ba40bc801f01d645b489d80131312460446d8d1d01260f1c000918f0df20b84251876504be03dc22a81af231612e41db401f8006011c00684010b8e08ea009c23b000500360018057008e013401884c906de0f040af83bd05d2004c00681a10282400c00f86a302ee03aa00fd2431b1d004e0018057008e01341b783c1077a0164084801300660abc6878193003e3bfc588401f80060dbc1e0804d055e01cc02b8047006213240af83bd05d241d4075823b00861acc6c1801e8067015c023804d006213240af836f07820ef41ba8035059600cc7dc8401029a073c41080eb255a12ec25989891b2e2cc2009c00306de0ef4026805700b2042402380310992004c16580331f7210040b4835701d608ec00f86348027000c026907506de0ef402b80590212004c023803109923cec1aa82890fc21acc0b6821101d501660d681a3028207c40cf405780060dbc02683bd20ea04d496a9201007606b44468359033d01361b783bd19020f02021c0eb0086102c08d40138026) (q (ReplayFast.packedGroup 5 0x22740688000801300bc1274007800218244738009000218240368083206e001a004c06d000a015c0008215001213240678401013d0026002805700da001c00480af00d600949d88038801300c402c40038006002c01e80ab00ed000e0018009173200f4001800907960034038806d0a7e056c05e8032801b000401d83cb0c920dc403685d50492082c6a88b990992056c880821500be22dc024400980120004304803d000e004478980468013001c004803d00da0034033806c801300f40404003800e000c00480430fee00d2006c04f001d0026004800d12861fdc4a7400d803a001c002800d002624044ee4013800e004664f801c801b03fc066907301850026003800d0007348400083030c12000c0048072801b0004304800d008601fc034400d8492001401f800113ce01b401b806f0baa00640028001010e00ec0bc8215218e440497184c91f1a391c0f390f30136015403a921321c2023c81c400b8eea001e00089e7000d00263288664800f01b4003804b00021824041883112b1001e000803b000a018c03680c1042a013400c80c72202480c069800e800718248ee4001804213bc0008003000e0974473800500da002c02b915d0332271c004807d015e017a005ce27001d001e277803d00da012c04191c480070014000801d000e132412e802101b2000c01084ef0142002a003c01d0002008406c84ef0c8e02140508007001700b48e24007800200147238041051602c2001c653012d000600e80170116008406c800500020f84001864707fa02ec092802924220222001c0010106005400b808b004213bc002800312d6016412e80bf000e07547e48972800f02dc05a400380ce001c0314001802a0004001800b0002005c045802101b2001432581d5024a017402d400b84ba08e401080d7000a418400690a48007000400b808b0042036427780050c8e049401480a3004609748874001802e022c01080d909de002c00081d5007e000c1ff864707fa02ec00c80530ea5000e00b808b0002075401f802101b2321c00180190ea5000e6438783002e022c00081d5007e008406c81c70ea5000600a80170116008406c80050016017400886470002026400c8061011a06446aa80a700ca4b8c0018013092e03cc3a94013801601842a2802109de001480582c3044215bc0d84011801601741128015002e022c01080d701b203542778dfd0f06321c0088065003e0144013844b08fe026404682c3016602b400180a902de029c32780130c06006c2ca863e804f002c00880510f0637f41958c8700ba089400a8017011601ec0138099020a0254015407b800a002c365808d043a) (ReplayFast.packedGroup 0 0x28007000201140018009000e000402286090006002c47380788017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36696 : (runProg 6 (evenMask 217) (s36696,get4 s36696 0) p36696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h54 h56 h58 h61 h64 h72 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36696 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,(R Z7355 u28 28),(R u1 Z5 1)⟩,⟨Z811,(R Z5251 u100 100),Z811,Z811⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5755 u106 106) u107 107),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2662,Z6885,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4422 u100 100),Z7508,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R (R Z5369 u90 90) u117 117),Z1046,Z1046⟩,⟨Z1957,Z6146,Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z6976,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z460,(R Z4603 u107 107),(R Z7623 u40 40),Z460⟩,⟨(R u20 Z1193 20),(R (R (R Z5477 u91 91) u107 107) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2256,Z6732,Z2256,Z2256⟩,⟨Z3378,Z7089,Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z4987 u117 117),(R (R Z7754 u28 28) u40 40),Z663⟩,⟨Z1564,Z5625,Z1564,Z1564⟩,⟨Z2489,(R Z6808 u28 28),Z2489,Z2489⟩,⟨Z3821,(R Z7205 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4276 u90 90) u106 106),Z7400,(R u65 Z28 65)⟩,⟨Z864,(R Z5277 u107 107),Z864,Z864⟩,⟨Z1788,(R Z5794 u107 107),Z1788,Z1788⟩,⟨Z2680,Z6904,Z2680,Z2680⟩⟩,⟨⟨(R Z294 u72 72),(R Z4487 u100 100),Z7539,(R Z294 u72 72)⟩,⟨(R (R Z1097 u30 30) u150 150),(R Z5395 u90 90),(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨(R u7 Z1992 7),Z6378,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3034 57),(R Z6999 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z577 76),Z4666,Z7661,(R u76 Z577 76)⟩,⟨(R u57 Z1248 57),Z5519,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,Z6752,Z2325,Z2325⟩,⟨Z3428,Z7120,Z3428,Z3428⟩⟩,⟨⟨Z696,(R Z5022 u107 107),(R Z7798 u40 40),Z696⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5657 u100 100),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2525 57),Z6827,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z4055,Z7242,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4322 u91 91) u100 100),Z7427,(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5314 u90 90) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1834,(R Z5833 u117 117),Z1834,Z1834⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6928,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4520 u107 107),Z7581,(R u71 Z327 71)⟩,⟨Z1121,(R Z5432 u91 91),Z1121,Z1121⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z6542 u28 28),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R Z3123 u128 128),Z7032,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4921 u90 90),(R Z7707 u40 40),(R u76 Z593 76)⟩,⟨Z1461,Z5566,Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6770,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,Z7148,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z723 7),(R Z5197 u90 90),Z7827,(R u7 Z723 7)⟩,⟨(R Z1658 u128 128),(R Z5680 u100 100),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2596,(R Z6846 u28 28),Z2596,Z2596⟩,⟨(R Z4086 u107 107),(R Z7273 u40 40),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4374 u100 100),Z7466,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z976 20),(R Z5346 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1919,Z5998,Z1919,Z1919⟩,⟨(R u56 Z2885 56),(R Z6954 u40 40),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4562 u106 106),Z7601,(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R (R Z5452 u91 91) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6715,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7063 u40 40),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z628,(R Z4955 u91 91),Z7729,Z628⟩,⟨(R Z1497 u125 125),Z5602,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2435 127),Z6789,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3647,Z7180,Z3647,Z3647⟩⟩,⟨⟨(R Z779 u12 12),(R Z5223 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1712,(R Z5709 u106 106),Z1712,Z1712⟩,⟨(R Z2634 u179 179),Z6867,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R Z4194 u91 91),Z7309,(R Z4194 u91 91),(R Z4194 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4236,(R Z7360 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z821 1),(R Z5256 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1763 u106 106),(R Z5762 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z6889,Z2666,Z2666⟩⟩,⟨⟨Z261,Z4447,Z7514,Z261⟩,⟨Z1054,(R (R Z5375 u90 90) u106 106),Z1054,Z1054⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z6983,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4624,Z7628,(R u76 Z467 76)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5483 u91 91),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2267 u12 12),(R Z6738 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3385,Z7095,Z3385,Z3385⟩⟩,⟨⟨Z679,(R (R Z4993 u100 100) u107 107),(R (R Z7759 u28 28) u40 40),Z679⟩,⟨(R Z1578 u63 63),Z5632,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2501 u128 128),Z6812,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3866,Z7216,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4288 u90 90),Z7409,(R u65 Z32 65)⟩,⟨(R u20 Z875 20),(R Z5283 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1814 u100 100),(R Z5800 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u56 (R u20 Z2684 20) 56),Z6911,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨Z298,(R Z4491 u100 100),Z7548,Z298⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5401 u90 90),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7009,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z581 76),(R Z4679 u117 117),Z7675,(R u76 Z581 76)⟩,⟨(R u121 Z1280 121),(R Z5525 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,Z6756,Z2336,Z2336⟩,⟨Z3445,Z7124,Z3445,Z3445⟩⟩,⟨⟨Z702,Z5030,(R Z7803 u40 40),Z702⟩,⟨Z1633,(R (R Z5664 u100 100) u106 106),Z1633,Z1633⟩,⟨(R u121 Z2548 121),Z6832,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4064 u91 91),(R Z7250 u28 28),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4332 u91 91) u106 106),Z7437,(R u65 Z64 65)⟩,⟨(R u20 Z926 20),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1844 u40 40) u164 164),(R Z5848 u117 117),(R (R Z1844 u40 40) u164 164),(R (R Z1844 u40 40) u164 164)⟩,⟨(R u126 Z2816 126),Z6934,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4531,Z7586,(R u71 Z331 71)⟩,⟨Z1126,(R Z5436 u91 91),Z1126,Z1126⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R Z6610 u40 40),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u126 Z3207 126),Z7045,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z597 76),Z4930,Z7712,(R u76 Z597 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5579,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2403,Z6775,Z2403,Z2403⟩,⟨Z3524,(R Z7153 u40 40),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z739 71),(R Z5201 u90 90),Z7832,(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5685 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,(R Z6851 u40 40),Z2605,Z2605⟩,⟨Z4092,(R Z7285 u40 40),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4383 u106 106),Z7488,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z983 20),(R (R Z5352 u90 90) u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1924,Z6014,Z1924,Z1924⟩,⟨(R (R (R u56 (R Z2903 u40 40) 56) u64 64) u184 184),(R Z6961 u28 28),(R (R (R u56 (R Z2903 u40 40) 56) u64 64) u184 184),(R (R (R u56 (R Z2903 u40 40) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4575 u106 106) u117 117),Z7608,(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R Z5457 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,Z6719,Z2198,Z2198⟩,⟨Z3323,Z7069,Z3323,Z3323⟩⟩,⟨⟨Z635,(R Z4959 u91 91),(R Z7739 u28 28),Z635⟩,⟨(R u126 Z1535 126),(R Z5609 u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2449 u107 107),Z6793,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3665,Z7189,Z3665,Z3665⟩⟩,⟨⟨(R Z784 u12 12),(R Z5237 u106 106),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1718,(R (R Z5721 u107 107) u117 117),Z1718,Z1718⟩,⟨Z2643,Z6872,Z2643,Z2643⟩,⟨Z4200,Z7320,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4256 u90 90) u91 91),Z7375,(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z5262,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1767,(R Z5769 u106 106),Z1767,Z1767⟩,⟨(R u56 Z2672 56),Z6893,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨Z268,(R Z4470 u100 100),Z7518,Z268⟩,⟨(R Z1073 u117 117),(R (R Z5382 u90 90) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4636 u117 117),Z7632,(R Z515 u12 12)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5490 u91 91) u117 117),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2310,(R Z6743 u40 40),Z2310,Z2310⟩,⟨Z3412,Z7100,Z3412,Z3412⟩⟩,⟨⟨Z684,(R (R Z4998 u100 100) u117 117),(R Z7763 u28 28),Z684⟩,⟨(R u127 Z1583 127),(R Z5639 u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2505 u128 128),Z6816,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R Z3911 u90 90),Z7221,(R Z3911 u90 90),(R Z3911 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4296 u90 90),Z7415,(R u1 Z36 1)⟩,⟨Z882,Z5290,Z882,Z882⟩,⟨Z1820,(R (R Z5812 u107 107) u117 117),Z1820,Z1820⟩,⟨(R (R Z2713 u100 100) u120 120),Z6919,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4498 u100 100) u117 117),(R Z7558 u40 40),(R u7 Z306 7)⟩,⟨Z1108,(R Z5410 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z6442,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7017 u40 40),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z585 76),Z4688,(R Z7691 u28 28),(R u76 Z585 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5538 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2345 u125 125),Z6760,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3469,(R (R Z7132 u28 28) u40 40),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),Z5037,(R Z7810 u40 40),(R u7 Z707 7)⟩,⟨Z1640,(R (R (R Z5668 u100 100) u106 106) u117 117),Z1640,Z1640⟩,⟨Z2570,Z6837,Z2570,Z2570⟩,⟨(R Z4075 u100 100),(R Z7255 u28 28),(R Z4075 u100 100),(R Z4075 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4342 u91 91),(R Z7447 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5328 u90 90) u100 100),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1885,Z5954,Z1885,Z1885⟩,⟨(R u56 Z2826 56),Z6939,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4545,(R Z7590 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R Z5443 u91 91) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),Z6638,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 Z3254 127),Z7054,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z605,Z4935,(R Z7718 u40 40),Z605⟩,⟨Z1476,(R (R Z5589 u100 100) u107 107),Z1476,Z1476⟩,⟨Z2423,Z6781,Z2423,Z2423⟩,⟨Z3611,Z7161,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R Z5206 u90 90),Z7852,(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R Z5691 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,(R Z6858 u40 40),Z2611,Z2611⟩,⟨Z4104,(R Z7297 u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4391,Z7494,(R Z163 u12 12)⟩,⟨(R (R (R u20 Z995 20) u28 28) u148 148),(R (R Z5356 u90 90) u100 100),(R (R (R u20 Z995 20) u28 28) u148 148),(R (R (R u20 Z995 20) u28 28) u148 148)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6038,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2941 57),Z6965,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4583 u106 106),(R Z7613 u40 40),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R (R Z5465 u91 91) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,Z6723,Z2243,Z2243⟩,⟨Z3352,Z7074,Z3352,Z3352⟩⟩,⟨⟨Z647,Z4968,(R Z7745 u28 28),Z647⟩,⟨(R u126 Z1546 126),(R (R Z5613 u106 106) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6798,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3725,Z7195,Z3725,Z3725⟩⟩,⟨⟨(R u76 Z790 76),Z5241,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1726,Z5730,Z1726,Z1726⟩,⟨Z2647,(R Z6876 u40 40),Z2647,Z2647⟩,⟨(R Z4206 u100 100),Z7326,(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4268 u90 90) u100 100),Z7384,(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z5270 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1776,(R Z5781 u106 106),Z1776,Z1776⟩,⟨(R u20 Z2676 20),Z6897,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z272,(R (R Z4478 u100 100) u107 107),(R Z7525 u28 28),Z272⟩,⟨Z1077,(R (R Z5388 u90 90) u107 107),Z1077,Z1077⟩,⟨Z1975,Z6342,Z1975,Z1975⟩,⟨(R u57 Z3021 57),(R Z6994 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z573 76),Z4654,(R Z7646 u28 28),(R u76 Z573 76)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R Z5501 u91 91),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6748,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3422,Z7104,Z3422,Z3422⟩⟩,⟨⟨Z689,(R Z5013 u106 106),Z7773,Z689⟩,⟨(R u127 Z1595 127),(R (R Z5653 u100 100) u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2512 57),Z6820,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z3935 u106 106),Z7232,(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4308 u90 90),Z7419,(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5296,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,Z5821,Z1827,Z1827⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6923,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4507 u100 100),Z7567,(R u7 Z317 7)⟩,⟨Z1115,(R Z5424 u91 91),Z1115,Z1115⟩,⟨(R u71 Z2021 71),Z6510,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3118 u128 128),Z7024,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u76 Z589 76),Z4704,(R Z7695 u28 28),(R u76 Z589 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5552 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2382 126),Z6764,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3500,Z7143,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),Z5049,Z7821,(R u7 Z716 7)⟩,⟨Z1649,(R (R Z5674 u100 100) u107 107),Z1649,Z1649⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6842 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4080,(R Z7267 u40 40),Z4080,Z4080⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4356 u91 91) u117 117),Z7454,Z88⟩,⟨(R Z969 u91 91),(R (R Z5342 u90 90) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1897,Z5974,Z1897,Z1897⟩,⟨(R Z2851 u63 63),Z6947,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4555 u106 106) u107 107),(R Z7594 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),(R (R Z5447 u91 91) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6694,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7059,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z620,(R (R Z4948 u90 90) u117 117),(R Z7723 u40 40),Z620⟩,⟨Z1487,(R (R Z5594 u100 100) u117 117),Z1487,Z1487⟩,⟨(R Z2427 u63 63),Z6785,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3635,Z7170,Z3635,Z3635⟩⟩,⟨⟨Z758,(R (R Z5212 u91 91) u106 106),Z758,Z758⟩,⟨(R u65 Z1700 65),(R (R Z5698 u100 100) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z6863,Z2620,Z2620⟩,⟨Z4116,Z7301,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4404,Z7499,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,(R (R Z5361 u90 90) u100 100),Z1032,Z1032⟩,⟨Z1953,Z6114,Z1953,Z1953⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6970,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z440,(R Z4595 u107 107),(R Z7618 u40 40),Z440⟩,⟨Z1182,(R (R (R Z5469 u91 91) u106 106) u117 117),Z1182,Z1182⟩,⟨Z2248,Z6727,Z2248,Z2248⟩,⟨Z3372,Z7078,Z3372,Z3372⟩⟩,⟨⟨Z652,(R Z4979 u100 100),(R Z7750 u28 28),Z652⟩,⟨Z1555,(R Z5619 u107 107),Z1555,Z1555⟩,⟨Z2482,Z6802,Z2482,Z2482⟩,⟨Z3753,Z7200,Z3753,Z3753⟩⟩,⟨⟨(R u76 Z797 76),(R Z5247 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1735,Z5745,Z1735,Z1735⟩,⟨Z2657,Z6880,Z2657,Z2657⟩,⟨(R Z4215 u106 106),(R Z7338 u40 40),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4228,(R Z7356 u28 28),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R Z5252 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2663,Z6886,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4427,Z7510,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,(R Z5371 u90 90),Z1047,Z1047⟩,⟨Z1960,Z6154,Z1960,Z1960⟩,⟨(R u121 Z2955 121),(R Z6977 u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4608 u107 107) u117 117),(R Z7624 u40 40),(R Z461 u12 12)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5479 u91 91) u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2259,Z6733,Z2259,Z2259⟩,⟨Z3380,(R Z7090 u40 40),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4989,(R Z7755 u28 28),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1565,Z5626,Z1565,Z1565⟩,⟨Z2491,Z6809,Z2491,Z2491⟩,⟨Z3823,Z7207,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4278 u90 90) u107 107),Z7404,(R u65 Z29 65)⟩,⟨(R u20 Z866 20),(R Z5278 u107 107),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1789,(R Z5796 u107 107),Z1789,Z1789⟩,⟨(R u20 Z2681 20),Z6905,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4488 u100 100),(R Z7541 u40 40),(R Z295 u72 72)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5397 u90 90),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),(R Z6382 u40 40),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7002,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z578 76),Z4667,Z7665,(R u76 Z578 76)⟩,⟨(R u57 Z1253 57),(R Z5521 u100 100),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2330,Z6753,Z2330,Z2330⟩,⟨Z3430,Z7121,Z3430,Z3430⟩⟩,⟨⟨Z699,(R Z5023 u107 107),Z7799,Z699⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5659 u100 100) u117 117),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z6829 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4056,(R Z7243 u40 40),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4323 u91 91) u100 100),Z7428,(R u1 Z45 1)⟩,⟨(R u20 Z918 20),(R (R (R Z5315 u90 90) u91 91) u100 100),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1838,Z5838,Z1838,Z1838⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6930,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z328 71),Z4524,Z7582,(R u71 Z328 71)⟩,⟨Z1123,(R (R Z5433 u91 91) u106 106),Z1123,Z1123⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),(R Z6562 u28 28),(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u126 Z3204 126),Z7036,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4922 u91 91),Z7708,(R u76 Z594 76)⟩,⟨Z1464,Z5567,Z1464,Z1464⟩,⟨(R Z2396 u106 106),Z6772,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3519,Z7149,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5198 u90 90) u106 106),Z7828,(R u7 Z725 7)⟩,⟨Z1659,(R Z5681 u100 100),Z1659,Z1659⟩,⟨Z2598,Z6848,Z2598,Z2598⟩,⟨(R Z4087 u107 107),Z7275,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4375 u100 100),Z7472,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z977 20),(R Z5347 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1920 u117 117),Z6002,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64) u184 184),Z6955,(R (R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4564 u106 106),Z7605,(R u1 Z405 1)⟩,⟨(R u7 Z1149 7),(R (R Z5454 u91 91) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6716,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3317,Z7064,Z3317,Z3317⟩⟩,⟨⟨Z629,(R (R Z4956 u91 91) u106 106),(R Z7734 u28 28),Z629⟩,⟨(R Z1498 u125 125),Z5603,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2437 127),Z6790,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3651,Z7182,Z3651,Z3651⟩⟩,⟨⟨(R Z780 u12 12),Z5233,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1713,(R Z5710 u106 106),Z1713,Z1713⟩,⟨(R Z2635 u179 179),(R Z6869 u40 40),(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨(R Z4196 u91 91),Z7313,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4239 u117 117),Z7364,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5259 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z5763 u106 106),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u56 Z2667 56),Z6890,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨Z264,Z4451,Z7515,Z264⟩,⟨Z1060,(R (R Z5376 u90 90) u106 106),Z1060,Z1060⟩,⟨Z1965,Z6226,Z1965,Z1965⟩,⟨(R u121 Z2962 121),Z6984,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4627,Z7629,(R u76 Z477 76)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5484 u91 91) u117 117),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u76 Z2287 76),Z6740,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3386,Z7096,Z3386,Z3386⟩⟩,⟨⟨Z680,(R Z4994 u100 100),(R (R Z7760 u28 28) u40 40),Z680⟩,⟨(R Z1579 u63 63),Z5633,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2502,(R Z6813 u40 40),Z2502,Z2502⟩,⟨Z3868,(R Z7217 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4291 u90 90),Z7411,(R u65 Z33 65)⟩,⟨(R u20 Z877 20),Z5285,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5802 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6912 u40 40),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4492 u100 100),Z7550,(R u7 Z302 7)⟩,⟨Z1103,(R Z5403 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6418,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7011 u40 40),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4680 u117 117),Z7676,(R u76 Z582 76)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5526 u100 100),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2339,Z6757,Z2339,Z2339⟩,⟨Z3446,Z7126,Z3446,Z3446⟩⟩,⟨⟨Z703,Z5031,Z7806,Z703⟩,⟨Z1635,(R (R Z5665 u100 100) u106 106),Z1635,Z1635⟩,⟨(R Z2556 u117 117),Z6833,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4067,(R Z7251 u28 28),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4334 u91 91) u107 107),Z7438,(R u65 Z65 65)⟩,⟨Z928,(R (R Z5319 u90 90) u91 91),Z928,Z928⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,⟨(R u126 Z2818 126),(R Z6936 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4535,Z7587,(R u71 Z332 71)⟩,⟨Z1127,(R Z5437 u91 91),Z1127,Z1127⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z7046,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z598 76),Z4931,(R Z7713 u40 40),(R u76 Z598 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5582 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2405,Z6778,Z2405,Z2405⟩,⟨Z3525,Z7154,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z740 71),(R Z5202 u90 90),(R Z7834 u40 40),(R u71 Z740 71)⟩,⟨(R u1 Z1678 1),(R Z5687 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2607,Z6853,Z2607,Z2607⟩,⟨Z4095,Z7293,Z4095,Z4095⟩⟩⟩,⟨⟨⟨Z141,(R Z4384 u106 106),Z7489,Z141⟩,⟨(R u20 Z986 20),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1931,Z6018,Z1931,Z1931⟩,⟨(R (R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64) u184 184),Z6962,(R (R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4576 u106 106) u117 117),Z7609,(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R Z5459 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z6720,Z2207,Z2207⟩,⟨Z3325,Z7070,Z3325,Z3325⟩⟩,⟨⟨Z641,(R Z4960 u91 91),(R Z7741 u28 28),Z641⟩,⟨(R u126 Z1536 126),(R Z5610 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,Z6794,Z2454,Z2454⟩,⟨Z3666,Z7191,Z3666,Z3666⟩⟩,⟨⟨(R u76 Z785 76),(R Z5238 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1723,(R Z5723 u107 107),Z1723,Z1723⟩,⟨Z2644,Z6873,Z2644,Z2644⟩,⟨Z4201,(R Z7322 u28 28),Z4201,Z4201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4260 u90 90),Z7377,(R u65 Z21 65)⟩,⟨(R u65 Z847 65),Z5266,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,(R (R Z5770 u106 106) u117 117),Z1770,Z1770⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6894,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨Z269,(R Z4472 u100 100),Z7520,Z269⟩,⟨(R Z1074 u117 117),(R (R Z5383 u90 90) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1971,Z6294,Z1971,Z1971⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6989,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4641,Z7637,(R Z518 u12 12)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5492 u91 91),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2313,Z6744,Z2313,Z2313⟩,⟨Z3413,Z7101,Z3413,Z3413⟩⟩,⟨⟨Z685,(R Z5000 u100 100),(R Z7764 u28 28),Z685⟩,⟨(R u127 Z1588 127),Z5641,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2506 u128 128),Z6817,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R Z3914 u91 91),(R Z7222 u40 40),(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4299 u90 90) u117 117),Z7416,(R u1 Z37 1)⟩,⟨Z884,Z5292,Z884,Z884⟩,⟨Z1821,Z5817,Z1821,Z1821⟩,⟨(R (R Z2714 u84 84) u120 120),Z6920,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4500 u100 100) u117 117),(R Z7559 u40 40),(R u7 Z312 7)⟩,⟨Z1112,(R (R Z5413 u90 90) u117 117),Z1112,Z1112⟩,⟨(R u71 Z2016 71),Z6470,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3105,Z7018,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z586 76),(R Z4695 u117 117),(R (R Z7692 u28 28) u40 40),(R u76 Z586 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5540,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2346 u125 125),Z6761,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3470,(R Z7135 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),(R Z5038 u117 117),Z7812,(R u7 Z710 7)⟩,⟨Z1643,(R (R Z5670 u100 100) u106 106),Z1643,Z1643⟩,⟨Z2576,(R Z6839 u28 28),Z2576,Z2576⟩,⟨(R Z4076 u100 100),Z7259,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4343 u91 91),(R (R Z7448 u28 28) u40 40),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z5338 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1888,Z5958,Z1888,Z1888⟩,⟨(R u56 Z2829 56),Z6940,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4547,(R Z7591 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5444 u91 91) u100 100) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),Z6646,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 Z3255 127),Z7055,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z609,(R (R Z4940 u90 90) u100 100),Z7719,Z609⟩,⟨Z1481,(R Z5590 u100 100),Z1481,Z1481⟩,⟨(R Z2424 u63 63),Z6782,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3613,(R Z7163 u40 40),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R Z5209 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),(R Z5693 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2612,Z6859,Z2612,Z2612⟩,⟨(R Z4108 u117 117),Z7298,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4399,Z7495,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1023,(R (R Z5357 u90 90) u100 100),Z1023,Z1023⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6046,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z6966 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4590 u107 107),Z7614,(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R (R Z5466 u91 91) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,Z6724,Z2244,Z2244⟩,⟨Z3353,Z7075,Z3353,Z3353⟩⟩,⟨⟨Z649,Z4973,(R Z7746 u28 28),Z649⟩,⟨(R Z1547 u90 90),(R Z5615 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6799,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3727,Z7196,Z3727,Z3727⟩⟩,⟨⟨(R u76 Z791 76),Z5242,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1729,Z5732,Z1729,Z1729⟩,⟨Z2648,(R Z6877 u40 40),Z2648,Z2648⟩,⟨(R Z4208 u100 100),Z7332,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4272 u90 90),Z7386,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5271 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1777,(R (R Z5784 u106 106) u117 117),Z1777,Z1777⟩,⟨(R u56 Z2677 56),Z6898,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z290,(R (R Z4480 u100 100) u107 107),(R (R Z7526 u28 28) u40 40),Z290⟩,⟨Z1079,(R Z5390 u90 90),Z1079,Z1079⟩,⟨Z1976,Z6358,Z1976,Z1976⟩,⟨(R u57 Z3022 57),(R Z6995 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4655,(R (R Z7647 u28 28) u40 40),(R u76 Z574 76)⟩,⟨Z1235,(R (R Z5504 u91 91) u117 117),Z1235,Z1235⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6749,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3424,Z7105,Z3424,Z3424⟩⟩,⟨⟨Z692,(R Z5014 u106 106),(R Z7777 u40 40),Z692⟩,⟨(R Z1600 u91 91),(R (R Z5654 u100 100) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2518 57),Z6822,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z3939 u107 107),(R Z7238 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4316 u91 91),Z7421,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),Z5301,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1828,(R Z5824 u117 117),Z1828,Z1828⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6924,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4508 u100 100),(R Z7568 u28 28),(R u71 Z324 71)⟩,⟨Z1116,(R (R Z5427 u91 91) u117 117),Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z6514 u40 40),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3119 u128 128),Z7026,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4714 u117 117),Z7699,(R u76 Z590 76)⟩,⟨(R u76 Z1439 76),(R Z5557 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2384 126),Z6766,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,Z7145,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R Z5052 u117 117),(R Z7823 u40 40),(R u7 Z719 7)⟩,⟨(R Z1654 u128 128),(R (R Z5675 u100 100) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z6843 u28 28) u40 40),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4082 u106 106),Z7268,(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4362 u91 91),Z7455,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z971 20),(R (R Z5343 u90 90) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1899,Z5978,Z1899,Z1899⟩,⟨(R u127 Z2868 127),Z6948,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z387,(R (R Z4556 u106 106) u107 107),(R Z7595 u28 28),Z387⟩,⟨(R u7 Z1143 7),(R (R Z5448 u91 91) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6702,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7060,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z621,(R Z4950 u90 90),(R Z7725 u40 40),Z621⟩,⟨Z1490,(R Z5596 u100 100),Z1490,Z1490⟩,⟨Z2429,Z6786,Z2429,Z2429⟩,⟨Z3642,Z7173,Z3642,Z3642⟩⟩,⟨⟨Z773,(R Z5214 u91 91),Z773,Z773⟩,⟨(R u65 Z1701 65),(R Z5700 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z6864 u40 40),Z2623,Z2623⟩,⟨(R Z4190 u90 90),Z7303,(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4408 u117 117),Z7501,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1038,(R (R Z5363 u90 90) u106 106),Z1038,Z1038⟩,⟨Z1954,Z6126,Z1954,Z1954⟩,⟨(R u121 Z2949 121),(R Z6972 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z446,(R Z4596 u107 107),Z7619,Z446⟩,⟨(R u20 Z1183 20),(R (R Z5471 u91 91) u106 106),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2250,Z6728,Z2250,Z2250⟩,⟨Z3373,Z7080,Z3373,Z3373⟩⟩,⟨⟨Z653,Z4983,(R Z7751 u28 28),Z653⟩,⟨Z1556,(R Z5620 u107 107),Z1556,Z1556⟩,⟨Z2484,Z6804,Z2484,Z2484⟩,⟨Z3754,Z7202,Z3754,Z3754⟩⟩,⟨⟨Z800,(R (R Z5248 u100 100) u106 106),Z800,Z800⟩,⟨Z1737,(R Z5748 u117 117),Z1737,Z1737⟩,⟨Z2658,Z6881,Z2658,Z2658⟩,⟨(R Z4216 u106 106),(R Z7343 u28 28),(R Z4216 u106 106),(R Z4216 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4231,(R (R Z7357 u28 28) u40 40),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5253 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u100 100),(R (R Z5759 u106 106) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2664,Z6887,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4431 u106 106),(R Z7512 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1049,Z1049⟩,⟨Z1961,Z6162,Z1961,Z1961⟩,⟨(R u121 Z2956 121),Z6978,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4614 u107 107),(R Z7625 u40 40),(R Z462 u12 12)⟩,⟨Z1196,(R Z5481 u91 91),Z1196,Z1196⟩,⟨(R Z2264 u12 12),Z6735,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3382,Z7091,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4991 u100 100),(R Z7756 u28 28),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1574,Z5627,Z1574,Z1574⟩,⟨Z2495,Z6810,Z2495,Z2495⟩,⟨Z3824,Z7209,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4283 u90 90),Z7405,(R u65 Z30 65)⟩,⟨Z869,(R Z5279 u107 107),Z869,Z869⟩,⟨Z1791,(R Z5797 u107 107),Z1791,Z1791⟩,⟨(R u20 Z2682 20),Z6906,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4489 u100 100),Z7544,(R Z296 u72 72)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5398 u90 90),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),Z6386,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z7003,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4675,Z7671,(R u76 Z579 76)⟩,⟨(R u57 Z1254 57),(R (R Z5522 u100 100) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2332,(R Z6754 u28 28),Z2332,Z2332⟩,⟨Z3441,Z7122,Z3441,Z3441⟩⟩,⟨⟨Z700,(R (R Z5025 u107 107) u117 117),Z7800,Z700⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5661 u100 100),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z6830,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4059 u90 90),Z7244,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4328 u91 91),(R Z7434 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z919 20),(R (R Z5316 u90 90) u91 91),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1839 u40 40) u164 164),Z5841,(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6932,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z329 71),Z4528,(R Z7583 u40 40),(R u71 Z329 71)⟩,⟨Z1124,(R (R Z5434 u91 91) u107 107),Z1124,Z1124⟩,⟨(R (R Z2080 u72 72) u120 120),Z6578,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u126 Z3205 126),Z7040,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4925 u100 100),Z7709,(R u76 Z595 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5570,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6773,Z2401,Z2401⟩,⟨Z3521,Z7150,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5199 u90 90) u107 107),Z7830,(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5682 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,Z6849,Z2599,Z2599⟩,⟨(R Z4088 u107 107),(R Z7278 u40 40),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4376 u100 100),(R Z7479 u40 40),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z980 20),(R (R Z5348 u90 90) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1921 u117 117),Z6006,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),Z6957,(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4566 u106 106),Z7606,(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R (R Z5455 u91 91) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,Z6717,Z2194,Z2194⟩,⟨Z3319,Z7066,Z3319,Z3319⟩⟩,⟨⟨Z631,(R (R Z4957 u91 91) u107 107),(R Z7735 u28 28),Z631⟩,⟨(R Z1499 u125 125),Z5606,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2441 127),Z6791,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3661,(R Z7183 u40 40),Z3661,Z3661⟩⟩,⟨⟨(R Z781 u12 12),(R Z5235 u100 100),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1714,(R Z5715 u106 106),Z1714,Z1714⟩,⟨Z2640,Z6870,Z2640,Z2640⟩,⟨Z4198,Z7314,Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4247,Z7371,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z5260,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5766 u106 106),Z1765,Z1765⟩,⟨Z2669,(R Z6891 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z265,Z4462,Z7516,Z265⟩,⟨Z1070,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1070,Z1070⟩,⟨Z1966,Z6246,Z1966,Z1966⟩,⟨(R u121 Z2963 121),Z6985,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4631,Z7630,(R (R Z491 u90 90) u106 106)⟩,⟨(R u56 Z1202 56),(R Z5486 u91 91),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6741,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3388,(R Z7097 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z681,(R Z4995 u100 100),(R (R Z7761 u28 28) u40 40),Z681⟩,⟨Z1581,(R Z5634 u117 117),Z1581,Z1581⟩,⟨(R Z2503 u128 128),Z6814,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3898,Z7219,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4292 u90 90),Z7412,(R u65 Z34 65)⟩,⟨(R u20 Z879 20),Z5287,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5805 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u20 Z2686 20),Z6915,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4494 u100 100),(R Z7552 u40 40),(R u7 Z304 7)⟩,⟨Z1105,(R (R Z5404 u90 90) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6422,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7014,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z583 76),Z4685,(R Z7689 u28 28),(R u76 Z583 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5528 u100 100) u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2342 u125 125),Z6758,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,(R Z7130 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z704,Z5034,(R Z7808 u40 40),Z704⟩,⟨Z1637,(R (R Z5666 u100 100) u106 106),Z1637,Z1637⟩,⟨Z2560,(R Z6834 u40 40),Z2560,Z2560⟩,⟨Z4071,(R (R Z7252 u28 28) u40 40),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4336 u91 91) u107 107),Z7442,(R u65 Z66 65)⟩,⟨Z943,(R (R Z5321 u90 90) u91 91),Z943,Z943⟩,⟨Z1874,(R Z5858 u117 117),Z1874,Z1874⟩,⟨(R (R Z2821 u117 117) u120 120),Z6937,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z4539 u117 117),(R Z7588 u28 28),(R (R u71 Z333 71) u72 72)⟩,⟨Z1128,(R (R Z5439 u91 91) u117 117),Z1128,Z1128⟩,⟨(R u57 Z2086 57),Z6622,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),Z7047,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,Z4932,Z7714,Z599⟩,⟨Z1474,(R Z5587 u100 100),Z1474,Z1474⟩,⟨Z2406,Z6779,Z2406,Z2406⟩,⟨Z3608,Z7155,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z742 71),(R Z5203 u90 90),(R Z7844 u40 40),(R u71 Z742 71)⟩,⟨(R Z1680 u161 161),(R Z5688 u100 100),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2608,Z6856,Z2608,Z2608⟩,⟨Z4096,Z7294,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4387 u107 107),Z7490,(R u20 Z157 20)⟩,⟨(R u20 Z989 20),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6022,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2939 57),Z6963,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4581 u106 106),Z7610,(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z5462 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2210 u171 171),(R Z6721 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3326,(R Z7072 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z644,(R Z4964 u91 91),(R (R Z7743 u28 28) u40 40),Z644⟩,⟨(R u126 Z1541 126),(R Z5611 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,Z6795,Z2461,Z2461⟩,⟨Z3668,Z7193,Z3668,Z3668⟩⟩,⟨⟨Z787,Z5239,Z787,Z787⟩,⟨Z1724,Z5726,Z1724,Z1724⟩,⟨Z2645,(R Z6874 u40 40),Z2645,Z2645⟩,⟨Z4202,Z7323,Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4263 u90 90),Z7379,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z5268 u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R Z5772 u106 106),Z1771,Z1771⟩,⟨Z2674,Z6895,Z2674,Z2674⟩⟩,⟨⟨Z270,(R (R Z4473 u100 100) u106 106),(R Z7523 u28 28),Z270⟩,⟨(R Z1075 u117 117),(R (R Z5384 u90 90) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1972,Z6318,Z1972,Z1972⟩,⟨Z3018,Z6990,Z3018,Z3018⟩⟩,⟨⟨Z519,Z4643,Z7639,Z519⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R Z5495 u91 91) u117 117),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6745,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3415,(R Z7102 u40 40),Z3415,Z3415⟩⟩,⟨⟨Z686,Z5010,(R Z7766 u28 28),Z686⟩,⟨(R u127 Z1589 127),Z5645,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2507,Z6818,Z2507,Z2507⟩,⟨Z3919,Z7223,Z3919,Z3919⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4306 u90 90),Z7417,(R u1 Z38 1)⟩,⟨Z897,Z5293,Z897,Z897⟩,⟨Z1822,Z5818,Z1822,Z1822⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6921,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4505 u100 100),Z7562,(R u7 Z315 7)⟩,⟨Z1113,(R (R Z5419 u91 91) u100 100),Z1113,Z1113⟩,⟨(R u71 Z2018 71),(R Z6494 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3106,Z7020,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z587 76),Z4701,(R Z7693 u28 28),(R u76 Z587 76)⟩,⟨Z1358,(R Z5544 u106 106),Z1358,Z1358⟩,⟨(R Z2347 u125 125),Z6762,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3471,Z7138,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),Z5040,Z7813,(R u7 Z713 7)⟩,⟨Z1644,(R (R Z5672 u100 100) u107 107),Z1644,Z1644⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6840 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4078,Z7262,Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4344 u91 91),(R Z7450 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5340 u90 90) u100 100),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1893,Z5962,Z1893,Z1893⟩,⟨(R u56 Z2832 56),Z6942,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4548,(R (R Z7592 u28 28) u40 40),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5445 u91 91) u100 100) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z6682 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3256 127),Z7056,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z615,(R Z4946 u90 90),Z7721,Z615⟩,⟨Z1484,(R Z5592 u100 100),Z1484,Z1484⟩,⟨(R Z2425 u63 63),(R Z6783 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3632,(R Z7165 u40 40),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5210 u91 91) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R (R Z5694 u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6860,Z2613,Z2613⟩,⟨Z4114,Z7299,Z4114,Z4114⟩⟩⟩,⟨⟨⟨Z194,Z4400,(R Z7496 u40 40),Z194⟩,⟨Z1024,(R (R Z5358 u90 90) u100 100),Z1024,Z1024⟩,⟨Z1951,Z6074,Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z6968,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4592 u107 107),Z7615,(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R (R Z5467 u91 91) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z6725,Z2245,Z2245⟩,⟨Z3355,Z7076,Z3355,Z3355⟩⟩,⟨⟨Z650,(R Z4975 u117 117),(R Z7748 u28 28),Z650⟩,⟨Z1553,(R Z5617 u107 107),Z1553,Z1553⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6800,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3729,(R Z7197 u40 40),Z3729,Z3729⟩⟩,⟨⟨Z794,(R Z5243 u117 117),Z794,Z794⟩,⟨Z1730,Z5736,Z1730,Z1730⟩,⟨Z2649,Z6878,Z2649,Z2649⟩,⟨Z4211,(R Z7333 u28 28),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4274 u90 90) u106 106),Z7398,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R Z5273 u106 106) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1782,(R Z5791 u107 107),Z1782,Z1782⟩,⟨(R u56 Z2678 56),Z6899,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z291,(R Z4485 u100 100),(R Z7529 u28 28),Z291⟩,⟨Z1082,(R Z5391 u90 90),Z1082,Z1082⟩,⟨Z1977,(R Z6362 u28 28),Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R (R Z6996 u28 28) u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4656,(R Z7650 u28 28),(R u76 Z575 76)⟩,⟨(R u57 Z1239 57),Z5514,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2322,Z6750,Z2322,Z2322⟩,⟨Z3425,Z7106,Z3425,Z3425⟩⟩,⟨⟨Z693,(R Z5019 u106 106),(R Z7782 u40 40),Z693⟩,⟨Z1606,(R Z5655 u100 100),Z1606,Z1606⟩,⟨(R u57 Z2521 57),Z6823,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3955,Z7240,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4319 u91 91),Z7422,(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5305,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1832,Z5826,Z1832,Z1832⟩,⟨Z2735,Z6925,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),(R Z4514 u106 106),Z7572,(R u71 Z325 71)⟩,⟨Z1118,(R Z5429 u91 91),Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z6526,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3120 u128 128),(R Z7027 u40 40),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4715 u117 117),Z7705,(R u76 Z591 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5560,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2388 126),Z6768,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,Z7146,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),(R Z5195 u90 90),(R Z7824 u40 40),(R u7 Z720 7)⟩,⟨(R Z1655 u128 128),(R (R (R Z5676 u100 100) u107 107) u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2587,(R Z6844 u28 28),Z2587,Z2587⟩,⟨(R Z4083 u106 106),Z7269,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4363 u91 91),Z7461,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z973 20),(R Z5344 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1902,Z5986,Z1902,Z1902⟩,⟨(R u127 Z2869 127),Z6950,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4559 u106 106),(R Z7596 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R (R Z5449 u91 91) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6713,Z2151,Z2151⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7061,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z623,(R Z4953 u91 91),Z7727,Z623⟩,⟨(R Z1495 u125 125),Z5600,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2430 127),Z6787,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3644,Z7176,Z3644,Z3644⟩⟩,⟨⟨Z774,(R Z5215 u91 91),Z774,Z774⟩,⟨(R u65 Z1703 65),(R (R Z5703 u100 100) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,Z6865,Z2630,Z2630⟩,⟨(R Z4191 u90 90),Z7305,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4415,Z7503,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1041,(R Z5366 u90 90),Z1041,Z1041⟩,⟨Z1955,Z6138,Z1955,Z1955⟩,⟨(R u121 Z2951 121),Z6973,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z450,(R Z4600 u107 107),Z7620,Z450⟩,⟨Z1184,(R (R Z5473 u91 91) u107 107),Z1184,Z1184⟩,⟨Z2253,Z6730,Z2253,Z2253⟩,⟨Z3375,Z7082,Z3375,Z3375⟩⟩,⟨⟨Z654,Z4984,(R Z7752 u28 28),Z654⟩,⟨Z1558,(R (R Z5621 u107 107) u117 117),Z1558,Z1558⟩,⟨Z2485,Z6806,Z2485,Z2485⟩,⟨Z3756,Z7203,Z3756,Z3756⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5249 u100 100) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1744,(R (R Z5753 u106 106) u107 107),Z1744,Z1744⟩,⟨Z2660,Z6883,Z2660,Z2660⟩,⟨(R Z4218 u107 107),Z7347,(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4232,(R Z7359 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z819 1),(R (R Z5254 u100 100) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5761 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2665,Z6888,Z2665,Z2665⟩⟩,⟨⟨Z247,(R Z4434 u107 107),Z7513,Z247⟩,⟨Z1051,(R (R Z5374 u90 90) u106 106),Z1051,Z1051⟩,⟨Z1962,Z6178,Z1962,Z1962⟩,⟨(R u121 Z2957 121),(R Z6982 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z464 u12 12),Z4623,Z7627,(R Z464 u12 12)⟩,⟨(R u56 Z1197 56),(R Z5482 u91 91),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2266 u12 12),Z6737,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3384,Z7092,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4992 u100 100) u106 106),(R Z7757 u28 28),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1577 u63 63),Z5630,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2498,Z6811,Z2498,Z2498⟩,⟨Z3854,(R Z7210 u40 40),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4284 u90 90),(R Z7406 u40 40),(R u65 Z31 65)⟩,⟨Z873,(R (R Z5281 u107 107) u117 117),Z873,Z873⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5798 u107 107) u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u56 Z2683 56),Z6909,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4490 u100 100),(R Z7547 u40 40),(R Z297 u72 72)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5399 u90 90) u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),Z6394,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7006,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4676,(R Z7673 u40 40),(R u76 Z580 76)⟩,⟨(R u121 Z1279 121),(R (R Z5523 u100 100) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z6755,Z2334,Z2334⟩,⟨Z3443,(R Z7123 u40 40),Z3443,Z3443⟩⟩,⟨⟨Z701,(R Z5027 u107 107),Z7801,Z701⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5663 u100 100) u106 106) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),Z6831,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4060 u90 90),(R Z7249 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4330 u91 91) u106 106),Z7436,(R u65 Z63 65)⟩,⟨(R u20 Z922 20),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1843 u40 40) u164 164),Z5845,(R (R Z1843 u40 40) u164 164),(R (R Z1843 u40 40) u164 164)⟩,⟨(R u126 Z2815 126),Z6933,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4530,Z7584,(R u71 Z330 71)⟩,⟨Z1125,(R Z5435 u91 91),Z1125,Z1125⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6602,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u126 Z3206 126),Z7042,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z596 76),Z4926,Z7710,(R u76 Z596 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5575,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2402,(R Z6774 u40 40),Z2402,Z2402⟩,⟨Z3522,Z7152,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z736 71),(R Z5200 u90 90),Z7831,(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R (R Z5683 u100 100) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,Z6850,Z2602,Z2602⟩,⟨Z4091,(R Z7283 u40 40),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4379,(R Z7481 u40 40),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z982 20),(R Z5350 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1923 u117 117),(R Z6010 u40 40),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64) u184 184),Z6959,(R (R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4571 u106 106),(R Z7607 u40 40),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R Z5456 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,Z6718,Z2196,Z2196⟩,⟨Z3321,Z7068,Z3321,Z3321⟩⟩,⟨⟨Z632,(R Z4958 u91 91),(R (R Z7736 u28 28) u40 40),Z632⟩,⟨(R u126 Z1530 126),(R (R Z5608 u106 106) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2443 127),Z6792,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3663,Z7185,Z3663,Z3663⟩⟩,⟨⟨(R Z783 u12 12),Z5236,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1717,(R Z5718 u107 107),Z1717,Z1717⟩,⟨Z2642,Z6871,Z2642,Z2642⟩,⟨Z4199,Z7318,Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4248,(R Z7372 u40 40),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),Z5261,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1766,(R Z5768 u106 106),Z1766,Z1766⟩,⟨(R u56 Z2671 56),Z6892,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z267,Z4464,(R Z7517 u40 40),Z267⟩,⟨(R Z1072 u117 117),(R (R Z5380 u90 90) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1968,Z6266,Z1968,Z1968⟩,⟨(R (R u121 Z2964 121) u125 125),Z6986,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4635 u117 117),Z7631,(R Z514 u12 12)⟩,⟨Z1210,(R Z5489 u91 91),Z1210,Z1210⟩,⟨Z2295,Z6742,Z2295,Z2295⟩,⟨Z3390,Z7099,Z3390,Z3390⟩⟩,⟨⟨Z683,(R Z4996 u100 100),(R (R Z7762 u28 28) u40 40),Z683⟩,⟨Z1582,Z5636,Z1582,Z1582⟩,⟨(R Z2504 u128 128),Z6815,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3907,Z7220,Z3907,Z3907⟩⟩⟩,⟨⟨⟨Z35,(R Z4295 u90 90),(R Z7413 u28 28),Z35⟩,⟨Z881,(R Z5288 u117 117),Z881,Z881⟩,⟨(R Z1817 u107 107),(R Z5809 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2694,Z6918,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z305 7),(R Z4496 u100 100),(R Z7557 u40 40),(R u7 Z305 7)⟩,⟨Z1106,(R Z5406 u90 90),Z1106,Z1106⟩,⟨(R u71 Z2012 71),Z6426,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7016,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z584 76),Z4687,(R Z7690 u28 28),(R u76 Z584 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5530 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2344 u125 125),(R Z6759 u40 40),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3449,(R Z7131 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z705,Z5036,(R Z7809 u40 40),Z705⟩,⟨Z1638,(R (R Z5667 u100 100) u106 106),Z1638,Z1638⟩,⟨Z2563,Z6835,Z2563,Z2563⟩,⟨(R Z4074 u100 100),(R Z7254 u28 28),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4340 u91 91),(R Z7446 u28 28),(R u65 Z67 65)⟩,⟨Z956,(R (R Z5325 u90 90) u91 91),Z956,Z956⟩,⟨Z1879,(R Z5864 u117 117),Z1879,Z1879⟩,⟨Z2825,Z6938,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),(R Z4540 u117 117),(R Z7589 u28 28),(R u7 Z335 7)⟩,⟨Z1129,(R Z5441 u91 91),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R Z6634 u40 40),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7048 u40 40),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z602,(R Z4933 u117 117),Z7716,Z602⟩,⟨Z1475,(R (R Z5588 u100 100) u106 106),Z1475,Z1475⟩,⟨Z2412,Z6780,Z2412,Z2412⟩,⟨Z3610,(R Z7158 u40 40),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5204 u90 90) u117 117),(R Z7846 u40 40),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),(R (R Z5689 u100 100) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2610,Z6857,Z2610,Z2610⟩,⟨Z4103,Z7295,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4388 u107 107),(R Z7491 u28 28),(R u20 Z160 20)⟩,⟨(R (R (R u20 Z992 20) u28 28) u148 148),(R (R Z5355 u90 90) u100 100),(R (R (R u20 Z992 20) u28 28) u148 148),(R (R (R u20 Z992 20) u28 28) u148 148)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6030,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2940 57),Z6964,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4582 u106 106),Z7612,(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z6722,Z2242,Z2242⟩,⟨Z3351,Z7073,Z3351,Z3351⟩⟩,⟨⟨Z646,(R Z4967 u100 100),(R Z7744 u28 28),Z646⟩,⟨(R u126 Z1542 126),(R Z5612 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6796 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3670,Z7194,Z3670,Z3670⟩⟩,⟨⟨Z788,Z5240,Z788,Z788⟩,⟨Z1725,Z5727,Z1725,Z1725⟩,⟨Z2646,(R Z6875 u40 40),Z2646,Z2646⟩,⟨Z4203,Z7325,Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4266 u90 90) u100 100),(R Z7383 u40 40),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5269 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5777 u106 106),Z1773,Z1773⟩,⟨(R u20 Z2675 20),(R Z6896 u40 40),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z271,(R (R Z4474 u100 100) u106 106),(R Z7524 u28 28),Z271⟩,⟨Z1076,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1076,Z1076⟩,⟨Z1974,Z6326,Z1974,Z1974⟩,⟨(R u57 Z3020 57),(R Z6993 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4644,(R Z7645 u28 28),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R Z5497 u91 91),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6746,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3417,Z7103,Z3417,Z3417⟩⟩,⟨⟨Z687,(R (R Z5012 u106 106) u107 107),(R Z7768 u28 28),Z687⟩,⟨(R u127 Z1594 127),(R Z5648 u117 117),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2509 57),(R Z6819 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3931,(R Z7228 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4307 u90 90),(R Z7418 u40 40),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5294 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1826,(R Z5819 u117 117),Z1826,Z1826⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6922 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4506 u100 100),Z7566,(R u7 Z316 7)⟩,⟨Z1114,(R Z5423 u91 91),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6502,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3117,(R Z7022 u40 40),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z588 76),Z4703,(R Z7694 u28 28),(R u76 Z588 76)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5549 u106 106),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2377 126),Z6763,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,Z7139,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),Z5045,Z7817,(R u7 Z714 7)⟩,⟨Z1646,(R (R Z5673 u100 100) u107 107),Z1646,Z1646⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6841 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4079,Z7266,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4352 u91 91),(R Z7451 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5341 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1894,Z5970,Z1894,Z1894⟩,⟨Z2838,Z6944,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4554 u106 106) u107 107),(R Z7593 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R (R Z5446 u91 91) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z6686 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 Z3257 127),(R Z7058 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z4947 u90 90),Z7722,Z618⟩,⟨Z1485,(R Z5593 u100 100),Z1485,Z1485⟩,⟨(R Z2426 u63 63),Z6784,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3633,Z7168,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),(R Z5211 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z5696 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z6861,Z2619,Z2619⟩,⟨Z4115,Z7300,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4403,Z7497,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1028,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1028,Z1028⟩,⟨Z1952,Z6094,Z1952,Z1952⟩,⟨(R u57 Z2947 57),Z6969,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R Z4594 u107 107),Z7616,Z436⟩,⟨(R u71 Z1175 71),(R (R Z5468 u91 91) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,(R Z6726 u40 40),Z2247,Z2247⟩,⟨Z3359,(R Z7077 u40 40),Z3359,Z3359⟩⟩,⟨⟨Z651,Z4977,(R (R Z7749 u28 28) u40 40),Z651⟩,⟨Z1554,(R Z5618 u107 107),Z1554,Z1554⟩,⟨Z2481,(R Z6801 u40 40),Z2481,Z2481⟩,⟨Z3752,Z7199,Z3752,Z3752⟩⟩,⟨⟨(R u76 Z796 76),Z5245,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1734,Z5741,Z1734,Z1734⟩,⟨Z2652,Z6879,Z2652,Z2652⟩,⟨Z4212,Z7337,Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4275 u90 90) u106 106),Z7399,(R u65 Z27 65)⟩,⟨Z859,(R Z5275 u106 106),Z859,Z859⟩,⟨Z1787,(R (R Z5792 u107 107) u117 117),Z1787,Z1787⟩,⟨(R u56 (R u20 Z2679 20) 56),Z6900,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z293,(R Z4486 u100 100),Z7533,Z293⟩,⟨Z1088,(R Z5392 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6374,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3033 57),(R Z6998 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4660 u117 117),Z7654,(R u76 Z576 76)⟩,⟨(R u57 Z1242 57),Z5515,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2323,Z6751,Z2323,Z2323⟩,⟨Z3427,Z7112,Z3427,Z3427⟩⟩,⟨⟨Z695,(R Z5021 u107 107),(R Z7787 u40 40),Z695⟩,⟨Z1614,(R Z5656 u100 100),Z1614,Z1614⟩,⟨(R u57 Z2524 57),(R Z6824 u40 40),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3966,Z7241,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4321 u91 91) u100 100),(R Z7424 u28 28),(R u1 Z43 1)⟩,⟨(R Z915 u90 90),(R Z5308 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,Z5830,Z1833,Z1833⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6926,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4516 u106 106),(R Z7578 u28 28),(R u71 Z326 71)⟩,⟨Z1119,(R (R Z5431 u91 91) u100 100),Z1119,Z1119⟩,⟨Z2058,(R Z6538 u28 28),Z2058,Z2058⟩,⟨Z3121,(R Z7029 u40 40),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z592 76),(R Z4716 u117 117),Z7706,(R u76 Z592 76)⟩,⟨Z1447,Z5564,Z1447,Z1447⟩,⟨(R u126 Z2390 126),(R Z6769 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R Z7147 u40 40),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5196 u90 90) u100 100),(R Z7825 u40 40),(R u7 Z722 7)⟩,⟨(R Z1656 u128 128),(R (R Z5678 u100 100) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2589,(R Z6845 u28 28),Z2589,Z2589⟩,⟨(R Z4084 u106 106),Z7270,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4364 u91 91),(R Z7463 u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z974 20),(R Z5345 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1908,(R Z5990 u28 28),Z1908,Z1908⟩,⟨(R (R Z2874 u117 117) u120 120),Z6953,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4560 u106 106),Z7599,(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6714,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7062,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,(R (R Z4954 u91 91) u100 100),Z7728,Z625⟩,⟨(R Z1496 u125 125),Z5601,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2431,(R Z6788 u40 40),Z2431,Z2431⟩,⟨Z3645,(R Z7178 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z778,(R Z5220 u91 91),Z778,Z778⟩,⟨(R u65 Z1704 65),(R (R Z5708 u106 106) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6866,Z2632,Z2632⟩,⟨(R Z4192 u90 90),Z7308,(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4416,Z7506,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,(R Z5367 u90 90),Z1044,Z1044⟩,⟨Z1956,Z6142,Z1956,Z1956⟩,⟨(R u121 Z2952 121),Z6974,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z459,(R Z4602 u107 107),Z7621,Z459⟩,⟨(R u20 Z1187 20),(R (R Z5474 u91 91) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2254,Z6731,Z2254,Z2254⟩,⟨Z3376,Z7084,Z3376,Z3376⟩⟩,⟨⟨Z657,Z4985,(R Z7753 u28 28),Z657⟩,⟨Z1559,(R Z5623 u107 107),Z1559,Z1559⟩,⟨Z2487,Z6807,Z2487,Z2487⟩,⟨Z3757,Z7204,Z3757,Z3757⟩⟩,⟨⟨(R Z808 u72 72),(R Z5250 u100 100),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1757,(R (R Z5754 u106 106) u107 107),Z1757,Z1757⟩,⟨Z2661,Z6884,Z2661,Z2661⟩,⟨(R Z4220 u107 107),Z7351,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36696 ok36696)
