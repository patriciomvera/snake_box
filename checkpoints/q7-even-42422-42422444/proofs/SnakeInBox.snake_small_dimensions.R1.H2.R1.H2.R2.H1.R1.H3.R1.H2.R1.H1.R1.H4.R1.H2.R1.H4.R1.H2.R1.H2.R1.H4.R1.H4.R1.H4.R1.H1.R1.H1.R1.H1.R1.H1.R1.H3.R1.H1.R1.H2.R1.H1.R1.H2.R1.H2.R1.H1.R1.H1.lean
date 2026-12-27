import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s25976 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 102261695397912) (lf 155653) (lf 155653)) (node (lf 12282388627) (lf 7822257256844736544822) (lf 12282388627) (lf 12282388627)) (node (lf 6510321755) (lf 111060070252556) (lf 6510321755) (lf 6510321755)) (lf 3506491)) (node (node (lf 5435957261) (lf 1026906483659063324) (lf 5435957261) (lf 5435957261)) (node (lf 96114251522628260181950494) (lf 102261695660090) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143297191) (lf 13154844740) (lf 131407143297191) (lf 131407143297191)) (lf 3506547)) (node (node (lf 10537361557) (lf 105564659515436) (lf 10537361557) (lf 10537361557)) (node (lf 44535120453701) (lf 1144024264971468872) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056403) (lf 1071957875780075532) (lf 2056403) (lf 2056403)) (lf 11543830572)) (node (node (lf 1035927981061849222) (lf 116560715481146) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726246480931749908) (lf 16442933274) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902398014) (lf 828759099599880230) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1035937874518523976))) (node (node (node (lf 7158066364012550996100) (lf 123151745466392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015642841255) (lf 8486403093894271664182) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825498701911) (lf 91269531746326) (lf 69825498701911) (lf 69825498701911)) (lf 3490121)) (node (node (lf 12013707411) (lf 1008900880973791272) (lf 12013707411) (lf 12013707411)) (node (lf 106115691389105) (lf 9371846814931498893376) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288176133265261609034) (lf 13154107460) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473789)) (node (node (lf 4228112407) (lf 837764094731173932) (lf 4228112407) (lf 4228112407)) (node (lf 113263322349706) (lf 9372062998708729348180) (lf 113263322349706) (lf 113263322349706)) (node (lf 8121147447) (lf 7969876226739257507860) (lf 8121147447) (lf 8121147447)) (lf 12482723851)) (node (node (lf 1417261) (lf 136352327729216) (lf 1417261) (lf 1417261)) (node (lf 52232775720983) (lf 16443293766) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 101166881685552) (lf 3293453) (lf 3293453)) (lf 9329000534))) (node (node (node (lf 1237127) (lf 109961632350236) (lf 1237127) (lf 1237127)) (node (lf 136352328261814) (lf 1116992771199811638) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101272273) (lf 114359544709146) (lf 15101272273) (lf 15101272273)) (lf 3391835)) (node (node (lf 116558232961156) (lf 17046683688) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 13503516619794991923246) (lf 7453151215494289850380) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1105944)) (node (node (lf 6644097059) (lf 954857686116761644) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 1035951066443415642) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 909828289865531414) (lf 206716307161204) (lf 206716307161204)) (lf 15301927012)) (node (node (lf 103915460010125) (lf 14227947604) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882121) (lf 134702523662358) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375389) (lf 972891881070067792) (lf 3375389) (lf 3375389)) (lf 1144037459715145824))) (node (node (node (lf 95118293082253) (lf 864776897476165660) (lf 95118293082253) (lf 95118293082253)) (node (lf 9224227823600260169882) (lf 864793389076840506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789637) (lf 111061815083046) (lf 15369789637) (lf 15369789637)) (lf 3359079)) (node (node (lf 153937533673492) (lf 1117009263874179112) (lf 153937533673492) (lf 153937533673492)) (node (lf 954873085387358340) (lf 1117002666804428872) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931)) (lf 819740903416971292)) (node (node (lf 125905692565637) (lf 1144008871808679980) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448521) (lf 9371981940512506298464) (lf 14027448521) (lf 14027448521)) (node (lf 1711434936395595868) (lf 7305676355290286866468) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 100064618528822)) (node (node (lf 35737416622121) (lf 125359358771296) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930377) (lf 134704671424600) (lf 136904298930377) (lf 136904298930377)) (lf 3309867) (lf 12885426200)))) (node (node (node (node (lf 1204357) (lf 105558888153112) (lf 1204357) (lf 1204357)) (node (lf 1499191) (lf 8486340043499488362550) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 91269397528596) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 14026940557) (lf 8486511165991677591580) (lf 14026940557) (lf 14026940557)) (node (lf 140200551866551) (lf 1008908578226700346) (lf 140200551866551) (lf 140200551866551)) (node (lf 2040039) (lf 14497022040) (lf 2040039) (lf 2040039)) (lf 3408249)) (node (node (lf 121506572230797) (lf 11543461932) (lf 121506572230797) (lf 121506572230797)) (node (lf 12101460473106039095364) (lf 116555346788436) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1728691) (lf 5682272796012252938260) (lf 1728691) (lf 1728691)) (lf 954857688331354156)) (node (node (lf 162730942472228) (lf 125356808634426) (lf 162730942472228) (lf 162730942472228)) (node (lf 119311307530389) (lf 16443031590) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204511772862) (lf 936849888703545382) (lf 140204511772862) (lf 140204511772862)) (lf 116554273030155))) (node (node (node (lf 4630683653) (lf 139646433312792) (lf 4630683653) (lf 4630683653)) (node (lf 135801968320663) (lf 954863182601158710) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825364451407) (lf 108861718052886) (lf 69825364451407) (lf 69825364451407)) (lf 3178833)) (node (node (lf 14161207443) (lf 12214255656) (lf 14161207443) (lf 14161207443)) (node (lf 12953559225) (lf 9371900858127027437632) (lf 12953559225) (lf 12953559225)) (node (lf 1941613) (lf 118760544075846) (lf 1941613) (lf 1941613)) (lf 3383707)) (node (node (lf 15100780689) (lf 864785692495446060) (lf 15100780689) (lf 15100780689)) (node (lf 5436432453) (lf 136347495645270) (lf 5436432453) (lf 5436432453)) (node (lf 7986798679) (lf 828747003898052630) (lf 7986798679) (lf 7986798679)) (lf 13422878792)) (node (node (lf 59926403964941) (lf 13422510152) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232641372183) (lf 16845979722) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 104465953439806) (lf 3260687) (lf 3260687)) (lf 139647305891926))) (node (node (node (lf 106507) (lf 123155772080156) (lf 106507) (lf 106507)) (node (lf 32439015923739) (lf 9150593966940080570422) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 12349374500) (lf 7181492323) (lf 7181492323)) (lf 3318163)) (node (node (lf 47830836387863) (lf 102260621656104) (lf 47830836387863) (lf 47830836387863)) (node (lf 15235375299) (lf 9371981922920320254016) (lf 15235375299) (lf 15235375299)) (node (lf 139654017630414) (lf 6051225687487578062860) (lf 139654017630414) (lf 139654017630414)) (lf 116557292929048)) (node (node (lf 12013838499) (lf 1035922479141011500) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 1035953265466703962) (lf 6375989323) (lf 6375989323)) (node (lf 16712130745) (lf 6493992588950267789338) (lf 16712130745) (lf 16712130745)) (lf 15435874315)) (node (node (lf 8707655931444491223180) (lf 15033172054) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769429) (lf 1130494776270176282) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 7969903274725300846660) (lf 3211559) (lf 3211559)) (lf 136348770959466))) (node (node (node (lf 774704907479523466) (lf 900805693421453340) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953559213) (lf 7822320309438543102010) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 96768432144426) (lf 15369543845) (lf 15369543845)) (lf 3359083)) (node (node (lf 85232590831888008332066826) (lf 7114244136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026937276696404100) (lf 109958277054536) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 811091) (lf 7453250294686092181516) (lf 811091) (lf 811091)) (lf 85771235967004)) (node (node (lf 125355399856260) (lf 109963377180726) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101206673) (lf 9371981942711529554020) (lf 15101206673) (lf 15101206673)) (node (lf 2007277) (lf 7969786163542802956324) (lf 2007277) (lf 2007277)) (lf 102260353220619)) (node (node (lf 91880723694654925561987088) (lf 139653010145376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354006204616) (lf 936857581996605510) (lf 136354006204616) (lf 136354006204616)) (lf 3522861) (lf 737304)))) (node (node (node (node (lf 1335431) (lf 954873077803057176) (lf 1335431) (lf 1335431)) (node (lf 11437512784544503578662) (lf 864791190053584950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 108861583835156) (lf 6241820701) (lf 6241820701)) (lf 3506497)) (node (node (lf 1204243) (lf 8486529180390187106332) (lf 1204243) (lf 1204243)) (node (lf 139650863194294) (lf 9150620990736868098106) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876169) (lf 111063425695806) (lf 1876169) (lf 1876169)) (lf 3506553)) (node (node (lf 12684861581) (lf 11543593004) (lf 12684861581) (lf 12684861581)) (node (lf 13490512069) (lf 116555346821204) (lf 13490512069) (lf 13490512069)) (node (lf 958549) (lf 7231862348601457147924) (lf 958549) (lf 958549)) (lf 94567328858156)) (node (node (lf 90068884478223274941366282) (lf 109964048269376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307415701) (lf 16845766704) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293443) (lf 7969786166841337839658) (lf 3293443) (lf 3293443)) (lf 116555346771979))) (node (node (node (lf 11074183301) (lf 1008892084880736284) (lf 11074183301) (lf 11074183301)) (node (lf 9076626847213796245654) (lf 9371900852629469298742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738600517712) (lf 10067099670) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473749)) (node (node (lf 46730922074131) (lf 14227767336) (lf 46730922074131) (lf 46730922074131)) (node (lf 1597507) (lf 1116998268757917760) (lf 1597507) (lf 1597507)) (node (lf 893029) (lf 118760812511306) (lf 893029) (lf 893029)) (lf 3506559)) (node (node (lf 15033663632) (lf 864785693569187884) (lf 15033663632) (lf 15033663632)) (node (lf 6241738765) (lf 125351439925334) (lf 6241738765) (lf 6241738765)) (node (lf 16712130791) (lf 7231871356900223533078) (lf 16712130791) (lf 16712130791)) (lf 1106006)) (node (node (lf 11068532859376786243596) (lf 13422641224) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1777753) (lf 16846094424) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 972885284000301124) (lf 3227927) (lf 3227927)) (lf 9060565082))) (node (node (node (lf 1155211) (lf 136349911810076) (lf 1155211) (lf 1155211)) (node (lf 11585104749883086422042) (lf 1035927976967716918) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007363) (lf 114360215797796) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 84023517546408279781031942) (lf 109957203165224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6778593349) (lf 954873077937373256) (lf 6778593349) (lf 6778593349)) (node (lf 1958097) (lf 7010456379322219577356) (lf 1958097) (lf 1958097)) (lf 9328869400)) (node (node (lf 15235080355) (lf 1035922479141044268) (lf 15235080355) (lf 15235080355)) (node (lf 16040730831) (lf 1144040757645852762) (lf 16040730831) (lf 16040730831)) (node (lf 1040507) (lf 7453250302382673575962) (lf 1040507) (lf 1040507)) (lf 16644104312)) (node (node (lf 3288719403) (lf 16643981398) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865689) (lf 137999044821018) (lf 66526426865689) (lf 66526426865689)) (node (lf 3408169) (lf 1071964470836445252) (lf 3408169) (lf 3408169)) (lf 85767678558232))) (node (node (node (lf 1187979) (lf 9150485866255372320796) (lf 1187979) (lf 1187979)) (node (lf 1564735) (lf 9371846811632964010042) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219142) (lf 111062083518506) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3285391)) (node (node (lf 85772310036618) (lf 139646433181736) (lf 85772310036618) (lf 85772310036618)) (node (lf 98531217821735768159698950) (lf 1008916274808094792) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023669) (lf 828759097855049740) (lf 2023669) (lf 2023669)) (lf 1105960)) (node (node (lf 88858040197222780681601030) (lf 123157516910646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107603027) (lf 9372063008604333998182) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 936849888569327652) (lf 1941693) (lf 1941693)) (lf 102263910383674)) (node (node (lf 12953460909) (lf 139653278580836) (lf 12953460909) (lf 12953460909)) (node (lf 51133398212635) (lf 81373255860236) (lf 51133398212635) (lf 51133398212635)) (lf 3309873) (lf 868376)))) (node (node (node (node (lf 1597579) (lf 1144024264971190296) (lf 1597579) (lf 1597579)) (node (lf 105015777091763) (lf 7822320307239519846454) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832803997) (lf 9932881940) (lf 14832803997) (lf 14832803997)) (lf 3260743)) (node (node (lf 3422773267) (lf 9372062967922403770396) (lf 3422773267) (lf 3422773267)) (node (lf 21475369022) (lf 9372062984415078187066) (lf 21475369022) (lf 21475369022)) (node (lf 59930564976683) (lf 108864805060676) (lf 59930564976683) (lf 59930564976683)) (lf 3375485)) (node (node (lf 8117414155484147122316) (lf 7822239236948668891180) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564270277) (lf 9150611997831264501844) (lf 14564270277) (lf 14564270277)) (node (lf 2023543) (lf 855785094202769428) (lf 2023543) (lf 2023543)) (lf 1144008872681259052)) (node (node (lf 94569476931722) (lf 123158187999296) (lf 94569476931722) (lf 94569476931722)) (node (lf 9002984002601856041108) (lf 16845881406) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3547567) (lf 101166479032362) (lf 3547567) (lf 3547567)) (lf 9328869462))) (node (node (node (lf 1105927) (lf 9150359765465805717532) (lf 1105927) (lf 1105927)) (node (lf 12886417590) (lf 1035927976699150390) (lf 12886417590) (lf 12886417590)) (node (lf 1585320401323098192) (lf 12349292570) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3408215)) (node (node (lf 117108525670533) (lf 15301640232) (lf 117108525670533) (lf 117108525670533)) (node (lf 13356277955) (lf 105560230543424) (lf 13356277955) (lf 13356277955)) (node (lf 1941677) (lf 130855843250256) (lf 1941677) (lf 1941677)) (lf 9060401163)) (node (node (lf 2617548835) (lf 9150485875051465343020) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285802479684) (lf 136347495776342) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16577781943) (lf 7969741119849947774998) (lf 16577781943) (lf 16577781943)) (lf 737291)) (node (node (lf 130303739125901) (lf 14227816532) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106603545) (lf 1130496974353940492) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522841) (lf 108863999950918) (lf 3522841) (lf 3522841)) (lf 139646433181707))) (node (node (node (lf 1155085) (lf 7379562406379015110684) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029098) (lf 9372062982216054931510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13134604257418382426180) (lf 96768163708966) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424613)) (node (node (lf 12215050374) (lf 1144024264971190312) (lf 12215050374) (lf 12215050374)) (node (lf 125908377182403) (lf 9150539933640156676168) (lf 125908377182403) (lf 125908377182403)) (node (lf 1712305) (lf 828752500785184780) (lf 1712305) (lf 1712305)) (lf 774704907143184412)) (node (node (lf 1351717) (lf 1026915280154820652) (lf 1351717) (lf 1351717)) (node (lf 1071971074416656582) (lf 8486529217773582450784) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2089211) (lf 6272640672762163413028) (lf 2089211) (lf 2089211)) (lf 17046683659)) (node (node (lf 4228243499) (lf 15435874394) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 134701181026340) (lf 66526426767385) (lf 66526426767385)) (lf 3162411) (lf 94563771711512))) (node (node (node (lf 1695879) (lf 954848890023739420) (lf 1695879) (lf 1695879)) (node (lf 34638576148527) (lf 9371900854828492554298) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007335) (lf 111062486171696) (lf 15504007335) (lf 15504007335)) (lf 3359091)) (node (node (lf 1286173) (lf 139646433312808) (lf 1286173) (lf 1286173)) (node (lf 1035937878814244998) (lf 9371972920119112007752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023651) (lf 909828289194442764) (lf 2023651) (lf 2023651)) (lf 9060401192)) (node (node (lf 100066766635142) (lf 136351656640566) (lf 100066766635142) (lf 100066766635142)) (node (lf 116562394103954) (lf 16442884116) (lf 116562394103954) (lf 116562394103954)) (node (lf 69826975096895) (lf 7969885242734605287460) (lf 69826975096895) (lf 69826975096895)) (lf 109960223178824)) (node (node (lf 1466419) (lf 16643981418) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 96766418878476) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522871) (lf 864791188308672536))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144016568389681176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550824099) (lf 837769592020877366) (lf 12550824099) (lf 12550824099)) (node (lf 6241869909) (lf 114358605185036) (lf 6241869909) (lf 6241869909)) (lf 3522875)) (node (node (lf 5436219409) (lf 1035913683048022044) (lf 5436219409) (lf 5436219409)) (node (lf 106115691405495) (lf 1116994970223067194) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076870067985174806694) (lf 13289062470) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539315)) (node (node (lf 10537361549) (lf 109962706092076) (lf 10537361549) (lf 10537361549)) (node (lf 48933166964805) (lf 9372062992111659581512) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056371) (lf 7453340366678639755276) (lf 2056371) (lf 2056371)) (lf 11543085067)) (node (node (lf 26940786663461) (lf 12482953274) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400518164) (lf 16845586458) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310388927) (lf 855785095410728998) (lf 140204310388927) (lf 140204310388927)) (lf 1117002667811340360))) (node (node (node (lf 1409392645) (lf 125351037157400) (lf 1409392645) (lf 1409392645)) (node (lf 100617327796375) (lf 900819988146356278) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690001951) (lf 96767089967126) (lf 53332690001951) (lf 53332690001951)) (lf 3375437)) (node (node (lf 14161191059) (lf 1026915279751708712) (lf 14161191059) (lf 14161191059)) (node (lf 12953575609) (lf 954868679890862144) (lf 12953575609) (lf 12953575609)) (node (lf 109412288176133265261609002) (lf 130855037943876) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506557)) (node (node (lf 6375596055) (lf 8264979109117012951084) (lf 6375596055) (lf 6375596055)) (node (lf 13826089098) (lf 123151745499222) (lf 13826089098) (lf 13826089098)) (node (lf 8523800679) (lf 7969885233938512265236) (lf 8523800679) (lf 8523800679)) (lf 12483387450)) (node (node (lf 26941055131685) (lf 139650862661696) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106488855) (lf 13288562758) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 1071957878195994672) (lf 3162383) (lf 3162383)) (lf 136348502523990))) (node (node (node (lf 1368199) (lf 116558702215196) (lf 1368199) (lf 1368199)) (node (lf 16644571321) (lf 1144014369366687798) (lf 16644571321) (lf 16644571321)) (node (lf 123709823844560) (lf 91270471270436) (lf 123709823844560) (lf 123709823844560)) (lf 3440987)) (node (node (lf 954848892909928580) (lf 900819985864507432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161600707) (lf 1026926275271098432) (lf 14161600707) (lf 14161600707)) (node (lf 17114718439) (lf 7674512144379207122956) (lf 17114718439) (lf 17114718439)) (lf 1138712)) (node (node (lf 6644129827) (lf 9371900847131911159852) (lf 6644129827) (lf 6644129827)) (node (lf 5436465223) (lf 123152416637018) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583256) (lf 972878684648833046) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 15301640203)) (node (node (lf 130303739076749) (lf 136353669906516) (lf 130303739076749) (lf 130303739076749)) (node (lf 48934106505241) (lf 101165137092630) (lf 48934106505241) (lf 48934106505241)) (node (lf 3440925) (lf 118759604600920) (lf 3440925) (lf 3440925)) (lf 1144037459110920203))) (node (node (node (lf 6346382602072256233604) (lf 9371810766343270563868) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953559227) (lf 8412580091001303466042) (lf 12953559227) (lf 12953559227)) (node (lf 15369789605) (lf 114360350015526) (lf 15369789605) (lf 15369789605)) (lf 3408231)) (node (node (lf 1269787) (lf 1144030862041055272) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 1144024264971305032) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974899) (lf 828755799320117260) (lf 974899) (lf 974899)) (lf 954848892238331932)) (node (node (lf 94569074278532) (lf 9372062976718496792620) (lf 94569074278532) (lf 94569074278532)) (node (lf 15101206735) (lf 1117015860944126048) (lf 15101206735) (lf 15101206735)) (node (lf 2056429) (lf 7969759141945038684196) (lf 2056429) (lf 2056429)) (lf 100064886964278)) (node (node (lf 35737416605737) (lf 126458870415456) (lf 35737416605737) (lf 35737416605737)) (node (lf 1117015867454554312) (lf 118759604838488) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326251) (lf 13422362648)))) (node (node (node (node (lf 1335429) (lf 1008911876090232856) (lf 1335429) (lf 1335429)) (node (lf 30239992635415) (lf 7379562420672666271798) (lf 30239992635415) (lf 30239992635415)) (node (lf 794717) (lf 96766955749396) (lf 794717) (lf 794717)) (lf 3375425)) (node (node (lf 1450129) (lf 1008892085552283676) (lf 1450129) (lf 1450129)) (node (lf 105565935583414) (lf 9371954898024021098554) (lf 105565935583414) (lf 105565935583414)) (node (lf 1892553) (lf 1507422) (lf 1892553) (lf 1892553)) (lf 3424633)) (node (node (lf 10537312397) (lf 123156845821996) (lf 10537312397) (lf 10537312397)) (node (lf 1477229061188665412) (lf 1117009263874195540) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 9224480056518695862450) (lf 6124994653782087483412) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94567060389932)) (node (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 16845684774) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204511707326) (lf 7969885243834116915238) (lf 140204511707326) (lf 140204511707326)) (lf 116557561413716))) (node (node (node (lf 10000375941) (lf 1144050653250650136) (lf 10000375941) (lf 10000375941)) (node (lf 7010591510958326464662) (lf 8265096208204882935862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364451359) (lf 111060741341206) (lf 69825364451359) (lf 69825364451359)) (lf 3375445)) (node (node (lf 12013756563) (lf 12482723880) (lf 12013756563) (lf 12013756563)) (node (lf 12953559217) (lf 1008911876090413120) (lf 12953559217) (lf 12953559217)) (node (lf 7315742821) (lf 13288325190) (lf 7315742821) (lf 7315742821)) (lf 3408255)) (node (node (lf 15101075613) (lf 8265006130714777223212) (lf 15101075613) (lf 15101075613)) (node (lf 5436432397) (lf 1026943867054456918) (lf 5436432397) (lf 5436432397)) (node (lf 7986798647) (lf 6272631657866327261206) (lf 7986798647) (lf 7986798647)) (lf 13422911560)) (node (node (lf 26941055082509) (lf 123158724870216) (lf 26941055082509) (lf 26941055082509)) (node (lf 65427317907479) (lf 16443375696) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293455) (lf 1071961177267748926) (lf 3293455) (lf 3293455)) (lf 123151745499147))) (node (node (node (lf 221195) (lf 125354795368476) (lf 221195) (lf 221195)) (node (lf 11585104751532957909034) (lf 8486529194683838267446) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504023779) (lf 104464611000356) (lf 15504023779) (lf 15504023779)) (lf 3375457)) (node (node (lf 47832447000599) (lf 1035930175722176552) (lf 47832447000599) (lf 47832447000599)) (node (lf 8338874188302428700867) (lf 1116998268758081600) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 6272586616372495335436) (lf 1958125) (lf 1958125)) (lf 116557561364504)) (node (node (lf 15235063971) (lf 1116987273641639980) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 125351439925338) (lf 6375989319) (lf 6375989319)) (node (lf 16711884985) (lf 7453223280784909303834) (lf 16711884985) (lf 16711884985)) (lf 1106026)) (node (node (lf 8707709976289488486540) (lf 15301640278) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53332287332377) (lf 1130496975293464602) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227943) (lf 7969930296323065118788) (lf 3227943) (lf 3227943)) (lf 139646433312779))) (node (node (node (lf 774704907278172292) (lf 8265042150715703230492) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953559197) (lf 8486403096093294919738) (lf 12953559197) (lf 12953559197)) (node (lf 9003074083391570215076) (lf 12349423658) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391851)) (node (node (lf 85232590957989897477251082) (lf 136347495612456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630687899719) (lf 1117002666804461640) (lf 56630687899719) (lf 56630687899719)) (node (lf 811059) (lf 7969759128750899150860) (lf 811059) (lf 811059)) (lf 1116978478823964700)) (node (node (lf 1026915284114751620) (lf 116560447045686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1008921229322158224) (lf 1117018059967381604) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007261) (lf 882806693040783396) (lf 2007261) (lf 2007261)) (lf 102263910252602)) (node (node (lf 11215841098488869093392) (lf 126459138850916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354476007624) (lf 1130517868967493702) (lf 136354476007624) (lf 136354476007624)) (lf 3178801) (lf 15033171992)))) (node (node (node (node (lf 1597575) (lf 109956934729752) (lf 1597575) (lf 1597575)) (node (lf 11437512784544503578646) (lf 8412580088802280210486) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761885) (lf 111060607123476) (lf 761885) (lf 761885)) (lf 3522881)) (node (node (lf 1543675923) (lf 9371972895929856196636) (lf 1543675923) (lf 1543675923)) (node (lf 139650796044470) (lf 9371981919621785370682) (lf 139650796044470) (lf 139650796044470)) (node (lf 16711983305) (lf 114361960628286) (lf 16711983305) (lf 16711983305)) (lf 3539321)) (node (node (lf 14832345229) (lf 136350985551916) (lf 14832345229) (lf 14832345229)) (node (lf 14027399367) (lf 1117009263874228308) (lf 14027399367) (lf 14027399367)) (node (lf 2040053) (lf 7969732111551181389844) (lf 2040053) (lf 2040053)) (lf 1035922481624170540)) (node (node (lf 90068884532267570048622602) (lf 116561118134336) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510330671253) (lf 2007224) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 855785095679164458) (lf 3318163) (lf 3318163)) (lf 116557561544788))) (node (node (node (lf 13221666949) (lf 1116978477548240924) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651826838) (lf 100061598629942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457348696) (lf 90170288537626) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490133)) (node (node (lf 46731190542357) (lf 704552) (lf 46731190542357) (lf 46731190542357)) (node (lf 4765294659) (lf 1144019866924793920) (lf 4765294659) (lf 4765294659)) (node (lf 7315693613) (lf 13556760650) (lf 7315693613) (lf 7315693613)) (lf 3539327)) (node (node (lf 15033958556) (lf 7822320301741961707564) (lf 15033958556) (lf 15033958556)) (node (lf 7315480589) (lf 1144039658134208598) (lf 7315480589) (lf 7315480589)) (node (lf 16712130743) (lf 7305658333195195957270) (lf 16712130743) (lf 16712130743)) (lf 704523)) (node (node (lf 97318390292645) (lf 136352864600136) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348821) (lf 2007134) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277079) (lf 909835988728627270) (lf 3277079) (lf 3277079)) (lf 9329000538))) (node (node (node (lf 1269899) (lf 139648446742556) (lf 1269899) (lf 1269899)) (node (lf 105016045559979) (lf 9150620988537844842550) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504007331) (lf 118758262374436) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 100065692762246) (lf 1026930672914726952) (lf 100065692762246) (lf 100065692762246)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958065) (lf 7453178237092054122508) (lf 1958065) (lf 1958065)) (lf 123154362794008)) (node (node (lf 12013887651) (lf 94565114265644) (lf 12013887651) (lf 12013887651)) (node (lf 13893198023) (lf 136347495776346) (lf 13893198023) (lf 13893198023)) (node (lf 1007723) (lf 909828290133966874) (lf 1007723) (lf 1007723)) (lf 16643981323)) (node (node (lf 3288719399) (lf 17046683734) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 1130534358689366042) (lf 66526963769417) (lf 66526963769417)) (node (lf 3424553) (lf 1071971067906211920) (lf 3424553) (lf 3424553)) (lf 327704))) (node (node (node (lf 1187975) (lf 9371846795140289593372) (lf 1187975) (lf 1187975)) (node (lf 35738356244535) (lf 8265096210403906191418) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012121219110) (lf 12349472816) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3309935)) (node (node (lf 102265051635850) (lf 1117015860944044072) (lf 102265051635850) (lf 102265051635850)) (node (lf 127007486173379) (lf 9150593976835685220424) (lf 127007486173379) (lf 127007486173379)) (node (lf 2007267) (lf 7969786150348663422988) (lf 2007267) (lf 2007267)) (lf 327691)) (node (node (lf 88859811084653856798556166) (lf 125356540198966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107619411) (lf 1144050653250650218) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 972878685588357156) (lf 1810621) (lf 1810621)) (lf 1116994971498381370)) (node (node (lf 11879686289) (lf 15435907174) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 90169349013516) (lf 52232909840411) (lf 52232909840411)) (lf 3359031) (lf 16643981336)))) (node (node (node (node (lf 1335443) (lf 116554004594712) (lf 1335443) (lf 1335443)) (node (lf 105015777091751) (lf 900819987072614454) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160135106716) (lf 130851816718356) (lf 123160135106716) (lf 123160135106716)) (lf 3342663)) (node (node (lf 5570256915) (lf 11543085096) (lf 5570256915) (lf 5570256915)) (node (lf 175926223028272) (lf 7822320312737077985344) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076801099) (lf 111063828348996) (lf 61030076801099) (lf 61030076801099)) (lf 3391869)) (node (node (lf 2080595991) (lf 8412535047308448284716) (lf 2080595991) (lf 2080595991)) (node (lf 972891882211819716) (lf 9150621005030519259220) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523817079) (lf 972878684514615316) (lf 8523817079) (lf 8523817079)) (lf 12214919222)) (node (node (lf 102266125508746) (lf 125357211287616) (lf 102266125508746) (lf 102266125508746)) (node (lf 9003002017000365523092) (lf 16443277380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 7453367404769078444074) (lf 3383707) (lf 3383707)) (lf 123154362794070))) (node (node (node (lf 188423) (lf 100066027552796) (lf 188423) (lf 188423)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890961617) (lf 107762474844186) (lf 123709890961617) (lf 123709890961617)) (lf 3424599)) (node (node (lf 85771907383428) (lf 15435874344) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624713411) (lf 1144019866924826688) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 14496284760) (lf 15906676909) (lf 15906676909)) (lf 85771235328024)) (node (node (lf 2885984291) (lf 9371846803936382615596) (lf 2885984291) (lf 2885984291)) (node (lf 12249124504285399777292) (lf 139646433312854) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1144050661371723958) (lf 828755799991205910) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1138778)) (node (node (lf 103915728511141) (lf 123159530176596) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287348809) (lf 792710508083281932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195163) (lf 936859785516154954) (lf 3195163) (lf 3195163)) (lf 139647305891930))) (node (node (node (lf 24740957921293) (lf 864776896133988380) (lf 24740957921293) (lf 24740957921293)) (node (lf 9224227824150620029082) (lf 7379562422871689527354) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134604257418382426148) (lf 12349390886) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457381)) (node (node (lf 48929945346069) (lf 116554004594728) (lf 48929945346069) (lf 48929945346069)) (node (lf 125908377215173) (lf 9371900862525073948744) (lf 125908377215173) (lf 125908377215173)) (node (lf 130857723101360) (lf 7305649320498383061004) (lf 130857723101360) (lf 130857723101360)) (lf 10470088732)) (node (node (lf 55528357437477) (lf 9150611975841031946284) (lf 55528357437477) (lf 55528357437477)) (node (lf 1712209) (lf 1026943867457142880) (lf 1712209) (lf 1712209)) (node (lf 2056379) (lf 828753601907441700) (lf 2056379) (lf 2056379)) (lf 837769595577647158)) (node (node (lf 4228243495) (lf 868442) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493385) (lf 1130500274633703462) (lf 123709622493385) (lf 123709622493385)) (lf 3195179) (lf 1035922479140667416))) (node (node (node (lf 113259362467974) (lf 85767947468828) (lf 113259362467974) (lf 113259362467974)) (node (lf 34638576148511) (lf 1144016568389910586) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040911047) (lf 114361021104176) (lf 16040911047) (lf 16040911047)) (lf 3391859)) (node (node (lf 15944730714125) (lf 1144050653250650152) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177416278150) (lf 1035937872572366920) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023635) (lf 936849886958714892) (lf 2023635) (lf 2023635)) (lf 9329000488)) (node (node (lf 126455045701766) (lf 139650191573046) (lf 126455045701766) (lf 126455045701766)) (node (lf 1744981) (lf 16845537300) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 828755801064947750) (lf 69826438225983) (lf 69826438225983)) (lf 109960491614280)) (node (node (lf 3959873587) (lf 17046683754) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 12349177868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359035) (lf 100061598367768))))) (node (node (node (node (node (lf 1106053) (lf 900825483422728216) (lf 1106053) (lf 1106053)) (node (lf 12550824083) (lf 837769592289312822) (lf 12550824083) (lf 12550824083)) (node (lf 761947) (lf 82473304375316) (lf 761947) (lf 761947)) (lf 3211583)) (node (node (lf 1187981) (lf 85769021243420) (lf 1187981) (lf 1187981)) (node (lf 140200686117051) (lf 1144016568389943354) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892581) (lf 13557497930) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 14832345243) (lf 116559775957036) (lf 14832345243) (lf 14832345243)) (node (lf 48933703852103) (lf 116554273046612) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859795) (lf 7969876222341210996748) (lf 1859795) (lf 1859795)) (lf 11543863340)) (node (node (lf 162730472685604) (lf 12482986042) (lf 162730472685604) (lf 162730472685604)) (node (lf 121510599237843) (lf 16443015204) (lf 121510599237843) (lf 121510599237843)) (node (lf 140204511772910) (lf 882806693175001126) (lf 140204511772910) (lf 140204511772910)) (lf 1144024265575612488))) (node (node (node (lf 2483134469) (lf 136347495612440) (lf 2483134469) (lf 2483134469)) (node (lf 105015642742935) (lf 9150485880549023481910) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701855) (lf 12349259798) (lf 69825498701855) (lf 69825498701855)) (lf 3457357)) (node (node (lf 10403111059) (lf 1116987273641295912) (lf 10403111059) (lf 10403111059)) (node (lf 12953575601) (lf 954868681233039424) (lf 12953575601) (lf 12953575601)) (node (lf 109412288167125515646877738) (lf 111063962566726) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539325)) (node (node (lf 6375858207) (lf 8486340038001930223660) (lf 6375858207) (lf 6375858207)) (node (lf 13624688778) (lf 125351037190230) (lf 13624688778) (lf 13624688778)) (node (lf 8523800663) (lf 7674755343157132083220) (lf 8523800663) (lf 8523800663)) (lf 12886007872)) (node (node (lf 26941055131661) (lf 116561655005256) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641470487) (lf 16845946950) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211535) (lf 7969885249331675054128) (lf 3211535) (lf 3211535)) (lf 139647037456470))) (node (node (node (lf 1630343) (lf 10469687324) (lf 1630343) (lf 1630343)) (node (lf 1531963) (lf 8412724203990356328502) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 93469494558756) (lf 6913040483) (lf 6913040483)) (lf 3473755)) (node (node (lf 116558702747780) (lf 1035927976698888232) (lf 116558702747780) (lf 116558702747780)) (node (lf 15235342531) (lf 9371972915721065496640) (lf 15235342531) (lf 15235342531)) (node (lf 16040911055) (lf 6124994649384040972300) (lf 16040911055) (lf 16040911055)) (lf 109960223064088)) (node (node (lf 11208532131) (lf 94564040491052) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 1117015860944044122) (lf 6376005711) (lf 6376005711)) (node (lf 206716307144792) (lf 7969885235038023893014) (lf 206716307144792) (lf 206716307144792)) (lf 15301959780)) (node (node (lf 6936768500368374268044) (lf 139652204838996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882073) (lf 138001058545686) (lf 66526426882073) (lf 66526426882073)) (node (lf 3522845) (lf 1071975470918910040) (lf 3522845) (lf 3522845)) (lf 1144037459983581280))) (node (node (node (lf 702640716170477700) (lf 7822320292945868685340) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12685107373) (lf 8486367067296275890234) (lf 12685107373) (lf 12685107373)) (node (lf 15906676933) (lf 118758396592166) (lf 15906676933) (lf 15906676933)) (lf 3424615)) (node (node (lf 50031738724379) (lf 6040502312) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670170696942895236) (lf 1008916274136957000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007715) (lf 7010528436916257636364) (lf 1007715) (lf 1007715)) (lf 85771235803164)) (node (node (lf 125355869642914) (lf 102266795671606) (lf 125355869642914) (lf 125355869642914)) (node (lf 15101206729) (lf 1144037459111002208) (lf 15101206729) (lf 15101206729)) (node (lf 2056413) (lf 828759099465662500) (lf 2056413) (lf 2056413)) (lf 100064886997046)) (node (node (lf 26941055115281) (lf 15033253984) (lf 26941055115281) (lf 26941055115281)) (node (lf 123159866671304) (lf 138003206307928) (lf 123159866671304) (lf 123159866671304)) (lf 3391789) (lf 14227767320)))) (node (node (node (node (lf 1597573) (lf 1116998268757737496) (lf 1597573) (lf 1597573)) (node (lf 34638307581975) (lf 7822284278442500816950) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321693) (lf 12349243412) (lf 6510321693) (lf 6510321693)) (lf 3408193)) (node (node (lf 1712273) (lf 9150593952646429409308) (lf 1712273) (lf 1712273)) (node (lf 1144019871287689398) (lf 1026922976736215098) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16711999689) (lf 15973417070) (lf 16711999689) (lf 16711999689)) (lf 3449251)) (node (node (lf 12684861589) (lf 125355869110316) (lf 12684861589) (lf 12684861589)) (node (lf 1477229061658452038) (lf 1144030862041071700) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 991349) (lf 7453160227091591118868) (lf 991349) (lf 991349)) (lf 94567328825388)) (node (node (lf 58827831877675) (lf 12483117114) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510599237829) (lf 16845717546) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227907) (lf 828759099868315690) (lf 3227907) (lf 3227907)) (lf 1008922874092453972))) (node (node (node (lf 11074117765) (lf 10469310492) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925158) (lf 8486457137089800208438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 114359276273686) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 14161240211) (lf 12885426216) (lf 14161240211) (lf 14161240211)) (node (lf 12953526449) (lf 1026926274868330560) (lf 12953526449) (lf 12953526449)) (node (lf 893035) (lf 130855172161606) (lf 893035) (lf 893035)) (lf 3441023)) (node (node (lf 15101075601) (lf 8412580083304722071596) (lf 15101075601) (lf 15101075601)) (node (lf 6241738821) (lf 1117015860944044118) (lf 6241738821) (lf 6241738821)) (node (lf 7986667575) (lf 828752501456273430) (lf 7986667575) (lf 7986667575)) (lf 14228185172)) (node (node (lf 11068532859376786292772) (lf 125357748158536) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 103367511432038939215151174) (lf 16846028880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 909834889216999492) (lf 3326223) (lf 3326223)) (lf 123154631229530))) (node (node (node (lf 352267) (lf 126454307012636) (lf 352267) (lf 352267)) (node (lf 11585104751532957909018) (lf 1026920777712959542) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789635) (lf 108862657576996) (lf 15369789635) (lf 15369789635)) (lf 3408225)) (node (node (lf 84022336846697872777953286) (lf 102261695397928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 1144019866924957760) (lf 1613893) (lf 1613893)) (node (lf 16040960209) (lf 6493947545257412608012) (lf 16040960209) (lf 16040960209)) (lf 9060401176)) (node (node (lf 11476983971) (lf 1008900880974168108) (lf 11476983971) (lf 11476983971)) (node (lf 14027448523) (lf 1144039658134208602) (lf 14027448523) (lf 14027448523)) (node (lf 1121531563521802424) (lf 828753601236353050) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 868363)) (node (node (lf 8707709974640019669132) (lf 15435874390) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426865737) (lf 1130512368456482842) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309863) (lf 936856480941473860) (lf 3309863) (lf 3309863)) (lf 10469212184))) (node (node (node (lf 253969) (lf 8486403079600620503068) (lf 253969) (lf 253969)) (node (lf 12684992669) (lf 900822187169611834) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 107763548586026) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 85232590957989897410068490) (lf 139646433148968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687948871) (lf 1144024264971337800) (lf 56630687948871) (lf 56630687948871)) (node (lf 679987) (lf 765688908775505932) (lf 679987) (lf 679987)) (lf 1144000076588236828)) (node (node (lf 125355869642884) (lf 12214517814) (lf 125355869642884) (lf 125355869642884)) (node (lf 1728595) (lf 1144039658134257764) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 891813892295540772) (lf 2007229) (lf 2007229)) (lf 1026922978950807610)) (node (node (lf 11215908654132681342992) (lf 15301689444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117015867454554312) (lf 1130517869235929162) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211569) (lf 15301640216)))) (node (node (node (node (lf 1204363) (lf 1008916274136809496) (lf 1204363) (lf 1204363)) (node (lf 11437512780695877238806) (lf 8486367065097252634678) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 114359142055956) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 1812111379) (lf 9371981903129110954012) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 1116994970223198266) (lf 1581121) (lf 1581121)) (node (lf 2040009) (lf 118760007204926) (lf 2040009) (lf 2040009)) (lf 3187075)) (node (node (lf 103914386137229) (lf 139649520484396) (lf 103914386137229) (lf 103914386137229)) (node (lf 14564270279) (lf 9150593983432754987092) (lf 14564270279) (lf 14564270279)) (node (lf 2007269) (lf 7969759133148945661972) (lf 2007269) (lf 2007269)) (lf 94567328989228)) (node (node (lf 90068884532267569981440010) (lf 12885606464) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834406084) (lf 2056376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3449251) (lf 909828291207708714) (lf 3449251) (lf 3449251)) (lf 1144030862041055243))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 1008906378532274230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348688) (lf 91269800181786) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539285)) (node (node (lf 46730922074117) (lf 737320) (lf 46730922074117) (lf 46730922074117)) (node (lf 6644342851) (lf 1008911876090445888) (lf 6644342851) (lf 6644342851)) (node (lf 892973) (lf 118761215164496) (lf 892973) (lf 892973)) (lf 9059893259)) (node (node (lf 123158188490896) (lf 900814489246040108) (lf 123158188490896) (lf 123158188490896)) (node (lf 7315529797) (lf 1117019159478976598) (lf 7315529797) (lf 7315529797)) (node (lf 17114783975) (lf 7453232285785140805654) (lf 17114783975) (lf 17114783975)) (lf 1138774)) (node (node (lf 97318390292621) (lf 139651399532616) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106603593) (lf 2056286) (lf 48934106603593) (lf 48934106603593)) (node (lf 3424537) (lf 936857586492899398) (lf 3424537) (lf 3424537)) (lf 136348770959450))) (node (node (node (lf 1400971) (lf 7379517370382741323804) (lf 1400971) (lf 1400971)) (node (lf 105015911276715) (lf 9371981917422762115126) (lf 105015911276715) (lf 105015911276715)) (node (lf 1035953273856082082) (lf 11006623780) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375461)) (node (node (lf 10134634630) (lf 109958276907048) (lf 10134634630) (lf 10134634630)) (node (lf 6778691653) (lf 8412670170690432434248) (lf 6778691653) (lf 6778691653)) (node (lf 1941713) (lf 693631314737446924) (lf 1941713) (lf 1941713)) (lf 136348502523928)) (node (node (lf 15235113123) (lf 1008900881645305900) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 139646433312858) (lf 16040714443) (lf 16040714443)) (node (lf 1007707) (lf 972878684917268506) (lf 1007707) (lf 1007707)) (lf 16644137080)) (node (node (lf 4228259887) (lf 15033172058) (lf 4228259887) (lf 4228259887)) (node (lf 53332287234073) (lf 101166076616740) (lf 53332287234073) (lf 53332287234073)) (lf 3457321) (lf 11543085080))) (node (node (node (lf 1695889) (lf 954848888949997596) (lf 1695889) (lf 1695889)) (node (lf 69823350956091) (lf 8412670162993851039802) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400238163494748198) (lf 107763951239216) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342703)) (node (node (lf 837755303000948874) (lf 1117019159478976552) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 927851487757353094) (lf 9371954905720602493000) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007219) (lf 882806691430170636) (lf 2007219) (lf 2007219)) (lf 102263909990440)) (node (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295916739) (lf 2056309) (lf 14295916739) (lf 14295916739)) (node (lf 1126034063100707004) (lf 101166076379172) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 1144016569262653498)) (node (node (lf 12953460881) (lf 136354877866086) (lf 12953460881) (lf 12953460881)) (node (lf 50033349713947) (lf 91268860657676) (lf 50033349713947) (lf 50033349713947)) (lf 3408183) (lf 17046683672)))) (node (node (node (node (lf 1597587) (lf 1008922871206674456) (lf 1597587) (lf 1597587)) (node (lf 105015777091735) (lf 8265042165009354391606) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690034775) (lf 84672461881366) (lf 53332690034775) (lf 53332690034775)) (lf 3408201)) (node (node (lf 10134659219) (lf 837764092583575592) (lf 10134659219) (lf 10134659219)) (node (lf 21475369008) (lf 900825484362317888) (lf 21475369008) (lf 21475369008)) (node (lf 61030076604459) (lf 114362363281476) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 4228112411) (lf 7379535393577343860780) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 1117009263874359380) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 7453367392674450538516) (lf 8121147495) (lf 8121147495)) (lf 12214951990)) (node (node (lf 837764100167843978) (lf 126456722931776) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9003002018649834291348) (lf 16845930564) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 936849889374634032) (lf 3178765) (lf 3178765)) (lf 123154631229526))) (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (node (lf 136352328261814) (lf 1144014369366655030) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305049) (lf 108861986488346) (lf 15101305049) (lf 15101305049)) (lf 3490135)) (node (node (lf 954848892909928580) (lf 868392) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161584323) (lf 1008911876761583680) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 130856380121176) (lf 1957999) (lf 1957999)) (lf 9060024344)) (node (node (lf 2886000675) (lf 954857684774584364) (lf 2886000675) (lf 2886000675)) (node (lf 12249124504285802430476) (lf 1144050653250650198) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2039929) (lf 765694406333644822) (lf 2039929) (lf 2039929)) (lf 15033491552)) (node (node (lf 97318390243469) (lf 125358553464916) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769431) (lf 134702523645972) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244315) (lf 972888582535184458) (lf 3244315) (lf 3244315)) (lf 1026943867054456843))) (node (node (node (lf 3020136461) (lf 8265006121918684200988) (lf 3020136461) (lf 3020136461)) (node (lf 9224227824150619963546) (lf 7822284280641524072506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 107763280150566) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3506533)) (node (node (lf 1261056275853262868) (lf 1026937269984591912) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 125908377182341) (lf 1008916274136924232) (lf 125908377182341) (lf 125908377182341)) (node (lf 1007735) (lf 7969732107153134878732) (lf 1007735) (lf 1007735)) (lf 10469212171)) (node (node (lf 10773348923200854310916) (lf 9371972904725949218860) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6510223433) (lf 9371972933313251541088) (lf 6510223433) (lf 6510223433)) (node (lf 1007725) (lf 828755800930730020) (lf 1007725) (lf 1007725)) (lf 900819990092513334)) (node (node (lf 7449468967) (lf 16643981402) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930389) (lf 1130512369261789222) (lf 136904298930389) (lf 136904298930389)) (lf 3244331) (lf 12214255640))) (node (node (node (lf 1187857) (lf 1008892084881113116) (lf 1187857) (lf 1187857)) (node (lf 69823216705591) (lf 1008908577555562554) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911015) (lf 118759067680816) (lf 16040911015) (lf 16040911015)) (lf 3424627)) (node (node (lf 1279072873654468620) (lf 100067101294636) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1035941177349128326) (lf 9371981927318366765128) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 972878683977744396) (lf 2023603) (lf 2023603)) (lf 136348502523944)) (node (node (lf 1035927981061849222) (lf 105565599039546) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102762974726248130400632900) (lf 16442900502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14093884496544902529118) (lf 7231889380094826070054) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 109957203165195)) (node (node (lf 12550856883) (lf 139654620758136) (lf 12550856883) (lf 12550856883)) (node (lf 104576584816600607743361050) (lf 107761535320076) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3391803) (lf 1144014369366392856))))) (node (node (node (node (node (lf 1138821) (lf 954868679756480536) (lf 1138821) (lf 1138821)) (node (lf 837769598262853778) (lf 8412553067204515938358) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869853) (lf 90169885884436) (lf 6241869853) (lf 6241869853)) (lf 3277119)) (node (node (lf 11879456909) (lf 1144000075715526684) (lf 11879456909) (lf 11879456909)) (node (lf 140200686117047) (lf 8486511182484352008250) (lf 140200686117047) (lf 140200686117047)) (node (lf 16711999717) (lf 13960151120) (lf 16711999717) (lf 16711999717)) (lf 3375481)) (node (node (lf 103914386186381) (lf 11543429164) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852101) (lf 1008922871206690900) (lf 48933703852101) (lf 48933703852101)) (node (lf 1859763) (lf 7969885229540465754124) (lf 1859763) (lf 1859763)) (lf 837764098019508268)) (node (node (lf 162730942472230) (lf 123157785346106) (lf 162730942472230) (lf 162730942472230)) (node (lf 119311307530437) (lf 16845668388) (lf 119311307530437) (lf 119311307530437)) (node (lf 1148555360443678910) (lf 909828290939273254) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 116557292978260))) (node (node (node (lf 4630618117) (lf 1117015860944044056) (lf 4630618117) (lf 4630618117)) (node (lf 135802505322663) (lf 9371846809433940754486) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 107762206408726) (lf 69825364451415) (lf 69825364451415)) (lf 3490125)) (node (node (lf 12013723795) (lf 1144008871808172072) (lf 12013723795) (lf 12013723795)) (node (lf 106115557171377) (lf 9150539929242110165056) (lf 106115557171377) (lf 106115557171377)) (node (lf 109412288176132714901618730) (lf 114362497499206) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3359103)) (node (node (lf 12953297041) (lf 837764095804915756) (lf 12953297041) (lf 12953297041)) (node (lf 113263322349706) (lf 7114276950) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800631) (lf 7969930269934786052116) (lf 8523800631) (lf 8523800631)) (lf 12885426187)) (node (node (lf 24741897609229) (lf 13422477384) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 16443326538) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 972881985465417790) (lf 3244303) (lf 3244303)) (lf 139646433148939))) (node (node (node (lf 1138699) (lf 10469720092) (lf 1138699) (lf 1138699)) (node (lf 34638576050203) (lf 8486511180285328752694) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 96768029491236) (lf 7181475939) (lf 7181475939)) (lf 3490139)) (node (node (lf 1237015) (lf 900822184887795752) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 1035933474525855808) (lf 14161633475) (lf 14161633475)) (node (lf 17114718415) (lf 6272568601973985820684) (lf 17114718415) (lf 17114718415)) (lf 109960491499544)) (node (node (lf 11476967587) (lf 1026915279752052780) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 1144037459110920282) (lf 5302214727) (lf 5302214727)) (node (lf 16712130777) (lf 6272631660065350516762) (lf 16712130777) (lf 16712130777)) (lf 15436144742)) (node (node (lf 8707709976289488486564) (lf 737366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287332425) (lf 137998776385558) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227941) (lf 891820484667686980) (lf 3227941) (lf 3227941)) (lf 125351439925259))) (node (node (node (lf 774698310208405636) (lf 900805693153017884) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12685107357) (lf 9150449853951027707962) (lf 12685107357) (lf 12685107357)) (node (lf 15906676901) (lf 11140841510) (lf 15906676901) (lf 15906676901)) (lf 3457383)) (node (node (lf 85231410240267290920763402) (lf 125351037157416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1026937276495052932) (lf 1026930672914874440) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1007699) (lf 7305676342096147333132) (lf 1007699) (lf 1007699)) (lf 85771235835932)) (node (node (lf 1026915284114751620) (lf 105565330604086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399313) (lf 9372063005305799114848) (lf 14027399313) (lf 14027399313)) (node (lf 2056381) (lf 7305703376888051138596) (lf 2056381) (lf 2056381)) (lf 100064887128118)) (node (node (lf 35737416572945) (lf 136354475212896) (lf 35737416572945) (lf 35737416572945)) (node (lf 136354476007636) (lf 1130514570432561222) (lf 136354476007636) (lf 136354476007636)) (lf 3457325) (lf 704536)))) (node (node (node (node (lf 1204359) (lf 1144019866924613656) (lf 1204359) (lf 1204359)) (node (lf 11437260579116744491030) (lf 864791189785149494) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761941) (lf 107762072190996) (lf 761941) (lf 761941)) (lf 3440961)) (node (node (lf 14027202705) (lf 9371954881531346681884) (lf 14027202705) (lf 14027202705)) (node (lf 139650863194298) (lf 9371972912422530613306) (lf 139650863194298) (lf 139650863194298)) (node (lf 2040037) (lf 108864402407486) (lf 2040037) (lf 2040037)) (lf 3473785)) (node (node (lf 14832345237) (lf 126455380754476) (lf 14832345237) (lf 14832345237)) (node (lf 114912455614661) (lf 1008922871206723668) (lf 114912455614661) (lf 114912455614661)) (node (lf 958565) (lf 7969669061156398088212) (lf 958565) (lf 958565)) (lf 94564040146955)) (node (node (lf 90067113590792198824411146) (lf 136351925076026) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121510599237781) (lf 16443113520) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260675) (lf 7453277332776530870314) (lf 3260675) (lf 3260675)) (lf 1026937269984591883))) (node (node (node (lf 13221601413) (lf 900805692213231644) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651925142) (lf 9150539923744552026166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018385) (lf 118757322850326) (lf 53332690018385) (lf 53332690018385)) (lf 3424597)) (node (node (lf 1220629) (lf 13422362664) (lf 1220629) (lf 1220629)) (node (lf 869299194305118384) (lf 105560230510656) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315742765) (lf 114362765934666) (lf 7315742765) (lf 7315742765)) (lf 3473791)) (node (node (lf 12886179984) (lf 8486367059599694495788) (lf 12886179984) (lf 12886179984)) (node (lf 5033730061) (lf 1144037459110920278) (lf 5033730061) (lf 5033730061)) (node (lf 17114800375) (lf 7453223278585886048278) (lf 17114800375) (lf 17114800375)) (lf 14227767307)) (node (node (lf 11068532857727317475340) (lf 126457259802696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151126) (lf 16443441240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 936856486981271620) (lf 3211543) (lf 3211543)) (lf 125351037190155))) (node (node (node (lf 614411) (lf 10469851164) (lf 614411) (lf 614411)) (node (lf 11585104751532957843482) (lf 9371972910223507357750) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789603) (lf 111061680865316) (lf 15369789603) (lf 15369789603)) (lf 3440993)) (node (node (lf 84023517438318590189256710) (lf 954873077803057192) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5704851525) (lf 9372062987713613070400) (lf 5704851525) (lf 5704851525)) (node (lf 16040960177) (lf 828747003226963980) (lf 16040960177) (lf 16040960177)) (lf 9328836632)) (node (node (lf 12013854883) (lf 1026915279752085548) (lf 12013854883) (lf 12013854883)) (node (lf 14027448519) (lf 1117019159478976602) (lf 14027448519) (lf 14027448519)) (node (lf 2056315) (lf 828755800259641370) (lf 2056315) (lf 2056315)) (lf 1138794)) (node (node (lf 8707709976289488437388) (lf 868438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972287513) (lf 1130514567479771162) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326247) (lf 8781587035567761784900) (lf 3326247) (lf 3326247)) (lf 900805692213133336))) (node (node (node (lf 81605370723245044590002182) (lf 900805694495195164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864795044787617948) (lf 9150485882748046737466) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 61029808136231) (lf 108863060230186) (lf 61029808136231) (lf 61029808136231)) (lf 3457387)) (node (node (lf 102814874558611) (lf 136347495645224) (lf 102814874558611) (lf 102814874558611)) (node (lf 98530627489893313900199942) (lf 8486511190180933402696) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 111830139851395718072385586) (lf 8781415867995595816972) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94567328481320)) (node (node (lf 56628540153895) (lf 12214550582) (lf 56628540153895) (lf 56628540153895)) (node (lf 5839167571) (lf 1144040757645885542) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 909828290805055524) (lf 1941725) (lf 1941725)) (lf 1035930178205564986)) (node (node (lf 106114751766673) (lf 136354743648356) (lf 106114751766673) (lf 106114751766673)) (node (lf 52233044189259) (lf 111058526912586) (lf 52233044189259) (lf 52233044189259)) (lf 3244337) (lf 15435874328)))) (node (node (node (node (lf 1335435) (lf 1117002666804314136) (lf 1335435) (lf 1335435)) (node (lf 11437512784544503480342) (lf 9150449851752004452406) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101304989) (lf 118757188632596) (lf 15101304989) (lf 15101304989)) (lf 3227975)) (node (node (lf 1812127763) (lf 1144000075715657756) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028272) (lf 1144016568390074426) (lf 175926223028272) (lf 175926223028272)) (node (lf 136354878750920) (lf 12751454270) (lf 136354878750920) (lf 136354878750920)) (lf 3219847)) (node (node (lf 121506572181645) (lf 7379517379178834346028) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027399365) (lf 9371954912317672259668) (lf 14027399365) (lf 14027399365)) (node (lf 2007253) (lf 7969786154746709934100) (lf 2007253) (lf 2007253)) (lf 1116987274916986924)) (node (node (lf 102815948431523) (lf 12885639232) (lf 102815948431523) (lf 102815948431523)) (node (lf 9003002018649834406036) (lf 16443228222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3514795) (lf 972878685991010346) (lf 3514795) (lf 3514795)) (lf 9060434006))) (node (node (node (lf 882795696851353733) (lf 774704903854850076) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 136902151184567) (lf 1026920777310191670) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457315920) (lf 96767358402586) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359063)) (node (node (lf 117108525670547) (lf 15033172008) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033746499) (lf 1026926274868363328) (lf 5033746499) (lf 5033746499)) (node (lf 1941733) (lf 13959413840) (lf 1941733) (lf 1941733)) (lf 1105931)) (node (node (lf 15033958544) (lf 900814490588217388) (lf 15033958544) (lf 15033958544)) (node (lf 5436383245) (lf 1144040757645852758) (lf 5436383245) (lf 5436383245)) (node (lf 17114783927) (lf 7674593214670058078230) (lf 17114783927) (lf 17114783927)) (lf 1106010)) (node (node (lf 95119232770189) (lf 14227783764) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 16846274670) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 972886383511928902) (lf 3490073) (lf 3490073)) (lf 139647037456474))) (node (node (node (lf 1663115) (lf 7379535384781250838556) (lf 1663115) (lf 1663115)) (node (lf 105015911276699) (lf 1144014369366818870) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 130852890460196) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 100065692762246) (lf 1117002666804314152) (lf 100065692762246) (lf 100065692762246)) (node (lf 117111478853827) (lf 954873079279550536) (lf 117111478853827) (lf 117111478853827)) (node (lf 1941681) (lf 8781343810401557757964) (lf 1941681) (lf 1941681)) (lf 139647305891864)) (node (node (lf 8338730055520019054755) (lf 9150593961442522431532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040714439) (lf 1144050653250650202) (lf 16040714439) (lf 16040714439)) (node (lf 1007675) (lf 101165405290522) (lf 1007675) (lf 1007675)) (lf 17046757502)) (node (node (lf 3154468903) (lf 15301640282) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 1103490771363348516) (lf 66526963769369) (lf 66526963769369)) (lf 3522857) (lf 900814488306286616))) (node (node (node (lf 1695883) (lf 8486457122796149047324) (lf 1695883) (lf 1695883)) (node (lf 69823350956087) (lf 8486457139288823463994) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012120989734) (lf 108863462883376) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3482023)) (node (node (lf 102264984453258) (lf 136347495776296) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486430125394151096454) (lf 9150611991234194735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056439) (lf 891813890684928012) (lf 2056439) (lf 2056439)) (lf 109960223064104)) (node (node (lf 127005875298467) (lf 12214681654) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916691) (lf 16845471756) (lf 14295916691) (lf 14295916691)) (node (lf 2089087) (lf 1071957877390688292) (lf 2089087) (lf 2089087)) (lf 105558888153099)) (node (node (lf 105564995944592) (lf 139653412798566) (lf 105564995944592) (lf 105564995944592)) (node (lf 104576584825608357357961290) (lf 93467883945996) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3424567) (lf 837769590141796376)))) (node (node (node (node (lf 1597603) (lf 1117009263874179096) (lf 1597603) (lf 1597603)) (node (lf 135802505339063) (lf 8412616117599299239990) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825498701915) (lf 90170020102166) (lf 69825498701915) (lf 69825498701915)) (lf 3457353)) (node (node (lf 10403094675) (lf 864785690750451752) (lf 10403094675) (lf 10403094675)) (node (lf 12953575613) (lf 9150485886046581620800) (lf 12953575613) (lf 12953575613)) (node (lf 58830516477995) (lf 118760409858116) (lf 58830516477995) (lf 58830516477995)) (lf 3441021)) (node (node (lf 6375596059) (lf 837764094462738476) (lf 6375596059) (lf 6375596059)) (node (lf 7181393995) (lf 1144030862041235540) (lf 7181393995) (lf 7181393995)) (node (lf 8121147479) (lf 7674728321559367811092) (lf 8121147479) (lf 8121147479)) (lf 12483354682)) (node (node (lf 102266058326154) (lf 12885770304) (lf 102266058326154) (lf 102266058326154)) (node (lf 52232775721031) (lf 13288513606) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 972878686393663536) (lf 3195149) (lf 3195149)) (lf 126452897726550))) (node (node (node (lf 581639) (lf 105563585773596) (lf 581639) (lf 581639)) (node (lf 16644513974) (lf 1026920777310224438) (lf 16644513974) (lf 16644513974)) (node (lf 15101305041) (lf 111061009776666) (lf 15101305041) (lf 15101305041)) (lf 3359067)) (node (node (lf 116558702747794) (lf 16643981352) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235326147) (lf 9150593972437638709312) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324327) (lf 7231790286609372577804) (lf 69826438324327) (lf 69826438324327)) (lf 94567328481304)) (node (node (lf 3422871587) (lf 954857685043019820) (lf 3422871587) (lf 3422871587)) (node (lf 1695823) (lf 1026943867054456922) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 7453277321781414592534) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 15033524320)) (node (node (lf 130304007577765) (lf 126458065109076) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287348761) (lf 138001058529300) (lf 53332287348761) (lf 53332287348761)) (node (lf 3277083) (lf 1071967774337515594) (lf 3277083) (lf 3277083)) (lf 1117015861950873696))) (node (node (node (lf 80999653353768227677749252) (lf 8486367050803601473564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9224218816401005428890) (lf 864793388808405050) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13134604257418382180388) (lf 108862791794726) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3539301)) (node (node (lf 153937533673494) (lf 1035944469373550632) (lf 153937533673494) (lf 153937533673494)) (node (lf 1026937276696404162) (lf 109958277021768) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 974947) (lf 8781388846397831544844) (lf 974947) (lf 974947)) (lf 10470121500)) (node (node (lf 125905692565667) (lf 1116987273641803820) (lf 125905692565667) (lf 125905692565667)) (node (lf 12396644407632502259728) (lf 9150621011627589025888) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 893021) (lf 7010528450110397169700) (lf 893021) (lf 893021)) (lf 954863185889493046)) (node (node (lf 1450033) (lf 17046683738) (lf 1450033) (lf 1450033)) (node (lf 136903762026697) (lf 138001461477438) (lf 136903762026697) (lf 136903762026697)) (lf 3260715) (lf 12482723864))) (node (node (node (lf 3288473613) (lf 1144000075715493916) (lf 3288473613) (lf 3288473613)) (node (lf 96111964126363120197550110) (lf 1026922976333479994) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15503777959) (lf 12752191550) (lf 15503777959) (lf 15503777959)) (lf 3473779)) (node (node (lf 1279072873654419468) (lf 102266124582956) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1646665) (lf 1117002666804592712) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 101164465766412) (lf 2056419) (lf 2056419)) (lf 136348770959400)) (node (node (lf 126456052375686) (lf 109963645616186) (lf 126456052375686) (lf 126456052375686)) (node (lf 102762974726248130400632852) (lf 16845553686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 14093884496544902529086) (lf 7969759143044550311974) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 1008916276754251848)) (node (node (lf 12282388643) (lf 7379535399074901999670) (lf 12282388643) (lf 12282388643)) (node (lf 1810525) (lf 108861046964236) (lf 1810525) (lf 1810525)) (lf 3440955) (lf 864793387331960856))))))
set_option maxRecDepth 524288 in
private def p25976 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2445088a610412079c73a40918082091c08e804b0ab60a5476b820901a6024407685bf0ce2177c0c781e51191023e5cc855b0b7601540cf8011036a15e404788a7914e2ea2047c08f069e01ea502c3731bf115e626984f709fe120c2ac8b8b176e2e946fe85791769229e5d6832b16ed227e28184f7046a156c5c58b7f173237f450245bb971a134c5c1855b17322ea45db8247093a37f454040998bb616ec1f9854f0ab2156c5c58b9916ea04f412380990329035603d801501a9227644f889d04ea229a5a8c47d02f503de0298e9d01ed04960908125178e05b45e84a4381f204ba508ca4314212a1619f8edd1dca2f9a502c247041a28122bcc57b08de2d4224cc0f900c903ae2ac855b048e15ec542409b83ae39d204cca8501d603b424c849f0af2104c04d80991be93bae02a807a9dd3022c03d4ee781162fb2771c1f300f52fb6156812e8b6701bc2d980ce864f015c1934beb823a012c7714be797da2f9c1a084d117d52fb61a3834309a22fb25edc1d503b62f6a772c55908f61322771c097041a3aa2770c52d1be93b7e1a685ec9dbb156c76dc055033e007c1aa83268647015c1aa83228b5b16b403745a38b4601ba33dc69d0cf613ba521c5590ab6290c1398277150928462ac855b14222aec13e8a609db300c405d4ed7848e09fa521c5590ab6290c13a8a048c0f19c43034ed58c92178206bc04101ad3b4e0a381ca9ce702747394ed1813a3b3e02080d48c37182430d41b580a2156c0da819a9d9b00b40db814702c53b2e2d2806e9d930ab41214e9580aa3a52763c53d0485033604b80cc9d8b10041b9841d07f13b0e20e8b5c9c27143470945d383c60a722cac5950ba517f634e85fc9d8319c42ef4ebf8a96090a17ac045069e0ae417a4ebd8bc219242d04ebb8c7a183a75cc5411d6f1584344869d0d35175633b85d49cff010473f45438a1a0dc41e884030a85165e2cb86329c27146c2a0468b8d56190634e86408c7b1a3434545ab8b5601ba316c63d0ca61ac22ecc69d0c5907a62ec8e1303d1160629284210b013ad6029855b03351a9e35486a71cad37f66fe8b829d670d4403d4e73808239ca2e5c6850b953ac603f8b769d5f060c5c34ead843a036602080d89d572ea470b8ba49d5300ec03785b301a117ee35485fa9d4f023422081369d3f01fc74d8e9f16ed17b602b832280cf014403341eb8bb617b40f545eb8bd607aa6fac4ef0ac237d433c459b8b361602752c50d0b36395a73ec45b09de39f432a4ea1809a00f409e8ea103221724751c6970bb53a7e1a68e9e8b4f169c03746178d0a185a5eec03d007e2f72750c13d02e53a7e02883229d3b006c0cf416d80a605b22f8ce81172917b634b85ec8b5316a403745b18d0a16c22d9c5b10d0a169a2d4c5a90b6603322c9c06f0b5607b42c985f09d37020c5d64e99897e243a74bc6710b7d3a562ad814d033d3a4e02880649d23046c0664e8f82063a0a746c5670ac6156c0e58e8b839e3a1e02a8e869d13073c743c147033d3a162ad8559054a0a3a741c55b01e7014c0794e818ab61564151828e9cff02740694e7d8d5219e273dc055033517362c985cc9cf31aac335c69d0cd539ce10e80d282db156c739416582ca002c0b64e7780a639ca73ac13d02e139ce05280f69ce307a42f5c06f0bd61a542d14e6f8ab615641494e6d808605140bd4e6b8a3615fc6f3cde70a7d39a602282b905f1399e006801f02c539962918e638afe166e353859b0d331a642b04e618ab6397e02980f69bd3146c6f445f98ab6156414745998986161a0a8c5990bf1053e0a781510a15150e1bf86330a86165e2cb86909cbb145c2ba4e5b881a10ca72cc51d0a7d395e28d8e469cab023409a4e538a520bac1d64e518a66144c11b854c9c9f051c01681669c9b149c2c04e4b8532084c30585f38d5217ca724c4310c5a1a743264e478aa216022cac5950c1d19f606582128c7f19f427745c38b8618be346862e8b8318fc35485c09c8b156429785869c8731fc6358247187116de2cb85b69c830f0c61746018c8e194c3004e3f8c5638f6354863e9c7718fc35486869c73022c0fb4e37819635122fbc5950bee084a71ac62b0c6f1aa431b4e338ab6096c12e82030331115622a850a9c63132c2ba44558036007422a4e2f8a5a0efc716c0cb075d38ae13585749c5314fc2188e278d161a343274e258a220ed41b7837c9c47002400e82e09c4300cc1744e1f9c2201540a381989c3b0a1412d4e1b882a04c270cc0a10175385e02b835305820c9a70ac0bb003605a2709c6950bd5097e2ad826504bd38462ad825e9c1f1564706c2690ae9382e03a81309c13011417a46198c3216ce33885b29c0f01dc03c80208297158432c868d0d3d05260a4814b0a153816022835305e9380e2a583ec9c03144c297854c9bff10fc2ba4dfd97520fcc5da432180ae0aec1a683209bf714841eb85429bf310142aa831f095a0fdc6fbc5610c7e37d635486989be714342a0845b1be31a2432bc69d0cad37be0d68ded8ac2179c33b86a09bd71554202831f07f937a62a0857f1bcf1a1c6f2c6a90d4d378e286851f078a150a056c0ad01e1378628683d30a89377e28685210a8537761ba83770041376e2ab81fb04e6092a0c0c14d030137662008555083a0dcc1fb4dd787760d746ea453f8a1a14fa6eac2eb0611) (q (ReplayFast.packedGroup 6 0x32bc1198c13190a02141518137088232c406d8ead1855033e0c881d90bba0a542e58171041208e46424003800601fc6008003013631840678083195e01f46428ba717520a8c34e85c91bfe04da067c13d03a2313c0d181910bba172c0b88209190a0a8c11c400398c207ac09e803d03a2013460081a50d06064423685dd1daa16c42e585a102e208240118e7f1856046c04b80cf0b560bb419f8ca505fa0ac415c8003004e326a011cc010b76304c011805e838b07242b881c483d707ac630469d805a02140e0811100c507ae04281eb0342068c627802d00c604440898ba71752021434e4945810a019a0f5c13d03a207aa342c02d01123a4a2edc6850bb602ec23180a30a16087c2a4823e91e3022403348a7805601aa44fc0250276017c75e81908d53023409846a58ac21a8e30982988d4304440898574857b0afc15e850a8d3f0444089869d8aea172601685c88c0b00b403245c98386019a0f5c1eb0321026e04d8c788933119c0b2442981f6066a04dc09b18e10a06046836a8327189c34b40ed85fe15e204dcc610136064c10480ed187e04f40e984990bba177c2e5860702e232440c1813d04fe078c0f38c01189e000407c85bb013a3b62076cc610136064c1048c3f027a074c24c85dd0bbe172c74b860702e232440e98247023a09fc14081e7185610a40764499832a064412381a51a05026e63c809b18e108ce015810b00c9026e630809b032508ae0ca8ea30c09026e648813d03a6082404d8183189e30fc01680650216126404a8c128137021409e81d30136172475181950322091c0d081a31a9600b4033419b812a066a0f4c22b09fa08ca0ecc1d103d100060ec80008b3715442cd419b83b2066a0edc1db17d51a6e2a88ea48d2b15446f4468d8832386a342c0311c291a0e0eb8ea08cef00c40b146758aa239aa339c5511c9919962ad8e1c894f154c25344a58aa61292251c553094512862a984a087f715541fd43f78aaa0fda22ec50f08b9039e02580e682e300f40b84191809a0642074c04b01d1017e024805e85df00fc17742f1807e0bc20bac03d02e905ce01e817281a300ec06840cf8076033a1c1c51107050e06288838086ff14441bf4195809a06522a0c50d0a8115f62a8857c8497155c12543fd8aaa0ff21fcc55507f109462ab8250849f155c127424d8aae09322a2c50d0a890df6288837c8aff15442bf445f8a1e117a22cc50f08b1116e287845a8c7f1a3431f46598d1a199231dc68d0c7516d634685b48ca71a3432c46158d3a1a0a2f2c69d0bc91636342858c8b8f1a142e345a38d2a168a309c6150c25180e30a86028bd318542f445d78c2a175a2e2c6150b8916e630a85b88ca3194c32846478ca6191a319c6530c65189e32986268c43194c310466f8cee19ba333c6770ccd189633b86248c3f19dc30f465b8cee196a2c8c6a90b2119a635486688cc31aa433046098c1219d2324c6490ce5158635285608d2f1a8c2b046838d361582340c6a10ac119fe34f856089df1a0c27746798d0213ba338c67f09dd164633c84ee80071644001458f8b1e000a2c6c58d000509fe123811d03b209fa2f5c285033d026e01e809a8bcf025c01d8e908bc3155476245818aa216022ccc5590b31176e0188e1880d701440354179808605e2192c057064905f6021817c82f7010c0bd417f808605fa0cfc055033d066602a8198833b01540ce458b8ab2162a2c3c5590b0d096e2ad825a8b0b15642c245898ab216221cbc517072d0bde02282f680c70144031406980a201a2235c51508d50e7628b839c8733145c1cc43958a2e0e521cdc51707351536289854c84c3156c130425d8ab6097212cc55b04b102b602980ac81e3014c07840f580a603d217cc04505f10bee02282fa824b047409245bf858238120c0c043030107a60f481908b77304c07d8c008b4b19dc2f3459f84d2071a24cc08500a212640cd419381b2064a000c04d048e06542f086490b42066c000805e8337013408e82470b3e039a066c11d007a0834066419383263242032c051010a01920c9cc61033630fc0ed804b023a31c4123813d032a176c34b86051dae321414a823881db047402580ed0326025c69f42fd808a0bf2214ccb303b610a42138bea8b3f06d40ca45798a960faa0c9c1db023a012c0f18c711856091c04b80ed032606d676085be83370834615418f9b0e08346a0416d88422512069ce8500dd023e024807f0356009402f406f81a6023c5d48b99009e3a0c08080f91d1e05b45c88b7f1d622ddc5bd81d500760484011818f00be167c34b85a500dd063e0d081a501d73ad45c6406f80de0d245da40d3811e3a3c26c88a681230c7c5d4408f97062e64075824701a6023c74a8091011e3a545c885670ac6156c0c78145170e071c0d18dfd1241063e0218b5081d7023c74a8b8c81a7023c2698e950121023e5c1808f173102661fa83f11be902465db8b8d1bfa03ac5da408f811e02640488b8b176e2e440698dfd176a15ec2ac88f11d9a3aba069c0550ace158c2ad8e89033502662b18567011e024402a855b0336067c0a381cf010a00445ed811d00962a1403d835106ae2f745c8855b00aa067c0a3819b03422e2c74d8eaf0bd502465d4808f171a2e44123808f17b60474025855b1716227c6fe8bb5007a04f41a480990d2e16942e4860500de) (ReplayFast.packedGroup 6 0x192632485aa8f1b111c22d46df8dbe08fa3afc0570ab20a4c037472380a2015402980e500ba332466681a319951b2e28686cb0ebe1e3475b8dfa8dbf3bcc02b8051000e015400b851302f21b7c15682a30e3a1c8c6af81630e0a312c3a7818d0e760c7c67481ab1b1d312e02a8c4a9abf0a8c156826b00aa381400380171dea12ec0b44d2b863e1282625ccc91a56091c6254d2b9abe34ac1068d589df30c7c1fb4c1d86e20dfa36fcef30dbe1c7436187230e76039460e80cb0e6930760298c1c8cfb14b433e4ef786de0ee41bf4e35882214b406583b901660ebc71a837e9a93102c33f4d47863e1292664c05100aa014c6648d47034a352277ac05100aa0ab40e24ef3802a035a778c4b903953bbe340865b08b13bb633784a29dcf1eec13e87649dcb001c00b81688c0f181c2514ed98e0a3b5e257874e82ab155c0aa4ed5883e37e22fbc5f70d593b2e109815182a21a4a762c6911bbd1d9e25787669d83107c1fc4e4b8a4207ec1398e4a9d7b18fc3564e6598260df246ec14d02f5233e46e82d1119d17ee2a884af097e39920aac4af031a1a642fd824a82a7054c0aa850a9d6b142c0aa8e109d6337641de841d1d4b190432684328b67025c2d94ea38a4615fa750c35705f53a760a3819c9d370a9414546a78d4e1a1a748cdf10a813a26223845c9cfb3bac03d80531c2132fe1958329197d39d62868e739d6e377a271c68b07f1085e11c854c841f083c27182169cbf194434b40ab8156397a2d9c03b0b6539ae01a846902d139362288e278a72142a1a9c0a501ad0b061a982c09c3b128c70dc2710316096270cc4df0af9385604380669c0b071c0e581130206045c5c18b8d048e2e626fac28303fa09626f4cde50af9360e0b78d829a97111422d4d3f86de0ecc1bf4d038cc21952659c4451cf9329632886b0992310542ba40c5882a0e5205fc0c5001202fa160c2c105ed31c6329866c98c312dc2ba4c3f8a260ba613684b90ae90b7e16f800d05d130ae01782bb05c1304e319869697db189419d4beb883e2f9e200843297bb12ac2e44bdb8bb2195c22c84e906f9093e13a824e97a30b6c1ce4bc7859e18bc1be4ba98d0219bc2524ba78762110a5bdc27104b52dd62ec842116a319342184a859c4e14fa540c41f07f5298631986910a7d290e025804f037a0dc4321862f06fd284628d853e913f09942ba48018d06162a0dec40303791a0e26381288ce33aec14c4129825201ea303c66f0d01179e13882988bbf07c426d45dd8a1e154c34c45c9809e01340df44998c7a19b2176ceb70a7d08ae2f0821f8c8618f429f41bf888e12920dec37107f906d6028808500f5066e0048162819b11cc333867080fb00bc749406d806205a2001c51502d100066388c3f00021364001400180da00040018c8500fa0ab4657808105da3002036c00118c2000c6428caf0102304c04a82ad00da01f40eb813d019a04bc09b8e8501f2105c0ca81b5048a0a2c10f8585180204445d384cf0ae9033603e813d055a04bc07c819a807b10642ba400198c2075c09e80010006022c01e80cd0116075c09e8c3f182606fc07c819b054a04dc2208cb11966036c08f81bc837f3b9c642418f8a6e161201ec003011631840eb813d007a03365d48c3f174e033409780f90216043c0868c010b92313c2ba81bf093103361528c91048e08ac0c7403d800631846428c3f055a32bc04581d7027a00f4026812f01f2066c7568c2b023632cc1a280cc858b0b14161850a80030004638427f855615d208ec34f05ed000661f800118c2000c13f807d023916ee31f864307ed09fe2dd80030002321403e8c91048e2fb4086827e8b77318409e800100fa000c2dd819b9922066c60945bb81f22fb464245b1898e16122d7c08b025d00060008c7089df006c05d442989ae15d210ec4ef02a2084a000cc610006000461f808b023906f66158c851ce606f46098245012a06d208ec11d18563ab4642411d990a0a84521811c819b033476541bd854208741454195851e0a441338682823b0a940eb813d0236025c0da8245051608242f385af019b07dc75181a103210006001808b187e318400180cd03ae04f408e8c91048e10a40008195182606842ef86070379047602c81d7027a03e464885bb048e06542ef8607031e04ba066cc6103ae04f4026803d19223004123811d00a206542ee8ea30b623b2c066833f1856010403d427f84ba20020dec1f7031f0a54156827f041239fc0c7402d810e00b40de469f85221a0e0fe8e108bb709b425c81cc837b06f403345c9834e227a001c00318f116861a78e0883d711ec17e41c9810a04ba0e1c34f06d5070626a85748007000c6384117838607042ba409b8112045c749405f85723822013c01f05c5000e0018c3e8047144c2ba400398c2026c00181eb030604f401e81d1009a008c5d48ba7189e321460080310546172473985db00fe08e41218191185603e4104854b0bba3a8c76a811b012e32c42d885cb0b423b2c068817500be0cfc1d1846d004e329464d82b905f9008e0e885c903223b542d081c9004517260d28c0083d707ac64242ed821604ba0f5c183054602140978ba9174e1a7c62741b581ce06d40ca41d9805a3a4a067c35705720bda001cc610006033c0e4c07f1801033e09e81d1009a30040d280ce8007000c04d81eb0106))) (q (q (ReplayFast.packedGroup 6 0xea41818c0f008630240228c110026001426882e318361d8e242876298eb0aa42ba44298852136460cc0451af63042214cc6d08511d8e237879e88530bfc21482e50ec510a66c284288727003c002826d017505060a0839318311a9e3538e1298db003c002810d01752e6e02287bf990632241828c8680c701cc00280628ec701145d78ba106062e6a3b0c011034206743b08bf303462fda3b0c1a503563112172c013000a145c28a82e487270bfc0228cbb191632ac1818ca10ec2004c002839305c11d860228cab19760c1465b87630086319c5da8bb300e61b341ec87a30ec204bc08681c08283050460c87bf0876322c5da8bb31d7e13546ad47bf9832325c65b83010eda32821a1c2ff0f7d05ce1a18d9318da075c2658ce109ae328c64d817318e9364e00884b90331361e00780051b0d3626039800f000a07dc6c28d5b1b0f145c0604d8580f2004c19380d29a9b32bc1978c02983b100c60e4c97808a32aa3b6c3910ed91efe009800505c1050664b8cbb1a9a1dfc3df83c10f3504fe0a0813f0b2136061d186cc9af7305c1828c149a9b10b46a64d5b801e00142ba826b0175355e22384ab08b5353617f807900e60dac6a64d4f8c421a426a6c35d196d34f626b8575054e090a036c46900d9018e08a80628ebf11a43af4d3b802600141718d298a2a3182686c51b0af93426151813699ff09d472b4ce180f2004c1934ccf8026001423282e2992f0bfc3bf83ea82ab12cc0aa4c43808a30441808c0e8eff1dfc2a58c8a8f8b10042cd47b382d21eb625d85748eff1dfc65d47a986de0df23d0c18318f91e7603981368f33301c06d8c1e8f27308c06d8c0a8eff1254369477980860104610804301b630223b7c04318851b4e369876f0f360f543bc476f877e0f0c3bf46d38da61b141dd86cc8ec701140208cbb18620e8c6554761846e1d8415187628edb003c00280c08ecf01cc3b2c13704d604c23b1c0411862083464b464b9bd2192a359c2970c261aca384c2711c891b6e36d86c08e031c24380475f800a00440b4464980f201cc1b5460983fa178e132825a8b9f0d5c17b45ab80ea04da260c5370b0d07960a78178807700ec09185aa83230b242854173807e11bc027849d027a06440b984c10b9d06460f281910bc6130630484c083cb079432484c08eb70b74018846a8e8319c42a2473b86aa0b24193471d8d0219bc25047158cde1912389cecf04691c461318df48e1b1fb442580b313791b6e36d80b30e591c263a0815b0de1035602080d48b831a2432b845881fb170407e45c380ba170a383c55b04c615d2374c4c30a6a161236bc4b10dad1b9616986e1888e116236cc537050e162236bc2d108b11b2e22284b108b20ce435fc6270cb90cf6340862506791aee200841f07ed170e07f85c3070109ee259815b03c606c20b3c02f00d5011e62580018dbe0004383875b000e005c0bc86f5008e05bc3b784850eda059c0ad8c48808f1c1c02b8051000e015400b8d7b19c2361c0d281a71b02356c26c816708d236241948d8480031b7c779871d000204ac023827b0e1a1afc2a686bb0e291afe36c8057002a001c02983dd017a1c2435f836f0166032c71a8d091a1a0fcc38846bb80ee14c4297871309920a4c38c84bf04fa36aa13dc6df02563bcc13d86e50dd2063402a86bb019634ea13dc6df04f61b7c36b86cb031a1eca36bc2711dce1b4629785888d9707ec02a824b0bfe18bc6c982930a5e15343cc83dd0f161b4433cc41101663bda2ccc271048f14d42cc40018002011e0238754835306ac671415582b6117a000c6df02aa0004028805500a61c3467f8d571b32091c0d28da9054a3682000c1550dbe06a436587990cf2015c029805500020fcc0288ccf0e1a017437246cb8f321c3402a8053031a1b940728d4e83531b5c20c86df02aa1b2c0d440cd82de033236bc26b02aa1b2c289875f0aea1b7c26584d70b0a0a4c15746cb8a5e1e643ce841f0f51055636f86cb04d61b5c0aa86e08daf1b2c13586df0e3a1b5c0aac52f0a9a16140aa85130ebe106471846d78dbe3bcc149805500a6355c6d4827d048e1b5c0658d3c8dc31b843d684210f751b8620e84270f891b2e03881308d87134c2c24679802e05e2301c2070a1510d672f8432835315340aac49507c9011e36f8705008e05540d484350dc116ce344853e886b1d9413dc0e500a2014c02e8cce83533bcc36f8705008e055413d873b0a1a014402a801700a6101c07281fb0aae353c6678d2903521584301824d041a05e46a6427b8dce09ec290850d0aae101475c43498cf20d06319837c84f3103c176415582561cfa023c7050ebe011c38e81550a1a155c13c86e70d7610046fd86890c2a09ee25786e884f314342ab873b080209e430a86891bf61b0a13cc41904d612a472e41558e3a055420484010f150556216855704f20f240aa42798d9612bc3c941558a1a155c6ef86891dae185202dc2d506f9011e382850d0aae103402387670d3238f43b280e50bc21d8a023cef30dbe1c14290840d0a1a155c02b8051008e01540298ed70d2e185432886891bf614fc1de87a103f610340c681551a9e34ec6718d9504f609e402d85b306820d2421a4d8f9db218526afc051000e015400b81690399333602880550396071425d8ee499930f6c1ca4c4b84d2014402a81f11de1) (ReplayFast.packedGroup 6 0x25ea3afc23b17c11d361e383c913651c2e2a8855313f51be61de82ec8dcb0f241e587f28dab11e46ad45c38822170a365c2d10d950e4e25583928da712ac37246cd86de38d2364c40115011a5628686948d7b105466446b989563a2235ac0a51d9d19de13b86728ccb102469f46498806290a30dc2630cc9173e025804f179e385c5e6804d17963a545e48edd17a613fc27b85ce88f301145d28677176903262868dfa813711e4064402b8056026a2eec2bb07351746627818318f1173e23784830e9117362a886808b9715442aa87b88b930f6c22145c18c7a15022d6c3dd0a9916a6329845a8b4f087c6ec458d8b1a101439c458d896e1d0c254874d0b9219a42ee4579850e1302267c15b0966352a0c2c15b096606146a5843b8cae1742217c01b001205a20a2c14502f90eae2848230874b0ab40eb40c3811201a2018c03101850e4e16a8e88871f10541cb436b8a52147c2928b70868738440d98e1e85d3114c01041dd8a360772172c47b0b9d08360a6819883b70a3c0c7828a83af022c097813703ee03b620b82e8819313e427984ff0a0a01e60a7817a80c70ee41df83c5162900ee25884588053147422285c10a81004e014803b002601040218c2f18420c141818c2d184e13646118c31073e1d7c60f81830df1004e020803b16fe032401482ff00260014031807916fa10bc3b081db1c0501e63b38063888200ec02080290ec2018c3af8c1e80c7010401d82ff01922dfc014876105ca018c2a58d3d1846010c61083b103061af437e86f90a3e14fc34885b701bd00ee0eb803b019200a403c80ec82830c0465b4079888208341808ca107521e5c180807900e6004c002832719360cac1f981410c9230ea106c0790026003c65b8c9d07521e5c1938caf07e60cbc6208141020603c2105c40306e20df209ec68908060dc409e41dd9bce15f20edc2e3071a11942ba41d7807603241a181d707ba0e3417f82e50026001465182e308ca082a0ebc38d05fe328c3b38d3a82eb397c21c413f82c611aa09ec5d906f9048e1bc850a807700ec091802901b63602091c029071e32ea064c041184a00a4064873082432e542ba40c98752322a049c2750d4d00a6022803b190600a402280c919520104614809305fe01e4039813d02420dac65341218f3a01140208c290546323c090804318be0ab463b81d3041a048c041813f1d52076c0248c3d02062ffa09fc045068a32aa09ec045019232a40208c290a96024c091812b0485048e021804518be01046148073025e04c465582ad054611040918c77191e329c0e98083041a0d1435c8ea8819301140208c2901b61b32014c045008230a4014839280c7004c002841505c100a6022843b194e018c0208c2919062e845d280290196032421e8cab0a9604fc2ba84b9068a010c0228c5f02ea04f40e981dd18ee133c656413d874a010c0228c5f007200442d385cb027a075a1d2c045002201340ebc19918dd05d60398045000a02040338bfe827b04f40eb82ff02ea11b425b849680530ec4022843b194e018c0208c29087a32ac09183ab074a0d142bc804519062e845d286d50052082e2ba813f8552090a014c6b505fe01140148ccf193100a60228ca70076010461480930086317c5d18b9f007200a429f84d70d0e31dc09f81d30106169c2d4858d04160ad42c8457987ba1b2417f80450026001417082cf193110ee0318045008230a4220839399560e8465442b38a0a0e6a031c04500c6320a09cc53f1a9e0c2a031c04505fe1b4c2bc8ca880770bfc03c807300c60dac09c8045007605ce6418c810602321a01dc03b00c603b20a0cc0306022ff2031c13900760504022806302e632646088441194e08cc19b8bfe82e710ec1c980410cee0acc6078c27024611042e6817319390ace22082b3060219dc1a5843b072600e4385876102460ea42e682331806135c63d85ad0c360bc423784cb197116b602481d300fe16b221dc00f000a10ec20a8417017a1c2a3b0c041184e0c04616470b9886305233bc0790082004c0078b7f064e39841d48dfd0f2d0e4e00780050a2e03045bc438f87521cc2031c1390076050402280430082003c0028b8b1712317c62d8c21181231741d4830118c610ec33b857107260e3c05d80631b12099c385876118b119de0218b89171607022e6cc6d0ae90e3e2a5800f000a004406082430cee0e3c7064139807604e42a582ff000a004c17083910b9a05040208c0507520ec436687a301c216e434985448b9b17340228c108c93040c74945cd8eda00ea2cbc18d1bb510be2208648827300ec3b68c0c821f320c1818c80807700ec17f8013001e00140878417082a0b8409c80c3182d10a616781718b2e0df209cc00f000a030c0228c110606303a087cd7b0076306409c8073021e04c209cc00f000a105c20a80bc807705040218041002210a43b18b9b183210bc1a5879b18fa32d46178c650106074c18083a9193e1ae4036803b18a6173409c818302e2083464a844300e634223cdc2ff08861b4a217c0450082329c6548c29085e0e84221879a8ec7050417f80451836320c644839f060632040218c5b008a320c009800509a20b8c3b18c8c9af70bfc3244c1b9af6306a651c0790026328a6bdcc6d00f2004c6c381c119470c9c64bce8100dd306e0a082ff008a01046088c05182e)) (q (ReplayFast.packedGroup 6 0x56c6f94f6593ae31bc4f04f639bb2274a79bc2d51a7b3cdc318837c843f087c18e8f5f081e3d841b884ad0aa614447b18d3d1e9e242a7b1ced513c13d864eb8f4f12113d7e18e8f4a9eb706547194f4b9e962452780cc4f0bd93bce13881f904b1087e7ad8265063a103c10f89ef13ba279c1b886e51de5087e132821f13c227541b88f031de5087e1e48f010792146c10f89d69ebb100c2048b469eb7099418e89f113be27f44f4840306e20f24779c4ab05aa0df4318865b0c4a19bc1c9833b037e056402c818b0399033677980cd1eb33c2c1924f579e2217b2779c0f904ca17b4192834d06aa007416482bb0bbe1a7c066846b173f06cc62740cd819a0c744fd8551082214444ed89ed06e212c416a867f0d321a043178e3d0c4a0e040de80fb06752da60c58f56925b12bc4964761973e2ea45b445fb81661fd2066c0cd082203e402b85ed064a0d341aa801d01e21d8413185df1c663c2c2fd476181f2104428885ed1e220c9400e831d04ca1a7c0c58ef31752123c24289f4819b03343b04f5781c63d560fc8e10819b098c2a9841101f2385c2f68325069a0d5400f801d0592177c0cc80f1095a3c2c3888e1102f207e427e84831e2a03323b0c7610956104478a469f81e21a7a797cf1f13b234244f147618a220c943b08f0b1e5d1d8607c8325003a12b4078841104ca0c9415d82c90bda154c288831d0cfe18f47aa848508d612447ab829104ba1d840c583cd175226ba7abc26503fa0d0c6274f558a223cbe4eb89f106e237e421389ca8d3f1a7c12e4f2b888e143c209853d1e5e19fc3298f2a9e633cc44894f53831606fa786c4110e163c327a8c1fd0e220a0c2998237041a08b27a7c40f0aa63c9a7a6c4210af9306e2b78c1a9e97154c4f8840f1e4d3d2616a84890916244c48183cd1df9126624c84a09e8f111428e8df29e0f377c7834c3d889212fc61e4f458cd63c7a7a1c6130ba53d061db83cd15b939962888e6481bb18d42dc80dc9e7f27f425f89f49e7b069c0df4e999d32245279dc44307620bb279cc52f0b093c86295850f1d711afe7858f2088bb0cec35f845c9e6f196c3704f358f52273a799c51d0a813cc64868029121d3cbe2a984ad137e303c7914f2d897a136a795c6d709162692794c84b1e4f0b5425685110d2e19fc52186270ca60cec0d3839283230b1c0c84f25895e3c8e340866f1e3d306e1b28c1a9e433c441934f0b803e00347854f1180ea3c4278fc449097e12822fdc271095a14442fd82d51e3917ee4f889ef121a17ec24489ea9e3b111c2a98eee9e37017419d4f19888e12b42a985110cfe194c78bc2d500753c5616a84470aa614447774ef394863bcc24489ee9e27098c0fe828304b5256625884b512b13c460fb8c4e9e1b14447864f0f896a1e8a786c91113da12d416a805d0d2e189c19d4f0b85920aec09f4f0988d61244170475d80261d72783ce5912e93c162a9851113ce27a428d84ad05da3c0e1db89c89e03111c77fc2d51dfb00ec6f88a1097ff2f6c5ff471d897e1c7277dc327189f0d346274ef786ba1b2a76bc4fd0c3500a616a802897472e8c76b85111de62e7c4f982d5096200a277ac2890a6e1622779c9ed13d62ea62568ba89827304c1c14ef185aa1ea2620c84b05aa3102773c55b03fa393276ec42108693b5e4f78b9f13f13a2645d88c1117a12fc751469f81e21a7a71dce3b03793a06255861487f7038c1fd4e5f937226f44c9896b1376270c4e089c5083e12ac13b869a9bcf09dc6f34e5d8a2a227a722c553088e12ac720c14b08b538fe25587a28e3b154c22384ab0e3938d626885849c0b2e7c3a14e0380ae37741ca8397057602dc010489f8ab6227a6fdc42707ed37d620e84349bd314946f3c4270b352ae63fa80c912f5177602b802101761772557c6890c822aba542ca8508652abe55c8dd9155d376e2108b24813f027c05d4c198a1a143c4f7478580261e123c1c0130f05180613b8c1884a3180412846f98a3e1be26d5c01b033d36863208b509b33062c52141bf895606fa6cac52704ee15fa6c9c37316113626319865c9b0b14d4241421f843e3422608cc110d592b7e1db83cd15bd36061e483cd15e135ee05280f09ab730644bb4c058aa230126a7c51b0b8219b269fc6890a8934f66fb8d089a77032c7204ba988922ea2684c3710d7531be1b886bb0a3631ba667c3b51391332629785b0995f0dc465781bc9973276c4f289f913f60dc41e486bb195f38fc1be4c41888e310422c4c6d98da16c2563cbdb0d11033628888b913ae27c44f5897306e2112429184bf01992a9655e8aa515962ae45638bcd037a38ec72c4cad9d62272a651c0b30a8531e6006816898df38ec2a04c6d89e215d2627c35509b5310e0f781ce988331c42524c3d85d611c2253c449097e129a61dc63f0cda1292618c14708d530b6508853f1853147c4e94c1b87c2110a60cc6711bbd30560b0846a982318f47094c0f8a1a14444e14c058c2a1a247094ba98aa62ea25ffc68914212f4e0098728979f126472c4bcd878e0f2457f4bcb8a3637ca5e4c421139d2e8e4de89c1173f143c5214b9b878e0ecc4d34b79829a067a5b8c19f003603d2545c3bd10352a0654384bf1515290e2a984ab088e2ea23d1c5510f37146c176476d9d6e15123b3c9ef095627e23b1c5570aa626323b0ca111bbe) (ReplayFast.packedGroup 6 0x13c428c83550b1609c42a1895913da27e401489f28a8717b4192801d063a12e444f8c4f07fe183c2a188808c1f077c14d8acb157a2abc2a0429b852e183430786410c7a15045b18b391bb22d4a04ac05b06460254253829b1687145425b817104ca227c2f68325082e16c4627801d05920aec27e80f1068611aa448c2d31a7916f616986d306830d0432e429b812a3b7c02d85ed064a007c00e85bd03320a6a440c573082e03c470846bf86de2ca214dc4ad0aa616c427e8ef50dd2144418e840f053615bc2b884431c220ec407185110d2e18543238689037a3c1c4ee429b86aa162c13885b10a3213f42ad8c4f03be0a6c133841718d90a6e0788e110ac218542b986130d12110c1d8829b0a7e26822dec05b0bda1ba419285b109e213f404a801d063a12e444f83ff082e03c412f854383162e8a0b8c4b70d7d02560b88094894f33242f6417180b605c4191c2850646162a0b8c4b70a2a016c2f683250d7e16c462782c90576099444f84fd08d6106c0828342812b016c37485ed06aa16c4664858b09fa13c428c8285064a003400f85ed081e154c288831d095a02540cc8f310d2e191c78885711c22038c0de8f4f13ad0256256831d0972099444f841b02d2025422381710cda06fc0c581cd021238420b8c65305aa116204ac9e113de275c4e583c90b4d016e70b805b096e0c9415d8095094e306c244817113f6276c4f689f3139e26c416a842705d6371a0b8c05b012a129c2f68325069a122425c801f03320c7420784a9097212dc2b78443076205c42b88890894f016c2f6834d012a12e425b831d094e144438589fb13f2103c28d8f0d1101129e18e805b095215c425c85ed064a007c0cc834d0ade025422183b1096e16f42b482c7094e3d3c2238f491685129e4f789d70a36129c4f58ee712e618044cd812b0e1a150c3f645bd8bda0d3422183b1063a05c64f8891513be103c16a837106fa18c432d86250cde0e4c79e833a812b016c25b831d012a12242de840f02e116f602d85ed06aa025424484b7069a0c7420785bc969727544ec8ef713512d0e48484a7121d22462888dd1094e243c7a789ea812b016c25b831d012a103c4f682d51971025618e805b0ae212e425b80951ebd03360bc8482812b154c2078095019a3c9c48940cd8aa6103c793890b1ed2242204acf6513dd016e4488095019a016c7ab8ae98256213a02dc89100b6144c04a80cd113e105c427489180b6123c04a889100b60c74449c48902e312540b842f186ba37320b8c9ed13ca27cc77b89b080b705c4178805a9103213c4f68911082e12cc79d405b819a02540b889fb13b627e476f851b06e2100c42789ed082e110c1d8853f0d12176402d4429889e30c20b8c09511220c7444085ed064a0d3415d8485092205c42148b4315d20b3c1ae8c9c9103025418e888116962db45b58c6f16b510a61b8889316c62bc46c084291c25224e1b88d0918de2f343218bc715fd05c64488b5516e62dbc58083711b0205c2448c40308122d0a440c31d1102276c4fc8c6f13c922062078b5516e62d942aa837107921d86258861785aa399214ec3c705a60df204ac0950a26033402b831d0c2e3d643b08f5704c61c1c09583ff064a12b400f801d091206640788e331c220a8c27e854d0762220479b8371053922064498881094e22423b0c31d0bda103c1a68355091216f624a85bc894f0dc42a98511089212fc2918f1f094e19b4355863f1de615fa30bc0950a260334288831d04ca227c1ff85ed064a0d341aa801d091e177c2448617082e1a7c0c58a431752224230bc513113e0ffc132831d0bda0c941a68355003a0aec2ef8489092a185c78c876095cf14446fb47618aa61444256876115ce3c8c5ac4ae786e2144476a4761967e2b9c6e78b488c2f1d8479245bd895a087c21585bd0caa0b5437045bd9c7a19a4797442b93c2275c4d689eb083e0d7425f8dd2843f27a44f889f71dee26d204ac21f012a0bc67ac82b18a2a3b7c132889f082e17b41928355189e007416482bb0bbe1a7c0d9846a853b20dc7a78880812b025410f80cd063a17b41928075069a007400680671e963d84158840305390ac64898f4f13dd0a7614e8267082e110c06083b1023228440718e3a853b154c794883481cf194c3074095881e0a7410f80cd04ca385c18e85ed064a12b419f834d06aa007415885df01ce105c22183b1012a27bc4ee824586e23cda04ac265012a2e9a073c4ad0d3e062c620409586e2146c1228a110d12176432084a706fe0fdc0de8095084e10ac07385bd0c2e0bc41218c82974f275c4238447082e2e9c77f429d881e17b41a68355189e177c0ef84ad0aa6144430a860d053a3c545624761895a154c28887610d2e062c323869f037a038c0ca825c9e4b3c645a64b69895e1a5a253c44906e2154c28886410cd619ec0de8b69094d3c16071818b1c2137462a989091e4a27622bec4bf0a4615f26e7c4bf059e0d746e7421f9eba087c18e85ed064a0d5415d848509223c144ee89e71e7e26cc20f82cf1ba13c162078f05079231bc50889d90d1212b47a24f5d9eba087a7b5c3711cc93d767ae89df13fa27a41b883c9090a12444fb89b502e30b3c0b88e5897b70b545ed4b2b884e2caa7b4c371088e146c2a985111a12107c32186450c8e18fc33786b103f206fc70d8e569ecf)))) (q (q (ReplayFast.packedGroup 6 0x3b3c6cc4df7840608140104dcf84ba01546e74df59dae36826edc119010a04da6e9c5550aa62d4a6e8c41d1bf1373e1428e329b3307f414485371b3208d26d0c2850b11353e34c8e3d1bd51a7e18f869e92c312b425a89609a1315546fa4cb9877a0f4c5714cad883a36846ec4c619bc62cea5e3c3d502e92e9e22484bf1c3a3a8a5cfc4ad096a257a5a5c41904ce14542ad8c60968312d44a94b23863e016a449c4b700451c4e071825a8d671acc2bf43ef9c2630143438de507de15f234fc4010aa61a6471e86810cde107c36486bb01c613a427084a50b36062c5e345dd86e637ea215c53303fa0b2613382c8869b07f4144825a85e315547b542c984b60964077820d0e250b1e2108e5a83670aec19241958c76190a014c0570052145c67081b3082a087c2f68325003e007400682c7057617740cc8cb90736099c08081948367033418e89db13ca10040d982c9112627e2164c0cd036627b425889e513b6143418e82c8836706cc0668325012a25644f2831d13da143c4ed82c988021554178425f89621a5a0d9c3250bda00a41a682bb09720b2423585b1189e13f40d9825e869b17b41aa834d0b4e0c9415d84b9059211ac00e8b9f04ca12e428b855b007a1a7a178c6991c7a37644e7421f8972227a066c029019a087c20a83dd1dbe110a10fc0cd0bda0c9415d848916460ffc1a68355092a123c664831d085612ac10f8b4b05e2353a215c42b043d2c8e01480cd0bda0c9416382bb072a0f7c1a6848f0a2e3424254848919920c746568dcf1a9e2c8c5a582f1883e016c4d782d105e12c8e205840516822c8c5d38ae49b9f291410f4dcd883e376a6a7c9ab13c62e9c4e44d098e0e227c7884cad93e227844f589cb0842016a066c0290a2e156c02b8ce1019a10542f68325003e007400682c7057632e42ee839b04ce04042ba84b90332065669e8e33032a13f42d840cd819a00a418e85ed064a32b437485b109fa27744f389f513a212b4224841d06e63764322866f094a062c12f8c191bf1097e00e8517096e3c2c12f889f083203c2656c0cd063a27744f389fd095a107c02d89f5090a306450289d098df10142058b4498db107c33b4c1b8a4e353a5e7c53908a6142a440c08709b51a6e213841f16590336014855b0bda0c941aa801f058e0aec06685b10b1613f428c82850d361054565839b0202099c69e84b918d91a6e19282bb058e003400e801f19c2154c34d84ab1102106470183b1179a2dee2058ab9880a2752440c4ab0a1a154c18e8aaf01e2306c5e78d3c8d37145c2ad831d0d3610641338575096e27846848cad13ad1a6e55783438a1a154c2568eb8819b0c9416482c7001a007400f85ed06aa0d346708e1700520c7463782630646169c65c84ad03321c4406684191c060ec434d8881068637342868d811c7d22064ef89e915721a243208f628d3727844eb89f112e61fb420f80c900b618f444089ea819b17b4192801f06aa0d342d381990e220c8c25682630592007470b8057063a2abc0788e33019a09c46e78b7b0c1e278c4ec841f0d35373e4f8860f13d531be19282bb058e007c2f680290a2e156c02b8c6f1b8d373624583ea9b8f16ac2f64da980ea04d26ccc20d04b136064f1840113b1353e13b859a819b34f427e80cc9a7b06647084d0993ae10044f04cb9882a04ac2ee4881819a13f44404c418a1a39cc5274a458816310251fca45080228fa637c41515960e6c08082670aea12e40cc8f5a988310145a34ab58816101455a4c318a3a147c59b4c1b9b32097a5e7c573072a0ec45e6c50d05d92f1e138825c974f149422384bf1e3e0bac336865908e12e8e328843296f724542868e4502b623025b6cdf10a7d2d8e15d8b5b80660b8a5accd4f1e3d2d0e0ad88b6925b12ac4964acb80ea04ba446c4130816223242ec40b08262172418c41310612af62058413111d2abe205841310912a96209884a9103107c32186ad0d921c7672b80e316f5025625b8f0a805300a404a89c08c1f12fc78f8e791d4502562f6809519921224014831d095a26e44e289bf136e109c02d42b18a26156c0fe85330a15025604a8323056110a621481988bbf26e44e28905137626fc257860e864712dc2f68325069a0d542ef8f0a856302541918029063a0ac2307c41f00b50ac62a989b9138627144de84ad0a363cac421812b13760ac44db45a78972177a130c1fd04c10fee2558e910dc10ac61de85a685370dcc58540958052270c14d809505622d0c4de42b180523bd44b586e9137e26e42558553080a3c8204ac29b005202544de84b7056205c21a1c4ab179e3c7a04ac4470052271414d8edf1386303c4dc831d064a0b1c202871d137e0d0c04a8427136d0d0e773856b0916110c4d283b105a23bf214dc029138626e418e89bb05361ba44df8f330d1219046ec89b6853700a44dc89bb138a107c14d831d095a121402d89be853700a44dd89b9138a107c4e1851b0802303c2a9831d137a12ac2cd8a431cbe1a5c138818b03fa191c1fd8260812b27144c9896b052209dc11d8da880b73c7c73c857c80530c7402d86e9064602540148515096e05c4132889f0bda0c941aa85b11992313c00e82c90576162c27e851903be1244235827103660d0c44080e305362a92014c05b094e00a22a1c4b30c2900a602d86e9064602542f685b109fa) (q (ReplayFast.packedGroup 6 0x37e2271c52506e6109c2718e46843b016c133821d0c7207f421582711572179c255850f13aa37a44e445e78956154c2878b47165e29141b98699063e38f42f3463980b6143c255821d133227a44ea897113922ae413b8de88bcf0ff47828a42843b0874071805b157212ac2a9850f0d3237244ea421d9d8a111c2a9850f00b6099c2f3863903f23da412e827113aa25c44e487eb06e614b4065821c8c73144c76282670a5e3ad420c8e330712085a2f3c5131d8a14bc22384ab0aa6143c02d82671e9e07e42f383ff13aa25c44e489bb06e23b822f3c55b0a26099c2ba84cb1e7103360aa88bc80b7016c7a886cb089603344f88dcd0bce275a08cc1191a790336287805b1ea21b2c289844b04ce23942a88e5f019a106438384a90816185431c8a4d0a1e154420586150d5629442be862f89122762066c5510a1e3d44133840b12b2185433f86390c5e033476a8a518a1e1a7a526ced513b5239628786cb13a627ec4ef8e5f14091fee310865c8d77194c32745e7939627b44b987ed06e638bc31c8641063e1aea066c9c713720ecc77840999c32128a02dc44b0132102c4ac86cb0e16016c4eb89f11b9a179c4f6831f019a2fba2f3c2670c2a1a7c3558b310cee29342c0405b95862b1455b831f1b9a016c2448ac08133112c36585e70802143c4ac870b04ce23943fd841f0d3e18543558677139e100428786991c7a185435582670b0237641388099085611142448a508ff71004287870b0d3238f44fd831f1ec5026620086991c7a185435585250b0217843fd809891cb143c55d850f04ce1a7c4cf47fb84e2038c0fc825a8bcf112c365870b132e277c205850f12b2185430688e518361fec2f3842a959b0c7c7934a3388020efc7528dd88ff71fec7b98a3291cb10840b6856111c92aee5598abb1ba22b32526c27108562932325c64b08653dce1df843482db107c0b64f718a4a149c4b64f6f897e24ba7b6c44709453ad62ad8eb51a793dae2f4865e9ed3080c0cc4eed8d02111c7764f6582de11ca0cac195075d32b638a84a08d973bfc22586cb13da1b2c24a844b081626b44eb835d063e272c1dd8cac8d97102c3654bc78196037a365c4950896256436589b113b6143c2aa835d178e1fc2365c495089625643658f65132d1b2e4ac86cb1ecb154c28786150c1a179c36846cb93220d7418f86cb091226727a9c50f063e155434c8a431e0a3722657c31f05aa082c657863101c619bc7a98e1091230f1c4484f6193ae271c7afc2d51e2137461b98dd09eb727b4178c2d505e1256625689589e9f156c69e8e110036007c1bc81529c8b143c7224dc99c7a19a47a741198016006c08c4d05859e372c6e4832b1a092fb65f686449e870dbc1a44ccf9eb62b441df8810902b333c56e83b910292da62a98b688457147c115444b891e112a384c4bd0e112d6628687a28ac33d0c2b043ef87de2d627aece3d07f13d6e1dd83d510352dd61e38b751c492d461e38b508233030408c4e49859e0d741e38e4904153d6613886d09eaf0dcc20e8e2e9eab0d745e34f4f863e37ac2748f4b89423d2625e8f389e8b0b3c7324f418436096279ec01b003e0de279dc1a706753b16144842a9b9f0a146e74e1f8aa2154c5b94bc9859e38925d4c40b18092d2e3d189de889712442254b0f88922ea42c8818b1ea929862078b0e88973cc45a5874d089629842058bc91366270c4ee89f906e20c7c70f4bc99696112c5308f310e9a3b9c6078f3b179225bc2058e729793102c7988ee7181e2f24739896897930dc41678e1f04160c7c3198ec512ed2d461b882cf06ba387c105831f0bb22f245a84f3b9696112c530840b1e621d347738c0f1e5f3adc6ef896a94c31d344d5897113ce26ec53089d49e3f0dc418f8e97878e387e167835d06fa0ce4312863094c30b3c290894594c2082a2c7ce970b1d177e25a84ad1281112e77a8b4b0e9a177c4a28c0f081e3cc477381fd0ab61a5c30a86330c8e1a2470f844b13b9387e798826706e23cbc178837f01c60b340578f1f1c3e34f4235800b0ade0462225c40f13520b3c72c8e6508962762798c4ad096a2442797cec1037a0c7c4fd4945881e26ac4ea8955059e0bc22efcb4b1372270418f84850bbd04664a281189e570dc46f54f298016007c170444b86da112a587c40b080a2c3a713c4e11cc9112e28a844b1c4d2d062568b409d830dc47604955895a12d44aa4f25883e24a2790c3c91e812c5e2aa855316212b6e58b83d315b53c7e283844f1a790a5e0f182969e3326cc4f383c713853c461b78e648d8b004c3624caf880632ba58acdf704b11d3658a874d1bf6207c0318b0a962b2c547a08f10962b2c1c58a83c115a53c5602980171a793c4657983b516593c3676781e8827f007c006844d027d2f265e489fa9e170ef44d34f0793ba0ef44e34eff8a5e368277ec35d19593bde1aa8f389dab273c3f889771daa0dcc7174ef39c7e279c4e883bf0fe53b9e2aa855313b53b5e290851f12d93b564ed841d139d3a461f583949cf339e43f183bf134d39e61ea83bb0fcd397e72b89df083a274a72bc421083e271a71fce3b0fd60f144e44e3b87ae0ef43f34e3384ce376a70ec50d0ed9380e029805504b937ee1eb83bd07a6204a6ccc071026d03be133834d01de3662410c821078a0f6456e4821902a0f044104d9984ce) (ReplayFast.packedGroup 6 0xdcc1d7449b9c3e2d4c5b984e3167100a604c80290a2e016c2ad841704ce15d424d84fd0691126e02d841709360e5c08083f980b6105c1338d3d00220fe4221449b80b6105c2ad82670a2e15d427d8349888613342c240298052016c27e809907ba0f6c3c18755089500a604c805b07ba0f6c3c182671e2a20041338f150132016c1ed83dd0f060fe41a483db082e112c09484fb0a6a160c01483591cd20e6a1a4c05b07b60f743c1834887f30d8c1b48e7c8693099c78a805b0896040475381290a6a160c69e802906b2007c17c42f1888e128208cc42702310876095805a81330d2410e81fd0132276c2aa82f113810d261fc821d03fa07e404c8553088e143c20782d50936242447e83710a420d2224dc5e715d910ae0658d4287f308740fe80991372101425585530a1e3cba10ec21d1382103c4ac8f5b13b5087613383f9043a32bc484421d87f2099c6578099043a277c28d8ac087f3087404c89b90956143c4e284050f450b2620282ec843b0264122821d0592276c2aa82f18806244428784b315710b261228267195e24244b78521069a22d210ec21d048b14dc14482c8843b26e4202809912822c5c2878e730cfe18f472c86e9145904661b98e2c8133026408c869f14a2270a08cc05b0256016c13384170ab6008c24a82df02321c2c254821d139e0fe44e0421d892a0b7c08c870b03fa07e42878447043a126c2078371048a3dc416a8348848b143c4e9897b05aa2aea10ec05b04ce105c2ad8023092a0b7c08c84a903fa126c20282f0823307f40fc850f00b63da477384a70232273c4e0897705aa103c1b7852d0692111424489f28233125413384170ab6008c25481fd03f2111c08c840f048a103c28789c712de0b5410e4119888e143c4db896b120a26e44d2852d063e10141b982d10b22366c32a862302310bc628789b7132625ac4e28f711bcd046679d86b88133127c4ac81191c3e099c04c869f0c020a6c70f8caf0c2d026670f850f04ce2c2c590869f01322c4a08cc05b0256256428782670e160464215878708060bc23c3cb1f1612138e202809888571c2c5938b1107f30b542078f108233099c4ac849b023232bc4db411982321c2c071850f04ce1e343c383f9085609c420284e287f3109c1b9850f132610141fc86470d6219dc5b489188f1b0dcc08c80e304ce32bc3c6449b8e1625644dc840f09351e364a1895f1bd6190c329878c8233016c133841702311ec67ae86988f0f100c04c471d9ed606c224fc683093d1a7e202840f16251a0e202840f137118b61688154893f256424f852f0c5a0a6c2978dd30a6a146428782670c2e32bc58d831f08a21a640718b0e8c5b14bc6e986011625127e24f862d053615544ac86830c2f185c58e4683893e18b41338caf138518b6316868306e2364a341c55512b2185c4e0462d92b2099c7a946019ebe2ca224fc959093e1ec43c38a4d0f2d127e133805b1e2a112a24dcf611371112e341858485370dc414d4099884e18b202dc05b08962784225805b13da102c22586010d3e12b40fe84fd03f22b3402d8da10e3a14344eb88231396146c6e6853f06e6154c34486870c8219ac33d8de51bb2127c24d80988d3f102c34f471d877a1c72411c55312ba12bc6204601959a016c2258b3116862b3402d844b04ce180434f855f08022d34592851b077a14fc34486870cd637945d38581169209c429c82c88d3f2d0c566805b0896099c34f84af12ba251c4a7816d0a360ef4521469f96862b34286855300b6112c13386f9164a1a7c599471d87ae208a300cb43159a016c225871d147e100455b8b4d0c022c9238ecb43159a154c02d844b04ce28dc257891b12ba251c4a78421077a0dcc38e8dde946f143430a86f90d562c945998aad18da28da598c1fd16612d0e77a8b428df3143437c4b43959a016c2258b31921a38ec2058b42959b112c02d8b3095831e6c45a4601877a1802389ce730e3511462a984051a9d0ba622882e88c5b0dcc34b8de90c8e09c438983f880b7016c71f862c80b7016c4f2862d00b6242c4e4851f159918b602d8ac0875f149406586770c5a0eba521c3730a7e1c7634486870c82379438e83f88f3712ac0ad8a42869b111c2558f6680b70d3402d8ef2869b2d2c200855517de143c1338d09122212cc34b8647080215547398977139e17843cd80e3069a27ea684cb4b17de372407784ab0a1e374425584010a1e34244e94dd188021e8a6e4cb4b17de143c6e48dd112d9372625584010aaa143c7394c1b8dae26a25a5cc1b0aee2fbc287805b12123c1c20584b31695306e60d8ef513bd306e5f7805b12123c1c2058aec97df2fbc02d850f13f237444e84bef80b627725a3c4ab148508ae1de822a832b0dcc0ca495f82b6238a2f2c5e50c191a2e25984ab12bd19ce204841f1d821a2c3394b438a1a154c2578e7312e52cc602d89ee95db12cc2878ee71ce625ba472c8e50a892b362558b4314852b0602d89e6957714b41a44ab99ce625da45ecee70792102445e4a51922627742f389f8949b0dbc79b4941896612ac4a04a438a7e23966f8878c917b143c17641958a5a032c20e81948d970f7c57643939b120e4a0cac19507f108762968f4280b7087402d844b13c1087602d821d13c918e613884e28bcf154c566421d80b6087477f89e913aa27242878373084e))) (q (q (ReplayFast.packedGroup 6 0x81420c87070be207c41708aba8be3145425b826b083215d45bb85df0d3e17c403786a7989e025604a83268d3f3a140378edf175a11a419b8b9c8bbf2b3421ac5f100dd081613584b70a2a2ac4528826b022212dc539820503e20b860af819f0395081652883ff040a11a425b8c0f0d4e1c2c60783ed05c2177c5cf89e7086a05d41ad869e8bbf2844348865115be12f456b8ada840b29cc52883ff055a1c2c2ef8a371e323c841028a6894e7041455c874d0bbf0fb464442058a1a05640ef82050bbe06346f74a6994d229ca587ccfd1b820cdc6d8419b8036066a581cb29063e2ce2528c26b022212dc28a8abb14a21c1c2ba83ed17622ddc5c38a37034e39ec5c64aed8576008256fc4db06b610e44aa8b5895b725546024ad783ba107c5a08c0485c31c2c60782e094d30f245344acd864a113415d846a94a31d340888a51096e09ac55d8c0f07fe1c2c170c9610eda0b82528c4b7022209ac55d83ff14a2279c4aa8c0f0f4529466078a51173e270c4ee8b5113652b06005801f1e112aee0f881ce95733c4c11f482385462e52353c823146e1a9c78c4a519e621e8a300ca511242107c3004ab792aa1e8a526ca4d12252ac62ba83ed0e9a2ec2088c111022609ac25b85150aea2a8e5ca8323054601ba521c32700dd045676782308223145425b8111022906ce20c8e90827b377474841158a2a06cc09e84b7022a0fac20c8395140714042ba4115827a10640d9811507d60e724a9c69b165210845a2413d827a254c25b85150226227a4a9c55b096e1454133861700b504460888a029283254c25f8950927b09d409f492b9486258a400c2971d111f660438a5c8f833c94495413d896e04f40898515064a04443e047b784ea0a6209fc913052e22fa09ec13d036612dc09f46bf8a1a1a9e10284af18091a8e6d38dc30af6371214dc29b0d7e2c4a09ec26d096e1454501874d090a016409e42e1936a2d5c5908b670f6e2dca09eca61027a1f6417088011c261a9c349857b0d45200679f89f885c30b84400893d0d290b86400869503ba09d420f8984827b27a44a0813d05c106ce25b85150366156c133803d036612dc28a8aa2954f146c7658a10954730ac13381130f8123ce46b835d11e506ce24281b2953714e4506850a952b09d44ff4a9188163d523d2c7a5189120866fd882094d30f4c5344a81846229b6054850a94bb28fc26d4a4d931e06344fc4a4396e6063454c41b3805e06cc70a8a428127024c0ee4a0d83fe28323c3c0430f0d1f063e08574948706cc52684b71486136a526c02f11e1024e526809314a3249425f8926949b3dbc4984a43836600bc0338a3f80ea132251bc21d1e311e963d28c72836711a40d94a0d84020082502c0130ded1f062fc806e85c32dcc5818e1f0f822c820d9c1b305c1280e30b824317290b86170841904da12dc28a82430241257e205835d08710b8613684b70a2a044c17080d30ae90b8601782e1003e09b44a3c19f038d1a9e70981dd0d4e1a4413a865112be102c4a3843092bf2a0454449478aa2146c3538275179a0d742568a6c92872a5425f8a908f8312b4288835d06791ede2568f1e8f4b060c62d43f98f821edc20e87a482d705ac1fc49198832377401080b7072d208e48c882315b520064f389dd083e20024a0c9c5059e26d209ec54513be04f44e2493d84ea261a48dc27504ee280a48ccb0316420f1c5b34823879a0f2457a480384e6200a40dcb9b199d203652e827d1419201e20b802281430284051850a9003200440386011366270c72489dc900f26d44ef8e49138920064f381dd13d114ee29d850a8d3f107c5898aeb06ba1a7a3ecc9991322265c4c9841f1c911e36479816f16bd1e1e020828f03d11e0e1218f0c8e27147459b47058a82384c61846b984ea1a5213cc50d076e09e234fc2cf078e372a311c2770ce5185e20b85748c033044686459180c2072a0f7c26d00c207bc0e544e38b22138c1e783b5101116465518a9b0786201a1fcc3f9154d05ae0b583b702d60f4440444e3900a0ee454e449f879e1fc20b5caa3078a201a04cc16b01320f3c1dc8ae087f32ac41dc880c87e326c41d7c3c1139d0bb64da83c113a50b5e1e683d910350916122893507b21f62122c3c1078a1f5a10ec21d079a0edc49a421d927a0f04499420595be2b5c1e08b0884070dc420187b082d72c2c40f83c315b1026640b83b5104900a610e82450406026402d84170a120ebc1cb80b902d600a429e81fd047a143c6b983f912b20bb402d84170a120e5429e81fd072e08f45f180b9040a080c16b81011bee381c1938d550e6e1c4c1f88dbc87f3015402887051b2e069c67e43af848a07f4014809900b60f6c4ac82ec848b026402d89590052143c20b8267048a0ebc61686890cae0fe4080839d059a1b8424f43af9dce143c02d826707b60ebc24f8c2d0d12195c26643af936a26a427189a6848b145c02d8267082e156c12283af00b60f6c17644cd888e1b5a176ced71dce143c17682c99dce0b244ed42ed9dae14fc34486570a1e111c17684051835126e20289de805300a424d8098893f1c2c4ed89cf09c627ea24dc51700b6156c20b8267075f07042214029875e07f4133809900b600a41ee868b0a1e126c4e889dd13fa109c4e88a0513b90ebe04c805b07ba00a44d089d112f21fcc4ee89fd084e) (ReplayFast.packedGroup 6 0x8a5f1c553095a104c30a4bc98ab215d25d4c4bb05ba30525cfc2d50dc12e6e16a89c296eb144c28b83e88dcb144c28b89b70dca27225b6c8b713c2056c4854b698a2e26ea5afc97f10822d4607289a8969711147774b498a2627425a2c4ab1e3920062908800968714ac7b24b4180c2073a59cc51704da00f259bc15b1aad2a061188a811d9d2cc614282ae804f002c0134b2982b237ca593c2cf081e12c45ff421182de084258ac01f002e0044005826716292c9620f8d0c9643147c20e8e28963f105c0784b1d8ade15cc0e5458f8832163a58bc51b07f51b4e36983cd16d92c4e0198394959309f40fd824a94cb0dcc77c4a159592299413e8a1495af14ac0b78ad6956f0d3c17d4a85811a110a3cbc15b13dd1dfe4b9815b11f91db60a9819c8e8f0b8c00e80ba861f3a0c5c142f5861e0bd20bcc00902f109360fd824c8e7b01340258cca82f30074171414d829a05e2377c53102fd026e04d8e6d08d5167e25c859e8d6f10745f3461d882a0d942e445f79d7a391a2dcc5b90c69163e6ee83948847199c35743f98a1a104c6024347888e196c3378ab708b50bbe28684130ed90ade2878eec856b12e43834213820603d400781b4829f053c0be420f80aa01440e286ee82870d1c15b82ee81d30a7c2ba40b58bb21872058c731016217dc104873d008601045e986c1077e032c69c8d43047e123458b40b18bee14b410483f9041e1cf401c83b10e8e1dfc211841d0b1209c436080cb0d6e2f4c1ef872d0a2210241b7879705161c7c109855703f617d433d85fd0bb219943d480b5016602c415a824d049603a40a1858e8f2f083c0398da1026d1d1e3a386c08eaf12e470747478bee14b41fc820f01961e743a88de30d0e17cc109c5891b4209c438f81fb04251cde13885888bef0fe4039871b0db204da276c5250bee16021fcc7570e620fe4292877f0e7a1d4439b83bd08022a12275c40b0c29083e107879c88ef0d6c2d34433831a12921d3c0e50bc1083e398873d074e10cc3cb83bd0a3214fc34786870cce17cc23b8b1d0a6e1c6c29a87470a32085410784eb04e2162c25e847288ef146429a87470a6e1c6c1d48b13077a14fc34385f30d1e199c23b8271050a1c7c108c1fb042111de2c584bd08ed0e9e21985370e361cc4022804300822c741d38d3301961b021d3c73d0f2e10cc58e85370e361cc41de85190a7e1a1c2f98b1f09da0e9c10a4b1f8e6214643cb873d077a10cc29b871b0a7e1a1c31b8e2f0d812c7629b871b0a6a2c5e3a38b1382de1bc2219c73d0e621d5c3cb83bd14221a44328873d0e621d5c210843308021cda3cbc73d0ea21cc43bf852f08421d5a1fcc73d07f2108420f8796962310647154aed88120f245424adf8086010428384f904612b6e62d846f19052b5e0fd827304212b0625586570cd6352c55bca8702b2062c0e342b3856611aa558c48102f52a262008eb085e312ac1784a8789563db253ec5591a511b8625586e08c0315443004a738f82016a2a1c50f0a8529162188ca51c8d2606202867e817b00cc71180bc92ab0bac6db4941881e2f2249ec08d1d6524be096807a900319c42a047f7898e01ea3bdc06118850fbe2048b74840b09d42cd41cd84ea25fa0b0c3c507b21dea09ec2750fed0486256811188161be2049c09304da081425b8515048604445ca861682232f4c049811104da0fbc40081cd02be08140908d9902c2106409e48cb864a01ba400c09304da0484088841905b212dc28a8469039e15d419280d287df048420c83ee82430814121809304da12dc28a8121040a105c389c3ed04861d34644460f8bda01ba1f7c093096e397219cc44f0671073625b81cd08d6113c0cf42c986d61c4a09fc19f0399024e2428515096e081409f80930f822e7c30789fc8127024c1768515096e0814049813f0f820fbc1648800919306340d642c99c261a4c30982c89003232c3d1ce13093709d433843ef925e12d4286899d132e0fbc1f842c98f6e0b2209fc093027e27f465c89e8827f016c102813f1042024a164c5d31191024e2428515096e024c3e082c912c218044fe850d09361db2164c2050126145425b87c105922e7c307c9a1131e09d44ee89f513f20c7c30742c9840a024c28a84b70f820b2450886930c261a1c6f2893d1002143425a87a3080a261249ec50d096a1e8c20289968593146c286892f0592232e28689271242232c492492f8a1a24bc4948931119712b41f742c984ea19d47988e9905911f062ad82670c2d182e20789808127024c4fe805b12c218042868a450ed918062ab8553152d024e242805b040a024c4d0898f04ea24f43058de513ea27e479f8ea28127016c10280931282143455a8f0e812718043e080929193143446688cb119212bc1f7494194221a4c30986871bca2504400c275100125062868a7312aa2a2453e83ef150d180628680930c0209d433a8941083e101455b413f9342279c4c78275027e182c6f2858113a129ce28684b5175129a602980551c21294613a8296867312dc56042e185c2136a0c9c35d08123a5c19c84e7032506a66c681a91ab928de6cb8d9f034a33f2491c05715d91a9e3538d9119e6069c6b446a78d4e068c0d58cea8d4f33740d28d628c031804491469f896e1a9a0fbc07103ed17c60f1818885c301d40fb4205825609ac08884b70a2a)) (q (ReplayFast.packedGroup 6 0x104c5744b078e9e267c1d789f90e1630c44d88977891e12244f68ad513e51d3e3a7897695ab143c22284b102961b5a4bbc9f312ee27e44f9870b091e30c44d889ed0a1e111425886d70cb61a0420289da92ef27ec61889b10a7a0f64508849b0d12024c32b89ed128b111436b491187b2126a3a7cc310e9e12244fc474f93f609d44d883d90e81126e42789fb0a361c2c2098ad313f60ebc4cf8c2d131a273c24d87f087e330c44d884151382276c1e682cf041618cc3488e5913e61ba458343af986226c43a783af082a27041e68ad4875f0ebc61883f0875f04ac5b9884f0e9e27ec38580cd0a1a284431e83ae8e9f1d3c61889b10dd227cc28e84151382276c1e682cf12891d3e3a7874b186203344d886e913e61b644bb89110fe2110c1ec89cf156e03641758e3692231564220812d0fee2dd413f84da875f104c33f8f310962383428a89ec819b30c44d884b7097227b448882d118820ebc34486570199310661889b1096e27b4168856f0dd227cc22286d70cba1884620844306b6273c1e08dd4988312dc4f68c3113621ba44f984450dae196c34783b11cb130c662089fb092a27e4621865b0d1e28441d88c309887122c4f9849113da111461883db1e2e2702620c49513f230c44e7851f07b627041d886e913e612444f684450a7e1a2432b8f16986312544fc83650886105420b8c411382213c4ed89fb0dd227cc28e8c30988312541b2844313b6105c4278415138227e428d8c3199461fc21d7c9fb0a360ebc29f4c2d8ab612e41328ad5138230ae28b8c9095ab27ec50886890bb2103c56a8f3496e7213c2ad8e831706263407289da8937126c6f14ad5859e0b5456a89b0960f28444fd4ad5892227b2569cf3117992b4624a89b115a2123c4f64ad1939e12244f982eb088a0b4436b865d0c421fc4562c3c3061524c61348ac4903b12ac2598930836301742098ded0361206e29b81149027143c2888ad488a7114c0cf481187ce0d941f442d790220f0416b481190220f141e88ad0902320441db8812902b206c40a8ad3103a0f0c5834b61872238825aac4410501081e10382c4842b05bc0658214967701e41184b31888a3c5a57ac5211543143475c4a9784c62cc2544c55703f619ea52bc49b142128ce1eb8a10919f09d42c0489982ca05a425c8ed2912f32741958c9a911f01640d281a890570b14704482985aa269240cc8cf10320b3c469481985aa233a365c1ab034a3562326c84d137e02cc3f745e1810a01a2272c28b0b110c4e139827d1541070e18981c288b301c409a44378cfe139422c412193a610542f08121086e193418f881916ce1b2c415481987be2bd440c86cb883a28ca326c6cb16ad10de2f0841507fe0ec441489df086e10744f44643858a0be221bc37314ca190c320863b0c9a394c5b0835d086d20a620a82ff09120faa2f0c121111e10541d88b6516aa2dcc1ef8b0110522cec1ae841d06e610dc326864f0c8218ec2f08e2f01c6039452b8a971e2604ca090c41502422d945aa8829112e193c31e8c60912f0ec435b8b3a824310544f4870b0242274a447c897082a30ac44c8887063e223c544887e9857221c18f8415111e0ffc1d883df10e63bf443f4a0f9236283a325c41f0c95306e4a98b66982b0f245e6471d8e3a116a15bc4ab056d30464eb88b51212133c4ec40a59e261c4414180a511ba08d25ffc4e51be52fe628f89c697ef007400680ba879726e4059884680c7018c1e583d107ae2c1a545c571055d0f2e0318b2d00c60f2c585481f9516209c40f83b310492b266448c2501b63032545ca8b1e062072545c3c9151508be27d8509045d2b160f882ae954f284c65440f584d6098c07a4a93897611aa31cce1104b2038c31c4a8f84fa07ec06583c5154d29b60c68ac894c70edc3fe47ff87d60e5a3fec36f05aa103c1be403d84ce156c28b803c840715542888202845b141c27c822c827b04f43fe827704fa1ffa52ac47b1d4118661aa83268287067c2f1819881a3034430c81428b430c4c2d0415382a6067a527c47f02f5029e0538a6c942b16c403d4a13993e0c0465a4a09942a2a4c1398a54940f293c5628273151d203e4078a1304fa298a407c27704ea281a401ca1504ee09d450447fd827a200c407413d827a1ff25b4c7d5106a02cc4824ab3997e347a558cab11a4a0cbc6614ab1866e0ca4660448183e229ea17ec3571562120400f82fc952b0f9c5f042e7806a0b9a3afc5130ebd1b961d8856b08861b942898517152a0ecc1de89c2952b144c54a8b6895530d5c17e4a95876e279a53dc51304862e4a3fcc43f050104f609e87f88bf717ec4294a7984ee2a52518ca3114f209cc5544a3d94f628f41398ab2875b0dcc1d64bf3881626aa228c4ad08a109e628f827886ff0dbc1db837e8ee3063402b805100aa014c02e8ce919960c7c07287708dcf104c20286e68dc7104c20786e297df105c5e44bd1882a0f6c5e8476b8aaa155c3b545db80a201542ed478b881e10143c543f7863e12b465683f68f7703946a946a5881a1a923bac1fd14d11c8e5f7872317e6068c5fc4723834a069c623471980020a2a376c7750f761c6439186ec84c30154029828904c1166e13e859a800f006400382e28df70154029826304b9083e37d820f031a1bd25f7cbf7188a06ac6344207803e00741034be78972) (ReplayFast.packedGroup 6 0x2bea23cc6e9092d0e9618f8b448413000c093807a83cf0b540f0c31f1e922d120b1c3f11a7d046e7738b4a82172b6416a8af681a30ea44d340c19e2e36243fe40b1902e1a2a053c2a503ad025e0538ece811f225c5fe400380061bc2039c2690581000e0018bd2808712b4695401386de2a22007c183171100166318c51030631ea001c0b1002611e4007826903e212e4615800500061b54021812b0db50016009849104d201cc00284171d2617aa021c0430023301c60481831815003e002800f011e02ec008816306ca12443808c070b921b6a047c12b0025000e009826908f2001400880030f65011620a8bc880830ee43d4401381823afc24980130dee030423c8a7b18a61b041d28c7c802711e437b84930d8a361c0eb80430082004c61180399842060c60f401388f21bdc24986c51b0e075c039812f0216040407c8725008600e40098c59186a2fd43b781e703c2012c08d808f0b3a1c6c2d1401388f21bdc24986c51b0e075c039812f02022f4c06080450dfa060c63b8c370746004c104816f048212343cf4013812e046c0228c770dee004c0688ce10ba11bf623c86f709261b146c381d7018201cc097810117a61c940228c4d188e30cc1d181e703c2012c08d8097092a09041048ea906963152362c6c50dee11e4020877914f6075c37e81830f311bf60208792892700445e9800502d2030424982428d8b1b1424a86fc8e3701140218c670696317a37ec24301811bde37b86fd092a281237bcec701811b06021818318c919c62aa8980899712c445e43ab89622d2a158c4b11541030606086c084f30ea464140c185621c9403983ab0f3a04bc3a8867100820014007837b01822b2421e84790e62032c5e18bc11c961c7c1338575095209e21d5c72d07562f4c3928041099619c409c87308ce3010c020871b0e6207a46f182710ce1132e1ed80b087571d44158c0130e52132c020804307562b7c15887871c020f843ce44cb8e4a125426582910eba122437b82770f091bde00980430f02360c37b475d892a1d72298c5310a99132e058852f0a2601cc79c84cb025e1f0427245c9882a17225b8c4150885231628e852111892d7620c839c96af1044059837e968b1b84595cc7105e1094e5bc820d04a6073a029c05300f52b4672f8ad113a902060408cfb010633c2040c07f01023672464c5e91191068e0d18cd8964f16141494b078092013c669481f84ca0962031c063103d2bb62b18e9503952ba649e84429063102c4184ae186d2136a568c9e9084e2722563cb2b16b92aee142826304b12a9e4608a8582b62452432c413081e219240bc82115e60efc40b495b809a0124673471d8966078c0ad871c8d1720844128ae107aa2cb2184c68b12b612bc5b540b5876a389405a830894e309b44284a658a1e2d12522ca7914e1213e258884e8bf717ec4e243f9895a0fe2519c3cb0fd1284e542812e940f1fcc42880b3138527ee6f28ea293f309a412149f3833e07124f6cb710389203e4078a068a0713f427a85030a12054a2c0c27d0b0127964a98b5687e312c41f8412188320482052c20101490a76204829c93b714947a646ef8a661bba464c4af119124462028a648ef709ac3bd402988ae00a2054c415015113ce2798910836f06dc727459f83e2167a164c53d0591270625c89c08e7b012439e49cf811201f20c9c5110325179e20185e691231024448445d896211721a4c56f0691046629281188dab361c36a42c98a360b224e0c2691575026616b80989363098c6e7499f88063b024c6c1ff179d0b0e15c82c307350b16042807c845314344ee4223803a035c111822905890aee01782bb05c50eae27d83aa92ef25dc5098305060632724bbcaa719320c1c6534941882a0f74221491189f2141c27f8642913302e405b82e8909f143433f8bcd0ca6137c36b46b78f6e3aec51940cd819a279456889f9139e0ef428f853f0d22194435b89da8ff722640e747f1958e15123d8c7fb1bad1eb625c8b388e9f09cc24d474b8a5a0bac222816f08e9084629582108b3710842cd467d898615e224fc0cb093d18d620f8a448bd712e40f88899157517162f581ee830f05bc0c344ed8a3e2bb224fc27d03f613b2073c4cf01ce174a24dc1fb0cf902a61ee8396813b0f74767809d01520e3a215c40701ca1ec21f8c40f17b50ebe2078f4486671434602430d888a2d0a160c5150f5904e61e2842a819b1d2c61889b1019a04e416089f919923ce424784d1088610544e082df094e06d424f8d04858304e40668c3113620ebc1f8899f0886273c1e084d10b0a162c29b82711ab504e606686e913e630c44d883b10fe20ccc4e083dd139e27e417583af1bc61a3c30f81390486320c18682c107070ca46424139866627041ee89f9019a273c37489f3186226c4175851f076204e2199c3b1019a1ba44f98c3113620b3c4e7894105d618c407fc61f061503363f8870b186226c43a780cd01fe270401e884f08260ccc4bb89f886671c2c3a780cd01fe270401e8c31122226c207fc9fb186226c41e780ff13f22c9c24d809313d903fe61889b1079e103c16785110e161d3c4fd80cd0a261f0442780b30706304c3158635139e38f42e280ff066617744ed40cd896e03344f689f9186226c424489db13e6101456a474f931a1d3c4cf8ae9160d2dce25c8e0c95d3))))) (q (q (q (ReplayFast.packedGroup 6 0x90409c43538a4214fc34485990d0e17cc2fe853d04820d4c33b80291512217652d874f11fe1e6c455467784da12e456143538b32148429f86890d26184c34385f30bfa0d4c0148a8914b61d3c47f85d311550d4e25585531c3a148429f84190a7a09041368a8706a619dc42e840b0fd519de3438de51392274c72b867690bb032c5e287ac8b33266c290853f0d12298c4ca85d90b3220fc3f08b5713251666290853f0d12195c563851710ba105410f85210a7e265434385f30d1e199c5228991115a1f844be874b151e126c4ce859913452176531885d09562b762a98e1c94c7148429f86890cae298c563475f8ebe2f940764ac79336355c54ec8ad02b62402531c5210a7a090454e899b097209b429f86890bb22b0c4ca8a6313252b0e5ca8c2a953b266c290855309562ad45504a9b83f625f2546cbe3109504e606c8138948b14f411e8a450fc12a260148a1c950f15643d6483d908a20fc3e6874f107922f62ad88bc849b14f41264719850a1c621a0c3c90681157626e855c8f3f0ef43cf4a7d8ace2bb253dc04b160d095612a85028c0f154c30344378a1e10da2fbc5510bed192e200864a94f3102460a4193859e064a15bc553056d15762ae8bfe911f077c44743f7880a0fda448c4ab11210d4e73f835294b71f542cb87de94af12e461548638826218a525c6011c39291e2038af4910b104c20288849117104c4454a4587b60ddc09c4a39881e26fa1bbc0d71cfe0ddc1c7442b86e6109c2154877881e21da43cc413081e21e2516c351164d28ae28b84b90ab61f0445e48599b9a2162504c5210a3a292a401c8031411287606689951306241c2cb896c919b155c2a988cc8e5b16c4396493d8a3a24f243bc41310ed285625f80cc941b291c1e48a2c941712dc28a8e2a940b102c2078a2a925b08fc157481d903a24b4561488b8816222a421c40f0826210a4c0c7ed078a272a464c1fb119124f628f85211471234646881c6926f29f4049492f810a072a493c4b5095a24da491c405135115fe28d857e89cf139c1be49198aae154c493491784da0b02472c51f0a3a273246ac4f90a0e13fc28285151da22cea469c4ad019922262058413111123460ec81ca8d83156c360489784ea37a243ac4ad063e3c8a437c4b109d51cae2ab872a90d308bc03c4859958e2cfa2f5c2690bd520be1b0836700f520ae5f1867110e9201658983968f8b256430a43d187a21f941e289b687a30edc1e887e6869f0d3c41544ed884213b20d8c4b503611e762a88e628e57154c54646a58e02142a2c0c41310b111de209840510d109ce4d9824d84e625a423b87a914221a242fe858112fe09f45a8824c8b03215c3e78a8f10cd11de4b4827300ca2be443985211dce12c42098aa084e709cc352879d03ce28443438de508ee16044bf4477943e287450886871bca1a2428d8ee71436225c20f8b250a8638a425e8477122d16064d58581134d0d1e25583468d4b04ac13943138316167a139c96912fe079c1398805151e2a72139c7a914ad079e03289b4832b107c3e2411b8236282c08d831314b5046e522827314f2289a032c6a50db211e43528eff00ca11e425389ad02ca20ba032c6a510de046c4e0859f033e002c032411b823611e4352886f097215641348c2b091226b44bf850f0962079c25385170eae0ffc0a2842f01ae1cac4b489a713521f8c73c819490df156408d87ad08f205944d684a70ab21eb4417c0d9120622bc4b489a713521f8c066815b01960c7c69746a58d4a3bd4417486d9af608d242ac50f1ddd20be35284790a5e046c2ac821707ba22f4099476f8ab21eb4099472b905e21a2352c4790d4a26b4244899112fe22bc481815b03c6039c2468afa83cf3b9c5778ae5143a2b74578831f06e6079a352c559023611e43d689ad0e5621044c889ab0a1e3b9c25886a48e5710541ee872b0edd20be436885510de219c3e7882f063e032c0b78d349193063461d43fd8a2e2c42128c31f06e6039412883fc917b1eb402d40fd81fa0ff244cc18d150d225e50e84011435220625889ac832b03940ca486b836a071240bc6550cd22a1a37cc40d0df1204e0c681be8ffb104c205886a865f076c2c5432b865e1ff4195832919e91ff66d6833719f1023e0478d4d06520cdc600432f99f636ec1978dae8e330a1c38c807a8fef234c46a83a511a11ece1668b5c8f5326cc3f183c5134d1dbe3b78f388f3f1004590479d9e1626aa3ccc8e501990d4e1a98dda8f0b07d43c24787850a1bec09387858e4a162a3c0c58709fa2aea3bcc51f15411a967ac86a480a7021c03440038006014a3b7c00315d11d76001889885d3000c174475180062852398c0031535163e001858e8e5b000c4974729800624f2392c0030fed1c7e00189228e37000c48c444b8006112a380c00314191bf60018eea8def000c77446f180063b8a0dac003036904a6001812880f7000c03d40218006008236dc0031bb91b563318b428d8b13e42c246c181da00a2345c0b30fc517460ac8e448b67030c4408068822312d408844cb800614dc225429984e60a621a0c40f05aa132c26f84e1068200ea2cec3f10b65058e1e88162891b12346ab41e78892079a249c4cf02b6078c246c8c90cbd046e08d89a483cf07ec295863f0cda3d2a08dc479102626b44d482d50962103c0f3811b0912) (q (ReplayFast.packedGroup 6 0xb640b3853d047e0be40bf88038f4a22bc44d88bb105a22cc02e82eb19ed0f4e4d783d313c5046e406811b05d6200a44acee70ffa3872273c4e70c2921b62098f1a8bc721b42f148878922024a441c8dd1e8121fe0348a3f0b6521f64b08e1c861721fc44a82eb061521e62588878858f0efc1634879896a228a43bc4d70d4d218e268897682af142c0ab86da902f1a1458e435186a2162a2f2cc5f030631da0d6c1ad0bca0a5a405c8171aad0ace25c82b28beb18542fa8ad68f6b1ed470e445d863e11723dac86315411dce0ad88008dab111c56086d487570b541d5452d905e169a294c52d147614a4529452d8a5614b459a4771895e2322219c44708651c5e097808b058a0712375cb0b16360bac56c410b9016042a1b6c7c90dd61dcc38b87710f690af615e851d10ed0af62868bcd0a7e21e420786890c7a0db2091c2bd0245216e258885a90f7137c4004473888a11ca431c51d0a42283242fca3f15c1216e25a895c907b143c5a5483795fe0c7c5754761881e1d82415c4c909b5209e06b8ac8904b250c54c480d947a283c13e891b14bd202e16882cf16312026518880d04ea09dc50048018a1e39023edc5550aae2a0a3e8cec316991f3e4a98c1b13ca107459e47cd896e11aa028c05700a20caa3d0c469092d0d2e1a58345194d1e6e5588ab31a391d3e20c82de8b43168424147459d5e2e2a39ac4b7089e11aa2dbce0b050102c605888210b6d1b3e20a8e0c821f043c644449b98be0c0c62e41419942050465541518a7e054424d46c798ca1e8462946bd825a1c92354c2df12ed19ee6ff86a88bb72cac6ab45d5975a2e741808ba48b6f16dc1ea83bb104916de41383c3165916667508f388b2f198431540b5859e02d22c7c2cf05d602d20b0c1610d9e0f04363443788ee10dc2028413110e21ec61e88828b03218c2c0841310b630f442f4503880a1fa210ac413042911d62098405106d10de2028bf885d33934174873087e31504344863d0cae10da1ebc55715e90ede1db859c877b112425f8b4286db12b441543538972357a159c5db0de22d0403d42418ae615c4159423d990a323424e8c6a842b1014423413d881621f209cca61154104662a9850d1d0103160668119018a1f7208cc119018a0f144b640c5818a0f4408c40c582720314290850d0a8218f43f48f310ce104e608c83d90a7a1ea430e8138818b031409e85210a1a150423a8688830f0f043f3416b8fa20f043e7413d82320f641e280c50a7a04f424887a8827b154c4e584ab108a291c4e341399c7e0462062c1190a7a08f409c83d10a4214f471f80c50a061fb2062c5410d1219041d883fb059a2d740628e7f0fce0dd43f4832512220c7c1d08d40827304641e8811907b20f1409c826d0762145c09e84bb1c7e2fbc515816b023620020b5c73505b62f4435e80b90a0a163c0af8a92827b04641ec853d1c7e28ac30e8272827314f408c8139042a05ac29e823d030e145c54380ed051a04f45ef4215823214f4515816a830f202c1de88088273046429e816b02320f5c1e2853d02722aac20c826d0c3a24da09cc187153604641ec83c50a4214f4139813902320f5c1e28aaa830f046429e816b0ab604641eb83c50a2e03b45554139955a150434485530a1a111c1fd867b059a04e208cc0cd030e04644b385450d26184c45485d311f9061e08c81870a8a1a242868be31075061e256853d0232061c12087450a06281456e41878232061c4b985450d120fc44b541878a7a090408c84b90a8a1a44328826d15862a1c4b8897b17d625ba09cc36d0d79046610a81190b3204e41a985210a7e1a242cb868f0baa14345f1883503c6061c242884c8b2f154c44d882d095e2bd420388b486a71f84290853f0d2216dc5e38994827304cc290853f0d1214f4120850d06a604e423acbe30f9904e6290853f0d1214345f1853d07d204e44224353896e1454290853f0d0e17cc344850d082a227c5f1883c842b14f408c824106a6145425b87c10e8a124424285210a7e1a1c2f9868f0cce175434485fd042a1e6c23a81e30b2e061c4c5447588ea1f6c492874f129111d6224816f15ae11d448e82eb123d1e6e1a981190a2a12dc3e0853d04821d1424282150a4214fc34485fd1136165c45542158a4214fc34385f30d1217f445687e112fa28744ce81fb04291d1628a8b9501d90d4e290853f0d1217f408c84b70a2a0d4c539874514b612dc28a8a730a4214fc34485fd0a7a124450e83eb13451d7e24883ea8e8b154c2568ab51c39166624881188a0709b414cc41905310d4e29e811906a60ffc2a984ad1ce90d4e1368299892224da0f9c4b903e6140c0e341198a42143429f868905322a3414c85990a4214fc3498613117204642e9890c8233148429f86870c6e272c25c826d0e8a1fb44eb81191eae27c44f08bef09e2112a14cc59906a60a6425585531086387214cc5210a7e1a2432b8d570a2e04cc20a8299043e1e6c3af885d8fa6056c3ea479b920e1e6c459475f8a4214fc34885b7178d0a66290853f0aa612ac34986130d0e17cc41e8e1d080e0a644c243538b32148429f86870be61a242fe8353136e29143af802910b91d7e29f868f0a7a090413684b90ebe20445ca80ed09023cb41a34a458a4214fc34489b70956154c29e83e713461fac53c87e4936f0fc44db49a38a7a) (ReplayFast.packedGroup 6 0x2de409e415d8256052e0298853082600544f884b101a71c2c069413d8e8a2e42069cc291541024616a87f080a7011402980cd1c261a2433586570d1e09a425c81f10b3e0d1c0c584bf037e133418f89a909162762029c045002a014c06980cd097207c43d689d71e020242069c01510960fe40664053802a26f402989e109da272a029c12b002a26f42078e130d121764386837f1395011600a80d3008a216c4608a8500a627a4205813b8aba21ec55040538256014a052cd570199014e00a80d3008a2304542855d122a216c28688530826052c6a5862d13ee122c4da404581a6011405284b31c261a242a8850d0272014a052c12b014904e670986890cae2cdc06640a581a6011470986890aa20292022ce130c7a154428684b1008a3524485404582560112069c01513e200540698959025604e44f040d3802a243428d8551096a2a9455040ad938a0d044f440a5842a150a022c4b10089014e27588b6808b11d4199402584d624b200bc40f079a0b3c0524015890a124400a88210a7a0094121801507d6322200ac49100a6044429b8045002a05842254015808a014c088853d004a151434485fd0a2a12dc3e084170ab2245c12184cb002e00540fb817b10361e0c3d281f904e21bd4107824a80a72474022c025026604440128053015a12dc28a853d008a04ec77a826f01a6015438b40d385b20b7429b85b1082a01ec0698369070e110a069c5370ab2145438084610a1502b6056849105da124405688d310ce0cca056c491059214fc3488651027a034c55e80ad0e162a84256833508722d92056c2c90a7e1a4432880ad157a1a3c30f834316de2c046eb8b6481a704f40298491096e0094088853d01a60574235813b09fe30aa0aec8d3059a1804164853f0d1e187c177830b10e5034e09e8053082a145410f8961059214fc347866709221c2c0698aa08277090c09d413d82ba0b2429f868f0cce12444698333112a222c4448413187a04f20aec05302ba00942488515082a087c4698333059214fc347866708260b240b380cd108a213425f8c3d0d2a09d442b41678b0221820aec491059214fc34786671e620ccc069c437110902b6597895f15c5029628680a50d1214fc26e8e26814b176427340539086234c77388e5154100de2f28c4c804b124408886d90a7a024c01b81f1004a014c410409f8646034a029c15d006e105402980250a2a12dc0b5824500ba2ddc13f40378a7a024c0ae809f090a00da04fc02510421214012811102ba0ec404f824502d6017425a84130c02105428a850d096e1a7c052843518ea04ec166844306b60cf204fc4151e2602b41c78805013d057629e8099004b04440b3815d0049059e0b3853d0125059e01281f1004a04440ae8025096e044428a81d102ce07b41ff889a83db3cc452541d1896e145415082a706461c2c037857507fe2b4c28d887c82cf0a0c3888f13041a35ec0f4415d89a615e2061cf290e6900962428024814b14542ef8574804b14f401282d7004a044405286d9006f00dc25d80c2806f12ec13481cf0a2a1b3c27f8036814b044436c80a5096e030a09dc7cd11aa0902061ce0b050220aa052c4b7004a105428a87071e620b243008215154101ae566806e804b0094088853d0db2024a012c111004a12ec13481c700d6073a03fc283033d01ae03f80a509f200de1628a92804b14f40888025018600dc1f186d900d5030e1318283055d0096088802503fa098c14187111e26220c35a823509f21f34794819880ff0ce40cf406b8672067425b807e804b12dc29e803702220fb414a8339033a01fc012857902ce030c035817b001a1b1c1728977115d01fe14a887f004b02fc22b86a716d22fc46898d151a2e009409d81d100fe07b42f785c702b902963888197050607f40bd85e2806f14f449284b71192044428a846b09f2113c052803704d2251a01bc8c90a2a044423584f9089e02940ce80bf006e0024035891a806f232428a811108d613e405286d9017e11ac226844f10fe00dc01086e31db22d6437640a5814a22b2464c53d1192249613583d2919312dc4648167017a388c7948111096e145448d819d115b22b4383491b8a7a0fa448d491f855234a248dc6a716d2305a433c41302d705ac1ec83c510cd232613482c5039d22b658f8f1285af09ac14c413988160cca088c91b115a0b5c09c853d0532099c136896511fa25c44b68557022122b616b80c50a7a0ce4456859f1192221a09cc2d7018a04e425d8515123a383c08989c082730b5c062813904d614f414c413992360b5c02d85211e621d8c09c491d8a7a221a18bc3170632110a48dc2d70a7a0f4c13580c491931e1c0cf48ad890a14f416b80c504d60f4c5308f31019a154c3da43d3896e14545f7888685af22b41e9849105ad200e29e8802915b0f4c42180cd095a229a3cfced715410f4e24883d3018a14f43cf859f03e20534401c23f0f491e7e40188b7115e0d7445a879f11650f4e40188ad1e6212141e9851d155e228a453c50d0a8a229c34448ad8a1a200c79885450d122abc453cee70c29228e7738aa09007124420a80c5100609a425d82c1159a227e737806e9007200c062853d096e145420a823f11372e5413f4803890a200a406c9c701ca2112401c80d082a14f411f8b951a521cd412087cd02fa229c2798802901b))) (q (q (ReplayFast.packedGroup 6 0x2642017c269086d008654e899a800f13ac29c8006803300d4017813e800f115c0038019000200d4056848b05c5006600c853d048619dc00382cd16f612c40fb4007803209b425c80070832145c501839a8033115c4ac8007003203342a98021080a0e4a010c1f700a6387200cc45712b2001c29e848b00320b3422f865b0d1e06fc2a2401996ba0ec43cc4007821a02dc05c84eb0832145c22b853d00320e2c010824300a22e544c6871f0916070400382e305e60d62003c0190a2e13ac29e84570042090c5ca80b907220b3420c848b0382001c17182b90f7e22040fb812917e5014629e845709d60084121851708322e547184021817214842628060803313ac20c84570a7a00641ca8501004200043d68164804310641ca83750a12140405b80b90a2e090c02b81770e36381c0388d9914d2035430b834902d5006627584570a7a13e429082430032122c01040198a2e02e405b8389045e006403b86e900a1008605c84570712145c27584f90a7a14841218b95131a05a405b822f076210643ae802105d2070403381f312b206cc23f81db0f0506ce1658173063a1514344866b019a25fc219890280cf02e427584f90a7a115c1c4852104862e5405b851705d226343ae822f076210640e080670442293c12381730c0222042a28e1d0d12195c5f980cd115e03b41e68d5680cf145c20c853d04862e540e080b90906385c0d980ed00ce0caa290c0b900023b940b280ad02d21d742d381770b4113e628b84eb017202dc1c4822f08ae14f4262806109f108be2ad8775045d13e612184c3098a0e240288019098a04a424581b280a30e2427c8d990882014227cc0b90a2e1d74398828f148501860008ee502ca17ac030807a89db016c73d44eb804a0312274c3cd115d0fce6428c8b07e630e2273cb4f148205bc47744e189c2216459944e38a362a820a6c405029910261d984210812276c5d186b084af009c73540ab84ae02aa0a4cf3d0291138642c87d08997132c27081830bca0e8c61044e1989a0e8c60f44cb89960e8c61141ad83c606b226fc5ab05010c9e7738e39064e1b1c499893507721f5a193ce390d8e1584271419183220c9a26ecd071af206ac6d244cb8bca359a24cc16f0196342a22ac5330a990d3601f8c82847b3a842c242018402115202bc4fb0699015602b8055047a1f2223ac12b00c5101e47a88f70892101a0d8c871036224e2170cab705f63a8417041b183c606c2229c35d0b1d11460da81ce889f12ec227815f08d510e62828ba90db510de49788d085b314dc2ac851508c20b621fbc41d07ed101e47588fb11de057447b409f896e145404f827e87f314cc2d643f18a22269216cc2dd070e0b6435243ef8a2226f21ebc50f10dd0f360ad8902878339942748854872722d40ad8908871f14cc289886903d10e062a88edc86ff2fdc161414783220c9203fc1cb039e051c03f435187ba39421a6c5050a122a02122c39304890d0e287840f07550d0616887b112890cf61b783b50b790cd61ae83ee81cb0394537427b8a1e32ca117c1fd05d1065e0cb8b1482d70a3c11740ad803e31e2012c20d0a7a115c056800106163b940f880250f0e09ec29a858302d509ee25c87511d0e07ba056c20d0a7a115c056851708320c2c0f882b505260092056c00102b20cd4056827b1c250cd6095820c8617059400042ef89661dca16bc53d092d0a9e11f89308543122c6258e0b105e13242d342839a9627ec32a427b8d12094632b80a4841b12c4106424b955e2a82106c1fb02b2085409d41fb841a00545528015041a07ec46983331396147c550855713e23bd44c4415d884e0572122c2d50701090625580cc8457017413d420d841a07ec1078289048210142588bf9098222141158541097a111c19684988483083c25881fb041a0a2406685531542091c472420f842a083a115c88517f20fea107c4b101a70ccc069420d819a1d8c10a84b10a1a2a84270851f1306271c406845083f7000406241f78a1a0fc426f84dd1ddd07b62aa8ad483a3155c40041c380fa0c6a0dfc7a907820f643f341678dfa21aa0b0c397100a1d1c1ca40a79d0a029a0a8c55907f905362a98874827b15542dd40fd8a4a166a07cc40701f9011607c8a328003011436c8015008a000429e813d0972312c3bd87250ea214b429a84968297049c392413d827a0054000805b0ec625645bd879e827b04ac000c0450db20114000859f138200540a581511062059c09e814d0986233446282b0829b14f40a5814d027a312c2d38089038605840b5c52d092d059e00a8151117105862298d8482a300040f8859f029a200a0a5cc4b0d7a312c0f884b90b4e2b841b1807a827b0a140da84c706a2169a000c0450db2011400a814b000204f4557816110f222ac1eb88a8827b25640668553027a22dc41686f9116504f614280cd1362038c123893d069a242c483822b121100060b0813d11560004454852104e222cc3e983c502a10006022813d0001058676b814b02c20332000c0010d7a162a0b0c50d0a820d343448be3106904f629e813d0089052e02286d9029505761b983f6829714f400a8045027a2434552884b019a25cc4c4818d03f6272c12889d6827b0a1437d86d90f0a08fc54b405387621eca022c053008a00544f888c1029605744f48341138a07c42cf87ad117a) (ReplayFast.packedGroup 6 0x399c02a844109b60b944d981730baa247a02ac443005a145425b849100d2123c7338469090a0d8c04a811d086a01844d9402d805a026c268844106d20d8c034849108d212142478159096e145403580a70f82399c08e805507f613642488ee7036211dc0e140558b160a2411d80c500aa01ea053c515096e00b40358095086a37fc268848f04de0cbc443409586c60252035c02d1dbe01aa04dc48f00d21a1434e83d280d71454034802d09a211042488469090a123c21a80ed156e01ac2c285370476031408789b280d700b42428491156e01a428a821f088211a42478243021e18042428491091e269c4d9847706d6234c550402d890a123c0168483091e01a40358515005a156408b809b048601a4234832a813712dc780406b80d212dc01684db08d2123c28a806b098e2f2404a869d04860caa035c02d090a123c241402d80d211a4016806b1a5206ec71c406b973a2eb419b8b7680d3123c0348ec900d601a4045809b014e04ba05ecbfb187203ec60640a780d21454053858b110d026e269806880d712440358069055604ac25b8515172a15d461582e3017a01c65038c0c80d701a415282ab01d212dc0f8812b090a11ac04d84ff089a134c1168c2b064a16cc08880bf049101a6038806b002a01a2035c4b705460aa407484db059601ac69440e98a2a12dc1b1843f04f501a6038812b090a27d425b851503ca01a426d843f0e0e2e5403980e90b6606cc07987a511ba32347218824836723dc47d88a5097e06ca034c071090a079416c87290a2a12dc1658707099204ac1ab84bd025a2e5403980691cf6101c3d2817b00363b3c13c42d980ee13220f2ca9703ca1af436c804683cb156425b851509b6162c21f80e880e3124425b851500e207943e0832f0125079625b807115c204ba038c015090a120c26380710eaa04a2038c4b7025e0da4042824300e211ac39d832a80e31214241812f06d20b2c03882430922284c2ac851507d20e1c16c81e50f4a22fa241c491096e024c42f812e836306c446b447f882612d433f41b19dce24e44388a9f00ba078c5dd81b084f307146458723184a09e44a54433887e00c426d43fb8486043a1fbc00703f50fd64fa88eb05d6235a1f7caa713e10e6e42e87ec844f089c03c438982b2202a1bcc0b312d50dd644982de86b30fec0664349897a202a193c7370e810c460b78c5a831f063c06240d58a821a2433580cd088e12ac1fd80c50a6e154c3ea8543062212f419384a5031a03543ef4327819a0fec2a086890faa154c19685428623111c255832d09410c3e2bf86b9094609c43ef818b027d0bce56d8c8c85d30c4473442e79166056c48342e3882e07ea0f2c17f0a6a07920f9c51d03e50ae624b84d90571028e05f80bb01460e52166cb7302c90b2e21e8030857311a43d2427d9cce066c1bc407f80fe0aba13dc60f0ae909ce2008634849b06d44e0424580b6041415a41ad84ea06b2110c6a900c907ce295852314b1070e2868491090a014c05bc9271d6d00c62218417006207ec30281f3016e08841228bf10386348419b8d26848b110c20b8b71017d070e018853d03862dc404c42218886105c01881fb03862dc40db41f38886070c20b803103f62dc40db81c303e502de5b88443082e070c06740318386110c20b8b71016e088401880cf90821a2c4d24031838602dc0678b71088615bc20b8573006108860f981b788d20b7a018c48f09a60b7c21780ad02ca10dc01881b70c321e6a0f9ca5510c5033e0f980b702b2110c1ff8b7113ba270c0678371048a03320f9c0b70386110c20b85730ade2dc44f7885113ba270c4d98371059e033c2e1891309a611a421b88631d9a385c04740cf96e2110c20b8a06816f02dc06789ef16e2070c05b80cf021612f44ee83a50199033e0e180cf134e070c269844314aa033c2448b71082e0ffc2b9856f03e6019425e8a3f044204bc728817f045f132c363422190321fda0f9cecf003605ec0f980d91ca22b2c0da81cf11020c9c45740cf838629545b886a8816f123c5b88339090a05ec0e18443082e15cc2b784d31366088416280cf039e02dc45f885112261b1c2f2805d060a300a110c4430ade070c4d9846b089a0b944bb41c396e2110c20b8221045e070c2b9856f049a134c228424d88862dc420b8221045e0c6c70b85e1017e07ec24a8248838702fc0fd807506ae0d5424a81c30493281c3cd422f8886105c1628b71017e08840fd85730ade134c24881cf092a281c0bb8c0684432dc424880ad09160b9c554831a83ef0bfc17c801d01ae30ba0f9c50f07dd076e1b983f6839b002c27741bf817e1a8c2fd8d1a836735dc6d181ab1a0105de45f879712250396072889f001a007400f8e170e3e3b7c2ea416b9e0201ba072c16b0a9e15642ad801d003e0394139848902fa2e2c0bb81b3143e230c5118a27144212ac25f8523176e134c0cf8b911cc22e340c18b83049209ec2ed83f5143506ce00f817d171626bc2ad81770ab205bc46c827d05262e620bbc9ff118e05bc53540e58ace15942ad848f15d624dc43880e5061d05ae2b385650ab614f4126893716be0c3a09ec373084e04f20b4c159000104fe0fe881e81ab0a242c340b98a1e26b205bcc5318a20c1462640678786314a030cb550ff231d408740538a82384c28e8afc80a3090c0b94035839a)) (q (ReplayFast.packedGroup 6 0x153407f81c90dde0c420e4c12b105a045e059810e81ff0dec53080ff092a123c4d389cb05a6272c2a884b1107903fe0d883b30842370a053c1c9015e14c47288495091e25b44ba896912e60bac08b896b014e0dbc1da82d308220df407f8630822f123c24a854d09f639440548399022e05e441341c99c0239444bd40a78a6239444b6883b12ea04ac0d880a3892a123c4b4834112e5022e6178cbb075232a2028c37f1c11000e2b885671672099413481330116000c05181fb014e0f6c1ee89b30b5e04cc1ee83db159607140cf801f1c120142053c0a30ae2159c59c8269026615cc22140a38006022c2b88567167209a409985730882028c0058265014d000e2b88567167209a409985730006110450940038ae2159c59c826902661724001405f8a1e22e2001c2690ae2159c59c808b04ca2b2c00181330bda07ec02f81c9128227e20e4c265128229c40e487bf07ba0e4405e8a70839320dc53787bb15d5022e2b88567167209a40e440038006084c04589ec85ef00b40b2413b9c7e0c3c06684ab0aa60f4417b8aa10276147c28e815907ee2732189c40f16190c3e016898085ef10144e383c5021d00e6008879301b600e2176c59902e50b9625c816485c7298434040a381460e7216cc43d086501862578060857b12ac27140a1916202cc416403380662fdc05d8b5b08c20282159c2cf06690aae25a886c854b147c369429787aa257a13dc93d0a5109e628783aa84df154c3b8424b8aaa10aa124c26d0565039607288ca848f10bc078422d8f1a292210ec46900fa27020f2c0170362279c45b812d12e2009411f89e1090a278c0f0c16f036504b60d88017025a12440f089e3002e079425e8579142a27a20f2c1b10fd6279c0f089ab07b2278c28e853f0d1219ac0f089e313aa0334021c4490085078624281b1002e04b609689e0837f05140c0859e83770e3416f41b1892a12240f089e2802f03340f289ab043a279c25681b1002e26ea0d8c1bf13c606c410e89e7019a06fc4f18007037508760df848913c507960df848b13c506fe0f289e7018a234c09c846d03ca06fc4f387050d1219ac4f48999019a112425f84a30d721a540c58987027f09c409f41bf837e079624a81e1891e26ac4f089c9088a1b5c32e862105a20bac562810e837f279c286851d037e29842a08689019a154c2568614838712b46a341bf82722a1c42489e70a1a3ccc3448be3019906c624289e0827306c44f181390912279a0d8c13913ce123c06689e116da06c472281c3130d06c6485818d08ae112409c89e7116e2db42678493101619544cc84bd097e17cc33089e9036215e44b8414b899e340c1de4139921603342578553029604e44f1851d0495052e48584b50272278c0df81e107fe052c2ac813913c6147448580cd00b611242a089870d121a4c0c6866b0c26128c25e8a0b133203142608271052e22da0f0c13913c61474451414b93d2154409c89e30a3a242c0f0814b13c212cc125414b8922052a0f0c90b0a7a12d409c89e3110e06fe0df89e0827312144f084eb090a278448588b716da04e433e824713320a240f18987091a033209cc485116e242c4f0813913d1070e02d8aae8297242c4f4851b0aa214f428680931092170423f412d93ce1cfc066812d0af212f40a581fb02b2176c18f89d4825b033422384b113ce04b44f441bf96da3d1a0ddcaaf0ba207ea0d9c17f18b506c65a18709042106b62a58c7281ff0b4c07f418f9cfe34ea0c3ca07041a1c32074c9dd01d2274208ece0105461b42087c10f005a1fac205848f0fe612443f18de10c7a14340668553095a19fa088c11d02221fac016810f8fda035408787f282231fd43f181110fda061c24787f2830f1f8c0c380d50fda00b43f58a110d2205a6328895e823b12543f980d509221fb208bc7eb0223102c22b8551022e1fb406a84890fe5043e24a84890fde1fb408e87f50fce14943f189450caa198461e80cc81ab14f406a87ef02d2043c08887f482d314f427580d50fde033422384ab0cfa1fd4096c1691795047606684950fc60b440f087e8822f2b543f741118986063a087c7f301aa1fbc06684471c261a2432b848b0dae1f8a06ac0cd088e12ac3f984eb02221f8479986890d0e19ac6f280d50fea043c25f830e81ab033422384ab0a3a37cc0ac835901aa07ec16a8a870fc904463f9851d019a111c25584eb1be63ccc0ac86890cd604443fa8579097a128c0c587110fbe22642cf87d482231fcc79986890cd6033422384ab0a3a37cc0ac810f097e0c4c251410f8fe6146c3ea84b30aa2140c55040fb91320332074c9110199029e26c89f2813f123c443409b8abe0af204ac4d30b1501ce25f83bd08463652038c4af066501ae0fe85e280d3033425f89fc80ab0bac654402d80aa123c121802c80c306340d6402d80aa01a4234802d087e105c3028acb0bda0caa02ac02d087e12dc21e803109b6105c20a8491091e169c15282ad017e162c0df8071082a0ffc17686bf043900b6016809f154634a415481e5096e00b4248809f00d204b409581d9154601cc7338efb0a2a1c1c74e8d29055211a4242805500d60bdc095832b088201844938477066624ec1768a3680d700b4034812d025607645518073096e027c7338efb1a520aa4234836306550156247802d0922027c25b806908d2) (ReplayFast.packedGroup 6 0x3e625682d517da3caa07bc7150385013e1de86630cce19ac3578ba6809b214402e891280972bac57f81db15e500f6066804b007a2f74336863d0091012e027804d00961a2433580f70e92033422484ad094903de242874281d7076434284850fb102ce016841a815700b428a8f13048a12dc131855b03e2382c33d84db090a1b64264404b807a012609d8544807b00f436e804b009e012439c873306e603e201ec7530166013c07580ab01ee04243d5870f096a163401e8789032612543be410981ee02ac0d884010b1a00f42aa804b009e1c0c39784b5036d03de39380f7009601343908759049e17f4083c60d0f6d03de05580f71dee041c73d81b50e79041e0558e7b01ee041c77b852f0ab2144c024804d0da20a2c6718219032103de055804b009e013407b8e7b1aa103de05580f7020f15642898107021216342ba40f78092013c0268e7b19d102ae0278049009a065c0de80ab19d203dc53d40ab837a02ac77b8355051e07340a340ab837a065c2898049009a073c5dc873d037214bc36880ab032106e6024804d051e339402680490e7a39dc6638ced1c2e256c1d481b8828f065c39e8049009a2ee40de85131e7206fc14680ab0a66051a0dfc049032e01346778f3919da06f40df8ce4839f06f476d8f39051e073607b8f39037a065c025804919aa335c66881bf8af606e43e1841d0f7106f66e3819714f6156c136810517cd06e63bb87a704ea1da20cbc1bf032e173c025804f009a07340de8b390372129c6a841bd94c21cbc39c804b009e15540de850f0c8e097a0e6c48f0e8506fe0cb85cf0f5a06fc24781cd095a12c43e341cd839a2984025804f0092073c3d589bb037a0b545f641cf8a1e013c02481cf0f120b5419d86250b99073e025804f00921b2432286250cde0cec5ee82d50f21073602587bd0f5e1e3c20f8202837f172c530804b009e1ee43ca8511037a38f434c84ad0f95065e084819681d7105c0758197987e0124026855b0b9e065c0e68bb8832f3a3c2e740eb81661c9c3818049005a1d0c2448749088a1c7437940b3832e1d4c059826b037e03ac2c68806837f01340df855b0b9e2e340e6cdab1cc106fe20b8c3e81671d4c00683b1037e043c36e80b30c921ce20dfc1970ea600341ee872e81d7013407585ce836f2b9c0de4197832e1d4a050c16f0142043a0cbc1b1091e102c027804d1c0a03320c7c1e5081638fc25988a6830b145c1f6874d17c1047614b86bb1289028e25c81f1086d023e76981ce805f12e40f8802e810f086c3df407d832e016a033c44505dd00e61cd870d16d2056c0504011977a2efc2ba400d823a019c0068415014639441bb85130886063c15481c0801b04ac72880d90912125400885bf05f639a417c8ab700ea0034749808e802302fc24a80a31ca20044326810f135e0f0c68780cb12e9004608780a300ce00440e68513055237fc06d8067017e084a008c067017e12540c280a31ca200e403e8977019e0ab4302801080fb3ca403e817d010e06dc1174039817e125472881bf1e5205f40878067030a06dc01c41bf892a043c14e80bf030a028c728814512ee07dc24c8a19077206fa14ec067017e043c109c1851ca205fc01c41f781ca19340b780cb1a62331419b8d36823b028c08781e5077e04745688cba839b2ec45bf83a3174906fe0678c16831f2ed45d883a116fd0616051810f030a0f0c24a88ae830b063c08780a3030a032c617418f9ca203620c2ce511151028e4598489014500e6156803881471254051401182fe0042072c7dd06f220ea06dc46705c9028e08789cd1ca2028c4b6816f1ca205fc63280db01b23082051c9a7139a028c0338e5101ca06145fb82f9039a05f40c7816f12d9063e4d38513031e2e2c2a48032830b305c1ea8a3502de0612072c9cd1ca225b40b780e5030b05fc60440e580ce39444e6896d02de0a8c05180e5120e061401689ca81cb019c05f84151ca209a407281c90a0201bc5c5839505760ab453e40e581ca0b02051c0a30912273201cc0390d8d052e17389ca8153298440040a79c061b7a051ce5112da05bc236826b0a26125424789cb030a241c25c81bf18ca2e2c73c861703c9019e054848f00ce272c4598e5112da38044e980a3120e052c06640a384d207c425c80cd097e1b52033c4950152029c2988e5100ce22a445781f7021d019e24a848f0152153427b85311ca2043c05181e501fe05940bf831112d21dfc03340a38a6239440bf80a91ca20c4405141f781960bac1e181f71a8a39fc69141c984d22f9a0c7c49b18c903fe2898b73097207c416c40af8596136a054c531042614c407f81c91ca225d405789bf0a9a13ec0548e51031e043a0e4c5310392123c4f54213892a26ba0e4c53101fe38044fb84b10a1e06c4205810f077e0e02057c531139a39442988e0113ee25d4057884d12ea043c366842713b102be1b780a7025606c421086650c5618dc717810e814f029c29880af0c9a14c40538495135e02bc4df8e0113ee072409582b30361072605380ff8a622732057c48f092a153405784fb1ca203fc1cc40a78a9a02bc27d8e51014e0e6424a848f01ff05e4413810e814f03fc05385311ca205fc62d816f116103fe07f80a71c02274c0e481b111820dbc24a848f136a27c43a585970539072607f8e0106f604ac2fd40ff814e)))) (q (q (q (ReplayFast.packedGroup 6 0x2ac29b8491047a22343ed89f503ca26cc06689d106ba0bac1dd84ad02ea39545f440ab93ea051405540558476031402a40ab847600ac62d4093813e02aa044c6f109b5021e248848f090a00b400a8089015609b414c80930672021c3a683e30ab214dc11e8e3502f61b1c26984c1136614544bb87bf08c2388c10c8122815700b400481328113123c004823b090a05fc04480150922123c242802d18b608b405580b304da0a6404340b3892200b400a848f090a022462d822d015623cc0048e691caa0fd46da40ab98b627d40b782b9144a0d746434089890a113c0be848f001208ec00a805598b627d4015c193117d0026625800900f6121402a84bb03e200ac52e4009897607c400480ab00aa027c1348075009f23440cf800b1d26023a015c0090156015404f81f104d212ec0a0844f005601d40cf88d080571244016828080131244247800901d6123c15380c300aa027c25d851504d215d405985a70012118c0a0844f090a123c0168c4b04aa106c21c853a801302cc2d38141089e0d6c02a809f091e1214061802d03ca09a425d8515138211ac044850509fe141c2ba802b1d26106c0fd8009073227d40cf80f1076204840f9825b04e209cc52088ef009e2d4a0a0c055013e11a44e789c08167123c11f80b300aa1214268809f099228fc1ab821d02e502ce25e80c3090a2374247849100aa22bc4b480b31262316c138816f13ea1a5457e40c380aa07c413484bb0b3e072c242809f03b21a143ec40b3891e08fa02ac48f03ea0a1424281f1005a12ec248848f0db2050402a84db047e0fac75087bf1365015602a85150eae12ec2ac83fd02be3a1c4e089cf0311015605987870282312c0f884bb0f0e015426d8491098e01ec06181ee80ab12442428ab7005a123c191874d07c627d4658883700aa2c0a059c51501661d5a0afc1f1102e167a061c19f1d0e030a0a0c4850db214f40fa8271005a079413d8491104214fc34385f303ee1a4432886890c8214543ab83ff03e212ec101843106b6136c75081f10a7a07d425d84db005a12440f28577002a057c2348197028225fc42083a70379080e0fb841d051507de4e68983116608444b641979896171439240eb83e212ec2ac809301d63a320c8c0cd121e12bc29e8191019a154c09d8e1c832300b409c8a61081a2134025888682e32a1c02541578476080a05ac6d900961244016848f0e25021e53088af11c223ac47983f50169012e2488157091e02ec01984b7005a121417080871c6a136c25e804b07d6218a025cb7b0095021e01984b7090a0b842478157017600b416e87a1002a27d40b8819711e2064426d8c6f02fe12f402580870b11065e24284b705c21e8400a802d136627d4489801713a20bac1dd84dc832300544d989d105d600dc45f4171891e00b41f5415781761b0a025c9a71dce249c3bc804b13e902ee0198171096e14d424882e10a6e14bc11d80c5005a02ec29a852f13ea14dc25e817f0096064462d82eb032e36e205dc4b709220b8411d80c513ea02ec6d98dbf08de06ca05dc9f5160620dc1758c828097269c57f8449009500ce05d82db05ba12dc0a885590a2a121424784610f42005401984fb0a12368473d836d02ae1b640bf4033891e02ec087803303ee0e3436c823f01b22b220fbc0bb005a123c16d87ff006702ec16d848f096e054401685590a2a0e440198537016208fc64440bb8176134401684b703ee12440a8848f0bc20a8c05883eb161d07de2c484b702a200b421480bb04be121428c852f09223a8455781f7136600b43af886284bf2aec27e8da0817712dc21480bb050a1e020fbc13b03ed02ee01684b70d8a1f3424782970b0a13ec0a8819b0176097a14bc6c50af2123c25b802d0eb60a7414b8b26853b00b425b875b091e161c14bc4fb04bf1d7c1cc42578a1a1c2c33f403d807a168a128c03d0b25088601e8e7080a7088422b806500a626d428d835903f6001c0a9405388ae019402986871bca26d406689af0afa269c21389a884430564128868900910616360805a8227044c5ca86a1187e0612101c19113e907d636c82a68313113c0cf415385a220a2027c4ad009d000e0a9800308ae12244cb89090726304445a865f03c6175c0c441538006080c12f81f509121b640bf800308ae05943d288b48147152c0b94003850e15dc051829702a606f422b84890ab20bfc2cc854b12ee088412b800314ad0a5e051855901fd028e29782971b42028a14bc577037a12244e3801706822762145c96f13b222d4108898482a7054c143c4d11e71054e0a98577037a0bfc22b82df09120bb20a9ce0107ba1dba051c52f0ab2144c006875704d2312c3a880750e5a0824051841b070a054a12fc54b0019093e1f2824b801a085a123c54b195109162a58c5a845f0a1c36841bf87ba00320dec9df037a06fc0328213892a2772101ccc90e321b420dfc491135106f64d481bd092206fa0fbc76315a5073e01689d6839b00b42ac8517082a0b320dfc6d9004a275a0dec1bd135206fc24889d6837f26142ab84b108ae2fe42a08aa10d121a0c10a8657150e001c60841bd9dea03120dcc2471e2506b60d68c7c834f06a444781a71ac903d607a81b78a6e14bc11f8095812a0aba0cbc9f509ce08b420e8190832705bc4bc419194760c44475414786e20eba084c4b10495) (ReplayFast.packedGroup 6 0x1ac03f800f08fa237417e81c7010605dc01983ef03ba026e1d48ba081072f641d48bd680ff031c289851700fe020c04d88e100ee27d204dc0110ad2136c25e80c700fe020c28b8033059214fc34786670136237c471844503ba0ea4238409b8a2e00cc063807f05920edc041c515117101fe008856909b612f428a84c3098a122c23e802f1172144c28b807f11c21bfc47b833d14c21044094883280ff13c427a851709d608d4138867511c60a9447c406b802215a426d85150a26145c03584c3091611f4017800f11ce23ac46d88e911da0b4c58b406b8a261b9428a851700d6239c47588db00660b242ce406b802215a42b6800f11ba071c5c285150295019e0088083171d003e033800f1709019e0088b8e80cb0fa45d7401180ca16bc156801080cb01942408e3880cb144c28b82ad025611d454a40118ad614542b685130a2e15a405f81870021014e07b899e806b144420f80aa805f014c24489af00a6123c0668035013612fc0338065124626b415b818b005d00d6066806b115e198c01a809b077a25a2035c053091e26b428789231dce01aa01ac09b0a46019c4918053091e26b405c844500fe03342558607006a1e740c5813e80ff285404d40658136285403380b30136148c4918053091e02e44d6806504da03344d484ab016e02ec01a81f10256044c03f40bb80a6123c4d680650a261f0445e8153074902de029848f017208dc05b855b006b00d43ce40b780a6019413689a9100e1eb40d888150c9502ce4b480cd0166026c4578073132102ce032846d02fe22bc04d80cd12d226a40b78b8b07fa0fc40a640ab86e217da033c053091e248c77389ad115e019c48140a7970e0ff204ac55f1d460a0c35986ad03061964239406580a6123c0f380cd012a26bc25f844900ca264425c8903135a3b9c45784e900ce176c198871c812b1224029406580ca033203ac54b1ad5019604a856f0ac612a40298075091e072403289ad09d2111c4da890312d229b42d485fe80eb014c00683b10ade158c289848f039226b40b284e912fe0614053807503cd029e4d6805307ba0b7c06780bf02a6344203ac0530ade158c0e484a9134e014c006807500a6123c05c800d07620e0409c409b80a6123c0f34095812a15c402985630ade2f9a04ac053046e122424784d709aa22bc0b289ad15160f346b887a502f608940138d2d1ad60ca46b78e171ada03446ba407580a621941ee87fc80a726cc029802d17e626cc03a850d1dce02dc024407580ea01544d640759366012434484570a1a3b9c4408bf30c29014e02989ac808f09146c54033819a00cc02380490d12298408c4047808e025402a80b4808f00cc014807503ca0f240234075802600a44c9813b064d011e00983271335010604a804700aa0102035c2410c29011e020826d06a600a4023824900ea1d42023c04104da0d4c77a80291d0e011c2d886f0808f12e413685910ea10106286803314c20124344805b016a1f1448c818f0e5500ce019809500921a2402080290b6200b413683530251010628680410f1609843b58d8e808300a4225803383f60bdc04a80490d12143402086e704c21dac01940418972025401485b100921a2428686f100f62b841b484c303f639b4020806b10861d8c019404189860124344850d05121d8c01883b1013600ce4698614805301042978537012a14d44fa80ab008e00cc14d80a7181e146427e897913a227bc4ee80cd08060cf44d98365173604ac01480b304d2169c0f884bd0daa22fa059c31f0806244c026826f01f2263c071861a8053033418f89ef13a2100c4bc8047097200a2020c52f0a6e025429a80b28053244c137898f021e01041dc8631005218941558850816727d411d802b036502ae0168032814f14bc05389c2806700cc053c537012b004c0624047888a11245b540338066298429789c30a5e27440f2853513ea011c4f78077888a0302023c49108a626ca019c52f00c500962448025091e125436882a31e7213441768064804b1b44006829f1e72144c2ac848f06320b7c1c68e30802b06a40d381a319e1004e0128009004a00b40128013008e005424286d90ec62abc79887b4802b00cc01240138db2009400a8463004a0054009846702a1004e0128015008e066c00985150ab2052413e8602808f3684009c025005a13f4009828513622aec0cc801b01e9004e28c813b0a7e1a2401280bb14c214dc29a876300261ed2012c30b008e1b64055802500ee162451681271d3601ec772816680ef3684012c6d9016604ec28c80250a7e1a1c31b81e512e6275c4e58f57021d011e02380ab0db2049c1358095055e029c0614047850a1b64055812700ee011c03d40778156049c03b80c38e4a169a059c12b015703ac37480c30aee02ac17f81bd0db20094504813b0a7e07943448641109602cc4c440eb8dd215dc05582ff037a04ec36c8025141207ec0e680250a7a061c29f86890bb230744de40c383f60a146d0842f01ea37d204ac2ad012902ce1d389ca81571ba416b4087850a098c0db8588802724f428680cd032212bc22488fd11fe241c009890480ab123c04980ab1dea021c242814500120152055c02d015604ec066876316f612b470e40ab8126123c248802d0fb602ac0b889b3019a1d344e189dd095a051a055c093005a0024242848f010e)) (q (ReplayFast.packedGroup 6 0x59e02a8c19019a0124255803f0252059c08f816d81ba079408c852508161084102416780aa033402484ab088e04a413681fd029a000406680e901ba19143238525063e19bc3588e471c361292024c04913dd00ae024802a82af01240ab404d80920132074c04901d101a6024806882c701244fa415f809205da0adc0491499054602486ea829f01245cd410b8092042a0a6c0490f9d052602487da828f012418441458092281a0a0c04914e104fe024892a827701246e9413980921a6a096c049111904a602489d0824b0124533412380922afa090c0491071047e02489a0823301244c74113809225e2088c049138503e60248a1681ef012451740f58092255a076c04912c503ae0248ace81c3012459e40df80922d9a06ec04913f90366024894a81ab012447540d38092244a068c04910a1033e02488be8197012447040c980921d9a063c55b03fa001a024c8d30002012431e850d0ce100fe01f87ac80af140402b406f8dee1142023c2ff0a5e0bac1dd823d008d00fe5ca829505462e6403782ad063a3aac01f81a11722075474f85ed067e049412840c587c20032061c3b5005d030625c8033087a00c42d340b7816e0f841ee80c1016e3ce414383e1005e152c52a81728183123c16f40b79e72134405b40bb92ee0c6c01740b98972004a05bc0311e71003e00782068167003c11340ad801e0d3a02bc00f00ad02ae007820080f3003c03c40a5801e190a04bc00f012d026e00780ec8133003c1114091801e1db2041c00f0d4101fe00782b480e7003c0a74071801e1f02035c00f0c2d019e00781d680c3003c7064045801e09fa020c00f038100ce0078dfe8027003c2ba4007801e142a001c00f179100060018997000e01ac0004007808a001c08780130002003401983e513be25bc0d889c7093e22f44c24033821e0004003800d01b20f740198a29160a032c2a58c248067004c01782cf00260004022841704d6001c00680d907ba25bc4e380cb16fe0dd4613401782e600ba003c001091e001c009802f13ae0b444a2865d0c66005c34189b91c4a271a00bc013005e275c0038001002e0d440f28341138d005e00189968027125400040038006019c0004003801e000400189df052a011445a8013092a005c4c282750066242407685f9173100ce01e859514a1005e00780010006044401780450d820f0c4e34013916a000400189df008a033400989090726016c03089848027005c4c2801312de04b4000800313be15441eb86ab119e271a00bc00f0002000c4ef8045043e22f44dc862f07fe154413c4013916a000400189df000e01cc06640078c5e000602289dd0002277c020817113ae00040de89dd000e14742a086890cae2512003c0450002277c4ee8041000e011400089df13ba01040b889d68003277400080c513ba15dc02280490d121a1c31e866b1bca033400b84af002600cc4c2825704ce07f45d38683000f001c4ec403393ba005c00980cd00921a2432b86e10cd601c41968812802f03344ee8083002e024403f8987081600ca048c9dd00021e8c4cb4017819a277402486890cae00040878091132e13345cf86b7005e26e430e801681232614041c083019a277402a80910abe00ca048c00f03fa277402486871bca1a24335804504da03345d384b90f8215dc0488d8101a50246007804509721f044ee857701222cfc20580d2812303344ee8551008a001c53082bc8107003c06689dd00921a1c6f286890cd6195c02280831242099c0fe8a73095212dc5d3894f173e2544003893e8107000449489dd00921a1c6f28cff02da27744a6802d0132253a009c5770106275a000c091013611144ee801313be146c00084b11651026e4ee8091008a276400389b902c6035204cc0490d12195c1c980a48123275c4ee80130107221c022406585a218740174045821e01140e78082808b019402281bd17f2154410a82b080cb0114109802e80a3003c10f4045808a27741ec805113ae07ec10a81590aba213a028c02d010501160418847138e01141ee8050808b271c423804500a326e404885b90cf10116022808308aa271c1e1806505fe10545658051048e0bac3174045938e0f0c423808312de032c02283dd06ee350c2a4824a808b26e402280dd0cf102464dc8045079e0382041c065026501fe0168a7e80cb01fc03289dd0092004c4ef85510c7a08a4423847f121101fe00489d700ca2774009820e80cb01fc03281e5046e08bc72f8c8a80ff019400683dd046e08bc08880bf07963032032c06513ba08344eb822912de00b40f280091212004c4ef8551108e11fc31e80c9021d019600683b100ca0f74423896f021e26e44e380450cf2032c06e4065938e01944ef806b8006019e24789d680cb00341d881b1108e25bc08782c70196193c2da80de807b056c2f84033895a0cca008c307005d003e00785130a2e00444088bae8023144c28b806306ca0262007c01100660bfc00786e50a26145c5c78bab17662df45d78067068a0c545d0803f07ce1ad45c9842d17023ab41af811f172e18a40ea803c80671b94289851700c9003e372800f02b201ac5a485151396145c019851b168e167458440338962145c0198b0d06260242035c0110ad2136c28a800f015a01ac04d8bb280d70d5c0f5400f8dca00442b484db097a14542b685130a2e) (ReplayFast.packedGroup 6 0x149409e401981fe0022005c00b003100ae247802a806b02cc0bf40318042000e0018009023e037408c80931832154446980310c2a041a018c405000100a600484b501a5000e066855300aa012460c84ab088e00a401286810cde000c0c581c30001000e01080091832154c02484ab004a19fc223811f01ba000c132825903f207f4089852704ee18fc000802101ba09942ad819506e2079452b81108053002408f802101ba12e400182650ab601ac0f280e902220004014825d04b2038c0fe8623022500a600180010042002408f82650ab612e403580e9022201f40f280cd00aa012422380dd031600a4089852704ee00d433981f901c6050a014c00300020084132855b097201ac074811103ca033402a8049088e037430480e300a5009620980d0804300940108029091e2562012c029092a00c4543848f05be1ba403380250b320f9405d4025850e00a2010c029092a14bc01880670042009445e824e8043019c0f280470052125424780310dd2008454389bd005e043c08e89be8043012c2ab8029092a00bc247802100be016a010c029091e01bc0108495005e243408783d50ba605a4308406f8a1e012c2ab8029092a00bc02dca91021d012e01080470052123c374805b0096262447f898b01ce22aa02dc029092a00bc24780310dd2156461f8a871dea0ffc53a8a7703da0002023c029092a00bc04283c700020dc42aa83ae805300a40128047016a051c0a48029004a011c05a86e902c6019c024844502be2dec400404780622a1c08880290292015402486e90686058a014c03100ce099c45e8029008e12e402a8003009204ec2c380cd019212f42698347181e0b8a023c03100ce016a010c021023e00c4033800900b6011a010c03100421e1c023c6d900490086010803100022a1c24a802f00ce264c023837103ca22440664047891e266a010c0670dd200c42478495008e012c36c807b011200840b284ed103a266c6a586550cbe19a42f4897d120203340c68899091a35740d781df04360164365859908de01ba044c0470db2123c4cd804700961b64247881d098212f403d80211a961954334897d01f6240203dc6e91339012e0778030808f00c4033805b004900c602380a3005e022403d80310dd2019c0b184970476012c014817f02ae08f41f1874d12a9011e05780a3005e023c04486e900ce123c0bf81e512e627ac0b78047139502be051802f00ce2abc16880a994ca0332051c089006201ec3748067092212540a3816502c604b4024815f047611145ea8800811f028c047802f092a033a051c0cf091e22e2047c06703ca023c1a088b2811f1ba445d408785a200ba03dc089010e0092018c6e900f613f429b852f004a000c0b18009103e0604018407b811200946d08089004a023c24a8e35005e1ba42cc805100aa01ec0dd8216811f000c2c4408980ce1b64099408580ce0792015c495004d0096012802b0a5e1392012c025005501ee05180ba80571ba40bf808500f60154248802f009639ec374816300ce0224167802b02b635f42348d58811300a40b180cb01ee05bc11e815107c61d346c540858dd2058c03d80550096056419c817d092239ec033802b02b61d341f18d7e80f71ba40b18049183212c4042815f001201ec06781130232047c2ab85f4810b012425886e902c6111403381e50232102c0e8407b80ce156453087ad025901be6b08cdb034a359a033c0670052161405b8001019a019c25e831f005a0124178866d0ca6053c3704067816e00b430e847880c30d740174031847600ac62d40038006002474280668007000c00482428007015425c80090062000c024806108b204d46d4812d010a022425e80cd088e00047228159038a094c3d281e503b60352030c06f00120184543828e80df0024030828f009212e4004803100c2000c26d80cd02920324263806f02b20924099406f888e02a2030c265199a00c40018009097204dc2d5808500de072c0ac818b019a015426d83490091013e25c87fa8063000c004808d026d000e0048b950136000c1b4812e800712e40048b950136013c016828f09b6131c16580f3036a00c400185ed0282018418b832a80c300bc52a817316c202f2027c4b904ca014401980ae801301ec01f804f03e2002425c810b05be0b645ce806080f700fc02783ed0e9a01ec0a28083817e305a03dc269097200fc027874d07da2ec400980090e9e042c64f403f807e020c04780eb0db20004004807b0091023e13481f10972295c411816a8107013c0f8800909720a9c04184db092e130c23d808f00fe0a4a047c02f047e1efc1c6817281070234153808305261a3403f4083809e002423c404f809e033203dc50f01ba034408c81090251013e02785a706c20d9c625807a809f013c15184b903e2122c25e8009009209a4625808f0e4a2e5400980c10542020c58e89c103160e22047c269147e049c04280871d1610da027c48b1262013c51f86d9047d013e49884b903e2122c134804f189e325c00980c1026209a40098083020a2c740478ab9033d013e62581f109720824134804f010e132207cc4470316070a075c0090372382c12640e9819a015460c8049095603ac0668553025a1a5c323814d01d103ae01f80cd00aa01242558c1902ce22f40b680eb01f2048c0928995081603f20b6c16d0251))) (q (q (ReplayFast.packedGroup 6 0x1cc0038030802710b4042400d80ee0102005c037001500160148004800f01ec0068072800b0e2c0168161021a04040008005011e021426a8032800b0e2c0168161021a2d8c013803f02f610d400284d700250016005802700da01741c5802d02c204345ad82bf16c608cc21a8005000e008400a80b9043207f404880870e4601ba008c0190015003e626839f18a9002e010800f00220184014800b0102006c16f80168037003c0088061007e2e5417c84f30036026400e40178022003c0308441002d006e005800f0022018401f8b9500a6006c052401d8016014c00e80c700fa007a007c03f001d007e04b81e8803b015c005401b83fa002c03e807e801f00e400780630021003e005801107ca014c5ca800f0036007c0ff82f9022a005c1c38078801f05ec00e800b02f6015c5ca800f08ae014c0558ece803b002c0298088801f00a42708c8a801700fc645800b03ca003c00e802b004207844fb402b804225ea007c421139a22cc0f0896c801700fc008802b0016003c072864d014206ca007c0110056002c05f800f006a3462007c0110056002c05f8067181a17ec0728277009a045c027400b8016003c03880110056018423282de801f003c0088061002e16fc64383831901003e00584d500e1002e0088441001e00fc033804b002201847348c83001631fa007c01100c2321c017806700962e540158059001e0be40238c7f00d2320201ac0670091004601c8c89005200fc01a801100a6321c2688ab700b605fc0bc80d700850046008806b05d2320a008cc8900223202035c06b1911016e641805b1901022611881e903fa01f2043cc93192a01ac6474073996e32ac0358cba801b10740f24005800a0034363406980d20b54039400b8016046a001c1ad0005021600584de81030fe4001407f871e000a03ec00b051d01ee4a0800280eb027400140738016203a037c00b113901a6005880880cb002c2d5406380163a9a030c3e1000501762a4800280b3151c00140538a66000a027c00b13250136005883e8097002c146404980160a42022c00b13390106005899a806f152c00140358a9a000a015c3dd0005008e0058994803b00844604019801608e200ac24b0005003603580368017000c24a8003001a152c001800b002a02fc00683e50032303200ac0030016003409583e48017000c006854b0016007400a82c48017008c001800d003a0e34134848f097207c4027807f0015008e001801d001a008c5ca838d0082000c01181bf011a1d92011c0230006007400683df091239a41a6848f02ca00845ca838d070e06fc14a854700e6316c01580810f4a31246458c7316da0fbc1a5842517f6074c0d582208057135c022402380061b640df848f02ca008c000401d80060004244800d0a9600541ef802b002e16fc17c801d01e20fca015c003037e00341ef80150b6d008e6248c8b07de107c5b64015800600342a58b9507fa1354001800d07be10642a58489002a005c17c80010586000c1ef80170b7e04041f9401580061064135800d002a024c01140158006158c0068387083209ac1ef81bf0a96122423284d517ce22f426b802b01b6067454580a3006a005464387a500c22282023c4870005010e6128c8305e60e8c4e6403f8912000a01cc495000500c620f89d2805b000c0068419082a04ca014c48f000500960018415037e0f7450940038062000401280030042027c248802d011200a425a80d9024203d429280850096193c31d84850086058a014c021096a03b2012c02500de0084001802d0112058c59180cc804b1214001c001080a01bc0008129004a011c06480030092143c44b8118804b00c406980490a1e0094064806f0006154403d40098962014a001c11f00020024001802d009204ac01280cd088e057c03e804d08b9000e01c848b00ca000c01f806900c605940af80cd009200a402e8d570cbe17a40ad81af00b239ec00183eb016221dc053406980ca0124043807480cb121401c405d800600fc0694053810e20f201cc00100a6008401c802d011212440588cba80a700e4016875e8087014c1d640398072000c01f8146807300e4001803f02be00840b18049088a116c32a8661019e01a418681128073000c01f814702be01240668003007e00840b1844508b6195433480010386010c01c8064800700840018a61181e234c02e400382220084001407b81a21a042d2807a81470aec08183f3000100be640802f190501d601280a90091019625f813e8007000c069802d009203342f3800080c70084443804680bb03740f2812900c60e02023c06f000204a4066831f080a0124223850f04ce011c2ee81f90c8a19bc0e1818b0c7100e638880f901990066095805d00ca028c00c812b00ba00b40a2800d00720594386814505be054c03a40a3825601740a2800d0127152c5ca4065818a051202ec12b005a06fc004816502be012403280d3028e028c22f865d0cbe189c2f481bf005a01240328009028e1784066809300ba0aac0d7849d19bd028e25e81bf00420374094802d00920334223815d0001024e0df80d0811f0c846fe40898272037c20e80e0810b10840258e5a80fb00b40248065029d01ee11580ce80df008406e402f860200ba035c305005d017e1e7802e80b70c0c0174055878600ba029c2eb005d012e1dd802e808f) (ReplayFast.packedGroup 3 0x3448280e7137d00360048039021e00fc00382d500be0034487844500761974319800184160002006c155087600f2004c005007200fc0048a39000a043c4df82d500be154425883c0801300e42a88009142a148c003800d04ea0252006c00507fe014430540078052001c01f8044800f00e4002810f009e017c0068022800b008401c800b005a003c1ca800705ea00141cb400f802600942808013013614040088053000e1424056801300ea00fc005802909a2059400789cd0296315c50a89d2801f00a4007839b00aa022a007c02902ca003c6294007800e01ec0f2401383ca001e216803f00ca0bec00580010026)) (q (ReplayFast.packedGroup 2 0x7940048001005224345d8809b0e1a020a001c00d03ca019c0048001005227c450a800309a632f2006c005000200a44de802113e2272c50a8408801300140008029137a043c1dc89ca80030014010803f007200244e289f705aa043c02f80010c62196c5984001800a008400089c48013001401f80070012) (ReplayFast.packedGroup 1 0x5004200a401c8001116222e446085511166030c1b787608003000c0008029007e27aa001c00b000a001c00181e3001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25976 : (runProg 6 (evenMask 217) (s25976,get4 s25976 0) p25976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h38 h64 h68 h76 h79 h80 h84 h87 h90 h102 h107 h109 h111 h116 h117 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s25976 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4822 u76 76) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1277 121),Z5421,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2351 62),(R (R Z6725 u4 4) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3595⟩,⟨⟨(R u7 Z338 7),(R Z5030 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1579,(R (R Z5562 u109 109) u117 117),Z1579,Z1579⟩,⟨Z2658,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2658,Z2658⟩,Z3840⟩,⟨⟨(R u80 Z679 80),(R (R Z5195 u26 26) u90 90),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1819,(R Z5704 u117 117),Z1819,Z1819⟩,⟨(R u121 Z2959 121),(R Z7000 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4190 u26 26) u90 90)⟩,⟨⟨(R Z969 u87 87),(R (R Z5330 u26 26) u90 90),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2161,(R (R Z5966 u4 4) u68 68),Z2161,Z2161⟩,⟨(R Z3234 u64 64),(R Z7578 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4869 u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1378,Z5449,Z1378,Z1378⟩,⟨Z2407,(R (R Z6751 u4 4) u68 68),Z2407,Z2407⟩,Z3658⟩,⟨⟨(R u65 Z421 65),(R Z5066 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1637,Z5597,Z1637,Z1637⟩,⟨Z2740,(R (R (R Z6860 u4 4) u68 68) u111 111),Z2740,Z2740⟩,Z3877⟩,⟨⟨(R u7 Z722 7),(R Z5227 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5788,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z3022 57),Z7148,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4259 u26 26) u90 90)⟩,⟨⟨Z1076,(R (R Z5350 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2196,(R (R Z6002 u4 4) u68 68),Z2196,Z2196⟩,⟨Z3378,(R (R Z7694 u28 28) u111 111),Z3378,Z3378⟩,(R (R Z4608 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4940 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5486 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u80 Z2498 80),(R (R Z6774 u4 4) u68 68),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3735⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2848 u56 56),Z6895,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R u1 Z827 1),(R Z5273 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),(R Z5818 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7251 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4290 u26 26) u90 90)⟩,⟨⟨Z1119,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1119,Z1119⟩,⟨Z2250,(R Z6194 u28 28),Z2250,Z2250⟩,⟨Z3451,(R Z7759 u28 28),Z3451,Z3451⟩,Z4670⟩⟩,⟨⟨⟨Z287,(R Z4987 u117 117),Z287,Z287⟩,⟨Z1499,(R Z5513 u109 109),Z1499,Z1499⟩,⟨(R u116 Z2589 116),(R (R Z6812 u4 4) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3784⟩,⟨⟨(R (R (R Z572 u4 4) u16 16) u28 28),(R Z5155 u84 84),(R (R (R Z572 u4 4) u16 16) u28 28),(R (R (R Z572 u4 4) u16 16) u28 28)⟩,⟨(R Z1760 u102 102),(R Z5678 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4064⟩,⟨⟨Z909,(R Z5309 u117 117),Z909,Z909⟩,⟨(R u120 Z2062 120),Z5846,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7505,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4334 u107 107)⟩,⟨⟨Z1187,(R (R Z5397 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2285,(R Z6554 u28 28),Z2285,Z2285⟩,Z3524,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4829 u76 76) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1341,Z5426,Z1341,Z1341⟩,⟨(R u62 Z2360 62),(R (R Z6735 u4 4) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3613⟩,⟨⟨(R u71 Z364 71),Z5037,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1592,(R Z5568 u117 117),Z1592,Z1592⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R (R Z6844 u4 4) u28 28) u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3859⟩,⟨⟨Z687,(R (R (R Z5200 u26 26) u90 90) u109 109),Z687,Z687⟩,⟨(R Z1839 u52 52),(R (R Z5757 u107 107) u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2963 121),Z7037,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4216⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z5334 u26 26) u90 90),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨Z2166,(R (R Z5978 u4 4) u68 68),Z2166,Z2166⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7592 u28 28),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4900 u76 76) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1387,(R Z5465 u109 109),Z1387,Z1387⟩,⟨Z2415,(R (R Z6757 u4 4) u68 68),Z2415,Z2415⟩,Z3689⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u80 Z1644 80),Z5616,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2772,(R (R Z6865 u4 4) u68 68),Z2772,Z2772⟩,Z3881⟩,⟨⟨(R u80 Z799 80),(R Z5239 u109 109),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u38 Z1925 38),(R (R Z5794 u107 107) u109 109),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z3032 57),(R Z7178 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨Z1086,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1086,Z1086⟩,⟨Z2207,(R (R Z6008 u4 4) u68 68),Z2207,Z2207⟩,⟨Z3386,(R (R Z7738 u28 28) u111 111),Z3386,Z3386⟩,(R Z4620 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4945 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1464,Z5492,Z1464,Z1464⟩,⟨(R u57 Z2518 57),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3756⟩,⟨⟨Z500,(R (R Z5107 u84 84) u109 109),Z500,Z500⟩,⟨(R u65 Z1704 65),Z5646,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2877 u87 87) u117 117),Z6918,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5280 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),(R Z5823 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3106 116),Z7309,(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z1125,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1125,Z1125⟩,⟨Z2254,Z6244,Z2254,Z2254⟩,⟨Z3500,Z7804,Z3500,Z3500⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z4994 u109 109),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u126 Z1541 126),Z5522,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2602 116),(R (R Z6818 u4 4) u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3801⟩,⟨⟨Z621,(R (R (R Z5161 u84 84) u107 107) u117 117),Z621,Z621⟩,⟨(R Z1764 u102 102),(R (R Z5683 u109 109) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2945 57),Z6976,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4108 u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5315 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 Z2076 120),Z5856,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3204 126),Z7518,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4387 u107 107)⟩,⟨⟨Z1203,(R (R Z5402 u26 26) u90 90),Z1203,Z1203⟩,⟨(R (R Z2292 u76 76) u107 107),Z6633,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3534,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4839 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1363 u28 28),(R Z5435 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2367 62),(R (R Z6741 u4 4) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3618⟩,⟨⟨Z387,Z5042,Z387,Z387⟩,⟨(R (R Z1604 u79 79) u87 87),Z5579,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6850 u4 4) u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3863⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u116 Z1847 116),(R (R Z5764 u109 109) u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7087,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4224 u109 109)⟩,⟨⟨Z1046,(R (R Z5340 u26 26) u90 90),Z1046,Z1046⟩,⟨Z2177,(R (R Z5988 u4 4) u68 68),Z2177,Z2177⟩,⟨Z3325,Z7639,Z3325,Z3325⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4914 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1391,Z5472,Z1391,Z1391⟩,⟨(R Z2475 u64 64),(R (R (R Z6761 u4 4) u68 68) u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3712⟩,⟨⟨Z444,(R (R (R Z5078 u26 26) u84 84) u90 90),Z444,Z444⟩,⟨Z1659,(R Z5623 u107 107),Z1659,Z1659⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z6870 u4 4) u68 68),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3885⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z5243 u117 117),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨(R u38 Z1933 38),(R (R Z5803 u107 107) u117 117),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z3046 121),Z7219,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨(R Z1102 u30 30),(R (R (R Z5359 u26 26) u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2242,(R (R Z6016 u4 4) u68 68),Z2242,Z2242⟩,⟨Z3425,(R Z7744 u28 28),Z3425,Z3425⟩,(R (R Z4634 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4950 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1472 u30 30),(R Z5499 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2547 121),(R (R Z6801 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨Z519,(R (R Z5130 u84 84) u109 109),Z519,Z519⟩,⟨(R u38 Z1724 38),(R Z5663 u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6923,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨(R u65 Z853 65),(R Z5287 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2013 71),(R Z5831 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7337,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R u7 Z1132 7),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2258,(R Z6284 u111 111),Z2258,Z2258⟩,⟨Z3509,(R Z7816 u111 111),Z3509,Z3509⟩,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5000,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨(R Z2634 u52 52),(R (R Z6823 u4 4) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3823⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z5171 u84 84) u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1791,(R Z5689 u117 117),Z1791,Z1791⟩,⟨(R u121 Z2949 121),(R Z6982 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨Z938,(R (R Z5320 u26 26) u90 90),Z938,Z938⟩,⟨(R u57 Z2089 57),Z5868,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z7526 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4408 u117 117)⟩,⟨⟨(R u120 Z1223 120),(R (R Z5407 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2304,(R (R Z6713 u4 4) u68 68),Z2304,Z2304⟩,Z3550,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4848 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1368,Z5444,Z1368,Z1368⟩,⟨(R u126 Z2393 126),(R (R (R Z6745 u4 4) u68 68) u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3647⟩,⟨⟨(R u1 Z404 1),Z5056,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5586,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2729,(R (R Z6856 u4 4) u68 68),Z2729,Z2729⟩,Z3873⟩,⟨⟨Z703,Z5212,Z703,Z703⟩,⟨(R u116 Z1858 116),Z5777,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z3018,(R Z7128 u28 28),Z3018,Z3018⟩,Z4252⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R (R Z5345 u26 26) u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2186,(R (R Z5996 u4 4) u68 68),Z2186,Z2186⟩,⟨Z3339,(R (R Z7649 u28 28) u111 111),Z3339,Z3339⟩,(R (R Z4592 u107 107) u109 109)⟩⟩,⟨⟨⟨Z88,Z4935,Z88,Z88⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5476 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R (R Z6769 u4 4) u28 28) u68 68),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3718⟩,⟨⟨Z484,(R (R (R Z5082 u26 26) u84 84) u90 90),Z484,Z484⟩,⟨(R u65 Z1689 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6877 u4 4) u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z814 1),Z5256,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1945 38),(R (R Z5812 u107 107) u117 117),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z3059 121),Z7223,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨Z1112,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1112,Z1112⟩,⟨Z2246,Z6056,Z2246,Z2246⟩,⟨Z3439,(R (R Z7751 u28 28) u111 111),Z3439,Z3439⟩,(R Z4647 u109 109)⟩⟩,⟨⟨⟨Z247,Z4979,Z247,Z247⟩,⟨Z1495,Z5508,Z1495,Z1495⟩,⟨(R Z2581 u52 52),(R (R Z6807 u4 4) u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3778⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5137 u84 84),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1746,Z5670,Z1746,Z1746⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6949 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,Z4056⟩,⟨⟨Z864,(R Z5299 u117 117),Z864,Z864⟩,⟨(R Z2024 u111 111),Z5838,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7489,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4311 u26 26) u90 90)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,(R Z6390 u111 111),Z2262,Z2262⟩,Z3517,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5017 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1564,Z5550,Z1564,Z1564⟩,⟨(R u116 Z2643 116),(R (R Z6833 u4 4) u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3833⟩,⟨⟨Z652,(R (R Z5189 u84 84) u117 117),Z652,Z652⟩,⟨(R Z1815 u107 107),Z5697,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2955 121),(R Z6995 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5325 u26 26) u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5958 u4 4) u68 68),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3230,Z7548,Z3230,Z3230⟩,(R Z4478 u107 107)⟩,⟨⟨Z1235,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1235,Z1235⟩,⟨Z2318,(R (R Z6720 u4 4) u68 68),Z2318,Z2318⟩,Z3579,(R Z4800 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4825 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1279 121),(R Z5422 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2354 62),(R (R Z6726 u4 4) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3596⟩,⟨⟨(R u7 Z344 7),(R Z5031 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1580,(R Z5564 u109 109),Z1580,Z1580⟩,⟨Z2665,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2665,Z2665⟩,Z3841⟩,⟨⟨(R u80 Z680 80),(R (R Z5196 u26 26) u90 90),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1820,Z5707,Z1820,Z1820⟩,⟨(R u121 Z2960 121),Z7003,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨Z971,(R (R (R Z5331 u26 26) u90 90) u107 107),Z971,Z971⟩,⟨Z2162,(R (R Z5968 u4 4) u68 68),Z2162,Z2162⟩,⟨Z3255,(R Z7588 u28 28),Z3255,Z3255⟩,Z4506⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4870 u76 76) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1381,(R Z5450 u117 117),Z1381,Z1381⟩,⟨Z2408,(R (R Z6753 u4 4) u68 68),Z2408,Z2408⟩,Z3671⟩,⟨⟨(R u65 Z422 65),(R Z5067 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u80 Z1638 80),(R Z5608 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2741,(R (R Z6862 u4 4) u68 68),Z2741,Z2741⟩,Z3878⟩,⟨⟨(R u7 Z723 7),Z5228,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5789 u107 107) u109 109),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3029 57),Z7154,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨Z1077,(R (R Z5351 u26 26) u90 90),Z1077,Z1077⟩,⟨Z2198,(R (R Z6003 u4 4) u68 68),Z2198,Z2198⟩,⟨Z3382,(R Z7696 u28 28),Z3382,Z3382⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4942 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5487 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6793 u4 4) u68 68),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3737⟩,⟨⟨(R Z491 u90 90),(R Z5090 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1700 65),(R Z5639 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2856 120),Z6896,(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R u1 Z830 1),Z5276,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1984 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7253 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z1121,(R (R Z5380 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2251,(R Z6195 u28 28),Z2251,Z2251⟩,⟨Z3454,(R (R Z7763 u28 28) u111 111),Z3454,Z3454⟩,Z4671⟩⟩,⟨⟨⟨Z294,Z4990,Z294,Z294⟩,⟨(R u126 Z1530 126),Z5515,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u116 Z2590 116),(R (R Z6813 u4 4) u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3786⟩,⟨⟨Z599,(R Z5156 u84 84),Z599,Z599⟩,⟨(R Z1761 u102 102),(R Z5679 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2941 57),(R Z6972 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4084⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5312,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 Z2064 120),(R Z5848 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 Z3197 126),Z7508,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4336 u107 107)⟩,⟨⟨Z1193,(R (R Z5398 u26 26) u90 90),Z1193,Z1193⟩,⟨(R Z2289 u107 107),(R Z6555 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3525,(R (R (R Z4787 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4831 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1355,Z5431,Z1355,Z1355⟩,⟨(R u62 (R u38 Z2362 38) 62),(R (R Z6737 u4 4) u68 68),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3614⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5038 u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5571,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R (R (R Z6845 u4 4) u28 28) u68 68) u111 111),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3860⟩,⟨⟨(R u80 Z689 80),(R (R Z5201 u26 26) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z5759 u107 107),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u121 Z2964 121),Z7040,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4218 u107 107)⟩,⟨⟨Z1023,(R (R Z5335 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2171,(R (R Z5980 u4 4) u68 68),Z2171,Z2171⟩,⟨(R (R Z3261 u111 111) u128 128),Z7614,(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,(R Z4560 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4903 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1388,Z5466,Z1388,Z1388⟩,⟨Z2417,(R (R Z6758 u4 4) u68 68),Z2417,Z2417⟩,Z3707⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u80 Z1646 80),(R Z5618 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u62 Z2777 62),(R (R (R Z6866 u4 4) u68 68) u111 111),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩,⟨⟨(R u80 Z800 80),Z5240,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u38 Z1928 38),(R Z5796 u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z3033 57),Z7203,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4268 u26 26) u90 90)⟩,⟨⟨Z1088,(R (R Z5356 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2208,(R (R Z6010 u4 4) u68 68),Z2208,Z2208⟩,⟨Z3388,(R Z7740 u28 28),Z3388,Z3388⟩,(R Z4623 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4946 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1469 u30 30),Z5494,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2535 121),(R (R Z6797 u4 4) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3758⟩,⟨⟨Z503,(R Z5110 u84 84),Z503,Z503⟩,⟨Z1706,(R Z5648 u117 117),Z1706,Z1706⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6920,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5283 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3117 116),Z7314,(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨Z1126,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1126,Z1126⟩,⟨Z2255,Z6248,Z2255,Z2255⟩,⟨Z3501,Z7808,Z3501,Z3501⟩,(R Z4719 u117 117)⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4995,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u126 Z1542 126),Z5527,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2611,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2611,Z2611⟩,Z3803⟩,⟨⟨Z623,(R (R Z5163 u84 84) u107 107),Z623,Z623⟩,⟨Z1773,(R Z5685 u109 109),Z1773,Z1773⟩,⟨(R u57 Z2946 57),Z6978,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4116⟩,⟨⟨(R Z915 u90 90),(R (R Z5317 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2078 u102 102),(R Z5858 u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3205 126),(R Z7523 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4392 u109 109)⟩,⟨⟨(R Z1205 u56 56),(R (R Z5403 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6636,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3545,(R (R (R Z4792 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4840 u76 76) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1364 u28 28),Z5437,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z6742 u4 4) u68 68),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3619⟩,⟨⟨(R u1 Z389 1),Z5046,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5580,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u116 Z2706 116),(R (R Z6851 u4 4) u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3864⟩,⟨⟨(R u80 Z693 80),(R (R Z5206 u26 26) u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u116 Z1850 116),(R Z5766 u109 109),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7091,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4236⟩,⟨⟨Z1047,(R (R Z5342 u26 26) u90 90),Z1047,Z1047⟩,⟨Z2180,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2180,Z2180⟩,⟨Z3326,(R Z7643 u28 28),Z3326,Z3326⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4919 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1392,(R (R Z5473 u107 107) u109 109),Z1392,Z1392⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z6765 u4 4) u68 68),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3713⟩,⟨⟨Z453,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z453,Z453⟩,⟨(R u1 Z1663 1),(R Z5624 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2790 62),(R (R (R Z6871 u4 4) u68 68) u111 111),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3886⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z5248,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨(R u38 Z1934 38),(R Z5806 u107 107),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z3048 121),Z7220,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨Z1103,(R (R Z5361 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2243,(R (R (R Z6018 u4 4) u68 68) u111 111),Z2243,Z2243⟩,⟨Z3427,(R Z7748 u28 28),Z3427,Z3427⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4951 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1475,Z5501,Z1475,Z1475⟩,⟨(R u121 Z2548 121),(R (R Z6802 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5132 u84 84),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1726,Z5665,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6926,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4022 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5288 u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2016 71),(R (R Z5833 u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R u7 Z1135 7),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,Z6292,Z2259,Z2259⟩,⟨Z3510,(R Z7847 u111 111),Z3510,Z3510⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5001,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1554,Z5544,Z1554,Z1554⟩,⟨(R Z2635 u52 52),(R (R (R Z6829 u4 4) u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3824⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5176 u84 84),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1803,Z5691,Z1803,Z1803⟩,⟨(R u121 Z2951 121),Z6988,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩,⟨⟨Z940,(R (R Z5321 u26 26) u90 90),Z940,Z940⟩,⟨(R u57 Z2095 57),(R Z5871 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),(R Z7527 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4416⟩,⟨⟨(R u120 Z1224 120),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2310,(R (R Z6717 u4 4) u68 68),Z2310,Z2310⟩,Z3572,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4859 u76 76) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1372,(R Z5446 u109 109),Z1372,Z1372⟩,⟨(R (R Z2396 u102 102) u109 109),(R (R Z6747 u4 4) u68 68),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,Z3651⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5588,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2731,(R (R Z6857 u4 4) u68 68),Z2731,Z2731⟩,Z3874⟩,⟨⟨(R u7 Z716 7),Z5216,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1866 u68 68),Z5781,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z3019 57),(R Z7133 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R (R Z1073 u87 87) u117 117),(R (R Z5346 u26 26) u90 90),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2187,(R (R Z5998 u4 4) u68 68),Z2187,Z2187⟩,⟨Z3341,Z7661,Z3341,Z3341⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4937 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5479 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2491,(R (R Z6771 u4 4) u68 68),Z2491,Z2491⟩,Z3719⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1692 65),(R Z5631 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),(R (R (R Z6878 u4 4) u68 68) u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u1 Z817 1),Z5257,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1949 38),(R (R Z5813 u107 107) u117 117),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z3069 u107 107),(R Z7228 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩,⟨⟨Z1113,(R (R Z5375 u26 26) u90 90),Z1113,Z1113⟩,⟨Z2247,Z6057,Z2247,Z2247⟩,⟨Z3443,(R Z7754 u28 28),Z3443,Z3443⟩,(R Z4648 u109 109)⟩⟩,⟨⟨⟨Z261,(R Z4982 u107 107),Z261,Z261⟩,⟨Z1496,Z5509,Z1496,Z1496⟩,⟨(R Z2582 u52 52),(R (R (R Z6808 u4 4) u28 28) u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3780⟩,⟨⟨Z550,(R (R Z5148 u84 84) u107 107),Z550,Z550⟩,⟨Z1752,Z5671,Z1752,Z1752⟩,⟨(R (R u120 Z2928 120) u128 128),Z6952,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨Z877,Z5301,Z877,Z877⟩,⟨Z2030,(R Z5839 u117 117),Z2030,Z2030⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4316⟩,⟨⟨(R u7 Z1146 7),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2279,Z6408,Z2279,Z2279⟩,Z3519,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z5021 u107 107) u109 109),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1565,(R Z5558 u107 107),Z1565,Z1565⟩,⟨(R u116 Z2645 116),(R (R Z6834 u4 4) u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3835⟩,⟨⟨Z657,(R Z5192 u84 84),Z657,Z657⟩,⟨(R Z1816 u107 107),(R Z5698 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2956 121),(R Z6996 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5326 u26 26) u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2136,(R (R Z5960 u4 4) u68 68),Z2136,Z2136⟩,⟨Z3231,(R Z7568 u28 28),Z3231,Z3231⟩,(R Z4480 u107 107)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2319,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2319,Z2319⟩,Z3589,(R (R Z4805 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4826 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1280 121),(R Z5423 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R (R Z6731 u4 4) u68 68),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3608⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5032 u109 109) u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1583,(R Z5565 u109 109),Z1583,Z1583⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R (R Z6842 u4 4) u28 28) u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3854⟩,⟨⟨(R u80 Z682 80),(R (R Z5198 u26 26) u90 90),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1823,(R (R Z5753 u107 107) u109 109),Z1823,Z1823⟩,⟨(R u121 Z2961 121),Z7012,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z5332 u26 26) u90 90) u109 109),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z2163,(R (R Z5974 u4 4) u68 68),Z2163,Z2163⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7589 u28 28),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,Z4510⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4874 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1384,Z5452,Z1384,Z1384⟩,⟨Z2411,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2411,Z2411⟩,Z3675⟩,⟨⟨(R u65 Z424 65),(R Z5071 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u80 Z1640 80),(R Z5613 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2744,(R (R Z6863 u4 4) u68 68),Z2744,Z2744⟩,Z3879⟩,⟨⟨(R u7 Z725 7),Z5230,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5790 u107 107) u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3030 57),Z7158,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z1079,(R (R Z5353 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2202,(R (R Z6004 u4 4) u68 68),Z2202,Z2202⟩,⟨Z3384,Z7714,Z3384,Z3384⟩,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1447,Z5488,Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R (R Z6794 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3738⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5097 u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),Z5642,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2857 120),Z6904,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5277 u107 107) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),(R Z5821 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7274,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨Z1123,(R (R Z5381 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2252,(R Z6196 u28 28),Z2252,Z2252⟩,⟨Z3458,(R Z7765 u28 28),Z3458,Z3458⟩,Z4672⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4992,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u126 Z1535 126),Z5516,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2598 116),(R (R Z6814 u4 4) u68 68),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3787⟩,⟨⟨Z609,(R (R (R Z5157 u84 84) u107 107) u109 109),Z609,Z609⟩,⟨Z1762,(R Z5680 u109 109),Z1762,Z1762⟩,⟨(R u57 Z2942 57),Z6973,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4088 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5313 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u120 Z2073 120),(R Z5849 u117 117),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3198 126),(R Z7512 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4340 u109 109)⟩,⟨⟨Z1194,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1194,Z1194⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6556 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3528,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4836 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨(R u62 Z2364 62),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3615⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5040,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1601 u87 87),(R Z5573 u117 117),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u116 Z2700 116),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3861⟩,⟨⟨(R u80 Z690 80),(R (R Z5202 u26 26) u90 90),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R (R Z1843 u4 4) u52 52),(R Z5760 u107 107),(R (R Z1843 u4 4) u52 52),(R (R Z1843 u4 4) u52 52)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7047,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4220 u107 107)⟩,⟨⟨Z1032,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1032,Z1032⟩,⟨Z2173,(R (R Z5984 u4 4) u68 68),Z2173,Z2173⟩,⟨Z3321,(R Z7633 u28 28),Z3321,Z3321⟩,Z4564⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,⟨Z2454,(R (R Z6759 u4 4) u68 68),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u80 Z1649 80),(R Z5619 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z6868 u4 4) u68 68),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3883⟩,⟨⟨(R u80 Z804 80),Z5241,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u38 Z1929 38),(R Z5800 u107 107),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u57 Z3034 57),(R Z7205 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5357 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2210,(R (R Z6012 u4 4) u68 68),Z2210,Z2210⟩,⟨Z3390,(R Z7742 u28 28),Z3390,Z3390⟩,(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4947 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1470 u30 30),(R Z5495 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2541 121),(R (R Z6799 u4 4) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3759⟩,⟨⟨Z514,(R (R Z5111 u84 84) u117 117),Z514,Z514⟩,⟨Z1712,(R Z5649 u117 117),Z1712,Z1712⟩,⟨(R u120 Z2907 120),Z6921,(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5285 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2007 71),(R Z5827 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3120 u128 128),(R Z7322 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z1127,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1127,Z1127⟩,⟨Z2256,Z6268,Z2256,Z2256⟩,⟨Z3505,(R Z7809 u111 111),Z3505,Z3505⟩,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4997,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 Z1546 126),(R Z5528 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,(R (R Z6821 u4 4) u68 68),Z2613,Z2613⟩,Z3805⟩,⟨⟨Z625,(R (R Z5164 u84 84) u107 107),Z625,Z625⟩,⟨Z1782,(R Z5686 u109 109),Z1782,Z1782⟩,⟨(R u57 Z2947 57),(R Z6979 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4120⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2083,(R Z5859 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R Z7524 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4400⟩,⟨⟨(R Z1206 u56 56),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2294 u76 76),Z6656,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3546,(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4842 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1365 u28 28),Z5438,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R (R Z6743 u4 4) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3620⟩,⟨⟨(R u1 Z392 1),Z5050,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R Z5582 u117 117),Z1606,Z1606⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6852 u4 4) u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3866⟩,⟨⟨Z695,(R (R Z5207 u26 26) u90 90),Z695,Z695⟩,⟨(R u116 Z1852 116),Z5772,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7114,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4240 u117 117)⟩,⟨⟨Z1049,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1049,Z1049⟩,⟨Z2183,(R (R (R Z5992 u4 4) u28 28) u68 68),Z2183,Z2183⟩,⟨Z3333,(R Z7646 u28 28),Z3333,Z3333⟩,Z4587⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4921 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1393,(R Z5474 u107 107),Z1393,Z1393⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6766 u4 4) u68 68),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3715⟩,⟨⟨Z455,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),Z455,Z455⟩,⟨(R u1 Z1669 1),(R Z5625 u109 109),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z6874 u4 4) u68 68),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z5249 u107 107),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R u38 Z1936 38),(R Z5809 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z3055 121),Z7221,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨Z1105,(R (R Z5362 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2244,(R (R (R Z6020 u4 4) u68 68) u111 111),Z2244,Z2244⟩,⟨Z3434,(R Z7749 u28 28),Z3434,Z3434⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4954,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1484,Z5502,Z1484,Z1484⟩,⟨(R Z2556 u117 117),(R (R (R Z6803 u4 4) u68 68) u111 111),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3775⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z5134 u84 84) u117 117),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u38 Z1729 38),Z5666,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6929 u111 111),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5294 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),(R (R Z5834 u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7358 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2260,(R Z6363 u28 28),Z2260,Z2260⟩,Z3512,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5013 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1557,Z5545,Z1557,Z1557⟩,⟨(R Z2637 u52 52),(R (R Z6831 u4 4) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3825⟩,⟨⟨(R Z650 u109 109),(R Z5185 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1813 u107 107),Z5692,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2953 121),(R Z6993 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4136 u84 84)⟩,⟨⟨Z943,(R (R Z5322 u26 26) u90 90),Z943,Z943⟩,⟨(R u121 Z2117 121),(R (R Z5874 u4 4) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7528 u28 28) u111 111),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,Z4420⟩,⟨⟨(R u120 Z1228 120),(R (R Z5410 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2313,(R (R Z6718 u4 4) u68 68),Z2313,Z2313⟩,Z3574,(R (R (R Z4798 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4861 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1373,Z5447,Z1373,Z1373⟩,⟨Z2402,(R (R Z6748 u4 4) u68 68),Z2402,Z2402⟩,Z3653⟩,⟨⟨(R u65 Z415 65),(R Z5059 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5589 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2735,(R (R Z6858 u4 4) u68 68),Z2735,Z2735⟩,Z3875⟩,⟨⟨(R u7 Z719 7),Z5223,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,(R Z5784 u117 117),Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z7146,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4256 u26 26) u90 90)⟩,⟨⟨(R Z1074 u117 117),(R (R Z5347 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2188,(R (R Z6000 u4 4) u68 68),Z2188,Z2188⟩,⟨Z3372,(R Z7692 u28 28),Z3372,Z3372⟩,(R Z4596 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4938 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5480 u107 107),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u80 Z2493 80),(R (R Z6772 u4 4) u68 68),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3722⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1694 65),(R Z5634 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,(R (R Z6880 u4 4) u68 68),Z2825,Z2825⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5268 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1950 38),(R Z5816 u107 107),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z3071,(R Z7235 u111 111),Z3071,Z3071⟩,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨Z1114,(R (R Z5376 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2248,(R Z6130 u28 28),Z2248,Z2248⟩,⟨Z3445,(R Z7755 u28 28),Z3445,Z3445⟩,Z4651⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4984,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1497,Z5511,Z1497,Z1497⟩,⟨Z2585,(R (R Z6810 u4 4) u68 68),Z2585,Z2585⟩,Z3782⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z5151 u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1758,(R Z5673 u107 107),Z1758,Z1758⟩,⟨(R u57 Z2938 57),Z6955,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R Z889 u26 26),Z5302,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z2041 38),Z5842,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 Z3181 62),(R Z7502 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4322⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2280,Z6424,Z2280,Z2280⟩,Z3521,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z334,(R Z5022 u107 107),Z334,Z334⟩,⟨Z1566,(R Z5559 u109 109),Z1566,Z1566⟩,⟨(R u116 Z2646 116),(R (R Z6835 u4 4) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3837⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z5193 u26 26) u90 90),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1817 u107 107),Z5701,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2957 121),(R Z6997 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4182 u84 84)⟩,⟨⟨(R Z967 u84 84),(R (R Z5327 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2157,(R (R Z5962 u4 4) u68 68),Z2157,Z2157⟩,⟨(R Z3232 u64 64),Z7570,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4483 u109 109)⟩,⟨⟨(R u121 Z1274 121),(R (R Z5417 u26 26) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2320,(R (R Z6723 u4 4) u68 68),Z2320,Z2320⟩,Z3591,(R Z4812 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4828 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1282 u90 90),Z5425,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2358 62),(R (R Z6734 u4 4) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3610⟩,⟨⟨(R u71 Z363 71),(R Z5035 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1586,Z5567,Z1586,Z1586⟩,⟨(R u116 Z2694 116),(R (R (R Z6843 u4 4) u28 28) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3858⟩,⟨⟨Z686,(R (R (R Z5199 u26 26) u90 90) u107 107),Z686,Z686⟩,⟨Z1829,(R Z5754 u107 107),Z1829,Z1829⟩,⟨(R u121 Z2962 121),Z7018,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4200⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R (R Z5333 u26 26) u90 90),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨Z2164,(R (R Z5976 u4 4) u68 68),Z2164,Z2164⟩,⟨(R Z3259 u128 128),(R Z7591 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4558 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4887 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1385,Z5453,Z1385,Z1385⟩,⟨Z2413,(R (R Z6756 u4 4) u68 68),Z2413,Z2413⟩,Z3677⟩,⟨⟨(R u65 Z427 65),(R Z5072 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1643,Z5615,Z1643,Z1643⟩,⟨Z2745,(R (R Z6864 u4 4) u68 68),Z2745,Z2745⟩,Z3880⟩,⟨⟨(R u80 Z798 80),(R Z5231 u117 117),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z3031 57),Z7163,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z1082,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1082,Z1082⟩,⟨Z2204,(R (R Z6006 u4 4) u68 68),Z2204,Z2204⟩,⟨Z3385,(R Z7737 u28 28),Z3385,Z3385⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4944 u26 26) u90 90) u109 109),Z194,Z194⟩,⟨Z1461,Z5489,Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R (R Z6795 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3739⟩,⟨⟨Z493,(R Z5103 u84 84),Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z5643 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2859 120),Z6905,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4004 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5279 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),(R Z5822 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z3105 116),Z7308,(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨Z1124,(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),Z1124,Z1124⟩,⟨Z2253,(R Z6224 u111 111),Z2253,Z2253⟩,⟨Z3491,(R Z7800 u111 111),Z3491,Z3491⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4993 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u126 Z1536 126),Z5519,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 Z2599 116),(R (R (R Z6815 u4 4) u68 68) u111 111),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3789⟩,⟨⟨Z620,(R (R Z5159 u84 84) u107 107),Z620,Z620⟩,⟨(R Z1763 u102 102),(R Z5681 u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2943 57),Z6975,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4092 u109 109)⟩,⟨⟨(R Z913 u84 84),(R (R Z5314 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 Z2075 120),Z5852,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3199 126),Z7515,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4356 u117 117)⟩,⟨⟨Z1199,(R (R Z5401 u26 26) u90 90),Z1199,Z1199⟩,⟨(R (R Z2291 u76 76) u107 107),Z6632,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3531,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4837 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1362 u28 28),(R Z5434 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R (R Z6740 u4 4) u68 68),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3616⟩,⟨⟨(R u71 Z370 71),Z5041,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1603 u79 79) u87 87),Z5576,(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6849 u4 4) u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3862⟩,⟨⟨(R u80 Z691 80),(R (R Z5203 u26 26) u90 90),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1845,(R Z5761 u109 109),Z1845,Z1845⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7049,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4223 u109 109)⟩,⟨⟨Z1044,(R (R Z5338 u26 26) u90 90),Z1044,Z1044⟩,⟨Z2175,(R (R Z5986 u4 4) u68 68),Z2175,Z2175⟩,⟨Z3323,Z7637,Z3323,Z3323⟩,Z4567⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4909 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨Z2459,(R (R Z6760 u4 4) u68 68),Z2459,Z2459⟩,Z3710⟩,⟨⟨Z440,(R (R (R Z5076 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨(R Z1654 u128 128),(R (R Z5621 u107 107) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 Z2781 62),(R (R Z6869 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3884⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),Z5242,(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨(R u38 Z1931 38),(R Z5801 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z3045 121),Z7209,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5358 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2212,(R (R Z6014 u4 4) u68 68),Z2212,Z2212⟩,⟨Z3424,(R Z7743 u28 28),Z3424,Z3424⟩,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1471 u30 30),Z5498,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2542 121),(R (R Z6800 u4 4) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩,⟨⟨Z515,(R Z5128 u84 84),Z515,Z515⟩,⟨(R u38 Z1723 38),Z5652,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 Z2908 120),(R Z6922 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z5286 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2010 71),(R Z5830 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3124,(R Z7333 u28 28),Z3124,Z3124⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨Z1128,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1128,Z1128⟩,⟨Z2257,Z6272,Z2257,Z2257⟩,⟨Z3506,Z7811,Z3506,Z3506⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4998 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1547 u90 90),Z5530,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2632,(R (R Z6822 u4 4) u68 68),Z2632,Z2632⟩,Z3806⟩,⟨⟨Z631,(R (R Z5170 u84 84) u109 109),Z631,Z631⟩,⟨Z1787,Z5688,Z1787,Z1787⟩,⟨(R u57 Z2948 57),Z6981,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4124 u84 84)⟩,⟨⟨Z926,(R (R (R Z5319 u26 26) u90 90) u109 109),Z926,Z926⟩,⟨(R u57 Z2086 57),(R Z5865 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),(R Z7525 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4404⟩,⟨⟨Z1222,(R (R Z5406 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2297,(R Z6661 u111 111),Z2297,Z2297⟩,Z3547,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4847 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1366 u28 28),Z5441,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2390 126),(R (R Z6744 u4 4) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3645⟩,⟨⟨(R u1 Z398 1),(R Z5053 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5583 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R (R Z6853 u4 4) u68 68) u111 111),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3868⟩,⟨⟨Z696,Z5210,Z696,Z696⟩,⟨(R u116 Z1856 116),Z5773,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7124,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4248⟩,⟨⟨Z1054,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1054,Z1054⟩,⟨Z2185,(R (R Z5994 u4 4) u68 68),Z2185,Z2185⟩,⟨Z3337,(R Z7648 u28 28),Z3337,Z3337⟩,(R (R Z4590 u107 107) u109 109)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4929 u109 109),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1427,(R Z5475 u107 107),Z1427,Z1427⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6768 u4 4) u68 68),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3716⟩,⟨⟨Z473,(R (R (R Z5081 u26 26) u84 84) u90 90),Z473,Z473⟩,⟨(R u1 Z1672 1),(R Z5626 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R (R Z6875 u4 4) u68 68) u111 111),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R Z3911 u26 26) u90 90)⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z5254 u117 117),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨(R u38 Z1937 38),(R Z5810 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z3057 121),Z7222,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R (R Z4282 u26 26) u90 90) u109 109)⟩,⟨⟨Z1108,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1108,Z1108⟩,⟨Z2245,(R (R Z6028 u4 4) u68 68),Z2245,Z2245⟩,⟨Z3437,(R Z7750 u28 28),Z3437,Z3437⟩,(R Z4646 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4967,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1485,(R Z5505 u117 117),Z1485,Z1485⟩,⟨Z2560,(R (R Z6805 u4 4) u68 68),Z2560,Z2560⟩,Z3776⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5136 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1740,(R Z5668 u117 117),Z1740,Z1740⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6931,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4048 u76 76)⟩,⟨⟨Z859,Z5296,Z859,Z859⟩,⟨(R u71 Z2022 71),(R Z5837 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7359 u28 28) u111 111),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4310 u26 26) u90 90)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,Z6374,Z2261,Z2261⟩,Z3515,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5016,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1560,Z5546,Z1560,Z1560⟩,⟨(R Z2638 u52 52),(R (R Z6832 u4 4) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3830⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5188 u84 84) u117 117),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1814,Z5696,Z1814,Z1814⟩,⟨(R u121 Z2954 121),(R Z6994 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4142 u84 84)⟩,⟨⟨Z958,(R (R (R Z5323 u26 26) u90 90) u117 117),Z958,Z958⟩,⟨(R u121 Z2119 121),(R (R Z5956 u4 4) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3211,(R Z7530 u28 28),Z3211,Z3211⟩,(R Z4435 u107 107)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),(R (R Z5411 u26 26) u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2316,(R (R Z6719 u4 4) u68 68),Z2316,Z2316⟩,Z3575,(R Z4799 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4866 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1374,Z5448,Z1374,Z1374⟩,⟨Z2404,(R (R Z6750 u4 4) u68 68),Z2404,Z2404⟩,Z3656⟩,⟨⟨(R u65 Z418 65),(R Z5060 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u80 Z1635 80),Z5596,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2738,(R (R Z6859 u4 4) u68 68),Z2738,Z2738⟩,Z3876⟩,⟨⟨(R u7 Z720 7),(R Z5226 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1879 38),(R Z5785 u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3021 57),Z7147,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z5348 u26 26) u90 90) u117 117),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2194,(R (R Z6001 u4 4) u68 68),Z2194,Z2194⟩,⟨Z3373,(R Z7693 u28 28),Z3373,Z3373⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4939 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5482 u109 109),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2495 80),(R (R Z6773 u4 4) u68 68),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3733⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),Z5636,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2836,Z6893,Z2836,Z2836⟩,(R Z3984 u76 76)⟩,⟨⟨(R u1 Z825 1),(R Z5269 u109 109),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1977,(R Z5817 u109 109),Z1977,Z1977⟩,⟨(R (R Z3092 u52 52) u64 64),Z7242,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨Z1115,(R (R Z5377 u26 26) u90 90),Z1115,Z1115⟩,⟨Z2249,(R Z6132 u28 28),Z2249,Z2249⟩,⟨Z3446,(R Z7758 u28 28),Z3446,Z3446⟩,Z4666⟩⟩,⟨⟨⟨Z268,Z4986,Z268,Z268⟩,⟨Z1498,(R Z5512 u107 107),Z1498,Z1498⟩,⟨(R Z2586 u52 52),(R (R Z6811 u4 4) u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3783⟩,⟨⟨(R (R (R Z571 u4 4) u16 16) u28 28),(R Z5152 u84 84),(R (R (R Z571 u4 4) u16 16) u28 28),(R (R (R Z571 u4 4) u16 16) u28 28)⟩,⟨(R Z1759 u102 102),(R (R Z5676 u107 107) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2939 57),Z6958,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨Z897,(R Z5308 u117 117),Z897,Z897⟩,⟨(R Z2055 u56 56),Z5845,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 Z3191 62),Z7503,(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4332⟩,⟨⟨Z1182,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1182,Z1182⟩,⟨Z2282,(R Z6536 u28 28),Z2282,Z2282⟩,Z3522,(R (R (R Z4785 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5028 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1574,(R Z5560 u109 109),Z1574,Z1574⟩,⟨(R u116 Z2649 116),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3839⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z5194 u26 26) u90 90),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1818,(R Z5703 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2958 121),(R (R Z6998 u28 28) u111 111),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4184 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R Z5328 u26 26) u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2159,(R (R Z5964 u4 4) u68 68),Z2159,Z2159⟩,⟨(R Z3233 u64 64),Z7574,(R Z3233 u64 64),(R Z3233 u64 64)⟩,Z4486⟩,⟨⟨(R u121 Z1276 121),Z5419,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2348,(R (R Z6724 u4 4) u68 68),Z2348,Z2348⟩,Z3593,(R Z4813 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25976 ok25976)
