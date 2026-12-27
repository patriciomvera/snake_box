import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s24182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15301959780) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 1117015860944044086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 891787498379329544) (lf 44535388921869) (lf 44535388921869)) (node (lf 3211529) (lf 7305793463174249873470) (lf 3211529) (lf 3211529))) (node (node (lf 80999653353768227677749252) (lf 116558702215196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 1080987063388209216) (lf 12819226795) (lf 12819226795)) (node (lf 8120967257) (lf 101164465848332) (lf 8120967257) (lf 8120967257)) (lf 3244351)) (node (node (lf 117108525670547) (lf 9150539918246993887276) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532077) (lf 9150611997831264501844) (lf 1532077) (lf 1532077)) (node (lf 125909249589412) (lf 7453250300183650320406) (lf 125909249589412) (lf 125909249589412)) (lf 3252619)) (node (node (lf 2214846491) (lf 125356405981236) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289221) (lf 6124949611188743929864) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974448) (lf 792723700276658212) (lf 1974448) (lf 1974448)) (lf 981883684142137396))) (node (node (node (lf 1335435) (lf 1080989262411497483) (lf 1335435) (lf 1335435)) (node (lf 101166211170440) (lf 8043681238323460374586) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 7231790286609372577804) (lf 5302214727) (lf 5302214727)) (node (lf 3277079) (lf 8781650082664010203198) (lf 3277079) (lf 3277079))) (node (node (lf 1433745) (lf 8855419025868775440412) (lf 1433745) (lf 1433745)) (node (lf 16174686381) (lf 125357748158536) (lf 16174686381) (lf 16174686381)) (node (lf 69825498701915) (lf 7453178241490100633620) (lf 69825498701915) (lf 69825498701915)) (lf 3195211)) (node (node (lf 2214780949) (lf 9371999926323713490988) (lf 2214780949) (lf 2214780949)) (node (lf 69823216672815) (lf 131956697071716) (lf 69823216672815) (lf 69823216672815)) (node (lf 66527500738633) (lf 7010510430214329516058) (lf 66527500738633) (lf 66527500738633)) (lf 3539325)) (node (node (lf 12819095703) (lf 9371999930721760002100) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453701) (lf 828744803935240200) (lf 44535120453701) (lf 44535120453701)) (node (lf 135255098540210) (lf 999900283486847014) (lf 135255098540210) (lf 135255098540210)) (lf 125351036895243))) (node (node (node (lf 13221568645) (lf 7822230220953321111580) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 8412724206189379584058) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553901350691461164236816) (lf 6272586616372495335436) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3195173) (lf 8781650089261079969866) (lf 3195173) (lf 3195173))) (node (node (lf 2214731785) (lf 7822230229749414133804) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703188) (lf 116561923440716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690018385) (lf 8191093040436098662420) (lf 53332690018385) (lf 53332690018385)) (lf 3440987)) (node (node (lf 85232590831888008332066826) (lf 8412553066105004310580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 8634103170363527299168) (lf 13356277955) (lf 13356277955)) (node (lf 1071985919098699946) (lf 792721500716531744) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 10469212171)) (node (node (lf 1335331) (lf 125351036977206) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 6125057697579801018376) (lf 57730333810761) (lf 57730333810761)) (node (lf 13872496543863466164312) (lf 792726998811541546) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1116994971498381370))) (node (node (node (lf 9740205138888510980100) (lf 1144000075715231772) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185293) (lf 1008922871206674496) (lf 11611185293) (lf 11611185293)) (node (lf 12544308434414017740820) (lf 738667310608580620) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178801)) (node (node (lf 10134659219) (lf 9150422824656682041388) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 9150666036628746534988) (lf 16711622837) (lf 16711622837)) (node (lf 876643) (lf 891794097059708948) (lf 876643) (lf 876643)) (lf 3539301)) (node (node (lf 18143888236557) (lf 9150485879449511854132) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 891787500862357512) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9372026984762365821102) (lf 891800692518862880) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 981879286095626284)) (node (node (lf 29140078338053) (lf 1053958868151468086) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291179273090748661770) (lf 7305703361494888349704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140204310257855) (lf 104465953521726) (lf 140204310257855) (lf 140204310257855)) (lf 1008916276754251848)))) (node (node (node (node (lf 548871) (lf 16644137080) (lf 548871) (lf 548871)) (node (lf 12416508069) (lf 1144039658134208566) (lf 12416508069) (lf 12416508069)) (node (lf 1495237412451287052) (lf 74772696924168) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3195149) (lf 882809987549134910) (lf 3195149) (lf 3195149))) (node (node (lf 112709673787525) (lf 8855392004271011168284) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583343) (lf 1117018059967332416) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 5903633724897170210836) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440961)) (node (node (lf 117110136283269) (lf 125355869110316) (lf 117110136283269) (lf 117110136283269)) (node (lf 1417373) (lf 9372062998708729348180) (lf 1417373) (lf 1417373)) (node (lf 7449944103) (lf 7305766419586253045782) (lf 7449944103) (lf 7449944103)) (lf 3449251)) (node (node (lf 4228112411) (lf 139650057355316) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 630578719991365640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974931) (lf 855774096133701668) (lf 974931) (lf 974931)) (lf 1053941278180196404))) (node (node (node (lf 1597603) (lf 1080992562758418538) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 9150503897146556252218) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 666609716570521612) (lf 14966972619) (lf 14966972619)) (node (lf 3162395) (lf 891820485338775620) (lf 3162395) (lf 3162395))) (node (node (lf 1695883) (lf 8855446047466539712540) (lf 1695883) (lf 1695883)) (node (lf 3691421747) (lf 139651399532616) (lf 3691421747) (lf 3691421747)) (node (lf 140202833862875) (lf 6051252713483388846100) (lf 140202833862875) (lf 140202833862875)) (lf 3178833)) (node (node (lf 5972959255) (lf 98960341909556) (lf 5972959255) (lf 5972959255)) (node (lf 105015844126878) (lf 136355146301546) (lf 105015844126878) (lf 105015844126878)) (node (lf 61030076604459) (lf 7305649331493499338784) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 4362346525) (lf 900822184887795766) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852103) (lf 675614716802023432) (lf 48933703852103) (lf 48933703852103)) (node (lf 958517) (lf 8191210143922015158310) (lf 958517) (lf 958517)) (lf 139647305891894))) (node (node (node (lf 11074183301) (lf 8633886960198017777692) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 9371972912422530613306) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 693631314334793740) (lf 14295916739) (lf 14295916739)) (node (lf 3227943) (lf 1071978764487688286) (lf 3227943) (lf 3227943))) (node (node (lf 5436088337) (lf 8633886968994110799916) (lf 5436088337) (lf 5436088337)) (node (lf 12148170917) (lf 9371900864724097204300) (lf 12148170917) (lf 12148170917)) (node (lf 1585320401457315920) (lf 765693305882492948) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244383)) (node (node (lf 120409073885339) (lf 900818886352961588) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 9150639026026098540640) (lf 13624729795) (lf 13624729795)) (node (lf 8523751535) (lf 891813892027105312) (lf 8523751535) (lf 8523751535)) (lf 1053928081825431563)) (node (node (lf 11208532131) (lf 1008916274136809526) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 6272640657369000624136) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040054) (lf 101166478983210) (lf 2040054) (lf 2040054)) (lf 524295))) (node (node (node (lf 1138699) (lf 9371783744745506291740) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 14630469696) (lf 4228259887) (lf 4228259887)) (node (lf 14295908500) (lf 7453250294686092181516) (lf 14295908500) (lf 14295908500)) (lf 3424565)) (node (node (lf 10403111059) (lf 1116987273641459756) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629418) (lf 128657088397396) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442819) (lf 1071938082557263892) (lf 15772442819) (lf 15772442819)) (lf 3391851)) (node (node (lf 1279039888305635348) (lf 8633995059783214399540) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 117111478853827) (lf 87968782680096) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856913489) (lf 909815092638990368) (lf 62129856913489) (lf 62129856913489)) (lf 1116987274916986924)) (node (node (lf 10773348927598900822020) (lf 14630469686) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410282221763) (lf 101164197216264) (lf 120410282221763) (lf 120410282221763)) (node (lf 140204243140798) (lf 107764488273988) (lf 140204243140798) (lf 140204243140798)) (lf 981896878281670732)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053962166686400523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 900822184887844922) (lf 12416508041) (lf 12416508041)) (node (lf 13758972044) (lf 5682263784414951669772) (lf 13758972044) (lf 13758972044)) (node (lf 3326221) (lf 891817186803892286) (lf 3326221) (lf 3326221))) (node (node (lf 7526974222789667537028) (lf 123155772080156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 1144050653250650176) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066907) (lf 675621313334919188) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 954862087049461892) (lf 8265123224305089069100) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244527) (lf 136354072559706) (lf 35738356244527) (lf 35738356244527)) (node (lf 7584161893) (lf 6125039693076896153626) (lf 7584161893) (lf 7584161893)) (lf 3187075)) (node (node (lf 6375858207) (lf 8412724202890844700724) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 6493920521460625080328) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 679987) (lf 8781415882289246978086) (lf 679987) (lf 679987)) (lf 1144013270727770164))) (node (node (node (lf 4630585349) (lf 1144046256076603504) (lf 4630585349) (lf 4630585349)) (node (lf 129204361732267) (lf 9371900854828492554298) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 5682272791614206427148) (lf 16040845519) (lf 16040845519)) (node (lf 3293467) (lf 909835983359918150) (lf 3293467) (lf 3293467))) (node (node (lf 1695903) (lf 8855464061865049227292) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 9371954905720602493000) (lf 3959873587) (lf 3959873587)) (node (lf 140202699612319) (lf 7453205263087864905748) (lf 140202699612319) (lf 140202699612319)) (lf 3375445)) (node (node (lf 5972860937) (lf 981883680853508148) (lf 5972860937) (lf 5972860937)) (node (lf 35738356162593) (lf 8412724223781565628506) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630361895557480490) (lf 7010510433512864399392) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 774704907143184412)) (node (node (lf 87046201075363972919820304) (lf 1008908577555300406) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166964745) (lf 7305604282303086018568) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147447) (lf 909818391173873702) (lf 8121147447) (lf 8121147447)) (lf 954865384912748602))) (node (node (node (lf 188423) (lf 837755296490635292) (lf 188423) (lf 188423)) (node (lf 1351106279510458380) (lf 954873077803057216) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 981901281160872082) (lf 828750301761896460) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195179)) (node (node (lf 11879456909) (lf 94562295398444) (lf 11879456909) (lf 11879456909)) (node (lf 12416622741) (lf 139651667968076) (lf 12416622741) (lf 12416622741)) (node (lf 1843422) (lf 891813891221798932) (lf 1843422) (lf 1843422)) (lf 3440993)) (node (node (lf 120409073868947) (lf 1080962874132135988) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235375299) (lf 9371999957110039068772) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090799) (lf 7305766425083811184672) (lf 132507192090799) (lf 132507192090799)) (lf 1144000076588236828)) (node (node (lf 11476983971) (lf 954875276826345526) (lf 11476983971) (lf 11476983971)) (node (lf 13490503816) (lf 7231871349203642138632) (lf 13490503816) (lf 13490503816)) (node (lf 3113076) (lf 8781505956480817807402) (lf 3113076) (lf 3113076)) (lf 125353654517824))) (node (node (node (lf 614411) (lf 1080949679992602652) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 16107044928) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 792710506137124876) (lf 53332287332425) (lf 53332287332425)) (lf 3408183)) (node (node (lf 14161240211) (lf 112161729380396) (lf 14161240211) (lf 14161240211)) (node (lf 12819325099) (lf 8855419056655101018196) (lf 12819325099) (lf 12819325099)) (node (lf 57731139018789) (lf 720658409120333846) (lf 57731139018789) (lf 57731139018789)) (lf 3375473)) (node (node (lf 88521223397525) (lf 8265096207105371308084) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 96764875833392) (lf 125908377182403) (lf 125908377182403)) (node (lf 1657386792662138960) (lf 1071944679627030560) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 98965375074356)) (node (node (lf 12148121765) (lf 16643981366) (lf 12148121765) (lf 12148121765)) (node (lf 129207314768067) (lf 7305766411889671651336) (lf 129207314768067) (lf 129207314768067)) (node (lf 3318163) (lf 1071965575314260038) (lf 3318163) (lf 3318163)) (lf 1117004865827602439)))) (node (node (node (node (lf 1597573) (lf 1026943869671735392) (lf 1597573) (lf 1597573)) (node (lf 12416589961) (lf 1026922976333267002) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 6272559594774731063308) (lf 5436465227) (lf 5436465227)) (node (lf 3260687) (lf 104460584615998) (lf 3260687) (lf 3260687))) (node (node (lf 81605370723245044590002182) (lf 136349911810076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 9150539933640156676168) (lf 11879702701) (lf 11879702701)) (node (lf 122060489179290) (lf 6125012668180596998164) (lf 122060489179290) (lf 122060489179290)) (lf 3162439)) (node (node (lf 86871553228934) (lf 9150593961442522431532) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956079) (lf 131956428636256) (lf 69823350956079) (lf 69823350956079)) (node (lf 7584161865) (lf 7453205266386399789082) (lf 7584161865) (lf 7584161865)) (lf 3416479)) (node (node (lf 14966595743) (lf 8855464075059188760628) (lf 14966595743) (lf 14966595743)) (node (lf 109964519030918) (lf 666607517547266056) (lf 109964519030918) (lf 109964519030918)) (node (lf 2023603) (lf 891813892429758502) (lf 2023603) (lf 2023603)) (lf 116557561364534))) (node (node (node (lf 4630814725) (lf 8412490002516081475612) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022243) (lf 136351925076026) (lf 129205167022243) (lf 129205167022243)) (node (lf 62128917192777) (lf 6493929530858903093260) (lf 62128917192777) (lf 62128917192777)) (node (lf 3440925) (lf 1071965570347958342) (lf 3440925) (lf 3440925))) (node (node (lf 1140957193) (lf 9371999917527620468764) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 9150639012831959007304) (lf 12550824083) (lf 12550824083)) (node (lf 9371954918371161129118) (lf 8781370836397368541204) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3490133)) (node (node (lf 1269787) (lf 1116991671687888948) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 9150612001129799385178) (lf 1597507) (lf 1597507)) (node (lf 130857656139978) (lf 7305676353091263610912) (lf 130857656139978) (lf 130857656139978)) (lf 85771235622940)) (node (node (lf 1008894837821505680) (lf 116553870213174) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120437257) (lf 7305631303900850290696) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114800375) (lf 1071947978161979430) (lf 17114800375) (lf 17114800375)) (lf 1008908580441292858))) (node (node (node (lf 1237127) (lf 981870486713974812) (lf 1237127) (lf 1237127)) (node (lf 11879686315) (lf 1144024264971190336) (lf 11879686315) (lf 11879686315)) (node (lf 48933972254741) (lf 7453205258689818394636) (lf 48933972254741) (lf 48933972254741)) (lf 3391789)) (node (node (lf 1204243) (lf 1026915279751790636) (lf 1204243) (lf 1204243)) (node (lf 11437260579116744491030) (lf 8634103159368411021388) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843360) (lf 855765300040679444) (lf 1843360) (lf 1843360)) (lf 3391845)) (node (node (lf 8043618171440365453450) (lf 7822320306140008218676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042054213) (lf 9150666053121420951658) (lf 55531042054213) (lf 55531042054213)) (node (lf 140203773485231) (lf 855771897110446112) (lf 140203773485231) (lf 140203773485231)) (lf 94567328563244)) (node (node (lf 15235113123) (lf 14227767350) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 8781397851398063046664) (lf 50032947060803) (lf 50032947060803)) (node (lf 1720444884563509310) (lf 882809992917844030) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 139647305891904))) (node (node (node (lf 1663115) (lf 9150485866255372320796) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1026940568519524416) (lf 11879702695) (lf 11879702695)) (node (lf 5973385289) (lf 891813890684928012) (lf 5973385289) (lf 5973385289)) (lf 3391803)) (node (node (lf 3557007381) (lf 8043735273822407524396) (lf 3557007381) (lf 3557007381)) (node (lf 105015911276699) (lf 9150593983432754987092) (lf 105015911276699) (lf 105015911276699)) (node (lf 13134604255219358924836) (lf 6493992586751244533782) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3482023)) (node (node (lf 10805813389) (lf 9150539922645040398388) (lf 10805813389) (lf 10805813389)) (node (lf 125908377215173) (lf 5460866824533992112136) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974510) (lf 7010528450110397169700) (lf 1974510) (lf 1974510)) (lf 918833289358835764)) (node (node (lf 15369281669) (lf 1080983764853276726) (lf 15369281669) (lf 15369281669)) (node (lf 8634058123378647646346) (lf 882780299124572168) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3514795) (lf 122058139484248) (lf 3514795) (lf 3514795)) (lf 1053958870097805396))))) (node (node (node (node (node (lf 155653) (lf 16107266160) (lf 155653) (lf 155653)) (node (lf 11745419427) (lf 1144037459110920246) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 891787498916200456) (lf 42336231399437) (lf 42336231399437)) (node (lf 3227913) (lf 882809985938522174) (lf 3227913) (lf 3227913))) (node (node (lf 81000833945388945089052676) (lf 8043735265026314502172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 1117015860944044096) (lf 16040452267) (lf 16040452267)) (node (lf 8120901705) (lf 855760901994168332) (lf 8120901705) (lf 8120901705)) (lf 3350935)) (node (node (lf 117110136283283) (lf 9371900847131911159852) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532061) (lf 9371972926716181774420) (lf 1532061) (lf 1532061)) (node (lf 125909249589412) (lf 855785094336987158) (lf 125909249589412) (lf 125909249589412)) (lf 3375481)) (node (node (lf 4228128799) (lf 128654940913716) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 6272523563778688778248) (lf 125907840311429) (lf 125907840311429)) (node (lf 974965) (lf 792723701350400036) (lf 974965) (lf 974965)) (lf 1026919677798285323))) (node (node (node (lf 1597579) (lf 1080989264223535204) (lf 1597579) (lf 1597579)) (node (lf 101166882275464) (lf 8265042167208377647162) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 7305577262904345001996) (lf 7449731147) (lf 7449731147)) (node (lf 3293463) (lf 1071961172301643838) (lf 3293463) (lf 3293463))) (node (node (lf 1695889) (lf 9150566931048665137180) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 128656283091016) (lf 132503030833297) (lf 132503030833297)) (node (lf 12913153249393756454942) (lf 693635711844433940) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244363)) (node (node (lf 1543675913) (lf 9150666019036560490540) (lf 1543675913) (lf 1543675913)) (node (lf 96114251522628260181950494) (lf 136354743648356) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66528037642313) (lf 7305658335394219212826) (lf 66528037642313) (lf 66528037642313)) (lf 3359103)) (node (node (lf 14966579351) (lf 9150666023434607001652) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964805) (lf 7010438362724686807048) (lf 48933166964805) (lf 48933166964805)) (node (lf 991349) (lf 101166210678822) (lf 991349) (lf 991349)) (lf 131948911968267))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 9150593969139103825978) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 828747003226963980) (lf 1728595) (lf 1728595)) (node (lf 3227941) (lf 1071967769371410506) (lf 3227941) (lf 3227941))) (node (node (lf 3288473609) (lf 98967589650476) (lf 3288473609) (lf 3288473609)) (node (lf 11363716796102272647188) (lf 8412670172889455689804) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018337) (lf 828753600833699860) (lf 53332690018337) (lf 53332690018337)) (lf 3473755)) (node (node (lf 85232590957989897410068490) (lf 8855274923874838855732) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 8855464099248444571744) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 792721502327144480) (lf 1957999) (lf 1957999)) (lf 10470121500)) (node (node (lf 2617548835) (lf 136347495432246) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852041) (lf 6272631650169745866760) (lf 48933703852041) (lf 48933703852041)) (node (lf 1693419988264583272) (lf 792726999885283370) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1144016569262653498))) (node (node (node (lf 13490004101) (lf 837755296893321244) (lf 13490004101) (lf 13490004101)) (node (lf 792728653582860428) (lf 1026937269984591936) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308436063486509076) (lf 738667311682322444) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3211569)) (node (node (lf 10403094675) (lf 9371783753541599313964) (lf 10403094675) (lf 10403094675)) (node (lf 16644513972) (lf 9372062994310682837068) (lf 16644513972) (lf 16644513972)) (node (lf 15772459235) (lf 909808493958610964) (lf 15772459235) (lf 15772459235)) (lf 3424615)) (node (node (lf 15944730714125) (lf 9371846808334429126708) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 720652914045222924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144046262788145326) (lf 891800694129475616) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 1053936880133685292)) (node (node (lf 55528894341157) (lf 1080980466318344246) (lf 55528894341157) (lf 55528894341157)) (node (lf 113813212455107) (lf 792708306576998408) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203773386943) (lf 1071961177267748926) (lf 140203773386943) (lf 140203773386943)) (lf 1117002667811340360)))) (node (node (node (node (lf 548875) (lf 17046790270) (lf 548875) (lf 548875)) (node (lf 11208532105) (lf 1117021358502264886) (lf 11208532105) (lf 11208532105)) (node (lf 112713566560397) (lf 74773770665992) (lf 112713566560397) (lf 112713566560397)) (node (lf 3244301) (lf 8781532989073698357310) (lf 3244301) (lf 3244301))) (node (node (lf 112710479093893) (lf 9150539909450900865052) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 1144039658134208576) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 6493929535256949604372) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473729)) (node (node (lf 810733704834072708) (lf 128654404042796) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102266662387868) (lf 123159932829786) (lf 102266662387868) (lf 102266662387868)) (node (lf 7047012391) (lf 855766398478565398) (lf 7047012391) (lf 7047012391)) (lf 3473785)) (node (node (lf 6375596059) (lf 8412697181293080428596) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 5682263782215928414216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974899) (lf 828755801064947750) (lf 974899) (lf 974899)) (lf 1080962875944468532))) (node (node (node (lf 7158066364012550996100) (lf 1117021359777448042) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 116560715481146) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 8191020978444014092300) (lf 16040714443) (lf 16040714443)) (node (lf 3195163) (lf 107758045757508) (lf 3195163) (lf 3195163))) (node (node (lf 1302663) (lf 9150593952646429409308) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 9150566955237920948296) (lf 3959857203) (lf 3959857203)) (node (lf 123710025195679) (lf 6272613642368306118676) (lf 123710025195679) (lf 123710025195679)) (lf 3211601)) (node (node (lf 5972877321) (lf 900818886352879668) (lf 5972877321) (lf 5972877321)) (node (lf 139650796044462) (lf 136355548954736) (lf 139650796044462) (lf 139650796044462)) (node (lf 1630363545429098570) (lf 738678305724858400) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473791)) (node (node (lf 6509830173) (lf 954865381221548086) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874311) (lf 675614717875765256) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023543) (lf 7453376409769309945894) (lf 2023543) (lf 2023543)) (lf 102263910039610))) (node (node (node (lf 13221666949) (lf 8855247889082935050268) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 9150639005135377612858) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 693631315408535564) (lf 14295916691) (lf 14295916691)) (lf 3260711)) (node (node (lf 5436219409) (lf 9150395803058917769260) (lf 5436219409) (lf 5436219409)) (node (lf 12148170901) (lf 119860458373196) (lf 12148170901) (lf 12148170901)) (node (lf 1585320401457315872) (lf 792714903646765076) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163)) (node (node (lf 102815008776339) (lf 12080119860) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161600707) (lf 9150666047623862812768) (lf 14161600707) (lf 14161600707)) (node (lf 8523735147) (lf 101165807894560) (lf 8523735147) (lf 8523735147)) (lf 1053928084040663068)) (node (node (lf 11476967587) (lf 1026930672914726966) (lf 11476967587) (lf 11476967587)) (node (lf 13490503876) (lf 6494001586253917896712) (lf 13490503876) (lf 13490503876)) (node (lf 16712122552) (lf 101166479114282) (lf 16712122552) (lf 16712122552)) (lf 524299))) (node (node (node (lf 106507) (lf 10469507100) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 15033172032) (lf 7449485359) (lf 7449485359)) (node (lf 117112082825364) (lf 765688908372852748) (lf 117112082825364) (lf 117112082825364)) (lf 3473717)) (node (node (lf 12013723795) (lf 1144008871808335916) (lf 12013723795) (lf 12013723795)) (node (lf 1414164371814629402) (lf 131955623329876) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772442787) (lf 5903651740395191353366) (lf 15772442787) (lf 15772442787)) (lf 3441003)) (node (node (lf 1279039888305635340) (lf 9150503893848021368884) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907571876035) (lf 87968782811168) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856913457) (lf 87966836457504) (lf 62129856913457) (lf 62129856913457)) (lf 1144008871808172043)) (node (node (lf 12148056227) (lf 15033172022) (lf 12148056227) (lf 12148056227)) (node (lf 129206375243971) (lf 101164197281800) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203706269886) (lf 108863999836230) (lf 140203706269886) (lf 140203706269886)) (lf 1026932874555457612)))) (node (node (node (node (lf 1138821) (lf 1053962168901124186) (lf 1138821) (lf 1138821)) (node (lf 12416589989) (lf 954865381221597242) (lf 12416589989) (lf 12416589989)) (node (lf 112713499443340) (lf 5903624713299868942348) (lf 112713499443340) (lf 112713499443340)) (node (lf 3162383) (lf 8781541996272953114686) (lf 3162383) (lf 3162383))) (node (node (lf 7527046280383705464964) (lf 125354795368476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 9150503904843137646664) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245001371) (lf 675621313871790100) (lf 122610245001371) (lf 122610245001371)) (lf 3195205)) (node (node (lf 7822230220957683957892) (lf 8412697176895033917484) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823350956091) (lf 139652607492186) (lf 69823350956091) (lf 69823350956091)) (node (lf 8121032805) (lf 6272613645666841002010) (lf 8121032805) (lf 8121032805)) (lf 3219847)) (node (node (lf 10805829787) (lf 9150593965840568942644) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 828743704423596040) (lf 1630279) (lf 1630279)) (node (lf 13651122103079349665842) (lf 828759099599880230) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 102263909990454))) (node (node (node (lf 1409392645) (lf 1144050654123114616) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498147) (lf 123157785346106) (lf 129204227498147) (lf 129204227498147)) (node (lf 53331750395977) (lf 5903633720499123699724) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326235) (lf 8781560015069509140550) (lf 3326235) (lf 3326235))) (node (node (lf 1695919) (lf 9150611967044938924060) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 8634103157169387765832) (lf 12148170915) (lf 12148170915)) (node (lf 1144037465621479630) (lf 720657309608706068) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3391829)) (node (node (lf 5972959241) (lf 1026919677798301748) (lf 5972959241) (lf 5972959241)) (node (lf 175926223028272) (lf 8855446081551400173658) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411962059) (lf 7305658338692754096160) (lf 131407411962059) (lf 131407411962059)) (lf 810733704162213916)) (node (node (lf 123705863954589) (lf 1026922976333217846) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729259986953) (lf 6125039683181291503624) (lf 57729259986953) (lf 57729259986953)) (node (lf 1040503) (lf 8781559997477323096102) (lf 1040503) (lf 1040503)) (lf 12482723851))) (node (node (node (lf 319495) (lf 85766202376220) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 13422362688) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 7010483400919983849484) (lf 1744981) (lf 1744981)) (lf 3244331)) (node (node (lf 10805715081) (lf 954857684640120876) (lf 10805715081) (lf 10805715081)) (node (lf 12148056213) (lf 9150566957436944203852) (lf 12148056213) (lf 12148056213)) (node (lf 15101313184) (lf 101165002588180) (lf 15101313184) (lf 15101313184)) (lf 3490145)) (node (node (lf 6862900449933387776138) (lf 1116991671687970868) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 9150666049822886068324) (lf 1613893) (lf 1613893)) (node (lf 140203907735759) (lf 855771895499833376) (lf 140203907735759) (lf 140203907735759)) (lf 810742494416699403)) (node (node (lf 12013854883) (lf 13690830902) (lf 12013854883) (lf 12013854883)) (node (lf 13490487432) (lf 7305658325498614562824) (lf 13490487432) (lf 13490487432)) (node (lf 2089087) (lf 8781541985277836836906) (lf 2089087) (lf 2089087)) (lf 128652189450304))) (node (node (node (lf 1155211) (lf 1116978477548437532) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 16643981376) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 792710507210866700) (lf 66526963769429) (lf 66526963769429)) (lf 3424567)) (node (node (lf 7748434236364146507923) (lf 8633995055385167888428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819325083) (lf 9150566961834990714964) (lf 12819325083) (lf 12819325083)) (node (lf 13134604255219359170628) (lf 720658409657204758) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3408241)) (node (node (lf 10805813403) (lf 8412670159695316156468) (lf 10805813403) (lf 10805813403)) (node (lf 117111747322053) (lf 12348989528) (lf 117111747322053) (lf 117111747322053)) (node (lf 1657386792662138928) (lf 87967910264864) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 837768496066019380)) (node (node (lf 15369347237) (lf 17046683702) (lf 15369347237) (lf 15369347237)) (node (lf 8043708269824413548682) (lf 855758701897170952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3416479) (lf 111063023091786) (lf 3416479) (lf 3416479)) (lf 1117004867103031372)))) (node (node (node (node (lf 1204359) (lf 1080987065200279648) (lf 1204359) (lf 1204359)) (node (lf 828759099600830600) (lf 1116994970222854202) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465223) (lf 6493920523659648335884) (lf 5436465223) (lf 5436465223)) (node (lf 3293455) (lf 1071961172301447230) (lf 3293455) (lf 3293455))) (node (node (lf 1187979) (lf 8265123215508996046876) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 9371900862525073948744) (lf 132503030849709) (lf 132503030849709)) (node (lf 120410617757850) (lf 6272586620770541846548) (lf 120410617757850) (lf 120410617757850)) (lf 3211591)) (node (node (lf 86871553228934) (lf 9371954890327439704108) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956063) (lf 136354475212896) (lf 69823350956063) (lf 69823350956063)) (node (lf 8121032777) (lf 720660608143589402) (lf 8121032777) (lf 8121032777)) (lf 3441021)) (node (node (lf 10671579287) (lf 9150611980239078457396) (lf 10671579287) (lf 10671579287)) (node (lf 113263121064070) (lf 666607518621007880) (lf 113263121064070) (lf 113263121064070)) (node (lf 1859795) (lf 909828290939273254) (lf 1859795) (lf 1859795)) (lf 442379))) (node (node (node (lf 9463472261) (lf 8633850931400998748188) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 139650460008506) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553310987325458780586000) (lf 5903651734897633214476) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3490077) (lf 108858631192646) (lf 3490077) (lf 3490077))) (node (node (lf 2214731789) (lf 9150666010240467468316) (lf 2214731789) (lf 2214731789)) (node (lf 837768498751226002) (lf 9371999941716876279880) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1144037465621381278) (lf 7231862348601457147924) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3539285)) (node (node (lf 50031738724379) (lf 1144013269854765108) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 9150639022727563657306) (lf 4765294659) (lf 4765294659)) (node (lf 130857656139946) (lf 7453250305681208459296) (lf 130857656139946) (lf 130857656139946)) (lf 900805696709787676)) (node (node (lf 123156108132508) (lf 524342) (lf 123156108132508) (lf 123156108132508)) (node (lf 57730333745221) (lf 720650712538939400) (lf 57730333745221) (lf 57730333745221)) (node (lf 17047683319) (lf 999890383721447462) (lf 17047683319) (lf 17047683319)) (lf 1026922978950807610))) (node (node (node (lf 1368199) (lf 1026906483658768412) (lf 1368199) (lf 1368199)) (node (lf 11611234445) (lf 13690830912) (lf 11611234445) (lf 11611234445)) (node (lf 12544308436063486623812) (lf 720652912099065868) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3440941)) (node (node (lf 1543675923) (lf 1116987273641377836) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 9150611993433217990732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1859683) (lf 882786896194338836) (lf 1859683) (lf 1859683)) (lf 3424613)) (node (node (lf 8043618172539877081226) (lf 109963242962996) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 9372063010803357253738) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144046262788374734) (lf 882793493800976416) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 837764098019508268)) (node (node (lf 8338730055520019054755) (lf 981901273039798326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 6494019600652427411464) (lf 58829979623499) (lf 58829979623499)) (node (lf 1720444884026638398) (lf 891817192172601406) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 954873081225707592))) (node (node (node (lf 1155085) (lf 8633995046589074866204) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 1117012562409111616) (lf 12819243183) (lf 12819243183)) (node (lf 8120901717) (lf 909828289194442764) (lf 8120901717) (lf 8120901717)) (lf 3440955)) (node (node (lf 5704491029) (lf 8265096202707324796972) (lf 5704491029) (lf 5704491029)) (node (lf 105015911211163) (lf 9371954912317672259668) (lf 105015911211163) (lf 105015911211163)) (node (lf 125909316706469) (lf 828753600967917590) (lf 125909316706469) (lf 125909316706469)) (lf 3539313)) (node (node (lf 10537312397) (lf 9371900851529957670964) (lf 10537312397) (lf 10537312397)) (node (lf 117111478853765) (lf 5682227753418909384712) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175186096) (lf 765702102512386084) (lf 16175186096) (lf 16175186096)) (lf 954862086109429812)) (node (node (lf 125905692565637) (lf 1117012562409111606) (lf 125905692565637) (lf 125905692565637)) (node (lf 8634058124478159274122) (lf 882780299661443080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3547567) (lf 12348883032) (lf 3547567) (lf 3547567)) (lf 1053958868151468043))))) (node (node (node (node (node (lf 286725) (lf 16643981319) (lf 286725) (lf 286725)) (node (lf 95668720124038) (lf 1053967664244621366) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388872717) (lf 891787499989942280) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326217) (lf 882809986475393086) (lf 3326217) (lf 3326217))) (node (node (lf 81000834017446539126980612) (lf 8412670146501176623132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 1144037459110920256) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 909804097522712588) (lf 1794139) (lf 1794139)) (lf 3375425)) (node (node (lf 117108525670533) (lf 119858310889516) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482925) (lf 9150639019429028773972) (lf 1482925) (lf 1482925)) (node (lf 15369535652) (lf 101165136805910) (lf 15369535652) (lf 15369535652)) (lf 3408249)) (node (node (lf 6375612447) (lf 131953475846196) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 6493884492663606050824) (lf 125908377182341) (lf 125908377182341)) (node (lf 958547) (lf 855785095276511268) (lf 958547) (lf 958547)) (lf 1026919680415924276))) (node (node (node (lf 1335443) (lf 1144039658134208523) (lf 1335443) (lf 1335443)) (node (lf 101166882259080) (lf 9150485882748046737466) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449862223) (lf 7453151215494289850380) (lf 7449862223) (lf 7449862223)) (node (lf 3408153) (lf 891820483728162884) (lf 3408153) (lf 3408153))) (node (node (lf 1302667) (lf 8412724189696705167388) (lf 1302667) (lf 1302667)) (node (lf 16174686353) (lf 131954818023496) (lf 16174686353) (lf 16174686353)) (node (lf 12913288357382577569822) (lf 693635712381304852) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3457357)) (node (node (lf 5972877333) (lf 9372062976718496792620) (lf 5972877333) (lf 5972877333)) (node (lf 140200551866543) (lf 139653278580836) (lf 140200551866543) (lf 140200551866543)) (node (lf 13282196226605860028488) (lf 101165405241370) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3383707)) (node (node (lf 14966841503) (lf 9372026952319524274228) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 7305586267904576503816) (lf 57729259987013) (lf 57729259987013)) (node (lf 958565) (lf 1071957877524906022) (lf 958565) (lf 958565)) (lf 131950724382774))) (node (node (node (lf 11074117765) (lf 8043591149838238384156) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9371954898024021098554) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 7010456379322219577356) (lf 6107603027) (lf 6107603027)) (node (lf 3162407) (lf 6980042832) (lf 3162407) (lf 3162407))) (node (node (lf 5435957257) (lf 8043591158634331406380) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461588500) (lf 8634031101774372962380) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332689952801) (lf 747678907372978196) (lf 53332689952801) (lf 53332689952801)) (lf 3490139)) (node (node (lf 120407194837147) (lf 9150422829054728552500) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161584323) (lf 9150612004428334268512) (lf 14161584323) (lf 14161584323)) (node (lf 7584211051) (lf 8781442900588476366880) (lf 7584211051) (lf 7584211051)) (lf 981870490002604060)) (node (node (lf 2885984291) (lf 954873077803057206) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874249) (lf 6493992579054663139336) (lf 57729796874249) (lf 57729796874249)) (node (lf 1693419988264583256) (lf 855785095679164458) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 109960223064128))) (node (node (node (lf 13490069641) (lf 8043618171436002656284) (lf 13490069641) (lf 13490069641)) (node (lf 3288719403) (lf 1117009263874179136) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 828753600296828940) (lf 117112149942421) (lf 117112149942421)) (lf 3375413)) (node (node (lf 12013707411) (lf 954857684640202796) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 81369766690836) (lf 15369789635) (lf 15369789635)) (lf 3228009)) (node (node (lf 18143888187405) (lf 7822338320538517733428) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115943860034904068) (lf 76973666336780) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1144045712696787118) (lf 8781541979780278698016) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 1080958476085461003)) (node (node (lf 10773132750418740527108) (lf 1117009263874179126) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410416455883) (lf 855785093397463048) (lf 120410416455883) (lf 120410416455883)) (node (lf 140204243271902) (lf 909834889216999492) (lf 140204243271902) (lf 140204243271902)) (lf 1144024265575612488)))) (node (node (node (node (lf 286739) (lf 1026940568519524359) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 1117024657037197366) (lf 12416589991) (lf 12416589991)) (node (lf 13758972100) (lf 74773770731528) (lf 13758972100) (lf 13758972100)) (node (lf 3260685) (lf 891817185193279550) (lf 3260685) (lf 3260685))) (node (node (lf 112711552835717) (lf 9371900838335818137628) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 1117021358502264896) (lf 62126769446959) (lf 62126769446959)) (node (lf 1558295504352788506) (lf 828744804740546580) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506497)) (node (node (lf 954848892909928580) (lf 131952938975276) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 125358956118106) (lf 1564735) (lf 1564735)) (node (lf 7449665575) (lf 855766399552307222) (lf 7449665575) (lf 7449665575)) (lf 3506553)) (node (node (lf 4228112407) (lf 8855419039062914973748) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 5903624711100845686792) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811091) (lf 7305676356389798494246) (lf 811091) (lf 811091)) (lf 1116991672963498036))) (node (node (node (lf 872488965) (lf 1144042957541720170) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 8265096210403906191418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 666609717644263436) (lf 14966972615) (lf 14966972615)) (node (lf 3244315) (lf 107759119499332) (lf 3244315) (lf 3244315))) (node (node (lf 1695879) (lf 9371954881531346681884) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 8412724213885960978504) (lf 3557187619) (lf 3557187619)) (node (lf 140202833862863) (lf 828750302298767380) (lf 140202833862863) (lf 140202833862863)) (lf 3244369)) (node (node (lf 2214764553) (lf 954862082686631988) (lf 2214764553) (lf 2214764553)) (node (lf 139650796044446) (lf 139654083887216) (lf 139650796044446) (lf 139650796044446)) (node (lf 1630363545429098538) (lf 6494001599448057430048) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506559)) (node (node (lf 53330676293661) (lf 12482723894) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 5903651732698609958920) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523817079) (lf 891803991053746214) (lf 8523817079) (lf 8523817079)) (lf 900822189115768890))) (node (node (node (lf 13221798021) (lf 9150395794262824747036) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 9150666026733141884986) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 6051252709085342334988) (lf 14698569923) (lf 14698569923)) (lf 3309863)) (node (node (lf 9731940489) (lf 9371756731943835041836) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 123158993305676) (lf 99517816152213) (lf 99517816152213)) (node (lf 1585320401457250336) (lf 792714905257377812) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342687)) (node (node (lf 120407194820755) (lf 981883680853590068) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235342531) (lf 9372063005305799114848) (lf 15235342531) (lf 15235342531)) (node (lf 140203907735787) (lf 999900283084193824) (lf 140203907735787) (lf 140203907735787)) (lf 1080949681804935196)) (node (node (lf 12013838499) (lf 1117002666804314166) (lf 12013838499) (lf 12013838499)) (node (lf 110514207752328) (lf 828753600028393480) (lf 110514207752328) (lf 110514207752328)) (node (lf 16712122552) (lf 7453340383171314171946) (lf 16712122552) (lf 16712122552)) (lf 1138752))) (node (node (node (lf 221195) (lf 981870486714056732) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 15301640256) (lf 3154468903) (lf 3154468903)) (node (lf 117112082825364) (lf 765688909446594572) (lf 117112082825364) (lf 117112082825364)) (lf 3522869)) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 1414162721943142426) (lf 136353669906516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1053967672365564066) (lf 828750302432985110) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3457387)) (node (node (lf 1279038238836817932) (lf 116560312827956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 101166210785318) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856716849) (lf 999887084515360800) (lf 62129856716849) (lf 62129856716849)) (lf 1144008872681259052)) (node (node (lf 15369281699) (lf 15301640246) (lf 15369281699) (lf 15369281699)) (node (lf 129207314784459) (lf 999900281473581064) (lf 129207314784459) (lf 129207314784459)) (node (lf 1148553160883421374) (lf 108863999901766) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 1053954472319729740)))) (node (node (node (node (lf 1204357) (lf 1080983766665396314) (lf 1204357) (lf 1204357)) (node (lf 11879620745) (lf 12482773050) (lf 11879620745) (lf 11879620745)) (node (lf 13758922892) (lf 6051198665889813790732) (lf 13758922892) (lf 13758922892)) (node (lf 3211535) (lf 104459510874174) (lf 3211535) (lf 3211535))) (node (node (lf 7527046286980976582794) (lf 128653330300956) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124826914795126800) (lf 116561655005256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122060489244874) (lf 675621314945531924) (lf 122060489244874) (lf 122060489244874)) (lf 3227973)) (node (node (lf 954862087519248516) (lf 9150566939844758159404) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356211743) (lf 125359358771296) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047258185) (lf 828750302701420570) (lf 7047258185) (lf 7047258185)) (lf 3375485)) (node (node (lf 10805829783) (lf 9371954894725486215220) (lf 10805829783) (lf 10805829783)) (node (lf 12027628456416746422278) (lf 7305577260705321746440) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2023651) (lf 855785095410728998) (lf 2023651) (lf 2023651)) (lf 9328656438))) (node (node (node (lf 2483134469) (lf 774704901438930972) (lf 2483134469) (lf 2483134469)) (node (lf 129205167038635) (lf 125356808634426) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418185) (lf 6051207673089068548108) (lf 62127843418185) (lf 62127843418185)) (node (lf 3375389) (lf 108857557385286) (lf 3375389) (lf 3375389))) (node (node (lf 7600842271574581133446) (lf 9371972895929856196636) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12148170899) (lf 8855464086054305038408) (lf 12148170899) (lf 12148170899)) (node (lf 1008928926708908190) (lf 720657310145576980) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424597)) (node (node (lf 1261056276323024916) (lf 1053941275965177908) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 175926223028256) (lf 9150593986731289870426) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407411962027) (lf 747685504442744864) (lf 131407411962027) (lf 131407411962027)) (lf 85771235541020)) (node (node (lf 123705863938193) (lf 1116994970222805046) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852101) (lf 828750301493461000) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523800631) (lf 91266445082662) (lf 8523800631) (lf 8523800631)) (lf 12483387450))) (node (node (node (lf 581639) (lf 954848888547098652) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 1008916274136809536) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972369429) (lf 7231844329804901122060) (lf 48933972369429) (lf 48933972369429)) (lf 3260715)) (node (node (lf 11879456905) (lf 11543167020) (lf 11879456905) (lf 11879456905)) (node (lf 828761849185206420) (lf 8412724216084984234060) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101313184) (lf 101165002719252) (lf 15101313184) (lf 15101313184)) (lf 3514795)) (node (node (lf 8043492070650799079562) (lf 1144013269854847028) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 9372026978707803340900) (lf 46734412161093) (lf 46734412161093)) (node (lf 140203907735727) (lf 855771896036704288) (lf 140203907735727) (lf 140203907735727)) (lf 810742500255236140)) (node (node (lf 15235080355) (lf 1053954470104891446) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 7453232278088559411208) (lf 1663051) (lf 1663051)) (node (lf 1720444884563640414) (lf 855785096081817648) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 136347495432199))) (node (node (node (lf 1269899) (lf 1144000075715313692) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 17046683712) (lf 7449600047) (lf 7449600047)) (node (lf 6510288981) (lf 855785093665898508) (lf 6510288981) (lf 6510288981)) (lf 3522871)) (node (node (lf 1220629) (lf 9150503889449974857772) (lf 1220629) (lf 1220629)) (node (lf 12550824091) (lf 9371927890719907987540) (lf 12550824091) (lf 12550824091)) (node (lf 13134604255219359170596) (lf 720658410730946582) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3441009)) (node (node (lf 88521223348365) (lf 8634031088580233429044) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 999903578733396030) (lf 125907840344261) (lf 125907840344261)) (node (lf 1657386792661942320) (lf 1071944679627227168) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 98965375156276)) (node (node (lf 12148056197) (lf 1008926169741606966) (lf 12148056197) (lf 12148056197)) (node (lf 8634004080183119200394) (lf 8781505937789120135176) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3449251) (lf 111063023288394) (lf 3449251) (lf 3449251)) (lf 14227767307)))) (node (node (node (node (lf 1597575) (lf 1117015862219309152) (lf 1597575) (lf 1597575)) (node (lf 101166882275492) (lf 7822320309438543102010) (lf 101166882275492) (lf 101166882275492)) (node (lf 6376005711) (lf 828743704692031500) (lf 6376005711) (lf 6376005711)) (node (lf 3326223) (lf 999903577189843006) (lf 3326223) (lf 3326223))) (node (node (lf 1187975) (lf 8412697168098940895260) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 119860189937736) (lf 16174686383) (lf 16174686383)) (node (lf 999919527894007962) (lf 828747003763834900) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975)) (node (node (lf 10134634630) (lf 9150611975841031946284) (lf 10134634630) (lf 10134634630)) (node (lf 34638576148527) (lf 139653010145376) (lf 34638576148527) (lf 34638576148527)) (node (lf 66528037642341) (lf 720660608680460314) (lf 66528037642341) (lf 66528037642341)) (lf 3473789)) (node (node (lf 12819095707) (lf 9371972909123995729972) (lf 12819095707) (lf 12819095707)) (node (lf 113263053914246) (lf 6124994647185017716744) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859763) (lf 101166210482214) (lf 1859763) (lf 1859763)) (lf 1138742))) (node (node (node (lf 10000343173) (lf 9150359765465805717532) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 8412697184591615311930) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553901283135817486237712) (lf 6051225687487578062860) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3522845) (lf 999907975907491910) (lf 3522845) (lf 3522845))) (node (node (lf 3288473613) (lf 9372062967922403770396) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 9150666034429723279432) (lf 1482805) (lf 1482805)) (node (lf 1144036915530023070) (lf 7305649324896429572116) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3359067)) (node (node (lf 50031738740763) (lf 837768491032854580) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 9150666044325327929434) (lf 5033730115) (lf 5033730115)) (node (lf 130857655943338) (lf 765699903489130528) (lf 130857655943338) (lf 130857655943338)) (lf 918820095219302428)) (node (node (lf 123156108132496) (lf 119852807749686) (lf 123156108132496) (lf 123156108132496)) (node (lf 48933166948361) (lf 720650713075810312) (lf 48933166948361) (lf 48933166948361)) (node (lf 2039929) (lf 8781650069469870669862) (lf 2039929) (lf 2039929)) (lf 1053944576715079738))) (node (node (node (lf 1630343) (lf 1053928081825644572) (lf 1630343) (lf 1630343)) (node (lf 11879686309) (lf 1117004865827602496) (lf 11879686309) (lf 11879686309)) (node (lf 12544308436063486623764) (lf 720652913172807692) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3457325)) (node (node (lf 1812111379) (lf 1144008871808253996) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 9371972922318135263308) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 827491) (lf 882786896731209748) (lf 827491) (lf 827491)) (lf 3457381)) (node (node (lf 1286173) (lf 8265042163909842763828) (lf 1286173) (lf 1286173)) (node (lf 55530505150469) (lf 9372063014101892137072) (lf 55530505150469) (lf 55530505150469)) (node (lf 1144046262788374702) (lf 882793494874718240) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 94567328645164)) (node (node (lf 1351717) (lf 1008922871206674486) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 7305676339897124077576) (lf 58829979639883) (lf 58829979639883)) (node (lf 140204310388959) (lf 104465953390654) (lf 140204310388959) (lf 140204310388959)) (lf 13422878792))) (node (node (node (lf 42333143932933) (lf 9150503880653881835548) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040468655) (lf 1026943867054456896) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769417) (lf 101164465651724) (lf 66526963769417) (lf 66526963769417)) (lf 3473723)) (node (node (lf 5704687637) (lf 8412670155297269645356) (lf 5704687637) (lf 5704687637)) (node (lf 855786745484361882) (lf 8634103163766457532500) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369781444) (lf 8781397859094644441110) (lf 15369781444) (lf 15369781444)) (lf 3359091)) (node (node (lf 720662262378037388) (lf 119858847760436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571875973) (lf 5903588682303826657288) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175186096) (lf 765702103586127908) (lf 16175186096) (lf 16175186096)) (lf 954862086377865268)) (node (node (lf 8412526040113556504708) (lf 1026943867054456886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 882780300735184904) (lf 1679437) (lf 1679437)) (node (lf 3383707) (lf 130854232637528) (lf 3383707) (lf 3383707)) (lf 1053958870366240852))))) (node (node (node (node (node (lf 548869) (lf 16643981323) (lf 548869) (lf 548869)) (node (lf 11879637157) (lf 1117018059967332406) (lf 11879637157) (lf 11879637157)) (node (lf 1495239061920104516) (lf 8781541966586139164680) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3178765) (lf 8191237178713918963774) (lf 3178765) (lf 3178765))) (node (node (lf 81000834017453136398098442) (lf 8634031075386093895708) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 1053967664244621376) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 5682272796012252938260) (lf 52232909840411) (lf 52232909840411)) (lf 3408193)) (node (node (lf 117110136348821) (lf 123156845821996) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482909) (lf 9150666041026793046100) (lf 1482909) (lf 1482909)) (node (lf 7449944135) (lf 999900282413105174) (lf 7449944135) (lf 7449944135)) (lf 3424633)) (node (node (lf 2080595991) (lf 136351522422836) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 7305541231908302716936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 974947) (lf 8191210142822503530532) (lf 974947) (lf 974947)) (lf 1053941275965161483))) (node (node (node (lf 1597587) (lf 1144039659006836836) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 9371846811632964010042) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 666609716033650700) (lf 13893198023) (lf 13893198023)) (node (lf 3490073) (lf 891820484265033796) (lf 3490073) (lf 3490073))) (node (node (lf 1433739) (lf 8634085118581622439964) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 136352864600136) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123710025195727) (lf 8781343814799604269076) (lf 123710025195727) (lf 123710025195727)) (lf 3490125)) (node (node (lf 2214780937) (lf 837768490630168628) (lf 2214780937) (lf 2214780937)) (node (lf 140200551866527) (lf 131957099724906) (lf 140200551866527) (lf 140200551866527)) (node (lf 1925227) (lf 7305766421785276301338) (lf 1925227) (lf 1925227)) (lf 3408255)) (node (node (lf 1318945) (lf 9372062981116543303732) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 675614716265152520) (lf 40136939708425) (lf 40136939708425)) (node (lf 958549) (lf 855775194571587622) (lf 958549) (lf 958549)) (lf 136348770959414))) (node (node (node (lf 13221601413) (lf 8412526031313100505116) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 9150611983537613340730) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 7453178237092054122508) (lf 14698586323) (lf 14698586323)) (node (lf 3211559) (lf 130849266532432) (lf 3211559) (lf 3211559))) (node (node (lf 3288604689) (lf 8412526040109193527340) (lf 3288604689) (lf 3288604689)) (node (lf 12416622771) (lf 9150539935839179931724) (lf 12416622771) (lf 12416622771)) (node (lf 53332287299617) (lf 7453250299084138692628) (lf 53332287299617) (lf 53332287299617)) (lf 3211615)) (node (node (lf 120407060603027) (lf 9371783757939645825076) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 9371972933313251541088) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574827) (lf 855785095008075808) (lf 69826572574827) (lf 69826572574827)) (lf 1026906486276390940)) (node (node (lf 2886000675) (lf 13422362678) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 7305649318299359805448) (lf 57730333745161) (lf 57730333745161)) (node (lf 1693419988130267224) (lf 891813892698193962) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 112159514787904))) (node (node (node (lf 900799099506311300) (lf 9150422815860589019164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 1144030862041055296) (lf 3288719399) (lf 3288719399)) (node (lf 14295908548) (lf 7010528436916257636364) (lf 14295908548) (lf 14295908548)) (lf 3391797)) (node (node (lf 14161191059) (lf 11543248940) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 125358553464916) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 81370840432660) (lf 15369789603) (lf 15369789603)) (lf 3359083)) (node (node (lf 10477894764999764770828) (lf 8412634130898297126964) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 112713432342723) (lf 855771897982861344) (lf 112713432342723) (lf 112713432342723)) (node (lf 1974385) (lf 909815091028377632) (lf 1974385) (lf 1974385)) (lf 1080958477897957420)) (node (node (lf 10773348923200854310916) (lf 1144030862041055286) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206509478091) (lf 891813890416492552) (lf 129206509478091) (lf 129206509478091)) (node (lf 140204243271870) (lf 107764488208452) (lf 140204243271870) (lf 140204243271870)) (lf 13691347020)))) (node (node (node (node (lf 548899) (lf 1026940571136852058) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 1144050653250650166) (lf 11879637129) (lf 11879637129)) (node (lf 112713499443340) (lf 5534689831825006821388) (lf 112713499443340) (lf 112713499443340)) (node (lf 3293453) (lf 8191246185913173721150) (lf 3293453) (lf 3293453))) (node (node (lf 6346382602072256233604) (lf 119857237147676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 1117024657037197376) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245066955) (lf 7010438369321756573716) (lf 122610245066955) (lf 122610245066955)) (lf 3522881)) (node (node (lf 954862087519248530) (lf 136350985551916) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738356244535) (lf 131956025983066) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012188328006) (lf 6051252716781923729434) (lf 13208400242012188328006) (lf 13208400242012188328006)) (lf 3539321)) (node (node (lf 6375596055) (lf 9150566944242804670516) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 6124985639985762959368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811059) (lf 7453250308979743342630) (lf 811059) (lf 811059)) (lf 1144013269854748683))) (node (node (node (lf 2483101701) (lf 1117024658312331376) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 9150539925943575281722) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 8781316788803793485836) (lf 16040714439) (lf 16040714439)) (node (lf 3277083) (lf 107759119564868) (lf 3277083) (lf 3277083))) (node (node (lf 1433759) (lf 8634103132980131954716) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 9150593976835685220424) (lf 3557187603) (lf 3557187603)) (node (lf 140202833862815) (lf 7010483405318030360596) (lf 140202833862815) (lf 140202833862815)) (lf 3342673)) (node (node (lf 5972959253) (lf 12080037940) (lf 5972959253) (lf 5972959253)) (node (lf 139650795946142) (lf 139654620758136) (lf 139650795946142) (lf 139650795946142)) (node (lf 1630363545428901930) (lf 828753601639006240) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539327)) (node (node (lf 6510092321) (lf 981886979388424246) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745223) (lf 6125012661583527231496) (lf 57730333745223) (lf 57730333745223)) (node (lf 991351) (lf 8191246172719034187814) (lf 991351) (lf 991351)) (lf 918836587893719098))) (node (node (node (lf 73735) (lf 9371756723147742019612) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 9372062984415078187066) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 6272613637970259607564) (lf 14698569875) (lf 14698569875)) (lf 3162411)) (node (node (lf 10805715085) (lf 837764092583657516) (lf 10805715085) (lf 10805715085)) (node (lf 12416622757) (lf 136353133035596) (lf 12416622757) (lf 12416622757)) (node (lf 1585320401054597152) (lf 855785094202769428) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408225)) (node (node (lf 120409073901723) (lf 1026919677798383668) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161633475) (lf 9150639028225121796196) (lf 14161633475) (lf 14161633475)) (node (lf 132507192090831) (lf 101165808025632) (lf 132507192090831) (lf 132507192090831)) (lf 1116978478823964700)) (node (node (lf 15235063971) (lf 1144024264971190326) (lf 15235063971) (lf 15235063971)) (node (lf 110514207752328) (lf 7010510420318724866056) (lf 110514207752328) (lf 110514207752328)) (node (lf 2039992) (lf 855777394668585002) (lf 2039992) (lf 2039992)) (lf 119856096297024))) (node (node (node (lf 352267) (lf 1026906483658850332) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 15704342592) (lf 4228243499) (lf 4228243499)) (node (lf 14295793812) (lf 7010555458514021908492) (lf 14295793812) (lf 14295793812)) (lf 3359031)) (node (node (lf 12013756563) (lf 9150485875051465343020) (lf 12013756563) (lf 12013756563)) (node (lf 12819325107) (lf 139652204838996) (lf 12819325107) (lf 12819325107)) (node (lf 1876069) (lf 7010483406417541988374) (lf 1876069) (lf 1876069)) (lf 3285391)) (node (node (lf 1279039888305586188) (lf 8043735278220454035508) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907840311491) (lf 96764875702320) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454063665) (lf 87967910199328) (lf 62129454063665) (lf 62129454063665)) (lf 98959670804491)) (node (node (lf 125905692565667) (lf 16107044918) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314800843) (lf 101164197412872) (lf 129207314800843) (lf 129207314800843)) (node (lf 3195139) (lf 108864000032838) (lf 3195139) (lf 3195139)) (lf 1080976070084001868)))) (node (node (node (node (lf 1335429) (lf 1117012563684425818) (lf 1335429) (lf 1335429)) (node (lf 12416491657) (lf 1008908577555349562) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 6124985642184786214924) (lf 1695823) (lf 1695823)) (node (lf 3244303) (lf 999903577189777470) (lf 3244303) (lf 3244303))) (node (node (lf 7527046286980775231620) (lf 131951865233436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678096) (lf 8412670170690432434248) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122060489244826) (lf 6051225691885624573972) (lf 122060489244826) (lf 122060489244826)) (lf 3342661)) (node (node (lf 10256632915856606773254) (lf 8412724198492798189612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956087) (lf 128657893703776) (lf 69823350956087) (lf 69823350956087)) (node (lf 8121098345) (lf 7010483408616565243930) (lf 8121098345) (lf 8121098345)) (lf 3391869)) (node (node (lf 12819112095) (lf 8634103146174271488052) (lf 12819112095) (lf 12819112095)) (node (lf 927851487757353094) (lf 666607517010395144) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023635) (lf 882806693175001126) (lf 2023635) (lf 2023635)) (lf 109960223064118))) (node (node (node (lf 4630618117) (lf 7822194192156302082076) (lf 4630618117) (lf 4630618117)) (node (lf 129204361715875) (lf 131953878499386) (lf 129204361715875) (lf 129204361715875)) (node (lf 62128917192781) (lf 6272568601973985820684) (lf 62128917192781) (lf 62128917192781)) (node (lf 3391773) (lf 108858631127110) (lf 3391773) (lf 3391773))) (node (node (lf 1187857) (lf 9150638988642703196188) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9150611991234194735176) (lf 12550824099) (lf 12550824099)) (node (lf 1144037465621479582) (lf 720657311219318804) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3473749)) (node (node (lf 1261056276323008520) (lf 1080962874132054068) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 175926222913568) (lf 9371954915616207143002) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411765419) (lf 747685506053357600) (lf 131407411765419) (lf 131407411765419)) (lf 837755301926486044)) (node (node (lf 88521290514576) (lf 109955995140150) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729796874309) (lf 7010483398720960593928) (lf 57729796874309) (lf 57729796874309)) (node (lf 974903) (lf 1071947978161913894) (lf 974903) (lf 974903)) (lf 981886982677020730))) (node (node (node (lf 1122439) (lf 10469425180) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 1117002666804314176) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 7305631306099873546252) (lf 46734814781461) (lf 46734814781461)) (lf 3309867)) (node (node (lf 11879587985) (lf 981879282806997036) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 9150593979034708475980) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101313184) (lf 855765298430066708) (lf 15101313184) (lf 15101313184)) (lf 3375461)) (node (node (lf 8043618172539944263818) (lf 7527172400960118521908) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55530505183301) (lf 9372063007504822370404) (lf 55530505183301) (lf 55530505183301)) (node (lf 140203773485263) (lf 8191210140623480274976) (lf 140203773485263) (lf 140203773485263)) (lf 94561624227851)) (node (node (lf 12013887651) (lf 1117004865827602486) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 8191102041038283653128) (lf 50033081294923) (lf 50033081294923)) (node (lf 1720444884563640382) (lf 891813893100847152) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 136348770959424))) (node (node (node (lf 1400971) (lf 109961632350236) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 1008926169741606976) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865737) (lf 882806691430170636) (lf 66526426865737) (lf 66526426865737)) (lf 3359035)) (node (node (lf 29139004465171) (lf 116559775957036) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550758555) (lf 8412724220483030745172) (lf 12550758555) (lf 12550758555)) (node (lf 13134604253569890156580) (lf 6272631657866327261206) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3457393)) (node (node (lf 10805813397) (lf 8855392017465150701620) (lf 10805813397) (lf 10805813397)) (node (lf 112713432342661) (lf 1071961172771455038) (lf 112713432342661) (lf 112713432342661)) (node (lf 1657386792259289136) (lf 828753601907441700) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 900818890580885556)) (node (node (lf 15369412773) (lf 1026940568519524406) (lf 15369412773) (lf 15369412773)) (node (lf 8634058124478226456714) (lf 7305793433487435923464) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3482023) (lf 12348883024) (lf 3482023) (lf 3482023)) (lf 1026937272601968724)))) (node (node (node (node (lf 1204363) (lf 1053967666459263076) (lf 1204363) (lf 1204363)) (node (lf 96768164659336) (lf 109963645616186) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449747535) (lf 7010429357724455305228) (lf 7449747535) (lf 7449747535)) (node (lf 3227927) (lf 104460584681534) (lf 3227927) (lf 3227927))) (node (node (lf 1302673) (lf 8634058096983858167836) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 123158724870216) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 7010456383720266088468) (lf 1826911) (lf 1826911)) (lf 3162443)) (node (node (lf 10604437638) (lf 9371972904725949218860) (lf 10604437638) (lf 10604437638)) (node (lf 69823216705591) (lf 128658162139236) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129454227529) (lf 828753601236353050) (lf 62129454227529) (lf 62129454227529)) (lf 3506557)) (node (node (lf 14966579355) (lf 9150639001836842729524) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 6493929528659879837704) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 101166210547750) (lf 1728691) (lf 1728691)) (lf 123151745204235))) (node (node (node (lf 11074084997) (lf 810733698457960476) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810634) (lf 9150566947541339553850) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 101553901350691461298454544) (lf 6125012663782550487052) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178785) (lf 8781650087062056714310) (lf 3178785) (lf 3178785))) (node (node (lf 5435957261) (lf 7527082324569524437036) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461703204) (lf 9372062992111659581512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843297) (lf 738671708118220820) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 85231410240267290920763402) (lf 102266661453876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 9372063002007264231514) (lf 5033746499) (lf 5033746499)) (node (lf 129207784521898) (lf 7305703374689027883040) (lf 129207784521898) (lf 129207784521898)) (lf 954848892238331932)) (node (node (lf 123156108116112) (lf 123151745286198) (lf 123156108116112) (lf 123156108116112)) (node (lf 57729259970569) (lf 720650714149552136) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528440295513) (lf 7010555475006696325162) (lf 66528440295513) (lf 66528440295513)) (lf 1080966174479351866))) (node (node (node (lf 1122313) (lf 1116978477548355612) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 14227767360) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974708232082422267924) (lf 7010501415318493364236) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3522861)) (node (node (lf 1812127763) (lf 837764092986343468) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 9150639015030982262860) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7181475939) (lf 891794095449096212) (lf 7181475939) (lf 7181475939)) (lf 3506533)) (node (node (lf 18143888236565) (lf 8412616116499787612212) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021381) (lf 747672312786239496) (lf 55531042021381) (lf 55531042021381)) (node (lf 1080995317913600174) (lf 7453376406470775062560) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 11543863340)) (node (node (lf 29140078338083) (lf 1026937269984591926) (lf 29140078338083) (lf 29140078338083)) (node (lf 99739700883462732043010058) (lf 7453250292487068925960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140204310388927) (lf 999903583229689918) (lf 140204310388927) (lf 140204310388927)) (lf 13422911560))) (node (node (node (lf 42334217805837) (lf 9371864809538799108124) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 1053965465221333056) (lf 11745452199) (lf 11745452199)) (node (lf 6510288969) (lf 101164465717260) (lf 6510288969) (lf 6510288969)) (lf 3522875)) (node (node (lf 46732801187861) (lf 8634031084182186917932) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532085) (lf 8855464092651374805076) (lf 1532085) (lf 1532085)) (node (lf 15369781412) (lf 6494019608349008805910) (lf 15369781412) (lf 15369781412)) (lf 3506547)) (node (node (lf 1302559) (lf 123157382692916) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 6051162634893771505672) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175186096) (lf 7010555471708161441828) (lf 16175186096) (lf 16175186096)) (lf 12080021515)) (node (node (lf 1368103) (lf 1053965465221333046) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 7453376393276635529224) (lf 44535388921925) (lf 44535388921925)) (node (lf 3178761) (lf 130854232637544) (lf 3178761) (lf 3178761)) (lf 1117009265149542484))))))
set_option maxRecDepth 524288 in
private def p24182 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a347c6910d1d19fe348867e8cdb1a44336465f8d22197a31ec6910c791b4e36a86d28d8b1b5436246b98daa1ae2353c6d50d4d18ee36a863a8dcf1be437646a58df21a9236ec6f90db917be39285ee8d9b1c9437346838d061b32357c6830d5d1a5e341869680231c4c00846938e261a4a320c7130c81174639085d08dff1c7c2e846fd8e3a17422c9c6ff0b2517be37e8592802317bc0084f078b523c1a751c0771d453a8603b8ea087e701e41f9409780e6025a049c07301250fd603c83f487f301e41fc420580b60812121c077048508ee03b823a847b01dc11e423f80ee08fa736c0771cd9090603b824080cf015c033409180e60242047c073011d025603980948237016408d415580ea05520a9c07502a5056603a8158873301741cc439b80ba0e6a747c3491d1d393e02d8e4e9e7705d476b4f398b6e39c279bc1951db3016476c4f3589d200aa070c0e1023b016408e4f3384a63cbe335865d8df2197276bc0cf036d19463298f2f0ca132c6658816102be3092658cc5902c632c208fc059032a047a30fc06d03120b9c06f805304e6071c16b822f0c3e194a1cec05d0739187e380861f022d1a060cc84ba8c9315342f5432384e606241738ed70646192438086809e63165c2f446298e2218a2797c7010e26190c33181e70a220a52796c027071d39be0ca80b48c3301dc73740998c320262431c851062e218a795c29d01693ca62b6843c8df71bec348868f066d3c9e34d86a18e261a821fbc07907ed0a8e15180b49e4b035c0dc43fb80f20fea791c43109793c8606884149e3f00b40424ee181a2160230ec61d0131184e04c86130e2217fc03048eb898a39f246fc6130131234646f88eb063e234214bc331052d1b2e00880991dc217ba32bc6cb0cad3c7613e85649e3701640d1811a8d2b1c0434a411981c2046230ac615013139f604c843f1cfa184a78cc27d0af13c5e786833684570b9c1154f1580de08aa761c5a31d853c4e18983329e231c9c33cc7190cf13c3e35786830c21183e32b86cb0c1d3bce03980d104be3bca786c7070d113c2e2e187178ba21c1438c87169dfb16a477e4ec38b5a170a35fc7190d7d19de76186768e0f1c24383461b8c360262359c7190d653c262d4812105813c1e15582c09d930ccc76486769e0b0aac15fc5a9057d394e72985d09e07144c7344f0185620c7c17546ef819e1bba776c0cd1dd9046602c81a102313bf61558efc8c9f1c4432746038e02180a77fc661052d3bf615f8eb905d53bee39286769dc7194477182949d2b00f474a46098e26182276aced5052939c62c985d11ce21bf277cc7230bb13bde72d86d69deb3a4427a4ef3808a023a778c7130ca113e61ab84f88c0f06040b080990106184c38886069ddf02f412682949ddb01cc01d808e8c2f185c04c469d8e021a72775c1a11dd3016408f4ee7816a007c08d4ee58c123b8e38986629da71c0430f46ef80e605d4769462f8dde18ba322c7110c8918ae389862a9dc31c4c30a415780ea055a76cc0e102313a3603b8ed88c9b01e474645f18be2193276fc4df1dbb14ac2fec5fd0dcd3b6e39386e98e321ba276cc281047d3b5e0e3820085270a4c76ac0990cc21c443094ed38086023a37bc5730bef17dc37b4ed18e46175a0adc07502b53b3e21684bc9cbf16b472f432d885a1342195c32d015e0caa33ac37308cd17ee2fd86749d733ae433b41d383a607542d04ecd827605a273bc5ad0bb117ce2f987171ced3b2e38286678e32199a2fac7070bea1a241994ebf85160cca266c5d1099a3afc38b47238e4617f62fe87158e2a1742367ceaf0d9d07360e6802a9d9317f43424ec78b6a1762762c1af06693b0e2fe868506693b06342866f8e4a19ba35ac6b50bea1c6e38d85d0899313243598ebf8e321b3a75ec1ad066919a633483350bea1a2275dc7231d731c943324eb78582073e2e881cf0cd13ad60d68eb3866a3ac63438eaf8be61c5c2e845c58b461712756c6391d571c2435a46bd8d7a1c9431a46278b72179a2fcc5f90c4d3aa639286bc9d4f18e4752c7090cd113b6012802709d93a8e0ec828304793a86140823a9d3f16542e446d18e0e1c243684e9d8b6a0c5c16d4e9b802a009c1c44699883615bc34c4e7b869239ea74cc079084e0d241fd4e979d2e30241d58c029d2f301460583af180130161e083a918090e5e02e83969d2b015c06980668c431bbc3104e93815202b401544f98b4a13e4748c5d10db6073e384871a839b07340e785a09d1f017421383969d1b10a41fd4e8b8b7212ca744c5790b0209f4743c43101693a1607384508d33001c00083ab072a1a6421e41bf894213320ddc1bf013e06ea741c5b90b993a0606b82a69cff10ec34cc6991cfb1c443544e7b80f2109c1f944b783ee1412259c4b7016212ca73cc5d106661c5c38c86869ca71c6c2fa86690e2e17cc3828e529cef168c2e84e75891239ce2e886bd1ce31c9438a4e6f850608fa736c1d1047539ae1ed852e9cd3168c2e184f51ccf1c1436cc7190db139961278e638ba2197437c871c9cc30f6c2464e5f8b8639762eb87031cb71c943914e59963211cc5754e578b4616c42e24e558892112c0154e538b8a162c15f4e51852215da710c2b1061e0ba26d4ce211c1e14346d44e4f83a209fc1024e4d8522093a2e0c5a30b81392e21a843915ad) (q (ReplayFast.packedGroup 6 0x11c04b507d8b5235fa37ac6db0de93f6e26f84f50dc33f6c370507180f201dc838507b8b6e13847385079861a179a83bc07900ea126283ace5b0bad164e2c986b908b541ce2d18f90a0e3165429f506f8b8a41b681e8704993b32b464e8161183941ae2d1906988e63e42833c2c10cda1c3c2e250658ae6150c2f34c319936345c1738c30a0c713d4830c6dd0cd5417e0f98262a0bb0aa407c82c09dff0aa4160442388463bfa6c4c5a30ba11b2e7528f0487b332a40b08c1487af0f5c1ec86ca9907320c1258d8882db05b42e84c3180e601d46188d1698df092c1238c6e9aff073c7824c5f98be09246bf505b80f201cc2084fb989be13d2655c07900ea12a424c4c9b80ee326c7dc816102c632aa7dccc9b00e601dc60c815f189d37362d184730dfe1c6c35c8fb8987f111422e477d80f201d461f473f8e7e03ec07c877c8e7f1ccc07e873e990f321c60781611911363e11483db1b9a340416b8d8ea0b3137c11483db0a61344622e8ceb8582326633686ba987f111c24d4c31987e0b5c6438ceb02ca30c261fc07300ea344464c8165187d415e37e85f70ae119f6373867c8def1bdc37e50558dfa1b742794c9b80e601dc03a8c411a26059464d5053a0a61ea41898794a0a70c3c828c31f0fb117f62fe852c8bf70b742fd85c28aeb1bf42fb8574a08b01e403b8f649a2f01cc03a8c45988a4114657816318a531166228d16993f19b464f45fb8bf61c3a827c2ab1d6d41361878eb2a097007c052811aa0931ad422d50478a9a15f27cdc5a31f35327e38785c2988b327c0b28c44a08b057c0b08c1ea087058c62d504189421eda81fc047012540f62d48eaea07708a438a8efb05d140e60eb81d90b4140de03782650c3540d62d985d6a067035c818c197016940be06b902d833202d2815c42f073540a613b8257204f072c11d5025990200cc66a5023807e019a55ac5170a36144c55a502189be13da80fce4f043d40762d1901b8e2e395a80cc2911cf1405e2b990158bee1c2a809cfad1cad0b7e614812b181d0b6616c858b05bd40461238f14a01f0924040860f1e29401601a9004a01b01dc14080b481b7036c06f8c10a01701340155009838a092c78a500784ca0714123822ca00b100412680851dca0a52801c19b200303a408d472d833a0bec14083288d8b1b1439686c30dce151c29585870ba93ffe06880929ffb3a943444ffb8452151c6e84ff989ba13d2265c4cb1fef1b4c396411581c6054a087c115002a043a7fac37509f93fce2d487149fe3166c27e4fef888e19d27f6c44708cd05b631e816c9fd7169c37e4fe98b4e3f9e35a845c9fcb13cc36d86ea9fc71ad423143918b521bf21c3c38700320e427f0c34307113f7e2e4859509fd3f761548fdb8cda0afa7ecc44708d11be637c84089faf17cc3828fba9fab111c2364fd380d601bc1284fd186f211ba7e7c2a9062e0b727e6c6fd0dce14c27e5c59b09fe13f4026834507113f260f6802a9f8f0dfc2814fc58cf63f0e7528f069f83138c29c4fbf87da12527dec4e700553eee2d685c49f731c1c22e85890b893ede2c384f29f673ecc1604fb589ce13940154fb38b161712151c44709290a6e14d82a29f633eac26a4faf8aaa02d27d6cf0d06693eae0da81b301693ea606b81b69f4f069c26a4251852209427d2c0ff02d93e8e1bc84668c6b3bec31a4fa18c7a17427cfc4e309fd3e762d4871505563bec1764f9b8e2e17027ccc54d0af13e5e15582ec9f2b072c11e4f938b563e4638b85c49f1f06b40b54f8d89be14c27c5c4450919108e03884230d3d3e261fb83fb068610527c3c6090d353e161df80609f07066c07481529f03038c0c9817102a51c9612381c50e493dfe0cb81bc9e6b13ac79a4f7d804e0e727bdc34d069616827bcc34707113dde18183289eeb3a242684f738aa617927b8c44509113dbe2ca85ca9edb107434f4f6b839e0b0a7b4c5570bc93d9e27184fc9ecb153429e4e6f80b239ba7b1c0af036d3d8626e84f69ebf06941944f5d85ce062409f4f5b832e06da743c1a51d0d3d66263843a9eaf153c05a4f55868e0e327a9c42d07393a1e1448e869ea310b41cd4f4f89c614fa7a6c2ab05d13d2e20280829e930afc333868706653d1e77d87149e8b0d041c44f4380520e2a003c00707293d061448562980b30141944f3f839e0afa79ec34107393c7e30180609dc710bc754c341072d301614485e491bf0dcc206472584ca3b8c11647218d5210ea38fc179011d1c762f18289065d1c6674884f68e273aa424447119d5e19c2384c68f06690d1e1a383450b411c060c5869e8ca719bc33241e583ca190c32946f98d4e1bfa303c0bb0c0d0c8e0298322845701bc115429784d20a5a34cc0cb0d311bb60358f1e8dcb0f0c6024061809e018227bc5a509ed04fe036813e8403014c100408580d60212116c06f045905060368140828701b40a1408180d602021f0c07107c10e5602a8394822f014408b43df80e20f7a041c06b0105021e0358086858716a416142c18b520b02162c5a90589117e2d3845e88c7169c23144618b4e118222ec5a708b908be037822e8b87168c2e145c78b46171a22dc5a708b513ce2d284f289eb169427a46e38e121b8a339c7090ce51b6e38486da8cb31c6432c46378e3218da36ac7010dc9190e38086428d3f1c4446f46918e22) (ReplayFast.packedGroup 6 0x150c8bac28b0af545ce18b8eb2962f2c5c8b15143862e450a8b8c6ff039e0b0435c859108c142ee2a185789a23406c49d49ff81fe344419989ff21761a1a8b7c3f522db10ac2bc4d1181fe11cc688916c9973077415f4ca7994e32e40b08c2ea2db11cc0d68f16a2d7113c0a8849682d33e840b451698a26170a8b3c35b18dd44168828460a2cb2d5c18b8a06a2c716a46888f909f170d2421383f4975b10ac2b247098e121cba57ac9db062e2bd2408c5431dbd1f8602e87e08ff718dc343478789be3bd23a4c2a917591af6036806b10221e1c3a487fb0d7a3e2a12cc2590af9375e6eb85c4a2c301e472a846708d20d0c080802a815b01e4056802aa2bf06ac437515d81620cba056c3430159456e071810aa2b306dc26a51578b4616944cd4f819f02134a8aac30f2025454e02e87e48fc701743f147c580ba1f12056c10b08d9007600e80aca2a30a2c19b4f179e2e17128a7c02700320442056c0ad07f50a6e14d857c9e9b3ae47a6504f8b52413a8a0c3512281453623b8aa2962f11cc58b514b88ee2a928a4cebb0bad451e2c8845ca28b07741a98502a28719a477f5141868613f289fc4dd21bd3af659484730b8a1c3c3478ebd112944f60d6816ea2773e840b751398d721182843c4dd0a22415235ac6b508c139ce7399086a26f16cc2a485d49e73111426e82a91e7144d675282c49baf375c3825087888a421a898c0ff226144ce2dc8f729d2f0a842bf46e59d2e1b92898c1ad1dfe3ff419b4fa5866e3c342e146bd8d7a3e92897c42b0af91b4605781bc8b8f133c36885c6a25b072c2814dcd81fe37320fdc1fb0a0544ae45d80ff160d44a675282c0a24f168c2d38978a24b152481a5123832602d2890c3830829447e75787051d8544762a1857aa237169c07f91189dfb0c4c77e477780ba1dda88cc1cf0589445e0f98504a22b07cc27f47db80ba1f6a889c4390d9d44460d68168a21f16e42f4510d81c6044a885c1ad151d44262388473154d441e15085809e233c442eb51058b220b02881c4df1f9905b62d380ff02d944061418560a14f11c42398960a11b14448534f1f818a3c7a001c269000531be289908c8a1f16cc2874c5f98de317a7bec42f1ef9431e01a90c6a16f0ecc85b458d8a8e163208bc18f022d3d2e05f8f4aa06709ec819422b84de08aa14bc0c7052d397e2d18e5ea1cb106487250e1833e4382868c03321a143fe2888ff89d470c5c763471d834a1c72376c0b90dd900160cf80049cdb14d4751427f84fe39b287ece6304a543ee11e828304ee15fa87cc3f707ea111c1a1846c9f2f01b40378f96a1ef10c487ac28301693f4e1c8865d1fa543ce0f18252a1e30d6c37c4149829243a2877c65f0b521742876c5970b99430e23390b98b2e172238fc0cf0e3d410e02481129a3b0d6c8104c499892410c68e4abb8a92151455d4e97a1723a5a372d0b918161b9460650b9a18642e255acab5156d00160788004a1d7070c1398200a1d3111c24b50e7833e0452872c33d07fe0f7a79dc1951e75438e01c83b709e20d8a870c429092612e22aec4e907d614e20e4c1c90409156e2ad80b30ab939f613480cb0ade39f2023c047011d42362d784dd2119437e1548e70a11b42342e150dd8c16190c0f350db888a116a367c6cf099d43662498154a06f3c5432b9036989305940af8c48a1af0a4419b50d5842613fa869c121174943460b280bb0105433e2cb8468a19b166c23650cb834e432624f84d4a16f0eac85b50c7849a0212862c1c3040143061148e208a1f152428750bf8a923b2e18b90348d771aec33682c499a333445c943b18b863b2c160405d80ba015c86086e5076242fc60043b1875e0ec460550c1a18a430485f50c580ba015c74b8c0ca1870ec4860c3b3075a391285fc05d2171198e3208662a17b16c464f8efea177199c77f50b9a1720f0c1e28e3aa17338d41e38e36a16f0e945fc460780da181a6ebc6670589334666883b319a9371e6e382491bad42d62d685d4a1670fb429c50b18e2e171a857c33f07bd2eb63828b8d8cce0afa5c5cb7b171a2de40b08b8a96f72dec5be816317592dee0b2815f16f542b63348f06a15713742794f879f0e020a854c05d00ae0f427a4c2a91e91429e3708ff89c932fac0948ba09c7f04845d04e3d821a0c1c0884dbd9b7a049c0968c8c9b7b32b40918cec974f2e9c0908b969a9b049c6a64dbb9c7a36ec6d7cdaf0a0e36f271ece491c7a142471f4e498a16143472450a5862e3b1c851c33321431a3c397509f824e04b4648500f86760e8c1ca4f1f88763c7c356463180760334033460d885e0e5a248c0b1014606f2006c34307e50016248815a80070b9c1248005027e000c006900e800b18c431786570c1a08ac0028080a01f0994807509d830e037c08b509b80a2063c30d509986a2168284bc18d022d4256215853306a20fd2849c5b113dd1b0e37386c2a1233e24208508fa11e03e407e8884a11f211c07d89729dcf0164773508d8e0a1b64279508b8d7a05aa841c07f210540362dc85c89db7137c2794d118b12162c68846c5832e40322c6c4a10d8a16342c4852b1db61752362c4a10d8a421a844c3ed08253f8627f84fd009a3f827f2c4df1fca14aa843c4a1091142162a2837d89c214aa1b5c36b06fa00aa841c16f1d5a1182796c0151e59420618b8334a0ff))) (q (ReplayFast.packedGroup 6 0x448b58149088e119c7ec804b0215232602184149173028c8ac489586a603d423642ef835a420203ec04908d9004603e889500220bbc4ba8afd060223fc0f187f913c1229e7528ad890bb32f411e45f58bea170a177c07d112a0bbc42e83d5114d22be18b8f48914f16a47c7485d80222b9a41dc5af10750bbe4b6801180fa2254008807d10ba16e4887913307f60d3c1a882ef0b41217603e8301133622e42d3885d151a232453f485d80fa22e442e85a7115e229c5058f391675229e03e801111722394180885d114e0fec1a1830300321054770808e914f10ac7b9912f0bd616ac1458303061a3af44ff88a6915f2d3c5a08dcd115d21764cb899f10ba24d265dc445162122e603e801111ca45b41ea88b90a86412245cc3fb0686007403c85eb064a0c9c05a8f210af9227e2d38eae802301f4660807d197600441ea88b90606169c4538e73113d22e618188b899830c044cd4cbd89ce44b21afc66d06bd32ee008807d060222544cd83d506063e9c2d388a5116a39cc44e49218b5e41ba485c54b0d7b16cc2ea437d888a22fa1afc58b057d0ce607e9162802301f444a815d06fa0f5403e86bd0602260c07f892122da0fec0148027003207f4089916d07f60d0c19c80ff1d32266c675890b0b4e078c38d8cbf197a32ec6608ea51d56107402a835f0586164415782ad08ba004434d900e99d72a1c5a08a05035a450a490c5a716a2247c490499b933613525d6c07f02dd266e8b683fb13363e221bec5a707aa1c5436685790a860df2472c07d11c92b1675f8bac9337006438f48e5a2da0fda44ad14122da0fea3fcc2a90b523cfa3bdcceb08c50bce2d3917080fb01f4562899b0ef62254179855507ca01e447287f91f152396179854307aa23924cdc14f064e3cc424b48e58b523b723bdc895158a01f417985550a8645ac1f283e900f20f543bd897509c214ac3758707133625cc4728f1c93371dec41c89791f7a443a44acac5060641a44c18895201a266c594506b84261602834c2f30a860f54824c5a71dbb138476e4f0389ba16bc7814fc9855216dc2f742f38bd617942cb82f3092d3ef61938f8b816a3cae15285809e3b141427f83831f793c6683082c49d7f3c642c046cf835e1b3a72bc4db163f077427f4b179d7e15ea562c07d15870f9454bc5791e3a1602479c477153d23960fc8fc891b316b483548bf8b4e4122457c303115d1d263a48e56910f275419b487b854a15fa41bc1e3223520462d381ce8cbf3a9475591470585102603d816e84e30b1416085910b16118427885c282d70a94795407da20e0f540b5830304e201f42048837110e2154442884103c6138456c866b0dba1b9c27a852b0a26150c44585b90bc91026883816b04e201f432f840911fe2b144f08afd03c601fc56c866b0cba3472204c3d50812298c47289b903c60aa445f866b057d10262d48f8b07aa102443d8810917f137c37388d890f716a476f871b0a863a942f285b913ca2b74480481187aa204458044098b52102476f85430bd60c348ba8e78881316a456188fd13be01fc2db86ff0d4e2a5c204465f82d609c403e83d512ea25cc49685a510ba197c4bc485d8b6e21262d2883b8a263c2a03ed10702d60c0c03e8849117e21ec41d885d115e0d6c0f184dd05521b8427b48bf87aa0c0c45f8fa70b4e204445948bf9f4e169c42d84e10b6e0aa438d90df20de3a9422a82c09093169c18183d510923e3c423407d82d6441c03e88bf11e5266e07f84d1162d22fe883816b00fa0f5445f48d9a17614aa45fc0ff0b4e17443368eff11b240244f6407d93063e2c17283d500fa169c7d3899b1023138437e85b90dce17942a1852a8cbf16e440885e480fb169c32f86ff1d5e1a9c38288bf00fa01fc204835306aa0f2c4af48bf92ce20e62d791688cbf231c8b388be82d70c0c0b5865f111a21042d48b1f110d197e138910702d620e447f8ac500fe25d457e81e30b52174432f8d1d93aa095241cc27102d6441c41c4ac9808a025a41cc3d5159216a441c85a9163f0f540b64ac992e616947c74a9786a6168c75787051f22170c1dd83cb152d20e62e8865f1592240c581807f03c63b7c8bb825482d70c0c0b5889504e220e2464c5af20d121fe239906e9073441c181816b1072169c37e86e707aa21fc46481e5116921fe37e86e707aa079443f48398b4e0f547c7883895bb078c56cc2a9057d23261ad85a70dfe1c6c88186a70db610241258d1c82d709c4883816b119223ce07f85a707aa242c479807f163e169c87848f391e62b624b4c34f2131247e0f1911891930f5413888c882d709c40b5416d8dfa1b9c0f2416b82d6441c48f80ff15ba01fc4b4816c95bb169c37e86e707aa07942e8866d15b9247e2d386fd0dce0f547d381e5123d23662d388d895bb2b74804c1e3058923667c788d882d705ac138d14122dd0796270854b0a5501f62d3807d220505ae883816a80fb0d6c2d386ff0e363b7c35386db04e2102468e807f00fa07140f2900882d705ac1ea8fa78b4e3e3e85d8ede82d7169c4a78967118e01fc2e8863d02d625a609c896882d73e3c0b58fa713213f7609c8f8e9ed73f742e849d585161602479c8f313aa078c1548f6aa2f310ac05a50fd80fe43f2464c5a7119125a624b834f22dd2326464899712d20d6c37cc07f0df132e61548cb8a2ef) (q (ReplayFast.packedGroup 6 0x28b250ec4731439101e58484071699324e059823a97332afc65a8b99024e324a679c4e30a7614fc2a78bbda2820fca5d4d1fb15c52afe55f8ba9025a33ca55fc12102462ef2203cb5b157e2b8c2038b3e966b12842d98ef8933f267c465499395f22b5c4c98aaf166a290c1aa91cb1e09489e1a783f2a44b399c588512d931e245451f91f116752716896847d138919a633482bea24f16a489351fd939247f445f522385121592904d20912493f3e2da8fcea443293c1878a0ea43f0c4c19a521d89c63f0429f81cb2409486e306857ea433113c0a39215242f459c24d5215892a125c1fa81471d2527267308b108ca72b643298fce828b051424b49c5938a272423989cca3e308a47a65135a3e244d2909c9630e92273a908cdfd1bf6141c6f64a5594aa483e1898a1ea41b0aac81d4a9f89022a7a50ec47d1439482e5328313145d267e4a28229133d48265ad8229149d481e1d583c517cd481629f85510475480e15982b5005548062d185af1f2147fe05080a30ac945368a68a989cbb16b472e4a55a31229528fbc287040944d650d831f1385133e21984ce953344d454c8af89497152c52551e1a3c229ca899ce550056040423444c989922a0a558d1f7156244ca8feca2f14520d5451251fb957e0d5458451f994623c144bd512f86260c5c4d64a57a25e2792528c473135511c65288a5714ca11c45414a5194a211dc2398a54a3ef2afc584847116992ac623b8473156113268f784c8a3eb0c4c51551f386260ba2509c5bb0b4126e6509831f137147c618b8313136947be53d84a11505039607280e70b41471e2d691c69e9b3c141898f4ca3db0aac15489b0a3d706f40be51e989c64452264ca5d14f629942648a56a3cf0c4c89251e5889e125a49ec929063e24f28f1ca5f08f2294a8f0c47b14bd477e22683f4a3bb10b41e84f8995da11e455343e388223e241f1864c91ef11ec47b514d91ee11dc4764ae9a29a2ba28edc4d109b212b47d551d986820e628ebc4df0a55475611190230439474e2228b0ea3a30c5c19951cf888a29a28ddc35b237547362d281cea397326486d51c98b6a0c5c2a382912041471e2da89f0a38b42842eb51c3862e1c2476551c1862e46fe3919124a37b151c76851bb86b22a4a730c44515d91e1e28885450f0d1b0e3618e60a31b0aa48c684689e7f169479f401d803a13d21b6c36d08d9122e2c8848a89ef16940f1871b0db63a9416282bf01ea163c27b846ca37316c44f451b783d607d401551b5824204a422e51b38cb21a1a8d8c7f913c946be2d889eca037168c80d89eca35b3c3c21d47878b4a3abc38a87870de61b342b982471f7940de1329036a3572b7448751a9835e3aca8d3c5b51639469664c84608e271c4c36b5075a0ea1bc28d1c5a520312cde4fa8317166d468615480fd0581467e2d38ef8914f078c453517d83c645f28cec49f1df1132e26585d8a28f11d407e871b1d6e3aac8a3519b861a40628ccc0fd2231465e757868721ad13de1a984f6a32b12845874a05862e28128c9cea31d762b628c8d18b0e4d463e2da892ea31b03d475b518b8b4a3aba8c4c4a114d13ef626f852c84a7078c7de8252a30f0aa47edc1e31fb51bee37d85769d8b3b148c2cffd0581460e361852a9e7f078c79f51818a2a3fe2830d06109ed45fe07e910ea2fb0aa4846517b85c23a0a8bac581042a0f3a8b8cf7b073945be07e877aa0d741ac27f4e5d9cba171254cc47f15311a2e2fb868aa23f168c88f46f785221bda2bac2910ae913261aa843308e2132486d516d852215ca228c02908a145a607e8eb6a2cf10a41fa51638aa615e28aed07b08aa3ada19cc47b06711a960d78336880f11141ed847106aa10cc22d84070d4a1ada8acc3530a09450e00b8029071144860fc850491e711cc479408b8116448289ac47508f22aba899cafb08fa2a6a897ca0108e22732530c2a90b620b6a528ca5114c1429e8538961132611c44bc50a7a25e429c23e8958a25f257423b897094a311f4528512d93ba11dc4e4512987ca1032228c02508a241a2884d12922121204576512995ca23cc58d47dd80ba1f7288ec10108d942c62d8892e9c8310e44ad4e1d890225fa70bc5a32161355e250854b07b63902353c6a7080d2a7e2418a9e9aa7354c70b84c71aad354e26184c11aa538566aa8e15098a3872887c2a91d6d440e15b82b9005543c62d889baa1330a441995069856e139c2d0458d87b61632367c47f0d9d412639185d4a043428c2eb4fbda26a196a7d3c687066d3e960d68fa19f1605ba734c2911cd13ac60ee85009cd306b42d48b8d9d620cda370c24d0589162e1a183f8829339a4382858f171900762c586e0802300440a4801c9f1f2b647a486650516396c88e8eca9f1716a47d04f3983c6145456c90611ff13cc61bf84fc815b1284586401d803a0c0c8b683fb0052009c00c834f01593ade2d48eb69e430c5c42b4edd81f206a48a14ebd83c61fe2739c04301a2023a733c4a1163533ae2898f9a9983139c27e4cbd80ce089257ec0b322b924d62d1893494ff3bb420a49ff835a3e921d7c3c107760ebc71248b9882a3bb41e74895816222e2161cea50db60b0c44a84f693c3399c2e0499b888e119c7ec834300960e2a4cbc4e703da13fa4bac37f08cd24d6837871b0b1644a247fc6ef0829239678c90208293) (ReplayFast.packedGroup 6 0x310e628815f18852ac60b18d148aef2ac42bb4e49806a093486e8a1c9a0b392409981271a0944b6011838aa07340e411d51298852003264ac127192944062428154a1ff40e475050dfa0e616c44e350c782a6419e00a9066a14f0ac41754c8b833e054a5c8c1a31dd1132664584c91721427603f8acea0cf009c1c5461f983e303c6088c170c3e306270ac1211839354e6a98e14a02b00f4088500f81a606f2213c42706920e727f1c1af035621aa456c8ad150a06ac43a48ad835e06a44564f5987523d621a8c3510936125c2808fcb8686459a7d7c3ed09353a9e2548496894f129c268458788f641ca0a4cea71d9900760a48587003905260a485c29f5b106421e4f79809a07f27b7c2e103ee3dbc27f43518b36125c24d835122cd3dd621483f29ebb240423a891891f7120423d88fa91ef23dc4874f298946050431586c68deb15c437a84f28643034c0dc429387e212520c8c19106420a4a77bd1251dee43fa0f0c1e11e090a4e065841d05253bf602689a08ca716d43294ed38a1a14246f74ead8326054a71fc0cb1e51184e02786129bfb0ffc8714df98836403a6f6c421067e0e5211fc23f0476076429c4de98a6e4402645c12d024e322a6e4c4e30a7537060ee8f6a9b7b153429d4d4d8d2a0d8a683c1dd04412fb66838d4d17d9360629b83f49a4b03fc77f4cbd85560baa5f5c48106f92e7e1bc84fc95d303fc75b4ab1a02a170a54cc1210669295e0918121177d17be15585ee94ab0ac418782da943b02f486348f38b52455a370c5a921bd0f5e03883d68ca3099c32843379d5e1c6c3438ea50dc20cda3f2c5a71fc51f8e07d8fe68fc300f403347db89fa265c1b547c581fe3c1a3d6c4af09a91e5e7d685c28c5b0aac1bec0f920cd03ae2a98fae81bb111407d845d1d5a3b32055c27d205d027625484d480bb461490f401b860e0c2418185810af20a2c2a1801b0f8a1f8c02e87e50f5a16b418990208037037400d905b0b020a943f0401b81ba0e0c4cb801b06fe1ddc28284fd03ba166c236810100b21e5c015405980e601e4209401b81ba0e0c075801b00ae016404e80ab022206f43ed87e311e62e62075c0dd06060e0c4cb80eb09fa166c27284e3048203c41be910908e200ac8f28147225212ec05781a30aca0b8c1958de91bf637246f68ddd074a34941738a1d144e152c6fe447180ea01e424d437d81ba03ac181850503ba1054318910909660b8c1958de91bf637745f58df9077e29545cf40f19d1e1032075c0dd0706265c07584fb05c603c4050829d197903c6171820506fa0a9410e40eb89fe07741818a5708e2265c06e838306de360407580dd06de0c0c4cb8a5701e213fc1c18d8101b205744cb824105c60cac6928dc91a0a37747ae862d1da6425c16b8d9f040e081490d82872421295e07889970606149c52b823b221203744cb838306de360454c80eb81da03ac5094a99932e2876171832b040a34946e48ddd1a0a187c6cf4471a14e11c45588a99229a2ba48f88a1c81e3265c06e838306de360407880ef142536060158c7100ea01cc04d80a523d535ee18783329a2308643724c7f85560c4c3344b9fa4262cba1c1c3832241295e14e8a2d8aa215fa4e2c62d1da6427206ec30901b9264e06680928eef13941b884fc800702f400144c9825a04845cf40dd81ba16020b9c3852241037606e8173071313f415dc59b08cd05ce1c480dd060607b427d81730202119415d417381ba0dc41c481f903da05cc14e8469089613222edc4830fbd132674984078aca15e21c4c29d054a037428284ff070a139c102837d85c6019c110417381ba0c0c27184fd09fe0dc41c281dd03da264c22381730eee1f1402e91530bb61eb20b9c77d226503762c080dd071213f41818fcb145a3304890850503ba1394145837d224e13640d38b8d23c503761c484fd06063f2c5168cc1224214140ee84e505160df415280930426085412080dd02ee136206ec32b02ba101c0b98de917d637ec6e48c7f1bba334c69280b9005a0efc03082e701ba062409f862b0c01101e0be900317790df64e2879706fa486490a8e930056029425d437d86fa101c2d784c88fc313640d98f7486fb449c1be8e531a210e261c4858085770aec50943899d360c0c3f081f903da0e2415d85bb068d101e203907309911f8614e84ff0b3a16542738f79040a01043f049c5a14e11c455888af1389101e83984068fc30b8c11047978eee1f143f1805d0fca1e5c3f0831723260aa43a484c30cd127164e28a568da302843684c7180960442635d2211521318627384fe98bf0c4c8a48f04849f08a41274bbd9b7a2ed471f8b92966b091c19945db86263d3477e8f05044e04e4332853b092e396c2a1849f0bb5264e90e8cf3177a072c64944c9a24e13248fe912d13260c4c59a4a2398be36fc633824d1af1268603c8a22919f233c6e08c7104963602467c8cf048e093463548cf98c209246bd48cd862e0c4c4674531928e268446684e1045214c2918c30f127548be2d18b8ca3cb051c8f2427784ee09f429d4a2d945a3e7a916c27704752ea611482e886fb2ea41be522ba3fe15ea8fed1fd145d48a663a824d1b092cfe02684fc86fb2c241be8b3e9e9700dc7a551fb839609028e5cbeb19a6048c6824a2d89c63f8490e415b833a056a511c3430055287650e8a2308ee)))) (q (q (ReplayFast.packedGroup 6 0x17242d582e7040a12f413187b50f9a127418783130f51127624e880a80bb0aac02e458d814e02947bb432f814a026c0db80a9014e029404d832f1dce017c0988abe865f004c00f810b014e0294806862b0ea21ce408d8735065e0c5c2c6462b814a01cc00f8075194a04ac08d8c868b1b32bc0938c8e87b30f6464b4529989a343c0b18ca8893b142428591c5024e3422131c0a9014e41c42b28daf014e02a42b2807900ee01a468a826319fa04ac6dc426380ea141c2948d23090e204a105c1ad171904fe3db8229102502ee11487b707b61eba034c0690a12141c6c640699ba6142c6c8402380d2008c053807300ee0084102813f0176098c1ef820b042618ac2c6865504961d643ad849d0eb919565e3850b178116365ee850b1791098e011809b014e02ec034830305fe04fc0108205014a007c009820b0426042c0db807300ee01d4315858d0a162f745e3826317291636039807700ea2f245e08b8f04c7092c5bd87308417008c034813f014e00841028bcd0a162f9a05dc02300d204fc91b80a9014e029488a82a10b2a157c18083290bce02ea09fc0a70042081410a8219027e3dbc17f87a70f820f7c10587d6827f0a2c27f859d0b2a04fc2e580a7014a0ca401082050f4e1f5c3e0820b861e376a09fc0a7014a01dc03a82fd061a0cbc74187d70f1a16a473c4069804604fc03483df06020bfc18680a7014a0cbc10580a70042081403980770f4e1e343b485b7055242d40ee821715b2199433782db0a16371c63c40698046098c09f83df05ca029c0108205246e029400f811b171201cc2c680690c572e1c2858b808b1b2f842858bca80d3428405480a700f201a403b80750b1a141c2858bc917aa2ebc5ce8bd90492099421081870abe159c76a458da14201e403b807517fe2f745d88bd3174a09b40e38249030e037c3b18f15206e19541ee862f028512962d4901888272e0c2098b7f048e2e12209c24904962f1209fc023027e104c01187d70f4e029c03b802100ea08142c6849d0f820bfc17e878d0b3a370427f449d893a0c3c2858bce8827008c2528627246e02a405384128b1b2d842858b5e894b008c09f80bb814e008c91b80a90aca008410280bb180d127603b807517ba2fc45d844138b02157a09fc809027e082e2098e82827f04fc24e84a506261634105807300ee288a105c313042e082c6ed458d84c61d7a252c7a9094a098c3b644a5861e48dc416807300ee08a47108c671b7e19ec1268ea51af22b640fb8790893b12743da413f893a04fc3d5449d80ee01d417e85990b3a172c10b84fe827f1e5413192370fa61d74114813f0827085c7ef413f8fa602a405380771d061f6418f813e880f167427f426380e601dc82f40238046098c40443df814e0294194426384c602a405383df1d06172c838840687bf098c10c858084c74034131438b982a13c461042e780f201d42cb849a84c701e403a85c90b2e098c24d923e84c7172403b80730b9e086410b82e104c61344009809b00ce01e42cb8075093a41c4052855b00e6007c173900f0cea40540be873f0716209c288883087170e2c41187a50f163af43b3438b80e601d40be85110a92329c3a342e78ab60b9c3f585110fdd0b9e03c82e71062206c4148d5710290b9e28888271032207c2c6880e827f15942a58dd08047104c01180bb8a16029c01082050152029403b807517922ebc05d856517b616741978bcf05fa0b9c3d58793062e1f0a05dc0a70042081405d4023814e008410280230a1602ee2838bd88047142c00f80a5014e0084102802302362e72011c0a7004208142e9802317ae178c03b8bc900ea2ebc5e782e704de061c06f807917aa10840398b8100aa029404d806907160e7c6f6869b0d3a18ac30b813f017605740db8bb287171f7c28a8800804701d45d7818700f22f5419f84210046004c24384a50d921b1c34e86a1072a0f7c1cf83a507fa0e2c5e84bdb80f201dc29f4b8980e62f6c5c280cb17112f6e05e80bf17c52f0e3b3882904521efa5c1cb83178609345ed523f8152029425e4bf185ce2fc2209c0230026104c82d83d10715104e0398b8700f22ffc5fb840308261f9a603cc070a122f4a91ec0a9014e40342b242598a9a09646de523b9d1e1042866c37f219a3f1a91cc027089a322e24d8c8b092948de03b80791e9d07ee1c281fa83df139c0f78fc6a38b0c4c8e2921e81ef0abc07b82c0a42b48544bc523581a6408a720ce41130948ce07d8842a443144c28b8998a42b0d6c4b54c9f8b62327c56c458f8b1e0afa73fce7f1bd93e1e05f8ded08023e1a909c2050435415626e9054a423008c1ce51fd88023c7a8f8c5b10f2d47ae44580fd1099478e5808511160d464e2aa857aa30b144c57f5157815615e2176c22905d9454e2d28f0a869f0d3c24783faa29b126c8738494a0f3150c83c401d83c600727a1c0171e8545260218096815710c405550dd873e2a7a85ac2e304394286027805100aa2e924c9c4a1216900ee01d89928e27111426f835b09e60f6c3894e438096119a621c31f05620ba2558ce431562310a764c0e301ce125a721c1651885376e6ed850b1b2902e605c80609c670a0c1214e319c420c3c7644db386ae13ca6d8d0a1210136ae68a8db11c6214347214d159a2a36ac2838db29a2b142c2848e32994b30a465281611969) (q (ReplayFast.packedGroup 6 0x1d3661a824919f11d2e532887301fe254a3a3c8fb1eb91d163a28ce30806309a3a2c40507fe30923a1c41b098e0ea421f473f895a3dca089c04b02251cf61ff8fac8e773c3c21e473981fa03ec427473786260c5c4d840ef81de054a39ac9e714620c3c533471d947627cc1878a748bab06a48e142718fba3e642c085791d7e153c2e485cf0b2e41c4817827109b23a2c25d819f09363ebc4cd82131f3d09c63ee85790a9e3afc2c085c920e240bc2d585990b2e09c42a1828b093e3e6426c871d1d1612ec0cf849b0a6e0bf439a86870e4e17544e78a591af6289a39aca530e6a227c54d47358baa1cd409f872e8e6b26a48528a108e673e6455447318b021a9e06a869b8082019a138c5811ea209c232ad0b70caa38b41d38c0a8cab0eb41d08bfc84e334442e741bf876e38d20b4cff7037d04fe3478f1281770ac4187903a8047008c13880bb0f2204fc05d802302d219543b341698d4e0c1439882e5246e02ec34d816900451cc609f873105fe1edc18387370e6a1eaa398c13f04e21a6c01187810ee61df41818730827f1ccc09f80bb00460bfc28b87be827f04fc399c0bb04e21e4a194c2911c6104fe09f82e50d4e1a6c1828023017648dc0b4c517065104fe05d8271027e1d643c583070e9904fe07a82e50d4e007c009815d0276042c0868795090a48dc0118169027e0c143ae41698b4606a40b446a781761db2194c07300ea05f43a68bc3193502ee05d8307017609c401185a306121d5418187730eea0ca43c482290e2a3bec710877086531a9c01140bb8d3609c401180bb0efa0ca4398c7330e7e1cc43ba46a7a46e1a9a398c6550b7a06a41718cac86531a6c05d865500460bfc39883290e851cd6011869b05fe0ca632a877d00e601d419487350f610ca632a80a7014a0ca468b877d00e601d418787990e6b11ec2ed47318e72326c17f87ab0e6a48dc18287d304521d7209fc7d30f9e1f1c3c287aa8177416c05d873b0ea204fc18282ff0046168c37e86e70eba1f4c3e787c70fa241643d5413f8d36416c05d873b0ea20bfc01185a300f201d41828731027e23c43b187610f3a1d6a09fc13f00ee01d43f487af0f6a04ec0d48d12827f01cc03a807f027e1cf43de81a9027630ea09fc07300ee04fc0d48c4e8e7b01fc03c807307b606a462c47318e8a1cdc3a3873d0e961cc426f83db04523f323cec13b03520f6c68c478584521e9239ac73500451d4617f80230b4601e403b8f650a7a1f342a185ad1da2008c28987bb06261f4239dc0bb04e2008c353c5130f0902ee82d82710d36007c00992370176042c3ce40bb817648dc82d869b060a1d443d4873d0e960f6c03b8079060a1cc491b874b05fe1cdc11480230b46026c009838900ce1cec5ef86ff078a0efc35347a985fe1a6c03c80750f5223c43b1875b07b604ec68c81a90eb91ea617f869b00f201cc3d487b500fe1f643de83db18b206a43d547d98d3601cc03a813b045230ec0d487d28f6b1ebc11487ec8f530bfc03b80750f4a1ebc09d8d1303521f1a3d2c07900e601dc03a807f18d231041ed813b0f791d4617f807300ee1d143f4876100fe04fc62781a90f9d02ee91b905b04e21a6c00f8013021a1e7417f830501761d143b0813f193502ee34d827120b6004c00f810d0f3a0bfc052807900ee02ec39b873d0e961cc41ed8229198e34ec090811b1a0102ee17f869b00e601d464d87a501761ff43f687bd0ec603ec03f813b182102ee17f80bb0ea11e763c087330ef21e241ed87a48bb7312465242718f3a03e401182710026007c15e815d021624d401185db0a2620023d2c07900e601d465887a91a320594623479d80461a6c3ce8743060601cc03a817d01ea120426c904f0f711e76490802284e30af4009801f02221ed434d807300ea05f439f80230b461e943ce8eaf0dfe3adc38d87050d720aa475282710f311f360118513104d1ed6011869b057a004c00f811100e601d40be873f0b461bfc75b871b0d7216441548ea5058a0774282835308c21e623d2c0230d361e923d4c07900e601d46588ca08f4b0af4009801f022201cc03a817d0e7e24d21c4c37907111e7623d87f68bb73f442ed479586fe01623c9c0230f23145c3c5476d80461d6428988228ecf145c40a475f852248ba34dc69b10061d6628b80228ea30f6c478469b834e008c34d8581051648bc39ac5130fa11a6e82d80a5013606dc1848303246e1cd434d81a70046168c3a886870fce221c3e787ab0fa61d743ba83db045235fc72b8fcc8ea317cc0114735814a026c18381b68d93424c839469b8d3632ac83b849f034e202c3ce87cd0d8f36c4751469b814a026c0de46558efa007c0098e3c893b20743be87ff08ea029404d801f00261f5c0de81af1c7a01cc03a817d196a03ec3a7432f87b6460c24442e786b61f92011c02301524842131c5a51dbd07c62d3901880d30c4c768402384c60bfc05380a50042081419480230f821eac1708e830f8612746ed402384c6008c02f8809014e029417f832900420814054807900ee01d41708e83044219540f8832f0b9641c417384bd0aca36ac0348da9090e04fc3b046558caa41443ca4655893a0c3c3d4462b9a8e049c681458d8246333a131c02304c6202224ec313062e1e4a197cd270a163482131c32f0152029c052801f0042046c2c6900d0606) (ReplayFast.packedGroup 6 0x209a57bc32b1bc12afe85c8674956b16bc6754ab187a63cf41e84a9b8272126a54ac1ad0d8d299e240907294c703ec66e4a59a02e170a528c5491cbd29260d4921e947715248e147e38b4e1f8a50bc5a50a2a285a518c5a50f9d288e8c58686942f13747488db2937f0a1c11149b18b4a3aca1d3c3a71c6926a60f1908c933715242a58b5892b32d742a28b5a8c5718ac5f2495780fe398c12a493589c63fd400d492187da4534227810d0096010c844491b88f62bba481c53f0a7223c614185628deb152437a48eb8906238e23d8a9491bb455c2c0481382ee06ea3a6c8130e9a30da468c23903b523366978cfb024e2f32142c2850409222618791a88c6b04ec0d4830f1d9a18d485346c387b61b0c295488781f2443a427cec105b520c62d8882d8b463c2a27ac5a90dfa174436e866d0b1e13d2414c61f0b363eba413c4811f75208e2d49198903f16a48a3481b88fa3eea40ccf350a7d205622383ed229a11b2245c3750a090bae73b87270cf21afc24582ea8f9b10a43e6415382a605640cf8494902701ec3a68cf7049a33fa407c017004a0432405c0a11ec5200e012802922863c741c6480192be1ff64ab835b12b11fde60285e88cfb0c3c18f8a588a5b14b433e82e882ab038c0aa4091819e010c04847ef9ef60e623f6d12f13751fae720897e86970d2c28d85190a2a2d4a37dc4350df51576014823b04820a0c2ae47e987da3d923f3c4eb0c3d1f7e2a685e6853b0a748c947db8fb6265c7da836b22411f6656c8ebb1d951f4e2a88f568fa30e0423647cf83523aca2c4c5891fcd1f361a183fa8f8f009c00c810a8f7f1efc07d80fd10951efe44480f912ed1eee3dd847b09022b9202dc07900b60a1c8bc47bd80f210a481646138c2631cc631824718d91eee58d847515d91ede2508b188643064c19047b5a3961ed4646813117411ed6095812517250e9e1d383b918051eae5b1913a8f3b01ac13282491da91bd628884dd0de91d9e68287668f330aa41be473d9e5e0afa362c37308dd198e2a18dc886a33e7c1a846238452310a25dcfbb062e1c3c72e868f0a862c5a0d2c1a50975187e1f6853e85130a24818405780ae44ca309c6131b86092c6c14613849a09246be45f181923db21a5cab50a26144455e433f8ab6158c215853e85bf028410240c588e6297a005c00b05bd014e01883b9067d002e00580530f32031461441c7869611b20cdc42b04fa1eba08bc4e30a05002e08b8c23038e066c607800b1826049c70a821116f1002e00582df96f2066c16f45658a6e38ca13cc53707f509b613c8204822f009c1ce8025016610bc1028116818b002c062420185ae080212bc5dd0b41066e0298ee880e306143db40538aca2de4029839f0be201c461140539852309c029841d1856068c6078199018b04a460940718162027c1cb801900cd014e6138053018a032430940538be2308c613856516f2002c609861f079230b46108c29098e01c42f88c23084e309c0cd8c1700a605fc0578c250e8a0cf421d86ad0d561aa434a86a10d3e37f41f0826d04ce30542938c191836072c12b823c8c3f17c461180b1073501c603887aa8be3066c0e3429585ae43aa0d0c0270239066e0bf819b1826002c0c98199032e2de46088c2b183e01b460e820d041230b460d8c15018609a40178c27078a17c20cdc29502fe049c6078c1d0342066c0d1820d183e30446158c2d183601b430f8c27009e0f1420e8e7c8c3f049c60781a31856131461346139826002c5bc45f1883a184a2b2cc2905be04cc0ca8c12852b0a545bc434f8a760d3a1cac42f07390e2e06b8e6e8647106419e83e08017002c14ac2111839002e0058c28838f0e5460b40db8ade1cf2005cc270be2045c60b8c2d0046034c02b800b184610bc06d8c19038e02d473781970326303c60f8c110c3e0b5c19185270ba615920e3c117182e30b413e8c1b019615bc3ce81c704da308460a838b0072091c14a866303cd17c66148041185a034c03383c9184e002c6114117985e30b42848c1681b710bc069805700ee1b141418c1f016a39bc13981990326303c61582d701b6045c31185f1218a1ed23dbc41d11d51ed63ce8c148f5f015c06a80b48307060c134869e84df01bc13786168f57109c6124347868e402a1cac50b18590cfe06280608017008c06987ab00ae106c02a839500160cfc61287af0856142c60b8287016a05fc0cc81971856307c2608e7d0f6d0e561ca87af8a0e30ba1cac7ab08360e5401180d30f56015c20d869d0d5a1eec3da8c1b0f5e1ec23ddc69d0d5a1eac20d8431185613043d887b798361ed610c8c1c8f63032c2b7843e8f5f13046158199016a0a1c2858c168f570ea461447a9850610ac29b83f50052090e121830104790a5612382948f4b10a41a7479d842e30723ccc11b181d0e9e1d38bfb075a38aa1d3c3a1074e30223c9c06307a51e4623d848115ed1e2e158903a8f1329f42398a628f0b2ac464e47758eea1e046378c6a8f032824545830f14911dd689a8c6f0ee71dcc4e0831f14311dce18b831313651dc646888cd11ba0c3c471476d839208923b3cd4b176a04ac6764763a26a31aa3b0d1350ebb1d741898737062e29423aec9b908e61d6e4df831f142d1d665338a8508e62a423aac925123611cc4814751825604c40998c888e9b1d3412582471871))) (q (q (ReplayFast.packedGroup 6 0x289e3638bb1093e284609c90e8939f168c493413f852204fa4dbc7f7155119f64e789b7139e19f450849cf944e0c3c90789ce824f342c5f981271aa91eae03f87aa8e9b15343a687de8fef403463e44b5896a1fda54dc3d5153531f6550883b154d1236845848c98f708a47de474d995a1d3263bc30f19e92ade67c8468955b2adc2408aac9803111c7ec8ea709523e0214fc2291f190a6607987d10055056e14c829f01690016002815a8807121c60043ff880631ec20083ff18ed31ee6f2840518f5100e63e8df30806379a0adc5e90546056a5e9c2ab17a5351e1108d4704391a9e11086a70439351e06a8066937f09f44df4d458162157a6a0c0d1012934ee03f8c5a8fbb0bc43a645298fba14a2611c7dd18451c063ee8700986b1f7461a4c218fba308260fc7dd183d07363ee81cc93371f744cd4b618fba2d8246ec7dd11b905ae3ee816a90331f7440c47bd8fba1ef2401c7dd1005349e3ee8fb08fa71f743e943478fba0d1a691c7dd1df90a263ee82889a431f747da40eb8fba03aa055c7dd01551f6e3ee87da93431f744d04d198fba44ca68bc7dd240534563ee91b69a271f748814d0f8fba3c72684c7dd22c10dae3ee836a9a0b1f748194d018fba3eaa67fc7dd1d0d33f63ee8e88816b1f7405a402b8fba00aa67cc7dd1ca933de2a682350e9a179264bc7dd23b522fe5b188be8fd312a475391df09311cb675c8adc850315341f687e9216608fc2ca82810fbd19262a684a91912325c32485971b7a1cb47534cf5835203e4856420b8522082a676c2290a5933ae2cc859d05661f7c7508dbc99bb127c268471f89a213641f180cf0e3e011c00c864c998f0c3c7a44cb783c613d2658c30f1d6932be849882c85371f7439f829a995b0a0411f8ca921fd1d367b2874d1b7932ae1ed8fe49953165c913848f1ed1329e1848876994b16bc4164ca186b630fa64ec35b20a9022604484109937025c83f804308d9326604b907f008a045a149c7dd183e0a4c0154c978952166c2ca84950a663222647c7dd1e69323625484d0991312a42f24c87a2da462c3794325864a15642f3468ba1ae1a2c8b6474d89d23dd2331c2270cc5183e5c8900321d105d60c98171036d024604881750216043c073867484570bec0ab4081806a092c0e280810c1e08aa00ec51d0039104e20988cf02561d3263cd0cf0b9131ce0ee8f9e98df167c2364c6d8b521c6a635c1f71f3d1f7685487dc966b0c3c59a8e2098d32b64631c66d1b11316626e86e0989f0d4c7b34c4d86f23d9a623c5af1883145c41644f389ba1444279499588e6265261fc5a5210d30f64ac8e22987714e429f8283207130e62e485950a0130de2cb8fa28a53039423281cc87b314a41ec4c3580ea448a400c80112e60d544b345298a5205940af8c3c985f32040b28d4e985b0f248ec434186820f240518396837f0e940df4c2b9c5e38ec1d08e449853032c614448f891e10a49134c29819234fa613c5a50b4e2c02612c419080210ec7878084984739542364c218b42307e227844d005530765068a8f061e293260dc5e7097910fe20f856d087d306626c819909a1305e271890297cb11947424113a086044c28148699c9e14ea2c6c58d17c9218e2158d8081b7032c1db80da8e0301dc87b42f980da1c02077c19d05f203ba430c86310c221a260ac0110545304e0f1907c982301041c74c0f93b211ec4f84c07888e113c0864c0596ba14445ab4c03961211d45a6499b8bce02ac2f4461780de099430b495993362562600c4211e4e37b25ffc5810822034402347098e12449223fca9f154e11fc58d40478822011c20646c382761b0a5fbc30911312fc605180b1036d2f9e215800c97c7145426e8db297c3119c2378bdf8896042a046c44b01192f764ba859b1f8d08ce11984eb03b52f660ee907c8bb316cc25085d8909f213c19a459386b2164a5ebcc99187d03760d580dc97ab04ec5d840dd88ea03725d8c30f0cee2ec25e9c30f1d892f4650e8ee51ddd2f3e1ba8f669077168c41d4a27a41e289a5e4c0132259171e29185c685d712841754bb388560fca493c13b176522360cb87f690eb0c4c75947398e72223407c897a85d704ec1754851924e214407f89aa90c7218c430c861179221d25e5ce9b02252f2618f8852978f0e7c03041499e0e06a40a44bc5866a1a1c34486670e0e3eca5e1d1eb01f603e44bc4bc1862e0c4c4934bb5a462251a5d9cf471e012ec618790a690c30c4c1878860975f0aac8b44ba5996e295c67a4ba1974235042b58d70974315bc2b48d4480bb06a402e4b9d8b66152c8e24b939322211c0d6894e8f0303fc3c0408d811a042a5c7cccf1a8e04846814b8d9696442c45d4b89a3da0b025c3d09509292e160af921e8f0306b402e47738ee61e025c1c3131979135e8738ead09ad209e18f8ec684e706bc413420184e608023a1c0c90e850fa61f4923896f3107c71f4189804a2de2001c1890005108621090ae833701e40cd40b9805a02e25c0c42b1bd102460ba80908b27169c2c94b7f8b52394a5bdc0bd20092de600a921896c723ac7c441c78682071a5b0c5390a7e10bc87a476d8eda088a5afc5a30b52263a0e6c0490399195614185371f290e9e32a83a716be0ef41da8c0096bf38941e18bf6874f0e9c71347ef8b2a16743f74b5986ea1032413d21f1e1a) (ReplayFast.packedGroup 6 0x8ae0ce822a868b0d145f24b0384f63a020c4c02703112ade2728e328f3b168c613436d88920db219bc5a9066d162605e879c8b07160c2c440578082015a401c18b1e5119460e186508f3316c43cc45f1802e200a0c1c0c7030506160c285f0950f16a47e44a6788363d62520c86f035e2292440c89108e62202515c47b145528260d49080940b360c1fa80b1022a36a2077c59f01de3a9a4eec0b11b11272e82d8d78932b167c22584491a2a0b52391c72308cd264670b85bd1062303a139c73513720c5c39b82731355238e0b5857e8fa3167c1b682b3195a1f4468b48df89520274446c88d0bd11c8e1bd8369195a2ada370c08b1c2d161e2d18d0b0b0d0bb615882ec8117145c04546bd854e1db215dc51316a9022e04589ef0d7a022c15d8723060e424c5938b21130a137c72a86e08577238c15d86bc84bf097c7ff487b86f212da391c08b112e022c4f7808b0e46168c53881a91d660c3c17f8a36894f3fb47f784a71bd60da41fa485d804e0fd2391c8e310ba1c8c15d90b10b0e25b242ec72310ba1c8c43d475d8a2e237a391c51701161c8c3ae46bd81161af44b8c47b15d50f4e1e9847313b1237e28988b090f7022c4c2485d8a3a26023aec08b13dd1d663ac8ced12e11d66239896c8eab2b644f14723910e225a374c51316411b262408b148d7b022c36445318a2e2c82261c379222d12661bc8504839b0dcc20a414b821600ac1b48c228117441c24c808b0296008c14e8c968297238c0a58499039a130a24cc14b0116238c01184ad09860de43ed8f2b22c60a7425b885d016a024c2d784991fa203d42d190730e3638747528b88895b134426c84af0959130e24c8513162912662d78a66840f12c4151414b8116008c8b18e770b0205ac25784d081270ae4193814b05f9022e50288e30932130c0e6808b060616bc2de85a30046081c43d87db002a024c18390730eaa397c2e8866d132a077419582e30eb239749148e78840f238c24c84c3039a022c181848b16b207741ea81f71ae216bc2e2897b0e0a1ba429880fd1bad07360118b9f06f207342cd911d1a41022e5028499060e022c2618499060616bc47185bd0b46008c7eb874710f61f6c4cb80150482024c757872706560b8c3ae85d718ea37142848249049636546ea82071b090f4e23d89dc8117130c24c88e300463fd40458d2109160dd45ac85a307a60f2c10a8e990afe47942a1849f0e461af2261c9910986126446f83070a262d444e5899c9323008c6bc849911be16bc2d18303240228241838513132203d47ec8d909323168c240871b13223f0c52048df950e237c9004a879fae144c6d84a098a261dca24cc499140b370c2bc48df8a2611ec58144998b5e12646b890728987144c504449991c639dc15d8fd71cee237c2d18eaf0e2a1c9c366851309860794485854b07aa127c76582a30931237e240851313f921ee8ff887a91730dcc45c88de90b7144c3c844c38986281454344c390b62d042618a869ba701146e94e778b7a1eec9004e6386f60da468b44ab895605aa4cad1f918d2265272fca0308e6279a72ec30f0e6a11cc5224e57809200aa71fc8dd09a1379e24f86c699db11cc4bf48eb856233b2471c02311d6238c4cb81f709fe166c27285af1bce32b42344de78b7a379a471c51b11d60bfc4714ab380fe38fa475c8eb0a36256a4e5c2a90b46395a475c9cb11d62acc2d1871b231a3a942cd8b1f15b12ace28d89c69397144c28d88eb0b462acc4e582a91caf41ec72ac4432319394e07f877a91d723ac9004b878b2a2e1a721c1dd22b137ae6c18fd889871c5472d8ea3062e130c75940ef895203bc2f44be9a40e2fa41d98dea9383008c6d949b3938227f45048273136531f618b8c7c90b7270442d8eb513f9390624190729c7f03ec0054e3da3ca37f2644c10f001512b625681b700ca2ac25c3c59b09522e1c6444e3b81460a9a71ac3951ea61792719c36f09f938c66e48f4f1c4b155c1f942bb86f2008c15d84670892112c6fe4e1581fa11ec6eb4dfd932e07e40154c7181ce31c215dc2bb0a0137a627284e71959370e54b843109a1073600a83851b861ddc01184fd0b3616540e64de796c641ca6f2c47315992d860118ab107a2028c5b0436b80460dac69084fc92f72dfc4bd40c5818a29aa6e9c08f1de648aa267c1ad099d371e8b380109b87008c28284ff1b830e146904dbf86fe3fc44ba4db98c1a15e2276c4ed01c936ce0b585809b6311ec5734dafa0fe00ec04a8097079e21ec00c83949b5741fc01d83d2958b15e45628bfe9173109c45c4b61884e2d826c8cd91162936a687484291b0536460568ef89b1b13ac29d423f847e14f26c4cfd5218e43a26c1c44722993606638901507a535fe22385a0893329f44c98a78889b113422783f51d5a1262656c109195935f672184689af7008c6bcc4d111ba13620e6c1cd08d935c62408b1c9aaf0f541514d0b81f616220acc0e302b133d621383ce82db0f6c0b64cad820600aa5f9cf051ffa3c4a54ec1dd16fd2846071810c939f06a48b949b7954e238e5f989c7136e238c50f85a31422273c54e4bf397e621da471c8e321bd31f675981a718f92fce4e38a1f0fee19f44db8a5315424074183830912b60ac447681e317e531f68ce84d297e7194c094866894231c5418f8e5b1df63b1c24f8a11214d)) (q (ReplayFast.packedGroup 6 0x3d4444a839a8abb3d542ae83868a8303c40fb82d305fe15042b090ed08d115862ad8c71065630122a0c0f105a607ac0fa8e0708d103c62e780f08a6736246c84477860a0c1c17f8e030b9a165426c880b1b8a3a046494463901e09b21aace8f07490cfe29d827f105e086a101c533040620ca078c2ff065603c472f823f9f3e08fa101cb81067e080c0ed423f847e0c1417f83870eda0b544df8d90847f14d4182876d05aa04247018d4704da17047278d8c81e30bfc19583050ac208fc638855b12b21d8c5bb8e0b08ee33041208dd1148a48241aa84631c2603c452e8ae12382275a231c3a11c3508fe2b0830505fe280c3b682d508c608fc01485408edb0c1417f859d05663024050827717ea21a410e4463865603d423183a48ac30bfc195830518de0424081876d18e215842ad876308ee3484281476d98de040c08483051a8e393c6d4876d00ce17023e6c3430f9a22541fd456198e2029c05485609c073a5426c4c6f98de0b52700c99508d9089641782248df72b6c4598b53123a2a240d482910df5378e2ad8de29ae31bf436e8f608abb0e342ca855c815b0cac0564541847e13a42a04c959066302429d8277192530f653f87669857442470f4c058ec611da417ce73082914d62e7882e80ef323c29a80771b5127762c58fcb13ba43e2417c2ff08fe20ba0e8c0b30146371415381d104352b7e56f8a2897f30f447bd8e9322e12fb6638832b17d92fd635b91f7043920ce3b686b7192a0a1c10d42638ec6392c602826316b518ae1d1862a905f0cac1d18ddc8ac3158403b832b10561da43e08833105e1d8c7fd4adf94ba275c47a90c115bd2a167118e1307662fd2525ca4b149d29165828d71145d0e9652283a51c020edc7064a459c22380c70c4a0383ee045a4dfc4e90abb15741f547ed948a2a141878a028edb028405185628a6b156c6478535014e2fe238ec4e91a1d1ade13e82a68b8326fc2b18e3b0ed90e8e1d1871c875f1d8c76843a38fda0c7c8978a14837f06fc1d783a31c5a0ea471441bf985606fc71583ab1c4d0e8e1da83a31c6d11de1a58c3c88c71dcc3b1873508ee14841ac84630d6e1ae436e870d1f6e1702743ce871d122c02725cc710ec6392a74dca4716a62a248f38b569d23461458344778ec611dc39a4e8b856609b6112826d0441392e5238a07169e0ac47254e8986aa0d6456d4e8786ae0d645634e858ed208a43e04e4b948e40ec48e4a939c962a4a5accb5909b130168e38ed08f8731c42ad87c285770aec6024e7d8ee63c0c3b14e5990163a041124b6783762d9a056c4b301592bee23d87910902396477b8afa950706ac0d48a829cef300c8df8b2a84e71d8c139847b10c21d8c6c3827301f6160a5b3c5a50bde2d9a704c7bb1bb91c8e67c87229c0f166c5ed8cf89b0f1dcc289876296eb323c50943c189660cac6388763174a37845ba8e071b0e13c41e044b986561df425c4e03874238221d2c3ab074a380a6f1cabb1bc5340e0578d030ed91cd639a89b9a3ea26e272fc55b18e22fb63b187c392b2378a1ffc3ff0f732b4c43e44b9a09602a405281bb097218ac5f690530f7241043e14e5da0962ef26efc5a520752b4e51489d715a618d452e40ad9bc202b46ef4e45865606ec7224e55816638ea722c67d0c5538ce28a87728c1b169477a423f872e183474780b3047d343e90285389a0702bc04f82a6992b0a9c9094c9384fe086a2a0c39b19261502606ccbb1fd1302e2d286fd0dba3fe215dc517057502b60568d0e981308ec6e24bfd8a923b425fdc21515612fe62748da91d26158a1f5c3eb0a7d2eae158852d8452152c29643c187822d5a056cbab0a2202b45924bab8a222c5206ec8bb160e2cf452680dd16952e969128b2e924f3b8c372458d8b1a340a1e0c8b31672291c4938a06877b35bc1d68d6287772e940968c9487730ef41dc83c707760f045fc4aaf88f2120c44543c39d1e18347e043bd87720f0c1de83b518150f0e5fe83c31c590ee65fd8aaf076e0ee46064aaf98120efc7224a93957a2a4c21b8aae94af295c5d54e1d8b760d1a2a0ce8f0a8137ee23f8dfa9bff1b945534df19b3e04ac67d4de99bd214242858df09bd336642838da48a8340ac2a04dc5867e14ea6d4c53b0a7a01e46474bfb9c5e38ac1e28bfa8bbf177c2dd4d9180960e326c4c027003204325f7c0a1015e06e25f4cbe917dd2aee55d8aa497df2fbc6fb83ad1bdd343e6878b189b0b3bac5c885e895f3222c57c81ab16d2444a6a5cd4b1af32c6c0d588989ae308a4480459388662b8226fc4df0b25343e8ca8b2c9a1737c46d2850b1bfd112e26c8c191f510016225800487c713641f18c191dad31d626883cb18323b3a1f1c3e309a12e162238c750686126a4b1c7f712c5160e2c18f9a97072e0c5c28f0699db0a1c2f34cad8116447a47fc8ff09b132ae8e78a5e992f028c5584c75888e485c8744b4186e62d02638c08b1949309e1ad8caa9847077407a90cc981f06a42f8464d8c9a00425f2c105020234825accc19036d2d560fb848a8487090c17e4b519dd22e440ca84d49683119c20687a509a129062708a869153064c0b548719f8e1e546f490cc8be321c40d788a88bdf29040d4915f14f910fe2d485ee8197032c21f4021804217c21a7c429069d299e0648a66956f2adc68740ef8b3203ba593c46518e1) (ReplayFast.packedGroup 6 0x1d8c33e8623224a1cbc34785830666146414883668c4731c454689c30c46151c2da8f108b07273450488788a6b31ac09f4367907a15241b345138b4a47021b3c51306ce236a289c3170a690d9e0d4868a827f01dc17082ff0a260c1409f8b5316ba16941b3413f8ec604fc5ab8583124904fe1b385a51d36291c48e8a89027e1cba289c5af00ee0b84623871d1642144c88f43678ec60d9c757871b0ba216cc33886870e4e1b6c33f8ed1224a248c5478a0d149a295459a85091ff11c8e28b86e88e3b0aec416404b80962322311cc71151a270c4748623143519f66388925149e2d745488a0f24120ca2307c1a91079173607d89008b8317040998129174517065db812b19dd16ee43387cf143516361bb87928b07468c54845618b4a2c8a2aec971165515067478ee30a7114d60d487088973336468681211ab10d9e48e836707774594544436796a64064544435591661f3c544434d83521b1a110c5a522e5080e1dd8a57173507d63e988e281e31454855407780ee0bfc1958305060e080c110827703ea03c42c0837706ce15e475f82a5008e01e468b82d503920d341d184b881e308841018077060a0c1c1aa873101e2157213bc1f709fe167416a41f58b9e08841aa8f2d0a6a080c183827703a215740f581f5059216ec5fc427786aa1e741108f2d00ee0c1417f8541182215e401483430e3a150c13b4541860e06ec11082031cba15740f585408abb3a2c16a435584060bfc19585cf06aa11a46f08023132914d611080770e6214d41c3914303ee09b229ac5cf044201dc29a8bc90e623d0c13690670a830b2470e453583ee05cc225435584420d4c17f87630eea0d1e6358c7084ff0d1c16a4221840601dc18282ff06aa08842e5859905aa15e41a6917484c7160420a82a51dda3bcc047801704d9088618382ff06560c1403b84b706aa088413f85810af20d341e7820f04c637821a6c427072a10bc014834d1a1e2a5a13fc8610e6a1d8c23d80fb04fd08862e7822086ab12dc2e78354878308542c0435584420bfc19589b7074a0f041aa840c878326dc1d2832b15ee376428d8e86874b38cc39a877306b20e3a110c20305fe0cac18383a51c0231c403a8073013602943b1874f036e3112101c2ff06560c1c16983c10b9e080c24c8f9f132e31c4136876303a23822101c3070406012c182807705a60f04795808f0b9e0bfc1958221101e09b42c083c903a2083c91682731bba1d1c6ed8c831b9d088610180770782173c1a982ff06561dd411083c90b02083c25ccddb1bc1088610185cf08ca0b4c110826d0b76074a1e0c5cf00ee0b4c101804b08960f02231cf4304d9112e4cb8f2b00ce09b21e0c203060e14cc101804b059601dc08184650782019c04d82a50afa2dd48ff43c184060bfc4db804b05a601dc18283071e5609b40478f4324761b921c7c7630ee642ac2d7848313c1080e03b8307047e080a131c32b1bb5080e183820305a60bfc28285cf04c50e36698850b1aa1098e19582731c11080e03b8307047e0b4c03b8505060a0c1c17f82630b9e080a131c30702120c1403b82d31e56023c08182cb05fe098c2bc85cf0b76153c8b883ca84c7351c0338e4f097209b46d488190052153c7478415074e0fcc3078e44847f112c2c0420398e20cac3b18b670782360c1ea90bb04c503c60fb81f5070e0e341a18bfe80ef0bfc19585cf00ee397a056c1d104d901de18380f100ee07442e7830505fe31ac10180f1060e01dc0e883051cb2136203bc5cf05fe0cac182807718e2156c4ac876316ee09da03bc23f05fe0cac1838c6b04e601dc29a81dd1bba1e7457d8e7680ef0c1c11f82ff18d6362403b804b071e248413980ac847f01dc1a980f105fe0cac1bc87750f860bfc183807706a603c41bc877503760cac11f8b8f054f412c4ca8468847f01dc078837b0596040c23282a680ef173c03b855b05fe2fb203bc4b705fe0cac182807703ba0b4c1d28e7d047e08542a0423f85fe0c1425b8077040707741698e7d0ac101de29a823f01e20c1c03b81d180ca2d6203bc30708c60b2c182830705fe042408184671fda01dc2cd844903a2240c101833f07e515066ee88f723c2333c6ec8dd508b20a444b88b0688ef0424391423f85fe0cac11f8e5e84ef31c43b18eaf0ba21c9c33f903504ed08fe25b82ff060a0c1c11f83a508ee3bb4139853503760cac0ee85411f062e3a2a0c1bb188a377457d8ccf1bb211644454477847e0e9425b82ff065611dc0ee8e7d1c1114d63b682d488ef0c1417f8540874b31bc23681eb03ea381a11fc4b705fe0cac07a823f1c121cd43b1827f08e61d843f6423f85a603c417f8305060e119c0dd80e10b3611243b38065047e0e541e5407780ee325213fc7351b0e160c3b1423f847e14ec13f821c854f16ec2d084eb00ed09de638892518e22d6c5278a912182283a11fc277054d03c617f832b0a6a03c433e83a5047e378c7b7830505fe11dc2e685970b3211a416a81f50ab911de1698476847f0e9417f80f10cfa0c144db81f7047e31c455c8abb11de273451284e111d51586195858d1a063ba21d2c5cf0749150616a859d056632521d2c2ff01e212dc4db40f185fe0c1418380f105a607dc0fa8541074a0e1c1c6802706860e8c195811d0b1a3bb4208432d865a0e6a1d2c2ff060e14d41d1832b074a))))) (q (q (q (ReplayFast.packedGroup 6 0x3142ca8d85012a0b841a382ff0eda3e7c27f84e7053a08f4282875b058e1eec0dd838f196a316c6958d3d148a092c33e42c78b2a1cfc163833104061eb44e0433183a21cc2163c88d095e06dc04d88dc843f0b441708347043e0254163879d0eb60cc417f84ac894f20f445b878711650cc617f834705c22cac04a821f058e0d1c170875b0f3a1d8c253809d01890b1e1708347043e025417f875b058e1eec595838f03762da439a42c783ee3e7c062860f0662008c10f82c68eb723a44398a5d15662992163c0c503ee14141a9834705c20bfc16384ff0b3616545c3819d15da03cc65d87db117d0cc610f82e1068e0cc43dd81bb0c6b35e46b94331843e025417083308c1f2e447758ee90bd602bc6a24331868e2cac06281f705fe0d1c27f8595170e06741988aed0b4e0c3210fc2d1043d12b639b8b2a86cf06ec1b3415981ea056431184ad0a2215864598a89140e2ce431a8a46895b0cc4253c75b0b4a1cd4151c1a91131087e06287750ac2183c17f821f1faa12a425382a2843f0b8406287750ac2087c256834a8ec7069c39a45618eea1582363c511164515861708347012a1b1c59582e1068e15842888a890ec62472363c1bb0f161b1c570892311762e3403f8c5c8f1706ec2d285ef16d5183e062860f05fe3002307c0c50eea0b84307834b08d2166c0e884d1095e2d82307c2e1043f0d1c5958775012a183c3c54095959235047768095012e087c05080170409183e2d280c5068e0b8417f90cf033a0c34198c8e910e6297453d8a1b027601fc625430d8c1e3abc39a830d0de60cc4832478b85c20d1c54482ff0eb51dd60fb876d89fe166c23447678b4a174437e867f0dba2f8c56f4763871e465a151c9dd0545186630c8e8d0bcd1d6e45981a90eb51d8656d8b39148e281c5a78d8f12391d6e59c88b3148e2f54503474d832e17a22eac11d0ba90d9e1b388e88c1f40643078eb28d8f29cc2e8868f0d8e243a3a3c371140517b611d8ea1015e02cc2ac85ec8e6f0e3c39a45ed983617b2311c8bb149a188c54747358ba23acc34790d711c20c3c46d47258e9e1f043d387d70c6a205a1b3c87314ba0d9c3d5471d91d2238446d883d0c6a2452363c38f21ad19de61f891c8c47283431a8b3c8033006400b85590aae08ec1f9853e8c1b06ec2eac7bb173116ee29d853d09d20fca0cec157033a067c2f443a59ebe17921a3c347074914d67cf8c708a5b17747ba8538875f0ebc5ed452180560fc440c44db853a409a1d2c3a5018a3e6463844b9a2962baa240cc8f005625a429c853f0ab208ea112ca7f044911c63be8534877715248b643af8b3611c21d2c2ff060e16bc1d28a35105a1d7453685a30f9e0c3c4f643a58b5e20b428e86e886ab15343a685e485d736c480d413f9f3203161aa807705c20bfc09f80c503ee3e7c638876309fe136c4cb8505065609041838ac520fe0e941758925117a4824571807f18cd0bae1d782eb10be282c0d48b9c85d70eec15882eb0a5a22da1ddc8db05d620f21d7c9b510ce292c2ea43a598e21d8c4748a8d13862a445d58a1a871f06bc0d488aa86ab441c09f42eb83520cd45d88687027619e444f8c43148a289c58840c5827e0314183823e818b01dc17082ff018a31c43b18355071e2d34175830524110e3e03b82e105fe03146388763071e2d245218a01168a0e941828918874b16943c5438f86aa01dc17082ff018a31c43b181af071e26c4503438f835e0cd43428e5b1d96152c594435580ee0b8417f80c518e22a341aa830511d10d563b189c314360ac46ef8a8885d7293c50781af0cee3882062c30501890ba63f687370eb50b6e06f880284e706bc4d840c7966e29da062c3070a4e01dc17082ff065604fc2b380c504e61d8c5b383550b763abc2e886710cfe0bac15882e909ba16dc16d838f1d6639e445680c70e4a3b44284860c871f06ec54883671da214246ac42eb938646a4500427384e616bc1758d8710590bae2d7832b240236ac42481bb0bde314c2408917114a01fc56a4273865626dc139876316ce188c50b835484e716bc4db838f0b461b1c7c840c5827e03141f68bfe818b01dc170813f05d622e406282ff04e61e741dd83a51806462c2d983af1df21a1c2a18b1723dd0e9603b82e1027e0bfc1d281bb0656355445683af0a8614242bf820d1b4d0e961958e1e818b0bfc03b82e105d622e413980c524010bae17f832b00ee0b844db82eb0ec614841f68b23074a12e2290c07705c211fc29043af8b660eba290c2ff00ee0b844db82eb07760cac3b184b98a2a387a1c7c52122a50bae17f807705c20bac1f6838f074b37ac884438f85d60fb417f807705c226dc0dd832b0e3a14841d28d83102a0a8c1a98b91071e12e21d2c2ff00ee0b844db832b074a30aa38ec1bb065617bc3b98d5485d70bfc03b82e1136e0bac86e8ab485d717bc36387731366404c50c8a7d10de29e41758a8a8d8f120c556467d81f620f2311cad710fa3ad452e40c587a6031442d91f1223e22b21ddcb450c462ce42508b5686ab0eec1aa46238bde281c5ab86c71511160e2d290548a6b323c6bf4367950621ca09fc07705c214d46388b2b0a6a04fc03b82e105fe0d9c43d83050cfa31c44ac87630c46160c14890a322490d9e18383668b07236c48085b50b4e3b421b3c07705c214d417f830518e2) (q (ReplayFast.packedGroup 6 0x14cc65a413f8f3a12b4539411d821a15e482d854d0aa60f8c46f809d0b2e16044548ea6821b1e74079ca73054619f2052c015014a22e4168846f08d23f641c085971b0a03cc0dd847f05ce019c5cc40f3827e1c7a052c015014a0b4436240a5812a0d1c1a580a5180203760dd847f0c69029604a834b068e29cc0528b2b0f161cda052c347012a1fdc539834b014a188c38e829105a233341968d10814b0d1c04a87f714e60d2c07a846908de0cb42cb83531656344433b829116e20c3204ac407002a2d5404a84ff0fde0d1c5aa84b70e6237fa04ac01516aa21c45b18347014a2cac553809501ba0fa41cc8d1114e6243c14880f281bb06ec5958c0d15f1025600a8b55068e21c40528aa703762cac5b18095121e0a4406e83e907323444079cb6f0e6d037606e85a715f1029600a8b5510e22d8c1a382d1191a029439280f2814b03cc03a8073013602943a781b7189103ce27f8ab70b3616546c2819d01e5025643980fb14c901de8ee8ab0802b0c1c17f8095002a01da081c5a50e3103b62a683a50fbd025e8608a38803314fc29c8559204d00568bd8015021a00643dd8347060a06ec07a914906ce243c44c8acf071e34ea00cc01501da00642238a05020604246c180291342119a00ad17b060a03b41a3810d03763f643dd844d1dda025c00a85d4821b03b400c833081db043407680951d060d1c07a830514e6452410f871c821b03b4086917b068e1eec44c8aed19761f8a086c09501da3a0c04a830503760d1c539890f11320e3c567807f01de2b2462840ef823a0b52076c0951d060d1c07680ef021a03d41828b2314e61c741ec87b8821b0d1c07780ed164600641828aed021a2cac0ac8b63070e1fdc8dd8a63088905666d782c6821b29cc576879d094e1bfc10381a901f618ec20440ed821a03d4077812b0fee0d1c04a8e83060a29cc38e85610f720d5c07681dd1ec21b7c31d889903522eb2076c347021a03d407780951d060064182812b0e3a29cc8a48e031d0603d43dc80e1025603b45f883f708c60ffa086c10d0257074414e410d821a04762cf8468821b043407780951d060064095830508de02541e081eb068e419c5e4827f023a2ef42c5835323f6077440581c90af2177c3b085a51ae1043604a82d518de1664159810c82570c1407780951d060d1c0958e8322920562095c0ef068e006404a812b054e07443da412b8fee0d2c3b386fa815b0b546378599056602b4086c5cd0d4d03be182801901de025413b80f5068e3dbc539860f0dfe1c5435c8efb0c3232ec2308353096d03be0fb8f6f012a0d1c13b84ff02e6040c4048d20803304ac04a8019059a0acc15a826d02190066136812b056a0474159859f068e0c14675801901de322c03c83f11a2a00ac7cf917b091a018c306423f9c620d0c7a7401982560acc2cc8095060a17b4136859d068e14ec00c80971d0608fc576426d82560acc2cc809504da1df416482cb18de173473186a685cf027c05184b484db0254741812b05960d1c09582b30b3a16642cf8095060a33ac2f6826d05ce07745918b2b0d8e302a173cc3b0a7631bc2ab800c84db1d1c718412b812a3a0c095834518d61d441698347012a03d413687bb05cd09b640784a91d920436086803d04d904ae1a28305068e0f3407a91490206042423885b9180206ec1b3890f113204ac56743cd9fb20d163a8834518d6025407a83471d061e745918aed0f721bfc65d835b22710d1604a8e8318d61d44182834503ba07ac26d834701ea1c9423b834b0fee1bec27c87b8868b3e641a3875101ea1c94182871d18d645243ad809502060424647830509a612042d08029068a32a43b184d10a72393c2578f530e02351c03283cc89a7040c0848c8f012a134c23b826d1a8e0d2c1078e4f0c25134e014852d0ec6393c11b821d1d02134a3b1cda91c4a14fa3adc21f06cd1d4604a82d503ee07741a38e831f321cd659586c70e69136e1aa84db04951cd61a38c0b164519f675987351839037639b80dc87bf412c1ef44df92022b1c03f888a87bf0f7c3a787c118621e9a222c85f10ce222c45188b711662abc2db82b1088a137a04ac30701290b9e5918acf05ce2bb230cc9e5160a24048608a2e8c1f169c57645dba13e2e9a2e6c205050a33b204ac305012912361a587f7070e2d8c7438e2e812b0b4404a43d995da32ec1ad88990352420a10fc7b903762264095c38f0f5503b644c81a900fe30cc5be812b18b5025617f834705c2087c04a80c501da0b1c1ec87bb037611363ad8acf11320e3c62d8cb500fe17321ecc649066302742548bf1089a1fa424a885d1d590b1e7cc8207047e222a103c75b0352081c5948af312022b1c5178e6107b604ec03f848c849716546de423f9132081e07d800b0e3a01fc56940ed840e04740768468840f0d1c170824b047e2c8c10f8095040e085c0dd8a73071e2b3c3078898840f04fc06282c70efa16048b1816b21f2081a163c34705c229cc44c8acf071e06ec06282c708da165c0ce890f07b201fc62e84f118a90b1e1a382e1027e29cc44c838f037603142c582c70662008c2348e630b2e18641bd84690b2e166c67c800503b6176c10887511715183e487807f00162df40918c32866331746b48acf080235ba163c47f0e622e6214ecc9716b108fe11f821e84970b440fb821f09fe) (ReplayFast.packedGroup 6 0xfcc50f85b304fe408418b89c684ff091c13f43f38b660aac18983f318be175c393872f0cf21a3c12e91f31e2621dc123830911d90fce1f48aa10a86152c55184e31b92089c58f8f4c87d313bc3fb8aa90b660fa450f8a5307ee2a941f981e318be45dc5f943f389de1fdc55485b307d2287c52983f7154a0fcc47643f7862616a45fe43f389de1fdc55483e9143e294c74b89c70a863b2c397825d194d0fa627787f71552294c1f489c7062e0c0447681e31f1d0fa627787f71552294c55285110a92321c13fc30111d9098600a895a84b7077429a42338fb2271a02dc20d0b01012e1b9867509b22d0436284150b3e134460c804b081a05dc18580cf04c2096c67c827f00b608ca1ded12909a10976347866d0cfe2e0a0d1c0792282068c1fc83f3014602c419841a38b0209740d181b307d243848a080791c7a0a841de801506150ef612e81a303660fa4870914100f245ac6fe4351877a2efa12ec4ff212a15e20d1c35109fe450403c81a304b90fae440889886a345042cd84e322ce125a12ec497089e37f20d1c493091e0d442bc909504ba195403c83e909fa0d0c02683eb03460fc446e8215042618aa1f8cd1305f90fae214807902d506ce03c85810af23afc215909509fa13fc006804d07d6124c0d984d487d712ac24b81ed183d0fa67cc914107ea459c21585ea835717c40d58c0f15010f9e026837903f90f8e00a82e284770c0c0e5823b205228b48fd41fd839600540fe425f9e9e097c81343df83c63d821ecc5a922310f3e05e8616879b3dec71a41278b82049a1e0c4130ee10e9685c846a873332cc5dd812319e1071e0e38398871f3a1441543818b5248321bbcba11ade35d42b68d4286db0de40ea84fc83f7166c0fd8cf8859313441648c19008e12f21b3c4e1065d0d3e27085fc86971fbc8ec84fc868f37040ea43458352224203ec1fd1ef201f219fc5a70b5225ca198c7d30af10cb648080ff1079071e3e381c6827704ec65e430d8f8e0db2023c0a307ce011a173c6c5009606d2170c35912c90b7e2d28c9c85b714444d142d5a0ea45b2169ca931696164c55e42d19bca2b020fac40d082a0f5403d8e75219605ba0dac67517be1b12046c3730cea1b1404684148367035c61a4179836606d40bc841100f20f9c0fa42cf99ea1032131d1e504c50b2e770804685930dcc268846708de13643d286ef081d0ade83685c285471a4439041eb802a14d441d82c918e207ac2d18b15112627b40d69173164a3ad4917830f051628d4180904712121d7c59041eb85960a8c0f582ce85030adc14041eb8a6a20ec6388b2513da07ac59085170a6a090641d824083d70aa4324854d03d6443c57480f508d22b9a167c535059b20ec4c042a38a6a20ec16482a313d90b2e41d8535112507ae2cd81ea859314d4163c83b14d90ad61ea82270a7d0ace1ad8460854f110c21f42a38b62168c63e429d802a262214dc015125d0a6603f83db190908de7cc808a83b708dc0ed4293802a2612140c4eb11a109fe2cd834e84ef13a41f5426d986e1722038c0c900e10246021809084c741dc149425f8166305a125c0e309ad015e1b48056848346bc4164225884a0b6a10fcfed18e9086e0ea8500840f02fc61241f782a22e120f5cca90a7107562cd8be508d900ae1c2802a8227039408941d189363f2c24b40058b2e00120e4c0ff234a34920acc47b0b0d055e7cf808a829b2b1c03f8900827f37247e0823b0166003208ec3a7079e1fda086cd211841042605883f481e717842f1829a81e308d41258cf681df08a406ed03b20f217f2022c04504bd03162d882b10bf502b6158884e814b1384361409d80ee134204acf670115005600a82e11d06031200ac2ff0029018e2a285fc802b0c1c0628305002a029404a8347015a027448780dd0f7603bc14083e9093a018c40782d3023a090446782a501e215e4075858d09622844603849681e31fdc299839914fe0e9a031c347013a03bc24e80a5012a03c42c0857900c6154c5fd40f1813a03741a3809501e503be04e80dd012a02940568015068e05642c08579054a15342a9858d011e424206ec0dd01c2027405280151172025405687f7068e2c8c0dd80ef06a630f2077c5a50dfa1b7407840dd813a06ec04a834701de11a40f58597132a17341ef409d814a025400a905b01ba237c04e859717e21604753816b029a3ab206ec2630af22ffc2a687cc815b00540fb8b550706112a052c3050149018e00a83e905aa167c15a8d171916018c1bb8cf4814b0d1c052810d014a02b40ee83470e6902b600a8347015a029459586c702123fbc06e4109812a02b40778109002a0d1c0528b230b4a2cac363890f027e0dcc53980150dee150c20684151dda39cc08e808f043600a40ea80a3067e0fea09fcb2b0d8e37ea056c347014a02b4086411d9dda39cc021821b05be023a056c015023a3004056411d827e1b12056c0ad03d6005404a815703920b4c4ca87d10239072604d80a720461af20abc09f2046340a08ec36d1dd2055c14c40ad814a025400a80ad023a04fe1b988fe823b02b43fb8015044a476470186e481e706ec5b18d4a814b00545aa81f710e22d8c04a834716e603ca04ac305059e02540528015068e047409f81590b0215e410c8553156105660dd87bb16461fdc5398aed071e22641ac80fb1ab6))) (q (q (ReplayFast.packedGroup 6 0x10046cd83432252016c2428d1f02c20604016814101b2037c78d8cfa805b106c02a84c70c6618bc31486af013218fc3a1828d0361001e6ce841b01a634bc6cf8001076a299c35686ab0d3a1a843048007019a31940698d2f21a2330c05b809f010600b40ae8161090a055468f405181a634bc0668c651b3a101453386ad0d3a37e2016c0b7013e43440418421080d002620f83e8800300046ce8da1098a34bc06980d7044500066d080011b32018463280511a5e034c01680091b3500b60698bcd005a032c6ce841d076a3c7c06b8d9301a62f3403580551b3a10741da80b70146027c1fe8405025a365c6c5834304ca0fd429380711de2195c30a909b031633ec8008d1e80e309241328055045a401c0e08d771a46081c1e7818b031e347c0748cfa80a301ac02a8d9d076a014403880cf179a035404d8d9280a3032c6ce841d076a033c5e680d51b2609a41328d951b16014435686ab0d3a18240438ded1b35021e6ce80b7014214dc0968a1d1aee072c7ca8565048a0bec08c8086825b0ff420288630686365a067c05f034e027c1fb40cb9b4a033c03580551b3a10741da80b704d6032c354869f05f2063c1ff409b8ade368a030c0d1019a088a000cd9d1b42107400080611b360d2404d8c65019a03445e68d9304d609940288da51b161ab443186030816061204dcda11b3a107404d86110d5e0144067cd9301ae035469780cf1799026e6d0800100c2366c1a4809b025a2f3406a80d31b2634bc13582651b4a362c431853707fa3a6450e90d11aee330c76481cb1cad04b66ce841d0456364c06b8d2f019f033c0968cc284570ed402886ad040f180c05c411982c2347a067c05f013e0462030cd9d083a027c03086ad0d56180c3508609019e364c06880d701aa3194697840121a20f0208cced91199033e1da8d9d04d209946ca8d8b019e319408c8d9701720d045e64119a1ca3d2c242848702ba08ac68f40cf819a033c5e68d2f025a233408c8cc2830b014c6cb4061876a367405b843b0802319406881851b2500066ce8da1083a0ed40008c65019a03440678d93030a2f340278d9d083a02dc35482f9119a400c68f4051876a06146ce40019b3a368420e83b5016e01ac0008cfb00a2063c34f861d0d521a0c21d83fd0802366c73d8485094500066ce8da1083a0ed405b80a30142026c0008d2f01a60e2c5e68d93005a018430286af030b1ec46d14009979a00b46ce841d076a47f2000c06b1b3a368420e83b50142104c3488185009e00040048bcd01aa364c2128d9b0802081c1f08245049a09242938d771f2a362a212c04f179a01947474413876a367405b86a9087610142008d971b363a3c6cf83c902662f321dacd9d01460e7c6cf83b50752365c7548d98880f330c1fc8d9a87ff347c8018cfa87f305740b08d1f01c643621e0c3c111990fde466812d07833b6466143a78b6e0c5c2a49020867f093c365865a85c71a1c8a842d9802a25ca142c1dd02ad018e270806284bb44ac4d1421b83520cdc7d04205926a33ca0ffc25d0ba107460a88520837b423c41d8bc28357249c1dc417b8426173a056c85f01fe279202dc4931ee90086171805b004202b400a81bd03fe02bc37f8eaf0d7219c439383f90a2224dc4a889771d3a0c5c7598591236a0b62056c2091fbe0084171801500b60fdc4a989a71346449c8e08938804300541fb898700420c0c00a8e4f0b9231e42cb85991afa042c01280e3050a0bf2010c05b00420b8c1fb8211041207fc00a817b03a209b404e81bd0b66081449b8951128606ac18b80ac840b14444a78b930ee61c220e8c01509320b6a0bdc05b0042008c1fb8209002a05ec16d8379043505ee1088021013a0c24171820d042208240bd41bd934a14444ce417b9c9e17242cb846901c2204c0bd832b0782049a057c5a5067d00861fb820d002a00844b085190b02268a010c20d002a1604010842508250086104820d05c600842c08211002a2f744cb8205016602bc0508f9f037a172463c84d10b2e136423384bd02ea07420dec55b1306081414280a1015e02cc0de839b07fe0ddc28c8949035e2572010c20d042208242038015084a104c214857b050e0814014802124360e9a214c01512c625244af892b0af6150c8c88eca884b1464288895e88272664204c51501c9101e1048fde87ff269449b895101ca152c18b8a8485c70054171820907fe16e463085cc87ff005402d89810a2226121fbc01507ed0fe64a78933217e266216dc2db07f10fee00a898687f300544c043f78b7a0b8a1a8c35107ee0ecc1d58bba87ef35841e28bb887d315a421e435f890a12ca1a7cdf50802320213fc23b09fd09862d185d106be20b2119c2a9062e3b12072c26114a603941198aa918e2403455340e5869e2a940728aa70a2e09fc2d785c30e1617dc8b688ed07d22a841f9c1f30a690d3e119873281cb08cc55480e51f322a92072c3e91542039414883f681cb0fa455083f3044e3d3c1198aa90b72138c7cf8f670b96265c4e3834f1a46435410b8d8515b2039433384c91f4d0fce1f48aa107e60fde8f488ec87e70d3c726865b1d4a2b644e3434f87d231cc550427f84662aa42d485430af22a9413f88ed188e2a9c8cd862684ff0fa48f48aa0846708cc2a185490af22a92119c23304fe07741f48aa11f3e2a8c2d4834e84ff) (ReplayFast.packedGroup 6 0x3a687781e3052209542d481cf058a05948cb40e798f641e45d440db89e61b6437986d71cb6152489286f5226e42fc0c8857281b3236c4658901039220f2067c6bb08bd033628b851b1549032e56c89f0817f3e2c19b913c81730cdc0b740ab8b521bfa04fc3fd03d5026e008864c81330de404a40498a46447a001c3791fa20124001409190a20b12044c0ff05e5021e1d980e4810b22dc45183db10f9020659f84fe805b00b426c4071815a24e2016c081005a01c426888dd0b0201cc03c802320b6084c63887f3069e37da041c0230ed21d3c41587f30532205a040c0710af248f471f402d9fbe00b203ec4e50a0500b61f1857900e201f401684d080fb16040388dc309fe0a8473685950b3a09f406b80710bd2154c4cd8199138230d46e582fd0a6a0e3a038c5810542020406b807109c648dc00a84fd070615e40bc836f06622ffc1858197032601f2040c4e300e23fd491b84d50b02005415084fd070615e4152836f1f3209c41988cff126a067c5ff830b00fb14dc1f840718b0206cc91b8fc10a9e30640b5401180fa00441f683af10521f9c29e81d1029e02243e9401180e20bfc00883e500f22a5c2588db280fb0c0403883ed21f607640eb807d0f4a020412b8578810301c41f68ac280fb0bfc008407188220c0418182ca80cf1eec66940619e620dfc3ca81d480bf2f0c644405b9fde0b2202bc0fb01f224b202ad22105b5014e15589a880a30c5c810404195ce11d458a4037806e000201fcdb51c8e143471b403d9b6e142c71c40379da6342a019c3c501c900b621885e32445007e14b81830cc1004e5f3813e801f160410a84fe800f0bfc0874003821e042c073846680033674000802d1a5e000c31880151b3e02446618125000d000e000802d1a5e003c6618f3b0005003e0168d2f179a048c003c11f19f500060078001000737c45e64001805a34bc00981971b2a06646d081931a3e02c40078cfb000e000c6cb8c650002010410a80671b3e368c00a8d77073e0f240928d991bd2330c593801f021e0dcc874800d1b361004201401f806a02c405f815d028a3e1c0408d9b1b160d0c13c4013801e33ec00380031b2e31940168d2f1b3e37c40928bcd19863a546d1839f0792008c02d80131b4202ac6f440139b3202fc2608de90336366c2008e7e801f00b408f8d2e800f364c0018d9718ca02fc035802d1a5e000400a8007044601046cf8da323aa08742b783c91b32015420d800f19f604946618b270026042c087802501c60de468f807d030e091476a82691eb63652009c02d1a5e000c6cb8d9f024a330c1e48d99083601546d1856f00460054632815d02e2347c0c385891b16072c02b914f002630441fe86990011004e27d91150476173c2ae400f8006365c00091d51b26368c2b78d9f001e0de42e785810ab9003e0168d2f032a00040db8c65005a34bc0018d97044600048ea8da300463cdc6618033032a0f246cc841b1b2615bc003815d00120ff408d802500ae3cb2004c0bf0e76020a003c001073e4752001c003076e368a001cc65080a00dc1a98003000e002400780791b36103c19e8361002a114c00f80130ef2044407e8cc2801f0a2c5e6804f080a00dc05f802d1a5e2db402d80531e3e18043028603097e18243578f4b0dda10f40ae82450ace3c94581817f1b2a09bc6838e648013000c5e68c650d2e0142003c003179a364c6328207080a182c35186ad0dda28745bc8245049235dc6d28d8b03961954141823d1b36149c191400398ca101401b8003002600fc01e8d771986368c27880071b262874724860b001e3532003c405006e00b4697805b000e1a541b284591b3d001e20280bf005a34bc30586ad1e9610ec0ae8163097e0c8468f400398ca101401b80bf1b46000c10a8d7709e2001c6d2856900121ab434a86d506ca149423d8d9e800f00b46978da300460004033800300b6319410a8d77000e347c278801500be101401b8b6d0156368403086430d2a438c1b2800f0676114c0f48d9901fa330c7be8d8080c3101405f860b0d5a3d2c21d81631d5e1304312813680b7107c20e8da501563682003cda3004600b469780010326001c20b841f02b605ac35b8da4800f00b469781931b4613c42028037017e016c0038f4b097e182c79286430d2a05c487183651986003c07e81e880b700b46978193002a0d4c000815d037212fc5f0843b221a1ab4661869501f60d92001cda3002a31942028353017e364c10e856f0006347c02d843d0d5618247a5815d17c244342c087bf1985016e20d8419083a36646cd8da10692105402d40038ade008c20280bf005a34bc000806101b62de4220843d1b36369425f8417083a0a246d08d950f7a2fbc141815d0006362a030c405006e02fc35686ab0d2a18247a5808502ba058c12282491986362c08781fd08a613bc1b2402d805a0384661812f1b3d014630280b8805b33ec0948d9e800f10148d68f4a800300045e68d9f1be204c4661809f1db100066cf8001076a367405b809f019a034c6328d2f098e001c6cb8405005a05740b281611986347c1fc81551b36121420c82a321c900b60668c651b3a001c6cb84051b3e034c69784c701aa364c1da80b71e961844357809b0881001e00383411b31001e0668c6500d6034c69780d51b26367c0008d9d016e01446cb800707fa)) (q (ReplayFast.packedGroup 6 0x42cc2ee8fbe82d316e43dd403f85a22b3a01ec03d007d05863c89072821b0044185410582d2176206ac27f040903462488e6e812f16040bd8fde812707dc072408b8656068c90e403d807a14242838dac810b067c67e40838612001203ec0ff02c101ce75b85911fd101ae7cc8c7113e201cc03583530a0a07740028015224e3e646388f6b130d01ce0028015224e3e64638802d15ca08dc4bc8901160a299427f82a909c241ec37f859b0b2a03bc4e4863b145e0c0c0fe80110936222c26f8fdc80d7001400a91271f3231c403e82a900e6394c44c8303121e01ac594407d802a3e64638898680e70aa47298f9918e2165427f889903ba0c0c56c86651df6243c594809714e501ae27080ef147101168b181968057067c17e400986e201f2002c58100d61ddc0028379093238d48ba4005800a00242bc80e5035603543f0400580d61ddc1018005020a04040de8d2109fe14a427e4005837205e4015800502f900ae02280d1207e1412002cf9902f2458c3bb83f500120c0c0028468801300547cc817904061ddc035916307ea06e40398009088e126c7ea818906160bd41c29069021900260bc916304063e643bb83f5072e06e411d807301ca159c7cc81790eee01ac8b183f5005a350400485791d7e02145f4819d042a003c3d7850509ce39b4049802a801314d4045821517d237bc6fb8cd5190240946fa841b185e1004004407380e61df46388082837301ac8b18203037206f60de88088477080c1f1408380ea05f4041420380d617220fbc1d104060d441e283ab21a62e520bccf99002a01840bc830a80d716545cf877709fe36e403580e4831307dc0c4423783ba00548d8897880d7160410a821317d1007e035801e819708dc59185a90e363a947cf81dd019508de595890f01d2078c44c907d060628e20d2cafd034908ce3fe835705c108be0f1906315b108ae2e981d883bf066c0b541d9a01a2c4a00ecb13003a07640b240ef855603ba0eccb0f046e076200ec01d03be0fcc0ef81e9045614748dc82b683bf2c4c0b2d00d16210076589900d003a2c42096cdc9044e3e7c0ee8e64801b138c7b38ff50019032639e8e4c803b2c4c11981e9120a04b400e8a7918e227dc29380c8825b14d40ee812d18e1032628b806b0b620a4400e880d05ca327c2fa90bd0b8629642bb81df04ea0c54382870f083e196434790d70192186c32b822f04a20594181889c825b08ec4de91b9025908ee28b8c9e846740340f4823b047a08cc48a8b39147e29ec0f18291198e27ea11ed00d03d208ec1198905003a08aa119c2330a6a08cc51f82ab093245a4579423383ba08cc48a8a3f14f60a4419f822d167508ee0f48a2117b2403455585350fed08ce29a81dd03da08cc130422d83da138c1168f668467022c04a84e3045b00641ba80128457145c41889f683d300544be41d9a37220b2018c0311f0907161df80e4838325fc8f681c482b716a448f40db80d6036a037c96b109a01fc465406d83820392035c15b0e0a01b4035806f0b62145c2e1406f80d607643e580150ede0c047e9875680d71e6c0ad87270e0a07a403687cb0b7a16c42e1806b062e3b2c2a1850900de372472783e3000101be036815b0e0a16c42e1867110721424530806e80d701b40ad870503d220e4115806b1f322092035c1d9060207a4116806b1f321daa116c1e91f3208b2035c06d02b61c142d885c300d6055a115c06d02b61c1441c81e9002a20844c291e90a6a1d94035c1dd00d501be00a878280d701ac037823a83fb450404d41e998e201b20adc5f300db1f2c119815b00da00543a9406d82b607a4119806d00d606a407c81670c723a9482e875682b700543bf81e9035207f4036806b01f2059c31c863b1d4a1a3482e82c50f3e056c35241fd845607a4036806b00de06a407c81fd04a6059c31c8ea520ba1e8c01687a084773ccc56c423380da01bc18282331f3a1dfa119c3010f6508b600a878e845700543bf41e98e8207a4403422385220e9a103c0fd046507f6035806f03f907a600a877f0606081c3fa81e906061eca0f4c1e9043b03d463c42078efe03f40f487b283fb09448d990d683d33f147cb41d9802a1ecc3bf806d00de3e720ebc015129507565c4897e810b1e14042887910fa22ac2198df283a3176c1cc41cb87c606ec6a78d79107617ba0e4c53b176614fa0e2c2bf12fd06f60118ca480cf06f4033405780ae215407e883e83831b948ec83b8837334144cd41b3905a098485841b19d22145c8f1419b895e1d343d6419781d602d42f3827b0af9040e2d285d1020619b42c7419581fa0bca0c9cc4d18e1057e65e815f1e0d064613281c5202106260c4830a831f16042e782190139062e12f8534830f1c6c0c2cea50e0e2b6414285c28307168c0c0c71b02ff14d47528cb882f30c341bf809b081904de28f8137224905be3bb8d1882c73c641ef416197ae3bfa04dc09b1b8d03ce25780f282b709347d241558cb237241138e4c828b16c4457831703ba05120a7cbd91f3d05160ab85f4828303fc88d8e4305e504fe2d4871b05e63a941a98eb1058904de26e85490e4e1ca439586d90dc617dc279850f074215c2097c5b70a920c5c16a412d8a2e04962e187050e1619642fb81239c9a198c8b6411b86da006a08cd0fd056a1be2088c71520921b3424f8d570a55) (ReplayFast.packedGroup 6 0x544a6886d1b9a297c626853501ca077423e8749137905e60bc8b0a82f72d7c38b4179962205840b28c711f322c4c2718179189a039440d870d0da63cc423e888f099e2b2a0bcc16518e23e6458985ad02f205ec43f888282f73e6400a8b5f1b9a2bd475a417998e2005442281ad16be05944988f9922e62c4a0b2cb0f14d200544be817902fa223c0d6819d162600740bd8164833b16a40d6804710ea26ba0bec179002a25fc44d85a901f2073c0ea417982f205f444381e882fb05e400a8931137a27d44fc85a902f906266388b1082fb082c18088d682f710e423e85c682f3216400a884510da228402388a1002a211443685a91136007421c86ce82d303e407e88828133148c04c416190762c3204cc09901c9048e5868097161d044e1d18ed081e7122c7fa837509c6374c20a405580aa0b1a024c04901c9015602a8c711f3220ec2d885a30a623c2a02ac0550b6216f408982bb0b861c1400a80f2822720ec02a88b50b6200544ce82a901e61c142e18d7b17d62d1a079c0551076267445a866720b9033600a899c80ab0c5c2d885bd002a033402891d10a861a2438386731d861424530857900a903361458015062e033441d858111623b744c240d997e615ac62f40cd8a2e294205ac2ef0ff64442056c5a50ba219b475786711dfe0c5c7e781211d65020607c83d8808f16a48e0403f89c203ba00cc85301fe24a2006cc710196003400c8015007e3e64023403f801a0064065883b235e00fc7cc8081015a11cc3c48aff110a27fc148830111f90206006883b203500fe065800d003200547cc803f008f20ec4bf8ae513fa2d0c45280ff0a2e42f201fc5bd007e011c3ae8dcd0361011e01f883b235e0ada01fc83b12e625044998b93129e11cc8aa400d8a6a077490080b5001a08e4065800b09c6114430f81ed03d500362de80191f320054271800b246e00fc6e48f4f0aae3e7c04084fd228207741a983011a2616bc2d08c21088638c400691090b8a1c1435980cd08b60674091403f9f3e077400a8f99007e00642de91090b5e3104023403f8b5e032c11a85bd0032138c2d1853503ba13f47fa835320e623ec01f811907d5033e0fc853481970c0c00c883b019646bc0b040cb8a6a48040ee80b580320054515907d0eb102b60568517168502b62de847303623292023cb7f1309006600c8309015a311c05a8047195d02d602386e918e2011c6468157045a12e406440ad86060062023c00b0e7e31c48228046803320ec00c82ea808f15340ef857c803300646388015015a002c271802d191a311c8498985008e17a424f84b90b8a1c1405a8af113f2474c0b440b58972171438286bf0d6602d41ea840d06a6436c57540b59ee22baa023cc71015a00b4552801901960054185800b064a138c089804720b616f419382f1016a09dc6e483c30bc6135406983e30f7e3342056cbcf003307ac0ee80150196006405681b3002a00b428b8984815b20ec63881eb03ba00542d188c7129e211c4b3895705160a448238984803307ac0ee85a3019e036400c85b1015903660f581dd18d220ec4f640cf907607ac0ee85a3019e3dac4ef40cf83d607742d1802d019e09842df871b030a145c4f140cf953a07aa066ca5f1956116a065c00b18e2032c3ef90450a9a03cc2f240cb87e600542de824103620ce4910400b819601f400580150b5603340168c4113090336065800b02fa16ac41680151f324882065c00b02f503260668e168017002c0bc847b0196002a056c53503ba061c00cd11b10ad002e0be81891f3e16e403e8c8d019e05f40c4802d139205e400a912703ba07cc0058f67045a0d4c11f8303044e1ad412e80ad065a1d2c15480c8801701f40c480cf0b7207cc646817d139205e400a85951ece3f841a9801906062f2c64c889901fe002c84e80d8819f06242ca8ff500fa06240be85b9191a27240bc8b6301fa3e7c0ee8c4f019d06262dc807d191a27242d589f118b22c8a0bec5b918e200544c385b918e227c42dc8c7100fa32344e48015224e0aa40c441798b722bb40be807d02f200b400a85b9224e16ac6388a5f0a6a0774091871b1d4a145c3aa8984833b3fd406641238b861c1438586590bee09844608123130905f60bc8595222905e603e8c8d002a16e489385ab02f227244bc89e5227e2c020bccc710b5620b42dc8f99036105a633386b308b6451456c407d80fa05a4065c0150b72449c7c9407d802a16e4893807d033a05e40be80cb16522c6c2dc85450b2a2c8c7fa80e50872146482b40cb819605f40cf807d033a05e40bd85b9165216e41548787121e2ba45fb417d833e01f40ce817b0b7216540d18ae5160e05f40088b01145e06e46098900837316e400a912717ee32c452f41a382f645fc0cf419d833a067e2dc89f0833b05ec15485b902d20054893859515da2b3c0cf835306b62c8c0ce84570a021c6c0ee865e833f0aa48b7419d959e0d4c1ad8b231ece062683d8b2882fb08dc27f407d8b7205ec0b4807d02fa06244e48aed13e22c8c54386650d62117407f8899061246aa0c4c4dd09c22d3a0bec07d0b7227240bd81690b2a13fc27e823706a6116c35889f114822ca203ec07d0b723e6459540cb8b722bb203ec5b915da159c2dc817b02d227c458880cb00fa2262065c5b90612032c539417b8b720fea0bcc5950b2e)))) (q (q (ReplayFast.packedGroup 6 0x32e02d805914e226ec00a894b00c229b40658a6b031e441c0728f3911cd032e02c8a71137616d42e980151296031c0308a6d0b4a17443368add11ce3a5c2a18113209200448c440c780b229c404089bb00c229b452d805b002a252c56e866b0dba0f7c1a9835b2186297a040d10711cd01960f1816280b326ec02d805901ca00544a5806114da45f44738301201a29d41d1813680b300544a5806114da020404e8065137645f402c8b58810329ac0408a5b0086297c00a881f129502060eb805b00c229b43e48511201a26ec2e48a7522fa165c06d82df06a6119c52f406180b640340408a5b002a252c03080c710d6016c04b8a7114de29d42a385a90b6613840b680030196044452f40cb8b5205b400184e10b663fac38a90490dce127c0f2830307aa28541538494818f00544a585a90ba219b482e89ba810300544a580610102031c43581411b7e297a063ca6f0b520c2418188e7142a0aac1d1903a8103016c2dc85c900b50186030886b002a252c181814f142901867cf81dd002a02044a5405b94e620ec53680151296006c8788c710a6a07746268e1514bd016618488e6809732340014043957e1b140e68043009600540da404b80b60dcc030830700b2012a030c37308de0184063883b0191031e08380f500b6031a064c6c92035031e51c904f130d016e181801505cd01366388b28803b261c07c889880370074026801b246a1362026c5bd07c6016c072834b17d1007654f800f0191006e29a805a801f039424186e100b6138c88a805b1ece003c27185bd018e003400d80e5090600542a0801d0a8616bc7cf81dd1ece0d4c016810d0b8a000c38287030d66396c026401d89c63e7c072857f21aa0072026c00d21b62b944c9897a801f016c2718535018e032c0268f4520d6138c072800f17d1032e7b3805a818f016c1f9805b000a31c42718f9f1e62022c02d8c710b7a001491b84e3132e1ddc0b98cf91a26284a04fcf13048e47ca02dc83b00b627b204cc54d0bc9016e2d88e4101c9007610a8be8800729a400a897d00b6007400181af018e078c63f80cb02b1007600181af018e007404c831721021a1472d91250245026600181af097e016c12280c70ba600744fb815b01321524136868b0a320392001c05b018e00740018121013e27dc4fa815b04da039406a85490a321bc43458e5b034e432489b409f8242000c02d80c7003a04a404f821d1dfd04a600e8b31012e088c59941218006007409080971619048602d80c702422bc411189da824327a400e8003018e46843328e5b1d96152409140d5803a056c28c83ba8007000c063805b03c604842d480d5039e0b1407e89da8243016c0f1801d0b92165c26e846908ce03d41a990610589035604f8adc8007016c06381e3057a000c0ae83031466070415586651cb619bc77d816113e9032e15483170cd1031e0ec801c818b16a48d440998b522c4c04c901915ea207c063409991ae23e4103891080a30774282401d80062c4402880d51626032c041801d013227da00ec0d51622007428d883b0006035458980511622032c18185b1010600544c58a79147a0aac18780c5076204843cb40d5962202646388129048a000c02885d301aa2c32094c003061202645888c710ba6014400180d5122501460c48051013320ec588405b80060c244824051961a005458885a300a2016c4a6405180a227e40288b11000604a40a281dd02aa032c04c8261162105560a281dd00a204a4589815505222fcc0acc159135d055658883f311ad051629a8b108253005449840519622033c91b800300a22c4c065853503da05bc00140519622005418b8051131a05fc344833504b6194c094874880a30c5c58885b107e600540b38145118a426402885350d0e150c0ee815482cf2c441f98015052223140bf85350e520774765856b193d004e27185351fea062c7b381ed0025040e0f1810282cb0d4c1ab821f01c905862da831f104e3c042eb822505b9056618180028287138c7a781c906863d9a06ac4e301a904d621a80e4813f0c5c33286671cb61a1c046cea321960cd2034c35901c9016e0c089bc8007059400a809f01ca00742e98069011a016c0f5800302c1023609a8169011a01a48dc8143113a220c23d819e828704d40be8069013e007419c8edd13b504d60348015108a05644b7408d907601a202dc08d00b501a653489e900d2223c0d4809f14760072034c88f035204d404f801d02863b74034815b93ee025c4fc4143813e059400e80151262379c2684069813e00744478edd111e03e4034815b11ad01a604f8135003a441c0b381431142227443685a50b661524180806910c9050e00a809f220e00740a1894d131a06a438483171261059e0f98fde828703e4827910f060226ba09ac09f003a00544518a7b131e3b744fd409f82f22c440ce817b01f246e4241883b034606a46eb8bc51e2e17143cc862d06fa0774382870d055a0abc04f86370bf204d4724818d0286059a0d1d1b914f2067e12d8dd682f700540bc898f2372120c0bd85c4828727140a1419d82f2228c8dc8015090641bc4224179911e05f40f489e91dba07620b2c01502ca05e404b817d033a21144bf898b035a16941158b1322e624c20cec1790456223c4f48b131dba05f64de886d002a221c4a6417982f229dc53d8c7102c2) (q (ReplayFast.packedGroup 6 0x4a4444813680170aac00a88f3001a1384114806b033a01ec00580dc80f70034270807b0006229c03581e304520aac32d867b0dd643cc12782ed17523ef414f80bd027a0c74211407b83c60aac22382c30cf61bac1768a9b053d01ae39690c080bf005401f88f3220e01ea01fc099220e13842938015000a002c893803f02ae01540f680ca807f00142708015055602ec2db803f00be01aa01fc015224e002c01f40bb802a449c00580ef0121017e893814100be11547384099a20e00540ac80cd01aa16a41548099001a0014035915d0191026675e80cc80f7055c0ac80550176056a02fc055221e024201bc015201a060c883900d00b64034016800d03c600dc7cc804d00f6017c4ea833e80f7078c472900906a619ac20a865d00f6347202fc03720b63e64646805f00161cfc0cd90911dc2065a02fc0371f324034026802d001a010c07280f900be0aa428a8fda80bf40340668303003100de806803680b303e4827403782e6403401b8c8d0006403402683db0132077c00580590bca127c24486c10db61cfc016800d002a017c3898fb9018e055202fc4af0046238a02cd00d191a000c026809900160f6c0ef80590e7e0ff4016800d002a150c2aa85e323ae1bac36d8eab17c6039407680231a4e075c159800f220e36bc0a6805e81db0f6c016800d23ae1bac36d83fd1db63ee461381e9018f078c883814081333234001900d005a003400a85790a8615542a9854d009a137426c84d1093e178c2ee832f018e110c0de84ed1afa3404085403787fa00dc076859504b100de2a683fd191a00dc04c85e70fba0d5201bc3fd191a15342ca8dbd0a72393c73d83e3006d03b664680f101da1cfc07941fd82f2078c0bd41f9886603920fbc1f715c90116193807d008907de52f8eb5001d076624f8c1503b1051e0a38002817f06b405f400d801a2c8a00ec00d003901be006806e80e3003403841f3801a35e202fc00d00bd0536006814c83db00344cf41eb801a44aa0f4c00d2429079600682d283bf00344e441d9801a2e920ebc00d178507560068bf6839f00344ac41cd801a1d2a0e4c00d241507060068e66837300343c641b5801a1e9a0d9c00d0e9d06c6006881c83470034402419f801a1ffa0cec00d0fa9064e00687d6831b0034576418b801a2caa0c4c00d13e1061e0068a38830b003458d4183801a261a0c0c00d143505fe0068a8e82fb00344eb417b801a23d20bcc00d12d505ce0068ace82df003452e416d801a2b820b4c00d0fe1059e006887c82c700344554161801a22ea0aec00d1079056e006895282b300344a24157801a24e20aac00d12f1051600689c2828700344f24141801a240209fc00d124504de0068918825300344744125801a2492091c00d0ed104860068a90823700345ae4119801a2b8a089c00d149d041e0068b2e81cf003450740db801a2c2206cc00d1451035600688e0819f003452640cd801a26d2064c00d145d025600689a68123003446d408d801a2832045c00d10e5018600688bc80b700344874055801a232a024c00d1099006e00688988033003442f400f91160036007883b003200340c9801a803301544f64013888e000a007c01b001e20ec0648c71001a010c0098f99020d004e007883b235e1c8c416400f8326003600683f3009100360248013009226440ab81dd001e2dfc00683d2802702342d6800f0b46061a006c08d223e012402d802d001e00344f7815703ba204456c400d8092055c0ee809109c602342d6805b001e00542d1852301ca2f3c00680130286089c030871b027e39940c28291003101860ab81dd0306446c41a40138026003402480cf132e148c072836b011a016c007916b093e055c0ee85ad2236467c790806080270034024815703ba003c00a808a801b0124048808d00b600b400680130606046c24f85ad233e44bc0304091995a0236024808d0a6a07745bf800e811b003448d405b8092003402d800f0306279a02dc05b14bd022e631809080b732b402484e30b5a00b400785a300b6022c0728535179e3d9c0ee835313c6234c4e881250232036442a83031355022e2d6804913c614d446985230225016e00785ad030a0c5c34487290119012641d82ea801f03341f9805b001e07ac0ee808b09c6036c2d680150b4620b4839809506a611ec073400f8116036c02d800d002a003c5e780491309022e65680da80270fcc29180e50606004a02dc0cd002a022c4c285bd125e035402d411b819e098c0f68534819b0054166408b801a20ec045802d019a0b6400a894f126611ec25d408b801a20ec04582d9019a005446c897e81170fcc04540f3846215442dd409195b23c1404840838106046a007c0f3001d022e63884e31f32003c7fa808a822707740924111892a000a086d0e90005041e10f84d909a230640bb8fd908d20ef42cd8f230a71022e7cf83030115039e4b288410232230206dc00d053903560068c710b46262418b901923d2230a065c2b101b902e60d480f90171031e2348fd90886165c02c800281033abc2e8907d0d0e19fc59a40598bd2179c24f854306cd004602c8a71018e01845368015129626ec15480cb14ea3e6453784dd01aa19ac33286dd0dce3bec543808100b616e40f180e7230228540728011008632aa06ac9bb002a252c0308a6d15ba4174473830910d5) (ReplayFast.packedGroup 6 0x22e1d1811080b30074180800d00b20042044c015003a022c0448124811702240948183023a057476e80908113060c00681e3001e010c06e84f480b3006c02c8113015a0332039c5d10cfe1c6c752815f1d65006600a801d00e6058400c804880e700342d2806b83521744347863d21ae02e44c240538022006c518800c803b01ac0068001003a03c40c3818b00a6016a00ec015060606240c1801d221d01c608388270311018e2d4818280c3001c0834051827e05b403f81608097004c0314017839e40d2007c051001e0a4c00b807300a2003c0f5904f0602033a00bc05100e6003c0b08293027e005c0bf400f81e20af4039800f039a022a007c04b01e2208c007404b81e2077403080eb18e6012a030c1d501e20c04025800f00c203fc2d486ff0d7217443368ae90f8a44142c880d906a60acc08a406181e216a404485d10cda003c07f86ff0d7218f40258ae9220a01c42c8835303ea0182038c30100e60292007c08d03ba01c40788073001e012c180814101d204f2046c0f10ff2050a038c0f1057a01cc00785a90192413c38d85d11d4a19fc038830f02be4132025c0150306012c008808d00a2073c2d38eaf0e4e041c7658188811b013406d809f060202340a0409f8192005452f8073001e449c0ff815480e70c0c039408d81b6297c8e4814280e702241d1805100e603c418480f30212027c046410980a203c4044830903120e8c07985a9008e046c09240f38b5205fc0a281210b6a2ff204fc13f010316a40404089809603c2039c0f100a2033c0258181019a011c0894051802a060c084801500a201cc83e91270e2a3bec81e868705560004083809f00b501460a98051031a022400d407380a20654000830100e6005489380db03920c240fb407382120054893800100e6036c0aa811702820c04064830901e5045e039801502aa00b40068051020501ce00a80730305042600a815b14be01ce0ca8051802203c4028830900e60142075c00d03c6016a039c05b06060d4c03981dd03c614140064073a0fa061a028c0eb0212045c1a9805b002a01440c180730035045e084802d001a0d6c075801503ae045c016800d07b2272c0fe4117805a00340248581231606a41714051802a25fc0b18137106e446c028800c821303ac00a91270282003c0aa85d10c7a02e2075c015224e0004180818301d6036c06480f383fe003a075c301030e00540c1904f002a060c07f81d4814b06140c3801b031a041c3c0801080e703fc05f404b802a03ac0eb804b0602006c008821b00b5012e00a80eb03ae01cc02580a50192297c0a4800e81d7063418180a5975e061a039c18d01fa1eec03940638212000a003c007022e03cc078903d0d0e413c0758011035e435c09d40078002062c0318007030a03cc00a8309014a05e402c8166814b0c24026804b07b600540798545210a1b9c1c886fd009216140524063800e01340798015029e25fc09b82290b52018a0a7c05b029e012c02680f3045216a41c8903d1f3a0e042e8865d0dce1a1c33685451cd614bc0b4816f07ba0c4412890d703c2181a0a7c01502b603cc17281ed00aa0ca40ab4007802a060c00380f300b20752003c0f1000e053c079400781e60aac00a800d0a2226a40038c3f209e32841a980f508de0502079c0f30036054e1818186822f00040c540f381e201ac4438091002e0512035c06b002a03ca045d10f028901ae18480ea800701ec8b3800280c301ac206401980c20064023808a822b045c0064083972e33940418ce6810f2e5c673808719bd04260718153021204520a8cd6d1ace121c68d414d830600440c584a500b504760c4800d027603c40f1811d15b101e603c807a827b3e7c006413b8612016a091c0e32201046e08d81210746406208ed1cd0019044600c813b019903ce0c4910f030503c600a818281df261409a817881db03b46b08d6f010e2eea076c0ed013202ac5df40ed977200cc6b140eb802a0072072c01308d10376204800c81a3070408340cb85ee01ea063c013022102f61cf836281770e8407240ab8756039204dc3a901c902661d680e4811f11e4072408588720392041c3c701c901f624284bc8007125c001407b8936000a035c3ed0005019e1f78002808b0544001403f889e000a01bc6d101a100ae04b8082805300040b24017815618ec05c400b8fc211b2003c179196e05ea000c001001500161e581bf01c900068838029002e00dc18180070b7201f400285810432083c0004017806e001c6168098800f00dc1818015002e167c2ce803f0b0200a410c82150b9613fc0158c2d08ce001c033402b86060002014d163017615e200bc0291f32005c87d801522c6160401585c900f500ae152816b017a0c9c01540299f32005c87d8037060600142c0828b054a01ac05e8045010a0bf200bc9970b0200dc18182a5079a005c014820f0432172c000c1f3039606ec000850b1a9100a608e83d11e85005e00b8f990606023c00a80290136104205ec5e50bd20c9c07540bb956206ac07240998b2e119c03e407b8046013400681230372461c0da406b806e005404b8005037206c40c981b5033e44c40d9405f9a86142c696400ba01a002a01fc1d30b99002e0058f990099002e8838099007e003402f82ab00163cfc048400b8132017c00a803f11e6441c01b85670016))) (q (q (ReplayFast.packedGroup 6 0x28cc58c8b1d13d6004401791e680a70e2400184d9162a27ac58e85a5234e014c7684003800600c4233400589a200e4014800500060142031c377187e17ba030c0e30295017e02f8d3e80b7150c2bc80530a9227ba029c01100a6005418b85490a862614003857b05160ccc511898080a70044019cc6d1d4a00cc7e782a90b520c5c7848eb2806716a4388402f85521c9c394872f0cce19cc34782c115323f3a015c0331599000e014836900060e747a984d10921000e1b4846506f6014c02a8009008e034c0ba800302ee00aa001c043021a000c03d81990f7a06dc01780231a1216640ed40098422002202cc2190011015610b800880a70f44028ce9500d900ae0dd802b09a100ce2508ad0803f007c02880ab00662e52028cb9b01323382007c0e5001e0432027d019118501360088fe3068900360068010807700043f5803b010a2c544f584dd045e241c1808309146631dc448403b800227bc59084dd045e24341848301112e03e401d4045802224245928b21025e27b200cc01915dd010620480690b05007600e884a807f00fc5da8954807700444f78a3717a62c6201cc42d073a3cf42248466800f025c0034037831e001a018d0b9000d00be74f80068047172400340218f6e2cb200fcce7000e00bc004802119be007c10b8031079232fc1d28cdb187213c40208ce4803f008466f802f172e007c0e28036803f001c5cb804f0042337c0178023199640345588417085e124457e8ce91966335c2b5801e8043008c665839300720084043403980120844026402f801200bc1088ce7198a00e42858cde807300bc01880090422331410b8cbf0386339c2138c2d19c6336c278833d0072011432386930c8202f40f383fd0e8a091401d4045800e00bc0048211198a085c65f81c319ce4034011850919d20e5421781a11922080466b85811e8100c60048211198a339c2848ce90a1640ac66f402380120864011802f813a020a011c00904322e5c0228009041a33141098cbf004617fc32281c3043232441008cd703a2035c7bf40238046002410c8b97042632fc0178ce7178e00c4043803799b63aa405884911dd20742011c00919ce008c1068cc5042632fc10c8b97016e0304659803709221b447bf8c351922335c65182d7052a037c3258621212d00866738cdf172e0084026c50b198900860618009041232fc0178bc70bfe193c0048209197e339c0108e4f209e0644664404599ca047c022401b80362152025c317125d00de06b8036808b04cc0988cb2807f2f0449e402780362102012c0b3004a009c022803f05720fc412180670195007600e80499312011e8068006805b2604110892e80572fc40cc807c803b004414d801d002a25fc66e834c805331e4003401d952a127c250810d01ca04e407a80b4803727640038a5f002a25b476e900d15dd006652f8aeb13b2011c4b6401780d21dea009c2331001003e0b881ba801b2c544f58b1d0a262c62004c5cf000f0054004800723d20032004c011000e0c040c380610ba600240c185a91d5e1c9c006802d0626005a004c1bd001a003c00384c30012001c23f801303ca0c240f981bb1ad5004e88380068013001c006800f03de07ec4ba4007802a0044006800f0032004c014801b000e00b47d1800901de16a40158135003a04fa015c029001a001c0168061001e00640098fa3001200ac077400980c200a40068007005a00240bc802b82da011c0be400980560184014800d000e00b400d800900a201fc046806e805701840068007005a006c0ae816100920a442d480590ae90026030800d000e00b40048055011a04fa004c029001a001c016800f0032004c00d8c9b16ca01aa003c029000e041c0c18019001e0394014801b0b5217443368ff31cb60064015800d001e03d416281dd00123e7c003800f009a012c0ec890a8057006c029805a8037003400d8f9f0032006c007800d002600ac0318147068e13fa031c0190052006c007800d00260024001401b801e00343bb800f0032039400780190026006c015c07500f1006e00781011bfa003200cc05b003201c403181830ba218f4011800f001a00ac05c801a80e30184038818280c300a403040718316011c0c44059801a150c2a3812d00990066014805b0032060c2d486fd0bee062c003800d001e1bdc1dd8e51039e0464626813480a7060c0c2801b1cd2062a00cc0190052016c003800d001e00b40688303030605cc0c2801b0b5202fc0d680f5099a3f440fc4029801a36fc007401d80d6058200cc0190052049406a8055003a001a014c019030e00a404a808101cd00a600380f1030e0076155800d001e3adc611907c8033061c006800f062606f40c1814d0b5201cc015801a801b0474008808900a60c6418d808b001a16942e8866d00e2016400e800f034605cc02d801b003200540c181e301ee040c4ab82bf06ba00a41478591055a03441eb8e74811703c4008800d06120224056801d060216942e8867f011601c6038910700b60034007801309ee03c2038c011011201c408e8019027e005402a808d808e0242038c09f011a061400685a50e2a396c184800f002611a400e83010496043424f8070813f0044044800d0602033400a80ad03050236180818700220224189801104e6003200cc0190021022600e810680b303c408e80590111) (ReplayFast.packedGroup 5 0x69c39c91c300ad008600289cb0606000c0028007001e002c000832b070e00fc0048e04803b441c0024019800a00044c48003000a001c0578011125e273c421400f801a0014000800f1312004e008897f035e00b2007c037000900360038005802a000c002800d01fa011c00c400d925e011c4c4800d062e0042006c003000a2614008896d0b4e03ec4218309009d0026001808f12d900160018015000a25b42d38015000a011c0048983001a26248c791bd130900364c4804b002100260048047001a0054002830923d2000c0578eaf127e262400888430d0e2922006c3010011002e0018012801300540088005125e000c0058009000a0c5c4b681f11185002e002804880130a4c002c011000a443c8278009060626b2004cf8b10ae02e446a4005861200148878301135a017442b4005a21e011c4f94003805213640028059001e0134002800d00160e6c014802100063584004801c8007001400680550c62002c1cd802900060b940558c571a5234fc6148035049a15bc0048d330ca2099c0c88bd116f6142469c83fd1abe1ea46b24021800a003402a800b073600540148d6f1ac602ec6ae869b0012028469b85810a1a35d42b1855f00223e7c01d401d8a1634d2005c00d000a00c4051869b001500360238005006211a402c84671afa0034001800f004200548ad85810152042c012835f0602002407a8c2d06a60e24014801d00c630fc21585ef00be05442b78044804300340188469000a015402c80f508ce0d4c1c4800f0052000c010802300560c04031801c80570bfc001401d803a2c84032890c804700c4233836908d235f402380030ac6156c47880a7050e0a041f882ff00c1008602c8580801b001402c85810062119c0238afd034a00140048c2d1e8236ec0238afd1e82010c00781a5006211a46be800508ce00548ad810d001230b41c4802b007a008421b800c800b00140018303005e00540e34005800a00c4001846708d20da455883d101620e5418181230af2011c0118afd0b3200c4233800306020bf472a83e7203d001600280c7084e0f4400280c7084e00ba002c00f00ee3d44002402f801e00160148004801f0c0c0014005809a03b2001c0470656001425f802f074612443408003007216cc25f84910736069c00784a10996383c04d81048073001400a83a3002203144c4402f800a12fc017835f01ca038401c832b00220e8c09381af00120e346ac402f800a0cac1d18d52800b001417484d90053000c0288028800b014c002802f000e005400889eb163a25fc0568b1480a7014c00a84d913d625fc0178007162a1374204822f220e241a017c01512fe)) (q (ReplayFast.packedGroup 3 0x240008007001e03f4008803300260e8c00c881f16390066181812a8027004415480011d8a00dc58e400f8006001400380090002297c006c03315dd002e004800500020034003801100662c92004c009001a27b2004c005000e16a400480030002279c02d85b300363b4418189b880130104005800f06a60022007c0050b020164167400b93a60d6c004c195000f00641818003000a0004005893b000e0044004897f035e02bc8268946801700240028007002500260018005000e003c0048021004e0074005923300061f94013401d80060084087801d000a000400780110af216045ff854316a201647478093003e) (ReplayFast.packedGroup 1 0x5400480070016000c52f800500020032005c00b001e002400380fd011e0aa400b400f800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24182 : (runProg 6 (evenMask 217) (s24182,get4 s24182 0) p24182).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h51 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h108 h110 h115 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s24182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4600 u43 43) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u20 20),(R Z5492 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,(R Z6864 u104 104),Z1928,Z1928⟩,⟨Z3352,Z7769,Z3352,Z3352⟩⟩,⟨⟨Z268,(R (R Z5012 u43 43) u107 107),Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5635 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2261 12),(R (R Z6999 u28 28) u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3609⟩,⟨⟨Z473,Z5275,Z473,Z473⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5777,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7232,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3854⟩,⟨⟨(R u7 Z707 7),(R (R Z5384 u43 43) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1756,Z6718,Z1756,Z1756⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z7518 u108 108),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5524,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6893,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3427,Z7795,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z321 71),Z5033,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1221 84),(R (R Z5674 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2404,Z7062,Z2404,Z2404⟩,Z3663⟩,⟨⟨(R u12 Z547 12),Z5309,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1571,(R (R Z5804 u43 43) u107 107),Z1571,Z1571⟩,⟨Z2680,Z7323,Z2680,Z2680⟩,Z3879⟩,⟨⟨(R u71 Z748 71),Z5414,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1819,(R Z6754 u28 28),Z1819,Z1819⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7594 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4347 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4942,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,Z5566,Z1074,Z1074⟩,⟨Z2056,Z6920,Z2056,Z2056⟩,⟨Z3489,Z7841,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z339 7),Z5198,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5708 u43 43) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2459,Z7092,Z2459,Z2459⟩,Z3737⟩,⟨⟨Z621,Z5334,Z621,Z621⟩,⟨(R u65 Z1689 65),Z5839,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2771 u125 125),(R Z7439 u104 104),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4087 u43 43) u107 107)⟩,⟨⟨Z811,(R (R Z5437 u91 91) u96 96),Z811,Z811⟩,⟨Z1835,Z6793,Z1835,Z1835⟩,⟨(R Z3092 u64 64),(R Z7639 u108 108),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4416⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4965 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u94 Z1119 94),(R Z5610 u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2161 u46 46),(R Z6955 u108 108),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3545⟩,⟨⟨(R u65 Z415 65),Z5233,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1435 84),Z5750,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 (R u51 Z2518 51) 57),(R Z7156 u116 116),(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,Z3783⟩,⟨⟨Z654,Z5361,Z654,Z654⟩,⟨Z1734,Z6001,Z1734,Z1734⟩,⟨Z2875,(R Z7469 u104 104),Z2875,Z2875⟩,Z4224⟩,⟨⟨Z881,(R Z5469 u91 91),Z881,Z881⟩,⟨Z1894,Z6832,Z1894,Z1894⟩,⟨Z3256,(R (R Z7739 u28 28) u116 116),Z3256,Z3256⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4616 u43 43) u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z998 84),(R Z5498 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6874 u104 104) u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3373,(R Z7774 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z286,Z5018,Z286,Z286⟩,⟨(R u71 Z1175 71),(R Z5641 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7038,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3616⟩,⟨⟨Z486,(R (R Z5279 u43 43) u107 107),Z486,Z486⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5788,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u51 Z2620 51),Z7258,(R u51 Z2620 51),(R u51 Z2620 51)⟩,Z3861⟩,⟨⟨(R u7 Z719 7),(R (R Z5389 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,(R Z6726 u104 104),Z1760,Z1760⟩,⟨(R u57 Z2940 57),(R Z7537 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4300⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z5540,Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R Z6897 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3441,(R Z7801 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z326 71),Z5039,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R (R Z5679 u43 43) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2430,Z7068,Z2430,Z2430⟩,Z3689⟩,⟨⟨(R u12 Z553 12),(R (R Z5314 u91 91) u96 96),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5812 u43 43) u107 107),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2735,Z7404,Z2735,Z2735⟩,Z3883⟩,⟨⟨(R u12 Z770 12),(R Z5419 u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1823,(R Z6760 u108 108),Z1823,Z1823⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7602,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4948,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z5576,Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R Z6928 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3501,(R Z7852 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z343 7),Z5204,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1319 94),Z5716,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7113 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3753⟩,⟨⟨Z635,(R Z5340 u96 96),Z635,Z635⟩,⟨(R u65 Z1698 65),Z5848,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u51 Z2830 51),(R Z7446 u28 28),(R u51 Z2830 51),(R u51 Z2830 51)⟩,Z4107⟩,⟨⟨(R u65 Z840 65),(R Z5447 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,Z6806,Z1848,Z1848⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z7648 u28 28) u108 108),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,(R (R (R Z4433 u43 43) u96 96) u107 107)⟩⟩,⟨⟨⟨Z194,Z4978,Z194,Z194⟩,⟨(R u7 Z1137 7),(R (R (R Z5617 u43 43) u96 96) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6976,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3566⟩,⟨⟨(R u65 Z424 65),(R Z5245 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5757 u43 43) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2550 121),(R Z7166 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3803⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5369,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1740,(R Z6333 u108 108),Z1740,Z1740⟩,⟨Z2884,(R Z7477 u116 116),Z2884,Z2884⟩,Z4248⟩,⟨⟨(R Z888 u20 20),(R (R (R Z5473 u43 43) u91 91) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1902,(R (R Z6843 u28 28) u104 104),Z1902,Z1902⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7744 u28 28) u108 108),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4635,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),(R Z5509 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6885,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3380,(R Z7780 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z295,(R (R Z5022 u43 43) u107 107),Z295,Z295⟩,⟨Z1197,(R Z5652 u96 96),Z1197,Z1197⟩,⟨Z2334,(R Z7048 u104 104),Z2334,Z2334⟩,Z3620⟩,⟨⟨(R Z490 u76 76),Z5285,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1555,(R (R Z5794 u43 43) u107 107),Z1555,Z1555⟩,⟨(R u51 Z2667 51),Z7294,(R u51 Z2667 51),(R u51 Z2667 51)⟩,Z3866⟩,⟨⟨(R u7 Z725 7),Z5397,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1764,Z6737,Z1764,Z1764⟩,⟨(R u57 Z2947 57),Z7577,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4312⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4728,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1053,Z5550,Z1053,Z1053⟩,⟨(R u71 Z2023 71),Z6901,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3447,(R Z7821 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z331 71),Z5044,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5692,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2443,Z7076,Z2443,Z2443⟩,Z3707⟩,⟨⟨(R u12 Z561 12),(R Z5319 u91 91),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1614,Z5817,Z1614,Z1614⟩,⟨(R (R Z2744 u54 54) u61 61),Z7414,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4056⟩,⟨⟨Z782,(R Z5424 u91 91),Z782,Z782⟩,⟨Z1827,Z6772,Z1827,Z1827⟩,⟨(R u57 Z3022 57),(R Z7621 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4952 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5588 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2131 u107 107),(R Z6936 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3519⟩,⟨⟨(R u71 Z363 71),(R (R Z5209 u91 91) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 Z1326 94),(R (R Z5724 u43 43) u107 107),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R Z7130 u28 28),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩,Z3760⟩,⟨⟨Z644,(R Z5349 u96 96),Z644,Z644⟩,⟨(R u65 Z1704 65),Z5859,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2855,Z7454,Z2855,Z2855⟩,Z4120⟩,⟨⟨(R u65 Z849 65),(R Z5454 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6810,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7659,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4988 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5622 u43 43) u96 96) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,(R Z6988 u108 108),Z2253,Z2253⟩,Z3574⟩,⟨⟨(R u65 Z431 65),(R (R Z5259 u43 43) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1475 94),Z5765,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2576,(R Z7197 u104 104),Z2576,Z2576⟩,Z3826⟩,⟨⟨Z679,Z5375,Z679,Z679⟩,⟨Z1746,(R Z6525 u116 116),Z1746,Z1746⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7482 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4256 u91 91)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5479 u43 43) u91 91) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1914,Z6849,Z1914,Z1914⟩,⟨Z3326,(R Z7753 u28 28),Z3326,Z3326⟩,Z4545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1013 84),(R Z5515 u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),Z6889,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3386,(R (R Z7789 u104 104) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5027 u43 43) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),Z5670,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7055,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3642⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5296,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1562,(R (R Z5799 u43 43) u107 107),Z1562,Z1562⟩,⟨(R u51 Z2672 51),Z7301,(R u51 Z2672 51),(R u51 Z2672 51)⟩,Z3875⟩,⟨⟨(R u71 Z740 71),Z5405,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z6744 u108 108),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u121 Z2957 121),(R Z7590 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4931,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,(R (R Z5557 u43 43) u107 107),Z1067,Z1067⟩,⟨Z2047,Z6906,Z2047,Z2047⟩,⟨Z3454,(R Z7826 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z335 7),Z5053,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),Z5703,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2451,Z7081,Z2451,Z2451⟩,Z3713⟩,⟨⟨Z599,(R Z5325 u91 91),Z599,Z599⟩,⟨Z1659,Z5826,Z1659,Z1659⟩,⟨(R (R Z2766 u118 118) u125 125),Z7427,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4072 u96 96)⟩,⟨⟨(R Z806 u76 76),(R (R Z5433 u91 91) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1831,Z6786,Z1831,Z1831⟩,⟨(R u121 Z3045 121),(R Z7629 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4958 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u94 Z1104 94),(R Z5597 u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2151,Z6940,Z2151,Z2151⟩,Z3528⟩,⟨⟨Z387,(R Z5216 u91 91),Z387,Z387⟩,⟨(R Z1362 u28 28),Z5739,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R Z7143 u116 116),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩,Z3776⟩,⟨⟨Z650,Z5353,Z650,Z650⟩,⟨Z1726,Z5869,Z1726,Z1726⟩,⟨Z2866,(R Z7459 u116 116),Z2866,Z2866⟩,(R Z4196 u91 91)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z6817,Z1876,Z1876⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7733 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4468 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5000,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5626 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u12 Z2257 12),(R Z6994 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3591⟩,⟨⟨(R u12 Z452 12),Z5269,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1485,Z5772,Z1485,Z1485⟩,⟨(R Z2586 u54 54),Z7204,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3830⟩,⟨⟨(R u94 Z692 94),Z5380,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1752,Z6713,Z1752,Z1752⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z7503,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,Z4272⟩,⟨⟨(R u84 Z906 84),(R Z5485 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1922,(R Z6858 u104 104),Z1922,Z1922⟩,⟨Z3337,(R (R Z7763 u28 28) u108 108),Z3337,Z3337⟩,Z4574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4612 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z944 84),(R Z5493 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1931,(R Z6865 u108 108),Z1931,Z1931⟩,⟨Z3353,(R Z7771 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z269,Z5013,Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z5636 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2262 12),(R Z7007 u116 116),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3613⟩,⟨⟨Z476,Z5276,Z476,Z476⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5778,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7248 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3858⟩,⟨⟨(R u7 Z713 7),(R (R Z5386 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,Z6719,Z1757,Z1757⟩,⟨(R u57 Z2933 57),(R Z7520 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5525,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6894,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3428,(R Z7796 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z322 71),Z5034,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R (R Z5676 u43 43) u107 107),Z1224,Z1224⟩,⟨(R Z2423 u43 43),(R Z7063 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3665⟩,⟨⟨(R u12 Z548 12),Z5310,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1579,(R (R Z5805 u43 43) u107 107),Z1579,Z1579⟩,⟨Z2683,Z7325,Z2683,Z2683⟩,Z3880⟩,⟨⟨(R u71 Z749 71),Z5415,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1820,Z6755,Z1820,Z1820⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7595 u28 28) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4359 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4943 u43 43) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,Z5570,Z1075,Z1075⟩,⟨Z2083,(R Z6922 u28 28),Z2083,Z2083⟩,⟨Z3491,(R Z7842 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5199 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1312 u28 28),Z5711,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2461,(R Z7097 u28 28),Z2461,Z2461⟩,Z3738⟩,⟨⟨Z625,Z5337,Z625,Z625⟩,⟨(R u65 Z1692 65),Z5840,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R Z7442 u116 116),Z2825,Z2825⟩,(R (R Z4088 u43 43) u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5441 u91 91) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1836,Z6794,Z1836,Z1836⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7641 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4420⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4966 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1125 u118 118),(R Z5611 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2162 u46 46),(R Z6957 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3546⟩,⟨⟨(R u65 Z418 65),Z5234,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5752,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u121 Z2538 121),(R Z7158 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3787⟩,⟨⟨Z657,Z5362,Z657,Z657⟩,⟨Z1735,Z6041,Z1735,Z1735⟩,⟨(R Z2876 u115 115),(R Z7472 u116 116),(R Z2876 u115 115),(R Z2876 u115 115)⟩,Z4240⟩,⟨⟨Z882,(R Z5470 u91 91),Z882,Z882⟩,⟨Z1898,(R Z6834 u104 104),Z1898,Z1898⟩,⟨Z3257,(R Z7740 u28 28),Z3257,Z3257⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4620 u43 43) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z999 84),(R Z5504 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1957,(R (R Z6876 u104 104) u116 116),Z1957,Z1957⟩,⟨Z3375,Z7775,Z3375,Z3375⟩⟩,⟨⟨Z291,Z5019,Z291,Z291⟩,⟨Z1182,(R Z5642 u96 96),Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),Z7042,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3617⟩,⟨⟨(R Z487 u76 76),(R (R Z5281 u43 43) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5789 u43 43) u107 107),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R u51 Z2623 51),(R Z7261 u108 108),(R u51 Z2623 51),(R u51 Z2623 51)⟩,Z3862⟩,⟨⟨(R u7 Z720 7),Z5391,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,Z6732,Z1761,Z1761⟩,⟨(R u57 Z2941 57),(R Z7568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5542 u43 43) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z6898,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3443,(R (R Z7808 u104 104) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z327 71),Z5040,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),Z5685,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2431,Z7070,Z2431,Z2431⟩,Z3690⟩,⟨⟨(R u12 Z555 12),(R Z5315 u91 91),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5814 u43 43) u107 107),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7407 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3884⟩,⟨⟨(R u12 Z771 12),(R Z5421 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1824,(R Z6762 u116 116),Z1824,Z1824⟩,⟨Z3018,Z7612,Z3018,Z3018⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4949,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5582,Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z6930 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3503⟩,⟨⟨(R u7 Z344 7),Z5206,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1320 94),(R (R Z5717 u43 43) u107 107),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7123 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z637,(R (R (R Z5343 u43 43) u96 96) u107 107),Z637,Z637⟩,⟨(R u65 Z1700 65),Z5850,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u51 Z2836 51),(R (R Z7449 u28 28) u108 108),(R u51 Z2836 51),(R u51 Z2836 51)⟩,Z4108⟩,⟨⟨(R u65 Z843 65),(R Z5448 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6807,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z7650 u28 28) u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R (R (R Z4435 u43 43) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4982 u43 43) u96 96) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5618 u43 43) u96 96) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6978 u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3568⟩,⟨⟨(R u65 Z427 65),(R Z5246 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5758 u43 43) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),Z7173,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3805⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5371,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1741,(R Z6341 u116 116),Z1741,Z1741⟩,⟨Z2885,(R (R Z7479 u104 104) u108 108),Z2885,Z2885⟩,Z4251⟩,⟨⟨(R u84 Z892 84),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1903,(R (R Z6844 u28 28) u108 108),Z1903,Z1903⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7749 u28 28) u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4636,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1007 84),(R Z5511 u96 96),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6886,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3382,Z7781,Z3382,Z3382⟩⟩,⟨⟨Z296,(R (R Z5023 u43 43) u107 107),Z296,Z296⟩,⟨(R Z1203 u20 20),Z5661,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2336,(R Z7049 u108 108),Z2336,Z2336⟩,Z3633⟩,⟨⟨Z491,Z5286,Z491,Z491⟩,⟨Z1557,(R (R Z5795 u43 43) u107 107),Z1557,Z1557⟩,⟨(R u51 Z2668 51),Z7295,(R u51 Z2668 51),(R u51 Z2668 51)⟩,Z3868⟩,⟨⟨(R u71 Z733 71),Z5401,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,(R Z6738 u28 28),Z1765,Z1765⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7578 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4732,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1056,(R (R Z5552 u43 43) u107 107),Z1056,Z1056⟩,⟨Z2041,Z6902,Z2041,Z2041⟩,⟨Z3449,Z7822,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z332 71),Z5045,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1270 121),Z5694,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2448 u107 107),(R Z7077 u104 104),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3708⟩,⟨⟨(R u12 Z564 12),(R Z5321 u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5820,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2757,Z7416,Z2757,Z2757⟩,Z4060⟩,⟨⟨Z788,(R Z5425 u91 91),Z788,Z788⟩,⟨Z1828,Z6780,Z1828,Z1828⟩,⟨(R u57 (R u51 Z3029 51) 57),Z7622,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩,(R (R Z4387 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4953 u91 91) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5589 u43 43) u96 96) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,Z6937,Z2136,Z2136⟩,Z3521⟩,⟨⟨(R u71 Z365 71),(R Z5212 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u94 Z1331 94),Z5730,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z7133 u28 28) u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3762⟩,⟨⟨Z646,(R Z5350 u96 96),Z646,Z646⟩,⟨Z1712,Z5860,Z1712,Z1712⟩,⟨Z2859,(R Z7456 u104 104),Z2859,Z2859⟩,Z4191⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5455 u43 43) u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6811,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z3211,Z7672,Z3211,Z3211⟩,(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4989 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5623 u43 43) u96 96) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,(R Z6990 u116 116),Z2254,Z2254⟩,Z3575⟩,⟨⟨Z436,Z5264,Z436,Z436⟩,⟨(R u94 Z1476 94),Z5766,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2581 u54 54),(R Z7198 u108 108),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3827⟩,⟨⟨(R u94 Z681 94),Z5376,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1749,(R (R Z6553 u28 28) u108 108),Z1749,Z1749⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7484 u108 108) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4260⟩,⟨⟨(R u84 Z903 84),(R (R (R Z5480 u43 43) u91 91) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1919,(R Z6852 u108 108),Z1919,Z1919⟩,⟨Z3331,(R (R Z7754 u28 28) u104 104),Z3331,Z3331⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4664,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R Z5519 u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1984 7),Z6890,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3388,(R Z7790 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z318 71),Z5029,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,Z5671,Z1212,Z1212⟩,⟨(R (R Z2346 u110 110) u125 125),Z7056,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3644⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5297,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1563,(R (R Z5800 u43 43) u107 107),Z1563,Z1563⟩,⟨(R u51 Z2674 51),(R Z7302 u104 104),(R u51 Z2674 51),(R u51 Z2674 51)⟩,Z3876⟩,⟨⟨(R u71 Z742 71),Z5406,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z6746 u116 116),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u121 Z2961 121),(R Z7591 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4335 u43 43) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4933,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5558 u43 43) u107 107),Z1070,Z1070⟩,⟨Z2052,Z6917,Z2052,Z2052⟩,⟨Z3456,(R (R Z7828 u108 108) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z336 7),Z5054,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1282 u91 91),Z5704,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2452 u107 107),Z7087,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3715⟩,⟨⟨Z609,(R Z5326 u91 91),Z609,Z609⟩,⟨(R u1 Z1663 1),Z5833,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7428,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4076⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R (R (R Z5434 u43 43) u91 91) u96 96) u107 107),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1832,(R Z6788 u104 104),Z1832,Z1832⟩,⟨(R (R (R Z3069 u91 91) u107 107) u115 115),(R Z7630 u116 116),(R (R (R Z3069 u91 91) u107 107) u115 115),(R (R (R Z3069 u91 91) u107 107) u115 115)⟩,Z4400⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4960 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u94 Z1110 94),(R (R (R Z5599 u43 43) u96 96) u107 107),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2157 u46 46),(R Z6942 u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3530⟩,⟨⟨(R u1 Z389 1),(R Z5220 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),Z5741,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2507,(R Z7147 u104 104),Z2507,Z2507⟩,Z3778⟩,⟨⟨Z651,(R (R Z5354 u43 43) u107 107),Z651,Z651⟩,⟨Z1729,Z5871,Z1729,Z1729⟩,⟨(R Z2872 u115 115),(R Z7464 u108 108),(R Z2872 u115 115),(R Z2872 u115 115)⟩,Z4200⟩,⟨⟨Z859,(R Z5465 u91 91),Z859,Z859⟩,⟨Z1879,Z6818,Z1879,Z1879⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7734 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4474⟩⟩,⟨⟨⟨Z247,Z5008,Z247,Z247⟩,⟨(R u71 Z1163 71),(R Z5630 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2258 12),(R Z6995 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3593⟩,⟨⟨(R u12 Z453 12),Z5270,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1487,Z5773,Z1487,Z1487⟩,⟨Z2596,(R Z7217 u28 28),Z2596,Z2596⟩,Z3832⟩,⟨⟨(R u94 Z695 94),Z5381,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1753,Z6715,Z1753,Z1753⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7508 u108 108),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,Z4274⟩,⟨⟨Z909,(R Z5486 u91 91),Z909,Z909⟩,⟨Z1923,(R Z6859 u108 108),Z1923,Z1923⟩,⟨Z3339,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3339,Z3339⟩,Z4575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4613 u43 43) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z5495 u91 91),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1937,(R Z6867 u116 116),Z1937,Z1937⟩,⟨Z3359,(R Z7772 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z270,Z5015,Z270,Z270⟩,⟨(R u71 Z1172 71),(R Z5637 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,(R Z7025 u116 116),Z2295,Z2295⟩,Z3614⟩,⟨⟨Z484,(R (R Z5277 u43 43) u107 107),Z484,Z484⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5784,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z7253 u28 28) u108 108),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3859⟩,⟨⟨(R u7 Z714 7),(R (R Z5387 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,Z6720,Z1758,Z1758⟩,⟨(R u57 Z2936 57),(R Z7522 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5530,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6895,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3433,(R Z7798 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z324 71),Z5036,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1227 84),(R (R Z5677 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2427 u43 43),(R Z7064 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3675⟩,⟨⟨(R u12 Z550 12),Z5312,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1594,(R (R Z5806 u43 43) u107 107),Z1594,Z1594⟩,⟨(R Z2692 u20 20),(R (R Z7358 u28 28) u108 108),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3881⟩,⟨⟨(R u71 Z751 71),Z5416,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,Z6757,Z1821,Z1821⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7596 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4944,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5571,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6923,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3498,(R (R (R Z7844 u104 104) u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z341 7),Z5200,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5713,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2463,(R Z7102 u104 104),Z2463,Z2463⟩,Z3739⟩,⟨⟨Z629,Z5338,Z629,Z629⟩,⟨(R u65 Z1694 65),Z5841,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u51 Z2826 51),Z7443,(R u51 Z2826 51),(R u51 Z2826 51)⟩,Z4092⟩,⟨⟨(R u1 Z817 1),(R Z5444 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1837,Z6795,Z1837,Z1837⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7643 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4971,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1132 7),(R Z5615 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z6961 u28 28),Z2171,Z2171⟩,Z3563⟩,⟨⟨(R u65 Z421 65),(R Z5237 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R (R Z5754 u43 43) u107 107),Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R (R Z7163 u104 104) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3795⟩,⟨⟨Z663,Z5363,Z663,Z663⟩,⟨Z1738,(R Z6081 u104 104),Z1738,Z1738⟩,⟨(R Z2877 u115 115),Z7473,(R Z2877 u115 115),(R Z2877 u115 115)⟩,Z4243⟩,⟨⟨(R Z885 u20 20),(R Z5471 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1899,(R Z6839 u28 28),Z1899,Z1899⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7742 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4625,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),(R Z5506 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z6879 u108 108) u116 116),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z3376,(R Z7777 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z292,Z5020,Z292,Z292⟩,⟨Z1191,(R Z5648 u96 96),Z1191,Z1191⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7043 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3618⟩,⟨⟨(R Z488 u76 76),(R (R Z5282 u43 43) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1553,(R (R Z5790 u43 43) u107 107),Z1553,Z1553⟩,⟨(R u51 Z2632 51),(R Z7263 u116 116),(R u51 Z2632 51),(R u51 Z2632 51)⟩,Z3863⟩,⟨⟨(R u7 Z722 7),Z5394,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,Z6733,Z1762,Z1762⟩,⟨(R u57 Z2945 57),Z7571,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4720,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,Z5544,Z1046,Z1046⟩,⟨(R u71 Z2021 71),(R Z6899 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3445,(R (R Z7810 u104 104) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z329 71),Z5041,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),Z5687,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2435,(R Z7072 u28 28),Z2435,Z2435⟩,Z3691⟩,⟨⟨(R u12 Z557 12),(R Z5317 u91 91),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5815 u43 43) u107 107),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7412,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3885⟩,⟨⟨Z774,(R (R (R Z5422 u43 43) u91 91) u107 107),Z774,Z774⟩,⟨Z1825,Z6764,Z1825,Z1825⟩,⟨(R u57 Z3019 57),(R Z7613 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4950,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5584,Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6932,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3505⟩,⟨⟨(R u71 Z361 71),Z5207,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1322,(R (R Z5718 u43 43) u107 107),Z1322,Z1322⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7126 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3757⟩,⟨⟨Z638,(R Z5344 u96 96),Z638,Z638⟩,⟨(R u65 Z1701 65),Z5852,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2853,(R Z7450 u28 28),Z2853,Z2853⟩,Z4112⟩,⟨⟨(R u65 Z845 65),(R Z5452 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6808 u28 28),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7654,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,(R (R (R Z4436 u43 43) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4983 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5619 u43 43) u96 96) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6980 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3570⟩,⟨⟨(R u65 Z428 65),(R (R Z5249 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5759 u43 43) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2556 u115 115),(R Z7192 u28 28),(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3806⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5373 u43 43) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1743,(R Z6409 u28 28),Z1743,Z1743⟩,⟨Z2888,(R Z7480 u104 104),Z2888,Z2888⟩,Z4252⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1905,(R Z6845 u28 28),Z1905,Z1905⟩,⟨(R Z3263 u125 125),(R (R Z7750 u28 28) u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4640,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5512 u43 43) u96 96) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6887,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3384,(R (R Z7787 u104 104) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z297,(R (R Z5025 u43 43) u107 107),Z297,Z297⟩,⟨(R Z1205 u20 20),(R (R Z5663 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7051 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3635⟩,⟨⟨(R Z492 u76 76),Z5290,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1559,(R (R Z5796 u43 43) u107 107),Z1559,Z1559⟩,⟨(R u51 Z2669 51),(R Z7297 u28 28),(R u51 Z2669 51),(R u51 Z2669 51)⟩,Z3873⟩,⟨⟨(R u71 Z736 71),Z5402,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1787 u43 43),Z6741,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2955 121),(R Z7588 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4320 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4922 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1058,(R (R Z5553 u43 43) u107 107),Z1058,Z1058⟩,⟨Z2042,Z6903,Z2042,Z2042⟩,⟨Z3451,(R (R Z7823 u104 104) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z333 71),Z5046,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1271 121),Z5695,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2449 u107 107),(R Z7078 u108 108),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3710⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5323 u91 91),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5821,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2758,(R Z7418 u104 104),Z2758,Z2758⟩,(R Z4064 u91 91)⟩,⟨⟨Z799,(R Z5429 u91 91),Z799,Z799⟩,⟨Z1829,(R Z6783 u28 28),Z1829,Z1829⟩,⟨(R u57 Z3031 57),(R (R Z7625 u104 104) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4388 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4956 u91 91),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5591 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2140,Z6938,Z2140,Z2140⟩,Z3522⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5213 u43 43) u91 91) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1338 u122 122),Z5732,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z7135 u28 28) u116 116),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3763⟩,⟨⟨Z647,(R Z5351 u96 96),Z647,Z647⟩,⟨Z1723,Z5861,Z1723,Z1723⟩,⟨Z2860,(R Z7457 u108 108),Z2860,Z2860⟩,Z4192⟩,⟨⟨(R u65 Z853 65),(R Z5460 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6812,Z1871,Z1871⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7688 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4461 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4990 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5624 u43 43) u96 96) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u12 Z2255 12),(R Z6992 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3579⟩,⟨⟨Z440,Z5266,Z440,Z440⟩,⟨(R u94 Z1479 94),Z5767,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2582 u54 54),(R Z7200 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3828⟩,⟨⟨Z689,Z5378,Z689,Z689⟩,⟨Z1750,Z6589,Z1750,Z1750⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7488 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4264 u96 96)⟩,⟨⟨(R u84 Z904 84),(R Z5481 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1920,Z6855,Z1920,Z1920⟩,⟨Z3333,(R (R Z7757 u28 28) u116 116),Z3333,Z3333⟩,(R (R Z4555 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5522,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z6891 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3390,(R Z7791 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z319 71),Z5030,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1215 84),(R (R Z5672 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2347 u125 125),(R Z7058 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5301,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1564,(R (R Z5801 u43 43) u107 107),Z1564,Z1564⟩,⟨Z2677,(R Z7303 u108 108),Z2677,Z2677⟩,Z3877⟩,⟨⟨(R u71 Z745 71),Z5407,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6751,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u121 Z2962 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4336 u43 43) u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4935,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,Z5560,Z1072,Z1072⟩,⟨Z2053,Z6918,Z2053,Z2053⟩,⟨Z3458,(R Z7830 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z337 7),Z5056,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,Z5705,Z1288,Z1288⟩,⟨(R Z2453 u107 107),Z7088,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3733⟩,⟨⟨Z615,(R Z5327 u96 96),Z615,Z615⟩,⟨(R u1 Z1666 1),Z5835,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7430 u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4080⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5435 u91 91) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1833,(R Z6789 u108 108),Z1833,Z1833⟩,⟨Z3071,Z7631,Z3071,Z3071⟩,Z4408⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4962 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 Z1113 94),(R Z5606 u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2159 u46 46),(R Z6944 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3531⟩,⟨⟨(R u1 Z392 1),(R Z5221 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),Z5742,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 (R u51 Z2509 51) 57),(R Z7148 u108 108),(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,Z3780⟩,⟨⟨Z652,Z5356,Z652,Z652⟩,⟨Z1731,Z5872,Z1731,Z1731⟩,⟨(R Z2873 u115 115),(R Z7466 u116 116),(R Z2873 u115 115),(R Z2873 u115 115)⟩,(R Z4204 u96 96)⟩,⟨⟨Z864,(R Z5466 u91 91),Z864,Z864⟩,⟨Z1885,Z6822,Z1885,Z1885⟩,⟨Z3254,(R (R Z7737 u28 28) u108 108),Z3254,Z3254⟩,(R (R Z4478 u43 43) u107 107)⟩⟩,⟨⟨⟨Z265,Z5010,Z265,Z265⟩,⟨(R u71 Z1165 71),(R Z5632 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2259,(R (R Z6996 u28 28) u104 104),Z2259,Z2259⟩,Z3594⟩,⟨⟨(R u12 Z456 12),Z5271,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1499 u125 125),Z5775,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7226,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3833⟩,⟨⟨(R Z700 u110 110),(R (R Z5382 u43 43) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1754,Z6716,Z1754,Z1754⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7510 u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,Z4276⟩,⟨⟨Z915,(R Z5488 u91 91),Z915,Z915⟩,⟨Z1924,(R Z6861 u116 116),Z1924,Z1924⟩,⟨Z3341,(R (R Z7765 u28 28) u108 108),Z3341,Z3341⟩,Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4615 u43 43) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),(R Z5497 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6868,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3372,Z7773,Z3372,Z3372⟩⟩,⟨⟨Z271,Z5017,Z271,Z271⟩,⟨(R u71 Z1174 71),(R Z5639 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,Z7037,Z2310,Z2310⟩,Z3615⟩,⟨⟨Z485,(R (R Z5278 u43 43) u107 107),Z485,Z485⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5786,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u51 Z2619 51),(R Z7254 u28 28),(R u51 Z2619 51),(R u51 Z2619 51)⟩,Z3860⟩,⟨⟨(R u7 Z716 7),(R (R Z5388 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,Z6724,Z1759,Z1759⟩,⟨(R u57 Z2939 57),Z7536,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4299⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5531,Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z6896 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3437,(R Z7799 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z325 71),Z5038,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1232 u96 96),(R (R Z5678 u43 43) u107 107),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2429,Z7067,Z2429,Z2429⟩,Z3677⟩,⟨⟨(R u12 Z551 12),(R Z5313 u91 91),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1595,(R (R Z5811 u43 43) u107 107),Z1595,Z1595⟩,⟨Z2719,Z7363,Z2719,Z2719⟩,Z3882⟩,⟨⟨Z758,Z5417,Z758,Z758⟩,⟨Z1822,(R Z6759 u104 104),Z1822,Z1822⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7601 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4946,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5575,Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6926,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3500,(R (R Z7848 u104 104) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z342 7),Z5202,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1315 94),Z5715,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2472,Z7112,Z2472,Z2472⟩,Z3752⟩,⟨⟨Z632,Z5339,Z632,Z632⟩,⟨(R u65 Z1695 65),Z5842,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2827,(R Z7444 u28 28),Z2827,Z2827⟩,Z4100⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5445 u43 43) u91 91) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,Z6799,Z1838,Z1838⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7645 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4977,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),(R Z5616 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6973,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3564⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5238 u43 43) u96 96) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R (R Z5755 u43 43) u107 107),Z1461,Z1461⟩,⟨(R u121 Z2542 121),(R (R Z7165 u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3801⟩,⟨⟨(R Z673 u30 30),Z5367,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1739,Z6313,Z1739,Z1739⟩,⟨Z2878,(R Z7474 u104 104),Z2878,Z2878⟩,Z4244⟩,⟨⟨(R Z887 u20 20),(R Z5472 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1900,(R Z6841 u28 28),Z1900,Z1900⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7743 u28 28) u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R (R Z4520 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4628,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),(R Z5508 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6884,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3378,Z7779,Z3378,Z3378⟩⟩,⟨⟨Z294,(R (R Z5021 u43 43) u107 107),Z294,Z294⟩,⟨Z1196,(R Z5650 u96 96),Z1196,Z1196⟩,⟨Z2332,Z7044,Z2332,Z2332⟩,Z3619⟩,⟨⟨(R Z489 u76 76),(R (R Z5283 u43 43) u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1554,(R (R Z5793 u43 43) u107 107),Z1554,Z1554⟩,⟨(R u51 Z2634 51),Z7293,(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3864⟩,⟨⟨(R u7 Z723 7),Z5395,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,Z6735,Z1763,Z1763⟩,⟨(R u57 Z2946 57),Z7572,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4311⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,Z5549,Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6900,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3446,(R (R Z7813 u108 108) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z330 71),Z5043,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),Z5691,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2437,Z7073,Z2437,Z2437⟩,Z3696⟩,⟨⟨(R u12 Z559 12),(R (R (R Z5318 u43 43) u91 91) u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5816 u43 43) u107 107),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7413 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3886⟩,⟨⟨(R u12 Z777 12),(R Z5423 u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1826,Z6766,Z1826,Z1826⟩,⟨(R u57 (R u51 Z3020 51) 57),Z7615,(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩,Z4380⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4951,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5586,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z6934,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3517⟩,⟨⟨(R u71 Z362 71),(R Z5208 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1325 94),(R (R Z5723 u43 43) u107 107),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7128 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3759⟩,⟨⟨Z641,(R Z5346 u96 96),Z641,Z641⟩,⟨(R u65 Z1703 65),Z5858,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2854,(R (R Z7451 u28 28) u116 116),Z2854,Z2854⟩,Z4116⟩,⟨⟨(R u65 Z847 65),(R Z5453 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6809,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R Z7658 u116 116),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4985 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5621 u43 43) u96 96) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6983,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3572⟩,⟨⟨(R u65 Z430 65),Z5256,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1474 94),(R (R Z5760 u43 43) u107 107),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2560,Z7193,Z2560,Z2560⟩,Z3823⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5374,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1744,(R Z6517 u108 108),Z1744,Z1744⟩,⟨Z2897,(R (R Z7481 u104 104) u116 116),Z2897,Z2897⟩,(R Z4255 u91 91)⟩,⟨⟨Z897,(R (R (R Z5478 u43 43) u91 91) u107 107),Z897,Z897⟩,⟨Z1911,(R (R Z6846 u28 28) u116 116),Z1911,Z1911⟩,⟨Z3319,(R (R Z7752 u28 28) u116 116),Z3319,Z3319⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1010 84),(R Z5514 u96 96),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,Z6888,Z1977,Z1977⟩,⟨Z3385,(R Z7788 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z298,(R (R Z5026 u43 43) u107 107),Z298,Z298⟩,⟨(R Z1207 u20 20),Z5666,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7054,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3641⟩,⟨⟨(R Z519 u43 43),Z5292,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1560,(R (R Z5798 u43 43) u107 107),Z1560,Z1560⟩,⟨(R u51 Z2671 51),Z7298,(R u51 Z2671 51),(R u51 Z2671 51)⟩,Z3874⟩,⟨⟨(R u71 Z739 71),Z5404,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u107 107),(R Z6743 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2956 121),(R Z7589 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4927,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1062,(R (R Z5556 u43 43) u107 107),Z1062,Z1062⟩,⟨Z2044,Z6905,Z2044,Z2044⟩,⟨Z3452,(R (R Z7825 u104 104) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z334,Z5052,Z334,Z334⟩,⟨(R u121 Z1279 121),Z5696,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2450 u107 107),(R Z7080 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3712⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5324 u91 91),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5822,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2761,(R Z7421 u116 116),Z2761,Z2761⟩,Z4068⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5431 u91 91) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1830,Z6784,Z1830,Z1830⟩,⟨(R u57 (R u51 Z3033 51) 57),(R Z7626 u104 104),(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩,Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4957 u43 43) u91 91) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5596 u96 96),Z1103,Z1103⟩,⟨Z2145,Z6939,Z2145,Z2145⟩,Z3524⟩,⟨⟨(R u71 Z368 71),(R Z5214 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z5736,Z1358,Z1358⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7140 u104 104),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3775⟩,⟨⟨Z649,Z5352,Z649,Z649⟩,⟨Z1724,Z5862,Z1724,Z1724⟩,⟨Z2865,Z7458,Z2865,Z2865⟩,(R Z4195 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z5462 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,Z6815,Z1873,Z1873⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7690 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4993 u43 43) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5625 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2256,(R Z6993 u28 28),Z2256,Z2256⟩,Z3589⟩,⟨⟨Z446,(R (R Z5268 u43 43) u107 107),Z446,Z446⟩,⟨(R u94 Z1481 94),Z5768,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2585 u54 54),Z7203,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3829⟩,⟨⟨(R u94 Z690 94),Z5379,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1751,Z6597,Z1751,Z1751⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7491 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4266⟩,⟨⟨(R u84 Z905 84),(R Z5482 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1921,Z6856,Z1921,Z1921⟩,⟨Z3335,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3335,Z3335⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5523 u43 43) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1987 7),Z6892,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3425,(R (R Z7792 u108 108) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z320 71),Z5032,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1220 84),(R (R Z5673 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2401,Z7059,Z2401,Z2401⟩,Z3661⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5302,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1566,(R (R Z5803 u43 43) u107 107),Z1566,Z1566⟩,⟨Z2678,(R Z7322 u28 28),Z2678,Z2678⟩,Z3878⟩,⟨⟨(R u71 Z746 71),Z5413,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,Z6753,Z1818,Z1818⟩,⟨(R u121 Z2963 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4343 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4937 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1073,Z5564,Z1073,Z1073⟩,⟨Z2055,Z6919,Z2055,Z2055⟩,⟨Z3469,Z7831,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z338 7),Z5197,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5707,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2454,(R Z7090 u104 104),Z2454,Z2454⟩,Z3735⟩,⟨⟨Z620,(R (R Z5331 u43 43) u107 107),Z620,Z620⟩,⟨(R u1 Z1672 1),Z5837,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7437,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4084⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5436 u91 91) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1834,(R Z6791 u116 116),Z1834,Z1834⟩,⟨Z3079,Z7634,Z3079,Z3079⟩,Z4412⟩⟩,⟨⟨⟨Z141,(R Z4964 u91 91),Z141,Z141⟩,⟨Z1114,(R (R (R Z5608 u43 43) u96 96) u107 107),Z1114,Z1114⟩,⟨Z2160,Z6950,Z2160,Z2160⟩,Z3534⟩,⟨⟨(R u1 Z398 1),(R Z5222 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),Z5748,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2512 57),(R Z7153 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3782⟩,⟨⟨Z653,Z5357,Z653,Z653⟩,⟨Z1732,Z5977,Z1732,Z1732⟩,⟨(R Z2874 u115 115),Z7468,(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R (R Z4220 u43 43) u107 107)⟩,⟨⟨Z869,(R Z5467 u91 91),Z869,Z869⟩,⟨Z1893,Z6823,Z1893,Z1893⟩,⟨Z3255,(R Z7738 u28 28),Z3255,Z3255⟩,(R (R Z4480 u43 43) u107 107)⟩⟩,⟨⟨⟨Z267,Z5011,Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5634 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2260 12),(R (R Z6997 u28 28) u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3596⟩,⟨⟨Z459,Z5273,Z459,Z459⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5776,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7227,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3840⟩,⟨⟨Z705,(R (R Z5383 u43 43) u107 107),Z705,Z705⟩,⟨Z1755,Z6717,Z1755,Z1755⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7513,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨Z917,(R Z5490 u91 91),Z917,Z917⟩,⟨Z1925,Z6863,Z1925,Z1925⟩,⟨Z3351,(R (R Z7768 u28 28) u116 116),Z3351,Z3351⟩,Z4584⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24182 ok24182)
