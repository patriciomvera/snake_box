import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s35163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328563244) (lf 57349) (lf 57349)) (node (lf 6509830173) (lf 1008918473160097844) (lf 6509830173) (lf 6509830173)) (node (lf 55531042054213) (lf 134700107366420) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 828755799856988180) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 900825483422728203) (lf 221195) (lf 221195)) (node (lf 11208532105) (lf 1080980466318344246) (lf 11208532105) (lf 11208532105)) (node (lf 119310502125705) (lf 134703463465030) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080994217999302828) (lf 909809593470238742) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 5435957257) (lf 125353654681700) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 8412634141893413404744) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 7305658325498614562824) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121024600) (lf 891813892429758502) (lf 8121024600) (lf 8121024600))) (node (node (lf 48380659286036) (lf 94565113954348) (lf 48380659286036) (lf 48380659286036)) (node (lf 105015911211163) (lf 8486529214475047567450) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967257) (lf 6051252709085342334988) (lf 8120967257) (lf 8120967257)) (node (lf 3211569) (lf 7969885260326791331908) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204359) (lf 94567329103916) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 1080983764853276724) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111478853765) (lf 1103472079396962336) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074083391570215076) (lf 891794095449096212) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 109958276907019) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831861283) (lf 8053932086) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416455883) (lf 134703731245130) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317645164718) (lf 765696604417376282) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5570224147) (lf 7822194192156302082076) (lf 5570224147) (lf 5570224147)) (node (lf 11879702701) (lf 981894677983346760) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 891787498379329544) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 101166478917674) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 8265042159511796252716) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893667069982) (lf 1080989262948466788) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066955) (lf 8191120057635816423436) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293511) (lf 972888576092667978) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 8053489671) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 900822184887795766) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1103490771363348516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 828752501456273430) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385041) (lf 1026937272333533268) (lf 385041) (lf 385041)) (node (lf 26391299309604) (lf 981886981401952314) (lf 26391299309604) (lf 26391299309604)) (node (lf 43985633050636) (lf 5903624711100845686792) (lf 43985633050636) (lf 43985633050636)) (node (lf 974947) (lf 882793493264105504) (lf 974947) (lf 974947))) (node (node (lf 5704491029) (lf 85769960472604) (lf 5704491029) (lf 5704491029)) (node (lf 8855301943827497320592) (lf 8265096220299510841420) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098997070630109380) (lf 6124985642184786214924) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3293453) (lf 972874282441506864) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 8486529189186280128556) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 1103490769484300296) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 7453340366678639755276) (lf 123710025195727) (lf 123710025195727)) (lf 3178857))) (node (node (node (lf 73735) (lf 131950724382774) (lf 73735) (lf 73735)) (node (lf 15369347237) (lf 109958276907062) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453641) (lf 1103489672254357546) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 909828289865531414) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433739) (lf 1026943867054456843) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 918839885153534016) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 7305586267904576503816) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 792723701350400036) (lf 1728691) (lf 1728691))) (node (node (lf 450583) (lf 8855392004271011168284) (lf 450583) (lf 450583)) (node (lf 3557064724) (lf 981901275053113428) (lf 3557064724) (lf 3557064724)) (node (lf 5973385289) (lf 6272568601973985820684) (lf 5973385289) (lf 5973385289)) (node (lf 3277089) (lf 108864000032838) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 102261695397940) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1103490769752735756) (lf 13356277955) (lf 13356277955)) (node (lf 53332220182560) (lf 6051225691885624573972) (lf 53332220182560) (lf 53332220182560)) (lf 774704907143184412)))) (node (node (node (node (lf 548869) (lf 918828887084204043) (lf 548869) (lf 548869)) (node (lf 53330676293649) (lf 1080976068271767604) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926090784102505085681668) (lf 1103472078725873686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1035953273856082082) (lf 882806691967041556) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1269899) (lf 105562176831552) (lf 1269899) (lf 1269899)) (node (lf 12416589989) (lf 119854821228598) (lf 12416589989) (lf 12416589989)) (node (lf 118760746303624) (lf 16443179112) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856929839) (lf 972859989864153110) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731940489) (lf 126452897874022) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 918844283200045128) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 7305703361494888349704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577847487) (lf 999900283486847014) (lf 16577847487) (lf 16577847487))) (node (node (lf 32437673631771) (lf 918828887084285996) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466155389082) (lf 119854821359706) (lf 104466155389082) (lf 104466155389082)) (node (lf 123159866671304) (lf 828752500785184780) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326257) (lf 999906875724660804) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 105562176487476) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 1080987063388209204) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1103486373048336416) (lf 125907840311429) (lf 125907840311429)) (node (lf 65428391796839) (lf 81370840432660) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 112711552868493) (lf 109960491892808) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 7822320309438543102010) (lf 102815948431523) (lf 102815948431523)) (node (lf 927853687049044106) (lf 134704670769240) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 972862188887408666) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 774704905868115996) (lf 14161191059) (lf 14161191059)) (node (lf 16174686383) (lf 8855446071655795523656) (lf 16174686383) (lf 16174686383)) (node (lf 14698569875) (lf 8781541966586139164680) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 7969885246033140170794) (lf 3326211) (lf 3326211))) (node (node (lf 8043618172539877081226) (lf 918828889097732140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575611) (lf 1103458883646619656) (lf 12953575611) (lf 12953575611)) (node (lf 122060489244874) (lf 7010555458514021908492) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244363) (lf 1071975465952673872) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 109955995058183) (lf 4630814725) (lf 4630814725)) (node (lf 29140078338083) (lf 918839882200645686) (lf 29140078338083) (lf 29140078338083)) (node (lf 927851487757353094) (lf 1103512761596231716) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108012517094375590) (lf 7969741119849947774998) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647179) (lf 116555346771979) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 1026922977675739194) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7305577260705321746440) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 891800694129475616) (lf 811059) (lf 811059))) (node (node (lf 46732801122309) (lf 864776898415689756) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 981896877006602316) (lf 3557187603) (lf 3557187603)) (node (lf 1098997070629994644) (lf 7010429357724455305228) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244303) (lf 909831590682116158) (lf 3244303) (lf 3244303))) (node (node (lf 87971467575436) (lf 94566053920812) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115624272048) (lf 1103503963624030216) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101321375) (lf 909804095912099852) (lf 15101321375) (lf 15101321375)) (lf 3162479))) (node (node (node (lf 1122439) (lf 918836583665713163) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 981896874993221686) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 134702523875376) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 101165136936982) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 123152416636939) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 954868682172563520) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 8781325793804024987656) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 909828290805055524) (lf 2023543) (lf 2023543))) (node (node (lf 10134634630) (lf 1008892086491807772) (lf 10134634630) (lf 10134634630)) (node (lf 531458844581576726) (lf 8855446078252865290324) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 8120967257) (lf 7305586270103599759372) (lf 8120967257) (lf 8120967257)) (node (lf 3309861) (lf 999910180299456586) (lf 3309861) (lf 3309861))) (node (node (lf 12819112095) (lf 1035933474257109044) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 1103464382010146836) (lf 13624729795) (lf 13624729795)) (node (lf 15101313184) (lf 7453178241490100633620) (lf 15101313184) (lf 15101313184)) (lf 918820095219302428)))) (node (node (node (node (lf 548899) (lf 981879286095626284) (lf 548899) (lf 548899)) (node (lf 123708011454623) (lf 1026937269984591924) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342723) (lf 1103489670912180246) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 972878684514615316) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 24740957921293) (lf 954873081494143048) (lf 24740957921293) (lf 24740957921293)) (node (lf 828759099600830600) (lf 1080987063388209206) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829174317131) (lf 134703328395332) (lf 58829174317131) (lf 58829174317131)) (node (lf 13503521126143666798638) (lf 6493992588950267789338) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11879456905) (lf 8053932039) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 8486457146985404858440) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 972878683709308936) (lf 1728595) (lf 1728595)) (node (lf 16510730430) (lf 7969885243834116915238) (lf 16510730430) (lf 16510730430))) (node (node (lf 85232590957989897410068490) (lf 94565113970732) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244527) (lf 1035951066711900256) (lf 35738356244527) (lf 35738356244527)) (node (lf 123159866671304) (lf 828753600296828940) (lf 123159866671304) (lf 123159866671304)) (node (lf 3350935) (lf 909835983359918150) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 116557292929076) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 1080989262411497524) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1103500666699710496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 6493974572352735019030) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552966797) (lf 112157300195339) (lf 112711552966797) (lf 112711552966797)) (node (lf 837765199746654346) (lf 900822187169611834) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1679437) (lf 5460866824533992112136) (lf 1679437) (lf 1679437)) (node (lf 62129789599792) (lf 7453250305681208459296) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12013756563) (lf 85769020932124) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 8855464086054305038408) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 999873890375827464) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 972870984980430890) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 8486457131592242069548) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 1103469878763061256) (lf 12819325087) (lf 12819325087)) (node (lf 999919527894007962) (lf 855785093665898508) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244369))) (node (node (node (lf 13221568645) (lf 116557292929078) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 105560230330422) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177349128326) (lf 1103489671985922086) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 828755799991205910) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 116557561659476) (lf 647215) (lf 647215)) (node (lf 130303739125925) (lf 1080966173204283450) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756131049612) (lf 5903633718300100444168) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007267) (lf 828755800930730020) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 8855337961075482624028) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959840803) (lf 8855464088253328293964) (lf 3959840803) (lf 3959840803)) (node (lf 6376071191) (lf 666609716033650700) (lf 6376071191) (lf 6376071191)) (node (lf 3162395) (lf 1071961177267748926) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 116553870131252) (lf 2214846491) (lf 2214846491)) (node (lf 106115221553312) (lf 1103464381473275916) (lf 106115221553312) (lf 106115221553312)) (node (lf 1843297) (lf 5903633724897170210836) (lf 1843297) (lf 1843297)) (lf 3342703))) (node (node (node (lf 1122313) (lf 1008908580441292858) (lf 1122313) (lf 1122313)) (node (lf 10847144912193109417990) (lf 112157300195382) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933166948361) (lf 1103492971191943216) (lf 48933166948361) (lf 48933166948361)) (node (lf 60480320782378) (lf 7453367393773962166294) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 7600842271574581133446) (lf 123153356161035) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 1026926276210622528) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 7231844327605877866504) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 1071957877390688292) (lf 974951) (lf 974951))) (node (node (lf 5972877333) (lf 1026906485001322524) (lf 5972877333) (lf 5972877333)) (node (lf 34638576050203) (lf 8855464092651374805076) (lf 34638576050203) (lf 34638576050203)) (node (lf 991321) (lf 6051225687487578062860) (lf 991321) (lf 991321)) (node (lf 3260711) (lf 130854232637520) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 981894675969933364) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1103473178103300116) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 720657309608706068) (lf 6913040483) (lf 6913040483)) (lf 1026906486276390940)))) (node (node (node (node (lf 1204357) (lf 1026915279751708683) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 116556286296116) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 134700241584150) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497435301) (lf 7969849205141493235732) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217805837) (lf 1008916274136809483) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275464) (lf 1080989262411497526) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979639883) (lf 1103500669249847366) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 828755800259641370) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 131950456012912) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 8265123239698251857992) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 680003) (lf 7453367386077380771848) (lf 680003) (lf 680003)) (node (lf 3162371) (lf 828759099868315690) (lf 3162371) (lf 3162371))) (node (node (lf 102814874558611) (lf 864785694508711980) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148527) (lf 8855473108646722584676) (lf 34638576148527) (lf 34638576148527)) (node (lf 51683154083866) (lf 7305676342096147333132) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342661) (lf 108858631127110) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 125351036878859) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 126451891093556) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1103475378200330276) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7969714098252183502870) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980976582794) (lf 1008922871206674439) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 8265096210403906191418) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 7453115184498247565320) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124990128) (lf 972878685319921696) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3556941843) (lf 918820090991263772) (lf 3556941843) (lf 3556941843)) (node (lf 12953460881) (lf 1035937873511891016) (lf 12953460881) (lf 12953460881)) (node (lf 46734747664404) (lf 5534689831825006821388) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178765) (lf 101166881767472) (lf 3178765) (lf 3178765))) (node (node (lf 15944663597068) (lf 981879284820557868) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584112) (lf 1103478674856214536) (lf 4362584112) (lf 4362584112)) (node (lf 6510338127) (lf 101164465651724) (lf 6510338127) (lf 6510338127)) (lf 3162463))) (node (node (node (lf 11074183301) (lf 123154631229494) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 981894675969933366) (lf 11611185315) (lf 11611185315)) (node (lf 57729259987013) (lf 1103503965637296166) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 7969786155846221561878) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302673) (lf 119853881704459) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 8412616123096857378880) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 6493929528659879837704) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 8191120070829955956772) (lf 2023635) (lf 2023635))) (node (node (lf 116558702747780) (lf 918820093944234012) (lf 116558702747780) (lf 116558702747780)) (node (lf 102266595197074) (lf 112158239965260) (lf 102266595197074) (lf 102266595197074)) (node (lf 531476438982475846) (lf 8781316788803793485836) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 3293467) (lf 107764488405060) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 126450682740788) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1103478675124649996) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 7010438369321756573716) (lf 53332287299617) (lf 53332287299617)) (lf 9328574471))) (node (node (node (lf 13490069641) (lf 1035930178205564986) (lf 13490069641) (lf 13490069641)) (node (lf 15503581351) (lf 1008922871206674486) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874249) (lf 134701986414640) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177901) (lf 891795194960723990) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 1080989262411497483) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1080969471739166784) (lf 11879702699) (lf 11879702699)) (node (lf 1071978770998051014) (lf 720650714149552136) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528440295513) (lf 828755801064947750) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214764553) (lf 1080949680529866780) (lf 2214764553) (lf 2214764553)) (node (lf 34088820228122) (lf 1035944470581657684) (lf 34088820228122) (lf 34088820228122)) (node (lf 66526426865737) (lf 7305604284502109274124) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 122058139566174) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 109958276907060) (lf 1318945) (lf 1318945)) (node (lf 55530505150531) (lf 1103489670777962516) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913024035) (lf 6493992585651732906004) (lf 6913024035) (lf 6913024035)) (lf 85771235967004))))) (node (node (node (node (node (lf 90117) (lf 837764098019508268) (lf 90117) (lf 90117)) (node (lf 53330676293661) (lf 1026932871938015284) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 1103512760522489876) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 7453250299084138692628) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 918839882200645643) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 116556286296118) (lf 12416589991) (lf 12416589991)) (node (lf 119310502109321) (lf 134703731900490) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 972859988790345750) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 126450951569419) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 8486421118188385828936) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192781) (lf 747672311913824264) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007277) (lf 909828290939273254) (lf 2007277) (lf 2007277))) (node (node (lf 48380659286024) (lf 94566053478444) (lf 48380659286024) (lf 48380659286024)) (node (lf 102816351084699) (lf 8855464095949909688410) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901705) (lf 6272613637970259607564) (lf 8120901705) (lf 8120901705)) (node (lf 3244337) (lf 8191246189211708604484) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335431) (lf 9060139060) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079184) (lf 119854821228596) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907571875973) (lf 1103473178908606496) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820014244) (lf 891794097059708948) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 86321394720901) (lf 109959216431111) (lf 86321394720901) (lf 86321394720901)) (node (lf 90067113590792198824411146) (lf 131949449314358) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 134704670638160) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 828759098794573850) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 8412490002516081475612) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 8412724213885960978504) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 7969885227341442498568) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 972878685991010346) (lf 3260675) (lf 3260675))) (node (node (lf 6862900449933387776138) (lf 8486403088396713525292) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732412989545260630046) (lf 126451891126374) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066907) (lf 765688909446594572) (lf 122610245066907) (lf 122610245066907)) (node (lf 3342663) (lf 972888577166475338) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 9060679732) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 1008908577555300406) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 134701180911652) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846534) (lf 7969732112650693017622) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647185) (lf 1026937269984591883) (lf 647185) (lf 647185)) (node (lf 26391299309580) (lf 1008908579166224442) (lf 26391299309580) (lf 26391299309580)) (node (lf 130305886871749) (lf 6493920521460625080328) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 882793494874718240) (lf 974931) (lf 974931))) (node (node (lf 3556941829) (lf 837755299711893532) (lf 3556941829) (lf 3556941829)) (node (lf 1466419) (lf 8412670172889455689804) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 6272559594774731063308) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3326221) (lf 972874283515314224) (lf 3326221) (lf 3326221))) (node (node (lf 88521223348365) (lf 1026915280154820652) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 1103492968507588616) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321435) (lf 855760900383555596) (lf 15101321435) (lf 15101321435)) (lf 3228009))) (node (node (node (lf 188423) (lf 9060679734) (lf 188423) (lf 188423)) (node (lf 15369281669) (lf 1080973869248479286) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745223) (lf 1103490771766001706) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 101165136740374) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1695883) (lf 1026943869671735392) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 8043735284817523802176) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 675614716265152520) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 855785095276511268) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3691175955) (lf 954848890963263516) (lf 3691175955) (lf 3691175955)) (node (lf 30239992635415) (lf 8412724220483030745172) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901717) (lf 6493929530858903093260) (lf 8120901717) (lf 8120901717)) (node (lf 3178789) (lf 1071965575314260038) (lf 3178789) (lf 3178789))) (node (node (lf 6375858207) (lf 102262634922036) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 134699570298892) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 6272586620770541846548) (lf 123710025179297) (lf 123710025179297)) (lf 85771235524636)))) (node (node (node (node (lf 286731) (lf 954857684640038923) (lf 286731) (lf 286731)) (node (lf 87046201075363972919820304) (lf 112158239719476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926681079912863791333380) (lf 1103473178237517846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 891813891221798932) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 105560230330379) (lf 1400971) (lf 1400971)) (node (lf 11879620745) (lf 1026943867054456886) (lf 11879620745) (lf 11879620745)) (node (lf 118760746287240) (lf 134706147819630) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129856897103) (lf 1071939182069088278) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715085) (lf 126451891093515) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 8043735289215570313288) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298487312) (lf 792708308187611144) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577716415) (lf 101166210678822) (lf 16577716415) (lf 16577716415))) (node (node (lf 50031738724379) (lf 954857684640120876) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 1080983765390327898) (lf 102816283967642) (lf 102816283967642)) (node (lf 15034163412) (lf 7453223273088327909388) (lf 15034163412) (lf 15034163412)) (node (lf 3244351) (lf 107759119499332) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 109960491499572) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 123153356161076) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1103489671583268896) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616135) (lf 8191327227616722354196) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 1008918476045942860) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082649251) (lf 8043681238323460374586) (lf 102816082649251) (lf 102816082649251)) (node (lf 981897982156300426) (lf 1103512765085892696) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129454063665) (lf 6272631663363885400096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403111059) (lf 900805692213329948) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607919) (lf 1008916275747618888) (lf 132504104607919) (lf 132504104607919)) (node (lf 981901281160872082) (lf 909801896888844296) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3350935) (lf 909820588586516522) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 918828890037256236) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 1103463281693196296) (lf 12953575599) (lf 12953575599)) (node (lf 122060489244826) (lf 7453277316283856453644) (lf 122060489244826) (lf 122060489244826)) (node (lf 3342667) (lf 999917871512141912) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 109960223064118) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 954868679756480566) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 1103478676869480486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 747680008495218710) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385031) (lf 116557561544788) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 8855473085556978401338) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756131049668) (lf 666607517010395144) (lf 129756131049668) (lf 129756131049668)) (node (lf 679987) (lf 87967910199328) (lf 679987) (lf 679987))) (node (node (lf 117108525670547) (lf 7527172387765978988572) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 1008918474770874444) (lf 3959873587) (lf 3959873587)) (node (lf 5973368855) (lf 7231790286609372577804) (lf 5973368855) (lf 5973368855)) (node (lf 3260687) (lf 972881985465417790) (lf 3260687) (lf 3260687))) (node (node (lf 86321998758028) (lf 1080958476622889004) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115624272032) (lf 134699302060040) (lf 106115624272032) (lf 106115624272032)) (node (lf 14967070927) (lf 909804097522712588) (lf 14967070927) (lf 14967070927)) (lf 3244399))) (node (node (node (lf 1237127) (lf 918836587893719098) (lf 1237127) (lf 1237127)) (node (lf 56628540137507) (lf 1008918473160097846) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729796874309) (lf 1103486374122078256) (lf 57729796874309) (lf 57729796874309)) (node (lf 58830516477995) (lf 1071957876451164182) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433759) (lf 123154631311456) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 981890279936835648) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 6272586614173472079880) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 101166076264484) (lf 8121147495) (lf 8121147495))) (node (node (lf 10604437638) (lf 8486529180390187106332) (lf 10604437638) (lf 10604437638)) (node (lf 531454995955236886) (lf 1008922872817385556) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 794713) (lf 7453160222693544607756) (lf 794713) (lf 794713)) (node (lf 3162407) (lf 1071967774337515594) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 105561169854516) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 1103466581033435156) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062240) (lf 6493974571253223391252) (lf 123709958062240) (lf 123709958062240)) (lf 954848892238331932)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900883591462956) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 1035944469373550644) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853827) (lf 1103490770423824406) (lf 117111478853827) (lf 117111478853827)) (node (lf 57181383442500) (lf 999900282278887444) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 42333143965709) (lf 981894679258415176) (lf 42333143965709) (lf 42333143965709)) (node (lf 101166882275492) (lf 123153356161078) (lf 101166882275492) (lf 101166882275492)) (node (lf 50032947060803) (lf 1103500669115629636) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503521126143398363182) (lf 828752501724708890) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879587985) (lf 9060679786) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 954873079279550536) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 101164197412872) (lf 696403) (lf 696403)) (node (lf 16510599358) (lf 909818391173873702) (lf 16510599358) (lf 16510599358))) (node (node (lf 87421711769747) (lf 94566053494828) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244511) (lf 1035951067651424352) (lf 35738356244511) (lf 35738356244511)) (node (lf 1794139) (lf 7453232280287582666764) (lf 1794139) (lf 1794139)) (node (lf 3178821) (lf 8781560015069509140550) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 116557561364532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 125352379449396) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 134700912672800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 4353927054535982596166) (lf 828750302432985110) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 6346382602072256233604) (lf 1080976068271767563) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837764100167843978) (lf 8855337977568157040698) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535388921925) (lf 6272523563778688778248) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129386946608) (lf 882806692772347936) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14161240211) (lf 1080949679992504348) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 1026930674257133640) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 74773770665992) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 909828291610361904) (lf 3260681) (lf 3260681))) (node (node (lf 18143888187405) (lf 954857686116761644) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299262110) (lf 1103472077786349576) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1826911) (lf 882806691430170636) (lf 1826911) (lf 1826911)) (lf 3260753))) (node (node (node (lf 10000375941) (lf 116557561364534) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 105561169854518) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 1103490771497566246) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 7453250300183650320406) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590002182) (lf 1008926172627337306) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 7527172407557188288576) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062962225558880396) (lf 6051207670890045292552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 7453250307880231714852) (lf 2007251) (lf 2007251))) (node (node (lf 116558702747794) (lf 900805695434719260) (lf 116558702747794) (lf 116558702747794)) (node (lf 3959840787) (lf 1026932873280389196) (lf 3959840787) (lf 3959840787)) (node (lf 5973270551) (lf 7969660049559096819724) (lf 5973270551) (lf 5973270551)) (node (lf 3195163) (lf 909834889216999492) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 119852807667764) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1103472078054785036) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 6124994653782087483412) (lf 53332690018385) (lf 53332690018385)) (lf 3252619))) (node (node (node (lf 4899020805) (lf 1026922976333217803) (lf 4899020805) (lf 4899020805)) (node (lf 88859811120685952352403462) (lf 1080976068271767606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 134701986218032) (lf 57729259970569) (lf 57729259970569)) (node (lf 58830449360938) (lf 882787995705966614) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1187857) (lf 123154631426144) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1035933474525855808) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 7305631303900850290696) (lf 14966972615) (lf 14966972615)) (node (lf 7986798647) (lf 7969885242734605287460) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214780937) (lf 1035913683316555804) (lf 2214780937) (lf 2214780937)) (node (lf 32439015923739) (lf 1026937271326900308) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287332425) (lf 6125012663782550487052) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 999917876880851032) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 1008916274136809524) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1103478675661520916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 7969714097152671875092) (lf 7181475939) (lf 7181475939)) (lf 1035913683047514123)))) (node (node (node (node (lf 1335429) (lf 94565113888779) (lf 1335429) (lf 1335429)) (node (lf 864779649745649808) (lf 1008926169741606964) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747322053) (lf 1103512760656707606) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260036) (lf 7453367392674450538516) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 80999653353768227677749252) (lf 1026930672914726923) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 125352379449398) (lf 101166882259080) (lf 101166882259080)) (node (lf 58829979607107) (lf 134703462809670) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194287) (lf 7231889373497756303386) (lf 16175194287) (lf 16175194287))) (node (node (lf 1812111379) (lf 131949449314315) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491191824) (lf 8412697192288196706376) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 679955) (lf 882780299124572168) (lf 679955) (lf 679955)) (node (lf 3187075) (lf 7969786166841337839658) (lf 3187075) (lf 3187075))) (node (node (lf 120407060603027) (lf 7527172396562072010796) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576148511) (lf 1035953266674679908) (lf 34638576148511) (lf 34638576148511)) (node (lf 51683154018330) (lf 7453250294686092181516) (lf 51683154018330) (lf 51683154018330)) (node (lf 3162439) (lf 8191327255104513048646) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 126452897726516) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 131948912394292) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 1103478676735262756) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805726941383) (lf 720658410730946582) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980775231620) (lf 1008922873824018516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 954865382698156090) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633099844) (lf 630578719991365640) (lf 43985633099844) (lf 43985633099844)) (node (lf 132507124990128) (lf 101165808025632) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 29139004465171) (lf 954848888547098652) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 1080973869248757832) (lf 16174817457) (lf 16174817457)) (node (lf 119311307530389) (lf 5682263784414951669772) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 1071957878195994672) (lf 3195149) (lf 3195149))) (node (node (lf 17594132365324) (lf 1008900881645305900) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584096) (lf 134702523547656) (lf 4362584096) (lf 4362584096)) (node (lf 6510338079) (lf 972878683977744396) (lf 6510338079) (lf 6510338079)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 126452897726518) (lf 13221666949) (lf 13221666949)) (node (lf 15369281699) (lf 1008916274136809526) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 134701315325990) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 855785094336987158) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433745) (lf 119854821228551) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 8855337980866691924032) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 828744803935240200) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 765702103586127908) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 8265096193911231774748) (lf 1237015) (lf 1237015)) (node (lf 3557179428) (lf 1080976068808933452) (lf 3557179428) (lf 3557179428)) (node (lf 531476438982475798) (lf 5682272791614206427148) (lf 531476438982475798) (lf 531476438982475798)) (node (lf 3326235) (lf 909835988728627270) (lf 3326235) (lf 3326235))) (node (node (lf 4228112411) (lf 7113982004) (lf 4228112411) (lf 4228112411)) (node (lf 5570617411) (lf 134702523580428) (lf 5570617411) (lf 5570617411)) (node (lf 53332622901328) (lf 675621313334919188) (lf 53332622901328) (lf 53332622901328)) (lf 123154362793995))) (node (node (node (lf 900799099506311300) (lf 102263910383674) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1035923583015338118) (lf 1026937269984591926) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 1103512762401538096) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676941) (lf 7969885235038023893014) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 125352379449351) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 7822338331533634011208) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434569) (lf 828752500516749320) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528373178456) (lf 828759099599880230) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 5972959253) (lf 954857684640104492) (lf 5972959253) (lf 5972959253)) (node (lf 32438948806682) (lf 116556286476372) (lf 32438948806682) (lf 32438948806682)) (node (lf 8120901717) (lf 7453178237092054122508) (lf 8120901717) (lf 8120901717)) (node (lf 3244331) (lf 1071978769453793374) (lf 3244331) (lf 3244331))) (node (node (lf 6509830175) (lf 1080973869248479284) (lf 6509830175) (lf 6509830175)) (node (lf 55531042021443) (lf 1103490770289606676) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181459523) (lf 828752501322055700) (lf 7181459523) (lf 7181459523)) (lf 1080949681804935196))))) (node (node (node (node (node (lf 155653) (lf 864785690750451723) (lf 155653) (lf 155653)) (node (lf 6509830161) (lf 1035940071326974004) (lf 6509830161) (lf 6509830161)) (node (lf 46734412128261) (lf 1103466581167652886) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504007363) (lf 828759098391920660) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 1026926277217255488) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 1008926169741606966) (lf 11879637129) (lf 11879637129)) (node (lf 118760746303684) (lf 16443179088) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856929895) (lf 82470352060438) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5436088337) (lf 1080990361923141643) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 918844282260521032) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 7305676339897124077576) (lf 62128917192777) (lf 62128917192777)) (node (lf 1999084) (lf 101166210482214) (lf 1999084) (lf 1999084))) (node (node (lf 48380659269640) (lf 864785690750533676) (lf 48380659269640) (lf 48380659269640)) (node (lf 104466155454634) (lf 1026940569861783642) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709622493385) (lf 7453205258689818394636) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260721) (lf 891820485338775620) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597575) (lf 9328574516) (lf 1597575) (lf 1597575)) (node (lf 1008911880453062800) (lf 1026943867054456884) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377247941) (lf 1103478676466827296) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 909808493958610964) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 109960223457352) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 864793391090106426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 16442523728) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913489) (lf 972878684917268506) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094675) (lf 8486276978811053899804) (lf 10403094675) (lf 10403094675)) (node (lf 132503030849709) (lf 8486511190180933402696) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 8191246156226359771144) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 101166479114282) (lf 3293443) (lf 3293443))) (node (node (lf 8043492070650799079562) (lf 900814490588217388) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405487) (lf 1080990362460094566) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245001371) (lf 8781415867995595816972) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162443) (lf 1071967769371410506) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 9329115188) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 102262634922038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 1103500666968145956) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720846502) (lf 828753600967917590) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 253963) (lf 1035944469373550603) (lf 253963) (lf 253963)) (node (lf 24741830492172) (lf 8486529196882861523002) (lf 24741830492172) (lf 24741830492172)) (node (lf 112713566560397) (lf 828743704423596040) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 891800692518862880) (lf 974899) (lf 974899))) (node (node (lf 5704687637) (lf 837755300651417628) (lf 5704687637) (lf 5704687637)) (node (lf 3691421747) (lf 8855392030659290234956) (lf 3691421747) (lf 3691421747)) (node (lf 9002984002601856041108) (lf 6493920523659648335884) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 8781623053369664536624) (lf 3162383) (lf 3162383))) (node (node (lf 720662262378037388) (lf 1026915281094344748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 134699301863432) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195679) (lf 7453367388276404027404) (lf 123710025195679) (lf 123710025195679)) (lf 3309929))) (node (node (node (lf 319495) (lf 9329115190) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 109959216431158) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 134701583564842) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282196226605860044872) (lf 972878684648833046) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1302663) (lf 1035951066443415563) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 8412670166292385923136) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 882806693040783396) (lf 2007269) (lf 2007269))) (node (node (lf 86871553228934) (lf 981870487788011548) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307581975) (lf 8486511196778003169364) (lf 34638307581975) (lf 34638307581975)) (node (lf 729173) (lf 828744804203675660) (lf 729173) (lf 729173)) (node (lf 3195173) (lf 111063023091786) (lf 3195173) (lf 3195173))) (node (node (lf 10805829787) (lf 1008911876090232884) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1103500665357533196) (lf 14161584323) (lf 14161584323)) (node (lf 15101313240) (lf 6493947549655459119124) (lf 15101313240) (lf 15101313240)) (lf 85771235541020)))) (node (node (node (node (lf 548875) (lf 954857688331354156) (lf 548875) (lf 548875)) (node (lf 106113677910173) (lf 981901273039798324) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115941660810297348) (lf 1103478675795738646) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139264581) (lf 909828289731313684) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1663115) (lf 105562176946240) (lf 1663115) (lf 1663115)) (node (lf 12416491657) (lf 1035951066443415606) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 134702925938750) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 828750302701420570) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 126453166309478) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 8265096218100487585864) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 891813890416492552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040845503) (lf 1071957877524906022) (lf 16040845503) (lf 16040845503))) (node (node (lf 85231410240267290920763402) (lf 1008900880973873196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1026943867457142880) (lf 1564735) (lf 1564735)) (node (lf 14564360392) (lf 7969732107153134878732) (lf 14564360392) (lf 14564360392)) (node (lf 3277119) (lf 972885278631592004) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 112155286732811) (lf 1335443) (lf 1335443)) (node (lf 3422855203) (lf 1035953265466703924) (lf 3422855203) (lf 3422855203)) (node (lf 8412670172896167502018) (lf 1103490771094913056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616103) (lf 6272586621870053474326) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479093893) (lf 1026932871938015243) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 8265042167208377647162) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981896882577490058) (lf 134705073422430) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129789796432) (lf 828752502127362080) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 12013723795) (lf 954848888547082268) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 8486529204579442917448) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 909801898499457032) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 8191264189316566958122) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 8265096202707324796972) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 1103464381204840456) (lf 12953575583) (lf 12953575583)) (node (lf 122060489179290) (lf 7969786150348663422988) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178833) (lf 1071975465952804952) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 109955995058187) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 981890277923356726) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035937878814244998) (lf 134702523793446) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 8781397859094644441110) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 385055) (lf 116556286296071) (lf 385055) (lf 385055)) (node (lf 130304007577771) (lf 1035930176930496570) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713499443340) (lf 7969660047360073564168) (lf 112713499443340) (lf 112713499443340)) (node (lf 64877763379250) (lf 972865487422292000) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 117108525670533) (lf 7822320292945868685340) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405347) (lf 8486529206778466173004) (lf 3691405347) (lf 3691405347)) (node (lf 6376071239) (lf 7305577262904345001996) (lf 6376071239) (lf 6376071239)) (node (lf 3293455) (lf 999903583229689918) (lf 3293455) (lf 3293455))) (node (node (lf 87971467526284) (lf 109955995058228) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115624206496) (lf 1103512759717183496) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967070879) (lf 8781559983183671934988) (lf 14967070879) (lf 14967070879)) (lf 3285391))) (node (node (node (lf 1368199) (lf 954865384912748602) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 1026932871938015286) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 1103489672657010736) (lf 44535120437257) (lf 44535120437257)) (node (lf 60480320979018) (lf 7969849206241004863510) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1695903) (lf 123153356161031) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1008911877701107776) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 6493974564656153624584) (lf 13893198023) (lf 13893198023)) (node (lf 991351) (lf 972878685588357156) (lf 991351) (lf 991351))) (node (node (lf 2214780949) (lf 1026906484061798428) (lf 2214780949) (lf 2214780949)) (node (lf 1573049) (lf 8486529211176512684116) (lf 1573049) (lf 1573049)) (node (lf 8120901705) (lf 675616915288408076) (lf 8120901705) (lf 8120901705)) (node (lf 3211559) (lf 118759604551760) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 918844280247222324) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 1103469879568367636) (lf 15235342531) (lf 15235342531)) (node (lf 15101264032) (lf 828750302298767380) (lf 15101264032) (lf 15101264032)) (lf 981870490002604060)))) (node (node (node (node (lf 1106053) (lf 1008900880973791243) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 116555346772020) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571876035) (lf 134700241387542) (lf 125907571876035) (lf 125907571876035)) (node (lf 57181383442468) (lf 101165002719252) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 24740957888517) (lf 1008916274136809479) (lf 24740957888517) (lf 24740957888517)) (node (lf 96768164659336) (lf 1035953265466703926) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829040083011) (lf 134703328591940) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175194343) (lf 828753601236353050) (lf 16175194343) (lf 16175194343))) (node (node (lf 792721505079361672) (lf 8053932043) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62126769446957) (lf 8855392028460266979400) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107603027) (lf 7969849198544423469064) (lf 6107603027) (lf 6107603027)) (node (lf 15973728446) (lf 8781559997477323096102) (lf 15973728446) (lf 15973728446))) (node (node (lf 102815008792731) (lf 837764096744439852) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356211759) (lf 123153356243040) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232909840411) (lf 828755799320117260) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195205) (lf 972886377069412422) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 123154362794036) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 126450951569460) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 1103512761327796256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526599) (lf 7231844335302459260950) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 112158239719431) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 900822188109135930) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921869) (lf 7231754255613330292744) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107185) (lf 891813892027105312) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 85769960456220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 1035937872572366920) (lf 132504104607917) (lf 132504104607917)) (node (lf 48384216547396) (lf 972852293282758664) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293449) (lf 101166881570864) (lf 3293449) (lf 3293449))) (node (node (lf 17594132414484) (lf 8855392013067104190508) (lf 17594132414484) (lf 17594132414484)) (node (lf 1581121) (lf 1103473177297993736) (lf 1581121) (lf 1581121)) (node (lf 6510338139) (lf 891813890684928012) (lf 6510338139) (lf 6510338139)) (lf 3293521))) (node (node (node (lf 11074117765) (lf 119856096297014) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 918844280247222326) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 134701315129382) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642343) (lf 7969759134248457289750) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187979) (lf 1026940568519524363) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 7822320312737077985344) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131000460) (lf 6124994647185017716744) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007219) (lf 765702101975515172) (lf 2007219) (lf 2007219))) (node (node (lf 116558232961156) (lf 8486421093999130017820) (lf 116558232961156) (lf 116558232961156)) (node (lf 12550824099) (lf 8855473095452583051340) (lf 12550824099) (lf 12550824099)) (node (lf 5570617367) (lf 8191020978444014092300) (lf 5570617367) (lf 5570617367)) (node (lf 3244315) (lf 107764488208452) (lf 3244315) (lf 3244315))) (node (node (lf 4228128799) (lf 123151745204276) (lf 4228128799) (lf 4228128799)) (node (lf 4765294659) (lf 1103473177566429196) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 6493929535256949604372) (lf 53332690018337) (lf 53332690018337)) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 1026922978950807610) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745419427) (lf 112158239719478) (lf 11745419427) (lf 11745419427)) (node (lf 57730333810761) (lf 1103500667773452336) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175177957) (lf 882787997316579350) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 1035953265466703883) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1035933475465379904) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 720650712538939400) (lf 16040714439) (lf 16040714439)) (node (lf 974903) (lf 8191327236412815376420) (lf 974903) (lf 974903))) (node (node (lf 5972959255) (lf 1035913684256079900) (lf 5972959255) (lf 5972959255)) (node (lf 34088820293674) (lf 1035944469642133588) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526963769429) (lf 6272586616372495335436) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 118759604682840) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 1026930672914726964) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 134702523645972) (lf 1613893) (lf 1613893)) (node (lf 6778806339) (lf 720657311219318804) (lf 6778806339) (lf 6778806339)) (lf 85770967531548)))) (node (node (node (node (lf 1597573) (lf 1080958476085461003) (lf 1597573) (lf 1597573)) (node (lf 1008894837821505680) (lf 1026940568519524404) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840344261) (lf 134702523695130) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260004) (lf 882786896194338836) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81000833945388945089052676) (lf 1026930675532202056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 1080990361923141686) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 1103512763877933126) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 7305676349792728727578) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 131950724448368) (lf 5570207763) (lf 5570207763)) (node (lf 11216124835161333678096) (lf 981894677043822664) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107586627) (lf 7969876220142187741192) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 792726999885283370) (lf 3195139) (lf 3195139))) (node (node (lf 120409073885339) (lf 7822320301741961707564) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 1080989262411546724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 50033282596890) (lf 765688907835981836) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211591) (lf 972886378143219782) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 7113965579) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 8053932084) (lf 12013854883) (lf 12013854883)) (node (lf 6912811079) (lf 134702523777060) (lf 6912811079) (lf 6912811079)) (node (lf 135805726941351) (lf 6272631657866327261206) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139275) (lf 1008922871206674443) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 954865383637680186) (lf 24741897609229) (lf 24741897609229)) (node (lf 43985633099788) (lf 630578721601978376) (lf 43985633099788) (lf 43985633099788)) (node (lf 16175186096) (lf 1071957877122252832) (lf 16175186096) (lf 16175186096))) (node (node (lf 46732801122323) (lf 1026906483658768412) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686353) (lf 109959216709704) (lf 16174686353) (lf 16174686353)) (node (lf 117112149942421) (lf 5903624713299868942348) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 7305766433879904206896) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397525) (lf 8855446056262632734764) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738289045536) (lf 1103486371437723656) (lf 35738289045536) (lf 35738289045536)) (node (lf 6376087583) (lf 101164465848332) (lf 6376087583) (lf 6376087583)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 9329000502) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 1026930672914726966) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 1103512761730449446) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454227529) (lf 882806692101259286) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695889) (lf 119856096542810) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 900825486644019264) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 7010438362724686807048) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 828759099465662500) (lf 1859795) (lf 1859795))) (node (node (lf 3691241495) (lf 8412670146501176623132) (lf 3691241495) (lf 3691241495)) (node (lf 3557179412) (lf 8265123246295321624660) (lf 3557179412) (lf 3557179412)) (node (lf 1777753) (lf 6051207673089068548108) (lf 1777753) (lf 1777753)) (node (lf 3178785) (lf 108863999836230) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 8053506100) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 1103486371706159116) (lf 5570650179) (lf 5570650179)) (node (lf 53332622901280) (lf 7969669061156398088212) (lf 53332622901280) (lf 53332622901280)) (lf 126452897726475))) (node (node (node (lf 1138699) (lf 1080966174479351866) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 1035944469373550646) (lf 11879637157) (lf 11879637157)) (node (lf 119310502125765) (lf 134702926594110) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 891795196571336726) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 125353386246244) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 8043699260418551283784) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 738665112659066888) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121139304) (lf 855785095410728998) (lf 8121139304) (lf 8121139304))) (node (node (lf 5972860937) (lf 1026915279751774252) (lf 5972860937) (lf 5972860937)) (node (lf 105015911276715) (lf 1080980466855444564) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769417) (lf 8191048000041778364428) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309867) (lf 130854232637544) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293663) (lf 109959216431156) (lf 53330676293663) (lf 53330676293663)) (node (lf 46734412161093) (lf 134700107169812) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181459491) (lf 828753600833699860) (lf 7181459491) (lf 7181459491)) (lf 85771236081692))))) (node (node (node (node (node (lf 286725) (lf 900814488306286603) (lf 286725) (lf 286725)) (node (lf 6510092321) (lf 112157300195380) (lf 6510092321) (lf 6510092321)) (node (lf 55531042021381) (lf 1103469879702585366) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007331) (lf 7969786154746709934100) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 1026926274868150283) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 1026940568519524406) (lf 12416508041) (lf 12416508041)) (node (lf 110514207752328) (lf 134704671424600) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856929871) (lf 8191327228716233981974) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436219409) (lf 126451891093511) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 8855355999663247949896) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 7453250292487068925960) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577847519) (lf 972878685722574886) (lf 16577847519) (lf 16577847519))) (node (node (lf 1269787) (lf 900814488306368556) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 1035947769116541018) (lf 104466155454618) (lf 104466155454618)) (node (lf 123159866671304) (lf 6272631652368769122316) (lf 123159866671304) (lf 123159866671304)) (node (lf 3309873) (lf 972885277557784644) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 102263909990452) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 123152416636980) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 134702523744288) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273482311) (lf 972858889278717972) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 112710479126669) (lf 109959216431115) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 7527172404258653405242) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 134706147213392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856913457) (lf 101165405372442) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 774704904928591900) (lf 12013707411) (lf 12013707411)) (node (lf 12953460911) (lf 1008916274808094792) (lf 12953460911) (lf 12953460911)) (node (lf 14698569923) (lf 891787499989942280) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 7453367404769078444074) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 900814491527741484) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405471) (lf 131949449314410) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410684874907) (lf 828759097855049740) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195211) (lf 118754235842640) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 102263909990454) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 900825483422728246) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 134701181108260) (lf 127007486173379) (lf 127007486173379)) (node (lf 1071983720075411622) (lf 7305658333195195957270) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385035) (lf 116557293109332) (lf 385035) (lf 385035)) (node (lf 26391299260428) (lf 8855464078357723643962) (lf 26391299260428) (lf 26391299260428)) (node (lf 130305886871693) (lf 7010429355525432049672) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 7969885240535582031904) (lf 811091) (lf 811091))) (node (node (lf 46732801187861) (lf 7379562406379015110684) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 954875279242330188) (lf 3959857203) (lf 3959857203)) (node (lf 1098995421161226388) (lf 828743704692031500) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211535) (lf 891817192172601406) (lf 3211535) (lf 3211535))) (node (node (lf 87971467575444) (lf 1035922480349102124) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115288670369) (lf 1103500665089097736) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321423) (lf 7453376395475658784780) (lf 15101321423) (lf 15101321423)) (lf 3342697))) (node (node (node (lf 581639) (lf 900822189384204346) (lf 581639) (lf 581639)) (node (lf 1026915284114751620) (lf 954875276826345526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259986953) (lf 134701583761450) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860028488) (lf 999900282413105174) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1433735) (lf 123154362876000) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8486457142587358347328) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 675614717875765256) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 891813892295540772) (lf 2007253) (lf 2007253))) (node (node (lf 86871553228934) (lf 981870488727535644) (lf 86871553228934) (lf 86871553228934)) (node (lf 531458844581576742) (lf 1008922871877861460) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6510288969) (lf 7231799293808627335180) (lf 6510288969) (lf 6510288969)) (node (lf 3227941) (lf 972888582535184458) (lf 3227941) (lf 3227941))) (node (node (lf 10805829783) (lf 1026926274868150324) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 134699570495500) (lf 15235326147) (lf 15235326147)) (node (lf 123709958062240) (lf 828747003763834900) (lf 123709958062240) (lf 123709958062240)) (lf 837755301926486044)))) (node (node (node (node (lf 286739) (lf 981879282806915083) (lf 286739) (lf 286739)) (node (lf 123705863954589) (lf 1008922871206674484) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681115943860034904068) (lf 134702523662358) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 55531981545509) (lf 101165002522644) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155085) (lf 954873081225707592) (lf 1155085) (lf 1155085)) (node (lf 12416589961) (lf 123152416636982) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 1103490773510832196) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503521126143666995246) (lf 6272631660065350516762) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10805715081) (lf 131948912394251) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622125) (lf 8412670170690432434248) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461164236816) (lf 101164197216264) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16510730462) (lf 7453376409769309945894) (lf 16510730462) (lf 16510730462))) (node (node (lf 85232590831888008332066826) (lf 1026915279751790636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1026943868396666976) (lf 35738356244535) (lf 35738356244535)) (node (lf 15034163400) (lf 738667311682322444) (lf 15034163400) (lf 15034163400)) (node (lf 3309887) (lf 7969903275824812474438) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597587) (lf 112159514787892) (lf 1597587) (lf 1597587)) (node (lf 6644080675) (lf 125351439925300) (lf 6644080675) (lf 6644080675)) (node (lf 7822338331541218279556) (lf 134700912476192) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273252903) (lf 828747003898052630) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552835717) (lf 1035940071326973963) (lf 112711552835717) (lf 112711552835717)) (node (lf 783720904639398026) (lf 8412616119798322495546) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 134706147213416) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129789796400) (lf 828753601639006240) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14161207443) (lf 1026906483658752028) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1026930673317609544) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 972852292208951304) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 909820590197129258) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 8412670155297269645356) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 1103466580228128776) (lf 12819325103) (lf 12819325103)) (node (lf 120410617757850) (lf 792710507210866700) (lf 120410617757850) (lf 120410617757850)) (lf 3211601))) (node (node (node (lf 11074084997) (lf 112159514787894) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 1008911876090232886) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177416278150) (lf 1103486373450989606) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129454243941) (lf 6494019608349008805910) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647199) (lf 116557293224020) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 102262635315258) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062962225558880396) (lf 666607518621007880) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 828753601907441700) (lf 2023669) (lf 2023669))) (node (node (lf 85771907383428) (lf 8412616103305648078876) (lf 85771907383428) (lf 85771907383428)) (node (lf 3691405331) (lf 1026932872340865100) (lf 3691405331) (lf 3691405331)) (node (lf 7986733145) (lf 7453151215494289850380) (lf 7986733145) (lf 7986733145)) (node (lf 3326223) (lf 104465953521726) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 112155286749236) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 1103463281961631756) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1008928926708908190) (lf 972854492306014220) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309935))) (node (node (node (lf 1630343) (lf 981886982677020730) (lf 1630343) (lf 1630343)) (node (lf 10847144907794593103878) (lf 1035940071326974006) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745221) (lf 1103490772168654896) (lf 57730333745221) (lf 57730333745221)) (node (lf 60480320978986) (lf 7305793441184017317910) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695919) (lf 123154362990688) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1026926275271098432) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 828750301493461000) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 101166076461092) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675913) (lf 8855464061865049227292) (lf 1543675913) (lf 1543675913)) (node (lf 1531963) (lf 1026937270387376212) (lf 1531963) (lf 1531963)) (node (lf 729161) (lf 675616916899020812) (lf 729161) (lf 729161)) (node (lf 3227943) (lf 12348883024) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 954873077803057204) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1103472078591655956) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 7231844334202947633172) (lf 1859683) (lf 1859683)) (lf 1026906486007955484)))) (node (node (node (node (lf 1138821) (lf 1008900883859898412) (lf 1138821) (lf 1138821)) (node (lf 123708011454621) (lf 1080980466318344244) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 1103500666028621846) (lf 117111747289283) (lf 117111747289283)) (node (lf 55531914428452) (lf 1071957876316946452) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 42333143932933) (lf 1008916276754251848) (lf 42333143932933) (lf 42333143932933)) (node (lf 101166211170440) (lf 125351439925302) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979623499) (lf 134703462613062) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058063) (lf 6494019610548032061466) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1204243) (lf 9329115242) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 954873080219074632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 745555) (lf 7305793433487435923464) (lf 745555) (lf 745555)) (node (lf 135255903944894) (lf 972868785957175334) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 120407194837147) (lf 864785693569187884) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356211743) (lf 1080987063925211232) (lf 35738356211743) (lf 35738356211743)) (node (lf 51683154083914) (lf 7231889365801174908940) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227973) (lf 999907975236288582) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 123154631229492) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 1080990361923141684) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 1103473179177041956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143526567) (lf 720658409120333846) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046280383705464964) (lf 112159515148364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 918836586618650682) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 7305541231908302716936) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175186156) (lf 909828290536620064) (lf 16175186156) (lf 16175186156))) (node (node (lf 1220629) (lf 864776894657511452) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 8855473093253559795784) (lf 132503030833297) (lf 132503030833297)) (node (lf 48384216547348) (lf 999873891047030792) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326217) (lf 972878686393663536) (lf 3326217) (lf 3326217))) (node (node (lf 17594132414476) (lf 954857687056285740) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356162593) (lf 1103475376321282056) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034719) (lf 909828289194442764) (lf 53332690034719) (lf 53332690034719)) (lf 3342673))) (node (node (node (lf 13221601413) (lf 123154362794038) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 954873077803057206) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 1103500667102363686) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454243913) (lf 828759098526138390) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187975) (lf 1035947767908483083) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 8265042170506912530496) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 6272568599774962565128) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 7969759141945038684196) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 918820093004709916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824083) (lf 1035940072535146572) (lf 12550824083) (lf 12550824083)) (node (lf 6375923735) (lf 666609717644263436) (lf 6375923735) (lf 6375923735)) (node (lf 3277083) (lf 972885284000301124) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 125351036895284) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1103475376589717516) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 828744804740546580) (lf 53332689952801) (lf 53332689952801)) (lf 3219847))) (node (node (node (lf 9731907717) (lf 1035930175722176523) (lf 9731907717) (lf 9731907717)) (node (lf 15503515811) (lf 981901273039798326) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852041) (lf 1103503966308384816) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177933) (lf 7453376400973216923670) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 125351439925259) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 105561170198592) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 7969714090555602108424) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 972867686445547556) (lf 2023655) (lf 2023655))) (node (node (lf 5972877321) (lf 85769960898588) (lf 5972877321) (lf 5972877321)) (node (lf 34088820293658) (lf 8855473099850629562452) (lf 34088820293658) (lf 34088820293658)) (node (lf 6510288981) (lf 828747003226963980) (lf 6510288981) (lf 6510288981)) (node (lf 3162411) (lf 1071975470918910040) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 1035937872303685684) (lf 14966841503) (lf 14966841503)) (node (lf 46734412128323) (lf 1103486372243030036) (lf 46734412128323) (lf 46734412128323)) (node (lf 7181492323) (lf 6272631656766815633428) (lf 7181492323) (lf 7181492323)) (lf 85769020735499)))) (node (node (node (node (lf 1138823) (lf 94567060668460) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079196) (lf 119853881704500) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125908377215173) (lf 134700510019610) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099004218327990436) (lf 7969876226739257507860) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000834017446539126980612) (lf 1035937872303685643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 126451891093558) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 134703731048522) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 7453250302382673575962) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 774704901304713244) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333661712) (lf 8855419050058031251528) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6107586579) (lf 882780300735184904) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 909828291207708714) (lf 3227907) (lf 3227907))) (node (node (lf 120409073901723) (lf 8043681230626878980140) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893935505438) (lf 125352379498596) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 423388398255423514) (lf 7969759128750899150860) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3227975) (lf 8781623065464292442182) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 131948911951883) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 131949449314356) (lf 15235080355) (lf 15235080355)) (node (lf 6912860231) (lf 1103489671851704356) (lf 6912860231) (lf 6912860231)) (node (lf 131407143297191) (lf 6493992586751244533782) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 1008922874092453972) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 981886980462428218) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336164282380) (lf 5534689829625983565832) (lf 42336164282380) (lf 42336164282380)) (node (lf 16175169712) (lf 7305793446681575456800) (lf 16175169712) (lf 16175169712))) (node (node (lf 3557007381) (lf 85769020948508) (lf 3557007381) (lf 3557007381)) (node (lf 132504104607889) (lf 1080973869785677896) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307415701) (lf 6051198665889813790732) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260685) (lf 7969885249331675054128) (lf 3260685) (lf 3260685))) (node (node (lf 88521223397517) (lf 1008900882584829996) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362469408) (lf 1103489669972656136) (lf 4362469408) (lf 4362469408)) (node (lf 12913153249393756454942) (lf 1071957875780075532) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342687))) (node (node (node (lf 1105927) (lf 131948911968267) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 1035937872303685686) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874311) (lf 1103478677137915946) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 891813891356016662) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 1026943869403299936) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 918839884214009920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 7231799291609604079624) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 7969786163542802956324) (lf 1859763) (lf 1859763))) (node (node (lf 253975) (lf 8486457122796149047324) (lf 253975) (lf 253975)) (node (lf 29140413874196) (lf 981901274113589332) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510288981) (lf 6124994649384040972300) (lf 6510288981) (lf 6510288981)) (node (lf 3244321) (lf 972886383511928902) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 1026922976333217844) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 1103489670241091596) (lf 6644392003) (lf 6644392003)) (node (lf 53332622835744) (lf 675621314945531924) (lf 53332622835744) (lf 53332622835744)) (lf 9329115143))) (node (node (node (lf 106507) (lf 102263910498362) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 116555346772022) (lf 12416508069) (lf 12416508069)) (node (lf 110514274869385) (lf 134703329247300) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 8781541974282720559126) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288473609) (lf 125352379449355) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 8265060189303468556360) (lf 16040468655) (lf 16040468655)) (node (lf 53331750395977) (lf 828753600028393480) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121139288) (lf 882806693175001126) (lf 8121139288) (lf 8121139288))) (node (node (lf 5972959241) (lf 1035922479140732972) (lf 5972959241) (lf 5972959241)) (node (lf 105015911276699) (lf 1008926171352268890) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288969) (lf 8781343810401557757964) (lf 6510288969) (lf 6510288969)) (node (lf 3178801) (lf 891820483728162884) (lf 3178801) (lf 3178801))) (node (node (lf 4362346525) (lf 954875276826345524) (lf 4362346525) (lf 4362346525)) (node (lf 55530505183301) (lf 1103500665894404116) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 6494019607249497178132) (lf 15504023779) (lf 15504023779)) (lf 94561490010123))))))
set_option maxRecDepth 524288 in
private def p35163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a392c72500251c8e39180128e3f1c7c009471d8e3a004a38cc719002543ae1b881db05de0e7281ec0652079404e0459012a017022c805500d811640327fec0591ff9129e04684a68177021c05d40b7810e02da30ec6e50c393f1e0368fc68953023425444ad811a12b213dc06d04f50ad604582b4855b022c15642af81160aba158c08b05610ace04582b28a871b9c2a1444b80de112a03dc06900f502d604380b48167021c05940b9810e02e20b3c06b02cd186e372861a8c471b94311461f8dca187a310c6e50c41152637385488a8b1b9c2a245418dce15022a3c6e70a8d3f0e0448fc2834b02240d241a38112068a226c06f0899113e037844e9fd70fa47f54fe180a23f827dbc06d1f6d43860e190e0a1d319ec38250e783ce41260359048a1cb048c0b4c06b02d1438e382867b04cd43860858087016a3f2c059416580d6059286fc67f05b543761748103076e0c5a0b5c06b03ce05aa86dc67f09954366179839ea1af07ac2f1821ca1ab178c10f445180de11423c7c7bd0f1d1eae3c887aa8ea31f543a850d380fe03e415f8041013543460178434a19f0d1c366416583ce0592866c1e701e1432e01884349fa3022c7e850c989e61932863c2bf01f240ea83bc611173109be032826e81a716fc06990770f751d2e3a580d2a18b01941b29054a187145c7e9509d8026427439e50c18f3e027a85fc32701e142f619480f0a1771aa428450b98f361cb2335c66b0d99127e1ec849ea0ab4154069503d85da40f23d3c7d70f4d42de04582f901e112ae04684aa8e8b018406987450faa1cb403a800720810cde19b80f0a16b044c10e44af811a12ba859c06d05f603c24a3c3b7128d42c637a86cca15f043426a50a1a14212ba856c037013d42ae398877aa15303fc2708720a14b136403083d92149429e03090a588c21102851c7ad0a11428601280f0a13f043435f474f8e9e034a84ec7d30e3d426e06987450faa1cb403a449f8cd2127a84cc5d72109425e39887b08e43119c0308720a12b0dcc36650938e8a034a820d04104dd42463988782a11f0edc18e508d8bae143282ad05504e11e363e6878ca097004c069904b0e391df63de877ca117048c844c06b03ea059a3cbc7d30f2d421e09190688f3f1e7c06947478e8e034a826c37101a641340c64fdd81a63f74283508581a614347eecfdd0e89420e398873c85470dc415150818a2e16d42cc507f81060a8a83ec7b70f221d0a83dc77d0f7a1d02393c7270f6d41e615284930efa004c3de8724a0ef1f343a550758a2a41ce2bd85368e9b1d340695071868e0d72837c217079941b62c08fbca0d7194437e5037821640da3b5c1090ed541a603581f302c9415e1a3835a8eef1f543bb476f8fa61dba398c7d30e611de63bc90570631418e0268fec8e771f5c39d5039a0720c6282ad0550edd414e03290628f4707440d780d3013a1e7e3a287d50e711dce07c82bf06311dae043804b01651cae3d1872781a61cac3a7471b8ed61dcc38d87270e5a1e8482947498e92034a390c0d30e8a1d2438d87210e5a1e7c829d05300e9419e3e9879ea0cb1dcc3de87a0a0c708c4137506183e6417e035816aa0bb03c40138166a0b7026c18b90598e76415e3eb8780a0ab1f4c3a447878e4e1e1a829c009088140de04381c3206d1d5e3e68756a08f411c3b550518faa1daa3a9c7d70ea51e6e3ea879aa09f063c069904d8ea6412e3eb8746834f02240d3504982460592823c7d50e5940fe045903e9fd302347f450458e4e1dca821c5f30cd941063b980d30e4e1d3281fc303056106a604481a8a07b08c413641a9825606a281dc3172073034c3bf87d50e8940de02980b2a06b02240d450338d2a1c42818c6e70836150273fc23d047e1b8a723ce7f1c8e18b473e502f8a0a176a816c079090d40ae10085dca053029c26a50278dd6196437d50258a2614da2acc6f1087a1562811c2370065408610383baa03f145c2cc501d84060eea80dc16106d1406610b85eca02f0e1c1c48355055d0cae19f832b01e11826016802f0c11405605382150391404e1218305055d404637a856b201f05842ad500d86060ab2805c301055d402633d84250995401e20480130f261f5438c45618ac240162898534a0070064017842ea0030e1c1c5808b046a0c0c1574fff87520e1a7fec127029d3f6e1f48fda96ab023427683e9095d2d365a68b550c9e196c5ab4b5596b619445aa4b4d96a62d4432a8b4c9ff73fec697845f1a453fee7f78d3308c634827fcc00700020b9c1378ff786321dac3ea877e9feb03647f9c0dd0b9d3fc606e80ed04393fbe23a845d1a4d112603784489fdb01a4087807a8473038c0748032846f08dc11c86e29fd701bc27684489fd313bc2574fe78d6e1afc17f8fe589ee03c27f1c1eb0b9d3f860878069090601ea3dcc7d50f713f7e0918150844b035c0728220843f089406c821e9fbb1f543d64fdb811a13b42534fd98dde3f5e2c086fe9fab1b4c3824fd3892e165a7e8c30505613f3e24b86709f9b1b4c7e5c67f0e093f2624b859c9f8f18fc7db4fc58dda15c437f4fc3826606925b4c5690ac62da27e0c6ef0dfd3efe291852500653ef637f86c506b53eee18a86b29f730d2c1c783749f6f08ec180827a9f6b16d47d9c5170b2d2b5e2b4856d15ad3ec6576856715b93ebe28085051695) (ReplayFast.packedGroup 6 0x48560f783810345484e089921183d203c2907c4c30e094836089920b83d603c2904c4f5089d481e17c82c9046a0ab2902c1e905fa0f141d94f3d878e0f0c79e52039b7a00fc70a5201809e01ea59bc65f0cb62cda8ffc6550cb2194459851fd8a2a16628fdc5f30c2d47e68ed80f101120e2a8fbc4b50966352a8fac315077147ce6a981771a7147c60858d50a3df0ae483f51ed8d521de63348778a3d700dc25a809ca3d3165424e507b857641ea8f3c05902a941ee04d907b20fd43c6176866921e147963ab873f0139478e0ec811f0319478684b8508a3bf420c04d51dd8cd21a428edc08b060603c28ecc1312069475e11582bd20fd475605482dc854b0b9411582b90549474e274862b08814746354831ca39f07b48e6c12b02cd46d627691b4a39707bc1c08303076547261c0900ca38f0b5408680b6a38b02c40e651c38be218528e0c5130abe14da8dfc1250345054e0ac801902a546f620e861aa3771b7430d51b98a4240c28dbc5210a8146d61f4844a886f19d435f442d885a007421b51b3868a0d6a8d8c5210a8546be2908546a35b01fc0418902a35702c48d4c19d0395469e20f8548a34b109431051a38b6616aa8d0c6d50e09466610b83ca9afb0fd42a04905833a16aa472c6030065235e19d83d0918b107426a48af8a6e227e36186fe8fe7081c2f047dd829a151a300c6030c0200ca19bc5210b510c9619283368b3f453c3874379810202141bc85110b3e167446b459f913e22bc472859f06f21b6438786990d361c4c3ee807d0102021403f80830a4e14a422887f30bd207a48b68d7d1af2155c0b38d5a8fe714a436c870f0d321a6c38985a703de467c0d183810bd245b46cd4379913e22bc472859f0fba01f40408085120a23148cc87f322e2235c1bc8877a33e1c521bcc38d23321fcc45788e50b3e020404185ab033a0de443b519f8d361a648ced1770bd1466e34d80f0a33322bc472859f0bd207e4040807f036d465e37686fea2ef085410780f0920b241444f517383f217a2482c6e722ee1c12481c3150585167e04080850b66170c46b85170b3d227e8cb88d7113e231445788e50b8602140418903120a242e3418670920b1c3c374890b11eb158c37f489f915e2394482852122e61ba448586fd0cc2196c44f88f50b0a107c2a05173915e23942e185210b521c4c387830b22e5465e04080850a2e1672457c903115e461c47a91958dca1c128c9c6ed0cb61bea8c8c3350d75463e1a3837a915f22bc8bb8904a31b0c148c5c235055d22be8c488af0cf6240c8c388f4a313021403f917ea30f02140419174a30b15a48c1c6e90dfd460619683c8a2ff140c25e517d83f20f328bdc70b070d45e610181b6a2ef0214041867511ea240c8bac5f30ce545ce27886a0a2e314542ce516f80ca1e8483390450e92002c137516d810e042c078516b87c211f42245169895612bc1f184d4a2cf0f642339165888242e403a4da985d60bdc6d4516389e607948ab85a3042a173a8b0c03d01fe11cc03a515f85d20edc3a6878f07393da67b385511ed145766e686311b8d456e02580b4a2b307b409581a2a2af168c7e142378dc608dc019860104cd455609281e5037a068a8a9c0fb008612e404f51518346069c09985a88ef30ae41158778a29f1b3c382514d807601d28a5c5930b9d452601781270252114431ac6350c761b8a8a3c6b50681451681b81c300a60b540ac91438dce1c121f6c3ed07d61b8a826c08305de41328a0c7690e4944fe823826ea27b1a64387513b890201ea89cc4dd0f9144de0f483b2a19b01ac866513581d6086a899c1f7076544c633b8704a25f0dc40ed818ca25b07dc7f2512b85aa1c12894c5d90a0d449e13780110881449627984509fcb0c2c7f2512389e6113a890c3e109e61122878c2bd21e1447e1a38374a23b12e404e511b8c5e372a88cc1791d61445e1a58376a22b0f842245113806210c27fbc2e70c5a1a9c7fb826ea1471f2485151118c220952880d1010765443e1f08450a21b1894228510b86de0632884c23704cd441e3988074a20b13d41f0844aa20718bc8329052a2030c2c38750ff8c5e43f61ea8440a1f70c2c87cc4f501e11de61728779054943de3d68506a1eb00b413350f387c210ca878c0410456026c83d82a4a15706ac3b543e7a15601d21f2c3e707ca1b8a877c1dd0f9143b616b8704a1c3094c3b3877aa18f0b9c860c0f900820afc82d50ad8a0212ea854c51507fa14d2853c4530b1d424e02990e0a11f1dbc1365065a0ca110282dc07f20b5423603f90c6a0ab01fc860504180ca41027f7c06520a91e8e07b87a29f630214854471b80ce1c6a151c08305452b5e26e908c8faf0ba4847449f810a127a3eacad71f611f4e26d90a68fa301fc85647cf88ee3fba03ac06100e90636040818c84db0194136409f80fe027a152c0830549063e040818e832302040c8444180ce110204dc07f013509ce032827284e30194138449d810a127204ec07f0139028603f80a08f9b140c25d471f8fa61c7a3e1c7d30f851d9e3e987668f931f5484947198faa1c623e3c7d50f911e963ea87a48f231e443e847c58f221f1a3dfc7910f7d1ede3c887b68f331e443cc47bd8f7a1f3a3ddc7bd0f891da63de87688f2b1f343dd47618f9a1d8238ec7d70e391d963eb87948e531f5c3b240138e52)) (q (ReplayFast.packedGroup 6 0x161b882bb05460634002800f1ab50a8e3ac87570efa1cfc15180070135359e2ca819087470bdc1d14d5b85ca41ea475c06303c21d32469c10b037e02ca468c3f10dc5232e2d28fda84e70bb413948ab85f60b2c11d82ae912704bc0b3487f843217a243ec1c9039a049481a487b89e20fc42544879831648ca43ac875027e05144ae4875925e0504508487180d64172437c69510db1bdc387486b8dd61bea433c5f30c2521860f491da90bb07240e38053016d21662ff861a908f194c413c5f10c25200e04c84c08fe31a143f3c5f70cd919ae33f80b105b9152e20a842300650d8e00c90d08123024443f87f110fa024c42386ef1006216437e86ff0cc2195432d886710f221d42a5808d011621ec2ff838d0dde021c2b48871247e1f9c1b4836706c6365404c886b083a13322a5c345104d0d8e37b855d011a09a41b186450e1a152c3358f6890b3024443f87f110fa211c377885910f2195437e48598dde1bdc389887b10b23f5c43848598b6602342e1886f0a2e3f4c43586fd0dfe196c2b18875201221b2429d13f00e91fee2d985de8fe30cec21b8093012221fc40187f10fd621e23f8c8750676021c0458651099f3c946de82bb1e7102560a08de48123133c04a80910fe2490446e47f1904248fc3fe834b031648cc48b44cf812a0d2c0488093011a022c41084cf106623743f888b711d6245a3f8c91710420a7c3739225071a1c141e4867b061a211448087ed849e0b02267c091104202541a5809311a21fc43fd8853122e0a7c912838d10aa243437b87110d0619bc2f989010cf62474479808d010e022c26787ed083a141445448558de617dc3664853a48a1fc2427c67709a1209637b903290031ba41c687108ff7023404485110a2a16bc46e47f9857e36523f8c0930122025441088f306961fc448e833b01260f243f089168fe322dc0458503122e1fb614f8f208fd70cec3f4c6950d791f9625a8f548fc30e3491247d98be21b32249c08d011216b21a9c3531ada12cc6b34353896a12dc73940e38a06176a04ac093011a022404a885901c62154419885306a616cc2d64353810e02242af85130bba07e429b8137038a1f940d68e8c81c72164043808901c61f940e481f90b6a0d462b585dc81c7062c8408858812b024c04a923f0fca062c24988008123024c91587e1104a22ac07187e510b21fa40488095a4822152048c853010e02240c5851522e21664048884f0132356c0dc816d036d0246271818b0fb2021c03e808b01124914430885d053e126c6ba8e2d06f6024404a81e10d920d4c1a8866f0e3a1a243a347e9906621540c58493811602242498e9881c71f84412922b012622ac3f587e90696021c04480e303160dec6bb8e2f05760af41bb8ea31d260d9413e8e9481c748ac04988250fd620cc1a580e30056005c46987ed0fe2161444984491fda058472f8cdb08c2398a3f8c7f10ae248ba3f8c38d1d2d1fb604983cb071a058491847e990661fb48a186ef0126023404587f10fd223ac3fc47f1a48a19ec3fd87f10cb61bf23f5c7e1104a024c45587eb11960a7c1a58087004e005c045837b1b2a06c40a88e009197494c46547eba4a61faa45fc4030c2522ae45588be91d70a7c24b8f1e91c7100c29a48bfa47e22fc2bd8fc110b122ae91f808d01161b9c41988d311c623ac14f8f1f092e43a445548e3906e005c045802911c6099c1278ed1053e23aa412d2591fb2209292ec24f20ad496e24b8fb4904b20943f25259901a3f64429883310aa49560c590809023173c38a480d8aea465a3f0c8010fc2494c40647e19002024c91588331022022492a87e10316058471740939f8a024a92bc14506b9495691f8fd9102d494e37788f4a48b19dc92252518b0a1502927c345246d49361a2835ca497021c04481caa47f021c044923ea46f04fc1ae4825904a48dc838524989ca491e34987bd0e99124e14f885c891f123c249904aa48b023404384d0a48717cc30a5241811a02242e185aca47f085c0e4523d8aea22ba91dc4970cd948e628a8536a46f021c044901b826e072a419c08d01121f7a3f1c7e3028204fc41947e38fc605143f54e9786963a4637a901a9bcb144c2b28536812721fc0498de50ffa062c46e8865011a02242d685af0b66144429088d11bd31bd40b085650ab53796432834b010e022442281cb1bc704dc1ae4d718be60a7c1cdc4970ce50e6604380890391024e043808901261ff46f1839b10420e64043808b011235c448b829f1aea0afc74b4d71810e022c0448d711d1e0aec7484de3908a378612390568fbf14842d7439b810e022c04482d907330f1c0e4409381260e640d58087004e005c0458089029e211409f8d3b1bc20af46f143998356021c013801701160224144814f108a04fc69d8de50576378a049c86506960ddc1cc839b1042021c0459235104206ac3ef83b5011a021c03e8027002e022c044828905ba053c422867f027e245c45b8d3b1bd237940498491207548d619682d8a4670a7c1bd516789c2459a918c6ef06d13a3604380891d1a35dc0d98de6a45f022c0448ea51e460dc47a5522d871e0eea915c02701be059a914c30d0d61489e02b80b6a44b0a7c1ba52238482090c37152218dc6090c1c5521f81060b943a6521d810a138c3e4521b85e6078c3a4521980a6485e08682cb016d) (q (ReplayFast.packedGroup 6 0x20408f81d92095340e2b2856b0ae22daa680c6eb0df933f61a286cc82bf18c4749415d80d601a40ae815f24c6338a65ec73d0ece09520afc15f02ba01ac23084671d0905760af8cbd08b61184233815d1f1533260df80b4997b057466447278a2a14d20aec15d1c52057c3938cbd02de114c0348cf50b1e178c2ab8d30997b05b4393415d8e4e05b40ae815f08be11842298e2300d233f46928cbc99fb114c0af845f08c2388c0348025002a10c465e80d7002a494c05b443b8eda09ba0aec15f08c238a43938d01007e34dc21d84531c46009400a80231cde49e41e387051a5a10c4258867f21c603ec22f846100da01a402f8d031a16057467e4d2d81f6117c230806d00d2017c30c8d031a5a342c67e84b502b939be23092609a6f114c73780e9004a130c254443b80d249842f185571a6d057611482e71f1210ec39e815d211d3dfe2d281a49b2701fc0428d929a031c9c034815f00d6340466d846120b93406034872702de340279ec3d9213934069338d0e82bf1c9c680815e9cf30b9c8608d29876a0db2692c4c90e0934060b7806f00d63402690c315077d34267bf846d08e63e62682c473191d340673c84791cf9225e0d98896996f020c118871c912f03dc04e415f80d201bc690815f0f9e348a0afc06900de348444b872700d633846868bc108a6009400a816102da057c67985e31a4a1c1465b867f0cfa10c46644cb789ba01b403780691a02039c06b8cb71a0a0b9c17982f51a123cf48a38d289a0b3e0c036806f00d23404073805f00461d243b7903d1a093e0e073806f00d2008c0418d05855e341265bc0e701ae01bc034801501f6041c65b8d09016e19dc1e3834099971b742a3489780d201bc22988970b1e348a664c06f00d2332468b8d2108d6349a664c06919923e0468f4cc988b211547c1472799921c9c03780691996345c693806f00d23e6e2358d209f03117c9444ccb99961c9c664855700d601a466f845919cd33267c0847308da332493e4f89857e027a7c0ccc90e4e01bc7bfcf811efd3afe33a88589993119c22d8ccb0e4e01ac2ab8e748e4f38a475f80691992332c0358557197e119c6ef450b8e4e142a664c06f00d2332475f8e289f0b0a7c7dc4e2980de01a471487cf1f0a3e246904f8588c611946994e299c52414c7c44e2980de01a47144ccb9f0a3e6c6658f94a4db08c482050a782e63a22829c46708c23e9a7cdcccb1f123e127cbc2ed20a53e260378e209f0b332c03780691ff6349c03780691ff634d403780691ff611746994ec58e521e02760c6790e0910ee1738229057e415404f843b0e7a1dbc1374e6f8e0a388e01280150dce1b942194ccb9996388c7378ec508a63e1422a80691f12347c29f8ec09f1301a45e587049f0b332c7118e6f1d8a3e0e0348d32997734ac25b8cba9d8b01a422f84591d7e346a737ce23199601bc0348d211cde11ac75f8d169cdf388c034806f1a4d388e7118e6f08b611b4037806b1f2e39e42f18ec49cdf332c7378e229f0311e47c24ec1804a0054219867b085d3afe29f927e9cdf114c01280151cde14fc219842f1ce71b948744e6f80de01ac73984611f0639bc2f18ebe9ce73e2473985e302e63b02711d0a71c463e047cac46108ce4a127c0d26f11de01bc034856d1c533fec69a4e23a4de23bc03780691c4638a445d857924da348c7c084731f3938a68538e2301d203940378f951f3649d42a04e23a4de23bc665806f1c4649c4477806f00d222ec2bc926d1c5149c629f842511be197c7ca8f9ca4cb1b141ae4f95a4de15b44774e2388a601bc0348025002a10bc29f8f951c4638846904f9588a6009400a842f0a7e01bc0348e299c42348a711c06f00d21f3a710ce2108ee11e47ce4e219f2a11ec7cc4ccb80de01a46658cc99992388423c8e229997332c2308e28999701a49328ccaa4df17442b3926f24e2114c2c79286a513116468d528780d234ba940c5ff0c3949fe010927b802a05523d1c0810f4549c693d926f250249c4942856724fd4a162328fa6a4e34a04229927124fa4a0e22d8f8aa503114c23d84670b1e49fe0378f94a4fb01bc7cc527ba4de49ec714c4671c5149ee937806f1c41192e32586d70c8d49e607280d7044549be93c847908ee49bc229806f0b1e3e7275fc1731d7d49e62b3806f24de01a48538d22a4ef19fc05884d4a4eb14842e7527384523c7a938c53f0b2149be034845f08c211748538d34a4d303a40129268a4db114c2c3526b903e210c12788fca4d319dc254526780de01a4686845f1a2549960378069199e117c66451658022001c8b2526380de01ac0348ce708be3382930c06f00d233e422f8cf2a4bf0d1442a52598cea186a868c06b00d2434269bc46108be34da929c67d0e0949168488318912f15ac2b78896a45f34440ba8cdaa1a337b48688cc500d601a4915c16d19b543460358ded00d233ba6f6cded02e605e46eb4ded9bda05bc719507b99c605b4665505d82de398a819c19d038d376e0b981791bb53b160b98ec49fb70ea41e64fd780de01b42ff86489ed3144c2ac4f21828a470278fc2e720811c6e38d826e9d471b7437082449d3308a4749c2f504dd3a362a081549c5f141c6bbd1070f6135b6025810900f51ea626c84b3093a10243cb87a88efb13d4225475981da037411142a387c6129a007c5a32069) (ReplayFast.packedGroup 6 0x367465980bd001a000c03f808308c201d4396879b23a6368a194c80b010601fc04087ff101212c4323859b11d221d44418d7524d21fdc03e84ab032e03c419488d89107020403f8e23113603bc27884ed055e0ac40188243095a06742d58d731afe35e436c8882913712ac254803107de2414159487591c21ffc405859b0c8e01fc0418da1101212c46ce8875003a226c2544875901601fc0418d9d0ffe166c32388e91b4220242588875113713c42768d99113632ce6598d95051e1af244dc0bd00061184675807490eb01fc04180811aea19d425584a90b4e00c401783e304ce365c6c38da3029e18446a1854710e9201e44d824f100d33ae05e80c900fe020c39b87b70a1a2b5c2e88ff11b05243e00d801d11f30abc07784a891c31ffc2cd88e91c461fdc40484b111f203bc18284a907d2238247cce23101212c41578031095213c427688e1810a020c32588b106f122ce38787150db20e042d548158c621c6a405c7ff0b36191c3fb88090962202c40a881d11f2042c2f4810d0fee205404280830cea22cc7968f2b1d62175c8c388e09167036c71182af056208d4459490b8d8e167247cc7f7102a202425880b700a6012c05c8081010a020c47c8e9f1a0e380c0df911891f312c405b801b1c460abc17c84b1016e012c02a8294905b06742d6480b8ffe166c32387f7101212c441680dd021212ac2548031003a0f8c1f783e90b56205440c80bb0382151c40e87ff101212c405d867504ce202a416c7f7101212c44749227017202dc00d801d0096015441684a901de13b4157880b103923de0ce88c38b561b841c5480b90120204041867511ee202c7478ed91daa06fc2f48eab0bae238420188bc9017121c405889b07fa230a405c24f101523de042807f097d23a640a87f780fe020c3fb488b905a02dc05d80dd107212aa416c01d00a646bc256481981b6037415780310951191e2cd87ff00fe020c32387f7921e1fdc33a926711ed191e3ff859b00fe020c416888b0c8e23a412382c5103123a6040808501063a7c0f8807f1b3619d44048815096201f476988d9021a471c7978f2b244e00540258f271a0e11b4308889b090e0ca427980f091b3020c042890b0d79191e44587ff0b3620b440a8e230c8e036c15782b1046a0cf4459c6750102021403f88b31af6362c1c088c9900a043c14a48b382120a52323c7ff0b362054711888b105a19d400580c7010a01fc4598d930c8e36ac464823504ce0abc6e5804f00ba0c1465c8dc51b9a4584316913e8c8f020403f80851af607c47118d930d6a0be46e58dcd055e18b4011824306f242dc2798646919301fc04280811af607c403e829500d21af4443c4f7060a03c2402c08500fe37046d58d85079a0edc44388049167388c40484b1016e006c0258055055e0be414a488b8ffe166c4048815096202f4006800301920204042807f010613bc25484ab006200741f183f107d216944458d751d363a7405b81091d4233ac22a80750e5a1e6c22088b18bee19ca445c08100fe388c15982af01b60c0c18280b7070e35fc6bc8d730db6220e318864d06f120b640488150962207640e8681010a01fc04182c5097e19cc12383f50bde187a40dc4f322d5206640a881d0cea461c40c48158cfa19e4407d18711f11fde48786791035166e3ff9271102a02042cd880900fe462447488b30bda07e410b81b70fed202e201880a8b3720542d988090102021403f880f1106462425f859b11d20fd420188d9116646dc464480f911620542d988090102021403f91ad1162462425f859b11d20fd4201880f101620b48db488b902a222a938c7ff102a20248c488e911661792443c24f110d49be36d8384a4531c541e686832451235619683cc916720544168869119122c6441881a915b100c25f482d902a20242c2882c91431bb437d482d810a01fc41688a0910719f447b4873826e0d8241fc5850bc920f610b85e8907306748054815901220e40428083230e19c43f886730d060de4363886d102a16cc7e988d52312170c470481590da16cc33e8fd3101e46242e18814907302140418671010a01fc041926f05852026042807f010620f433e86750cf622c445988090ce21fc4339868306f21b2437b871105860e3418a8883244a20e241ec83d00fe020c456867f0cee206447c88f705860c544438081010a020c33887f10ce61a0c1bc86c90dee1c441bd83a910e520f6938883f0cfe20f2938c08300fe499e12782c490d305146f2483fa30e206a41ed187116120e61d48868905b140425e47ff907219ec41e882d24ce20fc3ff808500fe020c338926f8d5212f2933c675107320f48c388388fff20f403f8083230e20e433e82c30ffd498e1d48710a4c313c418286a08e37459438d4273846209ca8ffc05902ad456e32d86551589451e20191faa1c7197432b866117353fee2308d089c4338847fd50c187160b2480047cf9c4234cc3e78d349f2b27d45878147129d38867ca8e20a13b2de42018b56a11f193c32e865b1671421659991ff1659003e099800e9fcb01a40848fe4a0bb08a4179826ca0a704248ad4fdf809a3f7a805c5210b553e0e0f891be9d27181c0194e6f8aea1bea714c3d709661272711c23b201534de024846b0c22102a095c12b20d134c6119827a9a5b0ba408386ab2109349602b80b29a17)))) (q (q (ReplayFast.packedGroup 6 0x28b290dc4030a2614e290ac5632427157c5c751d58ac6365e28988e29ab70fa427684a891cf1b841c348df946645d451e48c1833a38a2444c26105b522169378712844b3c9c112483b868a20c628b86cc8feb1a0c821422586f608943f7d1a10715089611281a5005e38842574225a32a12841bd808d091a3c9c4378d07075e1c141d486d30d9e16ac387868323aa005406b8d871b26089441887f52086230446f87ef1b2e22123fac2250fea231c4448d9711cd20c6418884310761bac6ad51d5864a475407851d1865a01ec14a51ad811a3efc2a0854307c6052c019515d840644628abc65b0cbe27ea83acfc1151d41ce10085e09aeb02346ba80329fab163c2a14e9b8cb6197459e4e2f803a35d61f18d748fbb109c3ee4d7d8aba35f26cac125029d364e10d85e89af345542f348a582ba22926bac14f0a8d0dee6bc837b01623f546ba8d93206a072c8f3815505c2006c17c82b49b2700b401782b501de12ba6bac0eb01da455a5c1c187231d2e061a2835e92df00944b74b5f853a45d2562c14520e92afe0aa81ca957700bc00e815492df03a4257496587e212ba4a1c22303910dee6bc8fd520e60dec4a18e2f1b2a2d5414e848d1aea45d44b2890b0ce219cc34285ef1b322b140c5896a92cb2dc44b7915d158d250e7178d9516aa0a742468d7522ea2e0c33886730d0a17bc6cc8b8086f735e47ea837b20e6259455d829d12860e346c94abb853a2aec0c5918e95772aec56785151d3525966bc8fd506f62afc4b28b5f2313051c83850738d6e38be278830522ad242e485867286f735e47ea8d7506f5366637b864c9aeb090c15a80ef095e27861f8907293bf0be46cc4243848638ba1bdc29d091a35d44f0917506f6277c50e818b125d27864f08a1f126245760c59170a2af0ad401884aea29f15d42bc8b26a29315d42bc8b28a27f107442c511d87ea186a88dc3f510b144662da85dca0e70f8c30d505b8752364a7eacd7f1af21c146c986cf07623f54387504d8d8e19ca7eac4f1095e3f541f180a909a93f962f88cfc9fab12bc01291da9f13061c1c34f81840606ea797c5f10c9e184a6cec32d1b393cb670b86a91c1d388627883310d791f3e71087ce9e57453c89e4f278762341a76cc10721453b562898e9a9d3b13c435d4d799d3a35e2769c30323393ac62899072958b45d43388ac70d0a2b1274ec08d094602c47588ed3039616ac2948ed505c208d402c8e9c9dab0be415a801b02a93b4e75884a10946066c0cb80b11da63b541704ed3811a3b4a76aced5065e42da76ac02301ce0ad2769c23504be3a72758c0b10942128c046819d055246ac0e485ab02521b841c3927b0066202402c82e09d5715a48cb4ea1887a18ca74fc2350c4135e66bc8fcd0b553a7615a80e700653a6e0a390729d1f051c91e4943a23e250a717c2350c3938a67ea85aa9c07158c8cb4de9828e14da6e6c2650c41372e20e84869b931b241ae4dc58b1a17926e0c1e501e136ae12383609b4b09843114da18ae615d45994d9d84c20b82447c15d111d35ee10181b49af335ec250914f1af1366e2898cfc9af3362c0468d790e25366618286b89b2f051c1018bec9b2b08ec18082b49b271c5438986f724c1362e06d80d9056a00b40d14d87824a055a6c2c3f52009360e0f282209aff0cc435f4d7b8702341a6bcc303242a07bc01080f09aeb28448ba8a149ae7051c0dc4d67860a1c521bdc6730d9217cc1bd89de9ab723d44214d078e0a1b3c3894d018ae615d44fe4ceb820238ba002c2e9000932de0ed904c996703e482d4b378ca234023d4c3d70f512b5e07c8d5a908f0ffc42348e9820e4742470c0652435236627a91489193021c7f2489780823e22441c065196d21d62338f80903b07746b3480f8ca22cda405c0fb2239202617e9212900b144c6f447ff8cee1afa3fbc10515ad1f5e08187d6893f138424f47d189b238a23b8c03f112d1a5e32791c28c8f03d43e8400f83e2003a2cdc1f122ad0e8e33c867706520e8c06e80b9016e23dc00e84ac874719e433b8329095612a447b801d01750ca640c890f016d02f602a826680fb166c3ff880909621fdc03e881d0cfa203a03ec80b010201fc04283291af6020c6cd86470cf2388c6c9807d01de0ac41c08715010a01fc34b84f51b960de43178dc680fb202c194807d00fe202c04180850652366c33c8e230cea02046bd87ff01b60abc15882350702362c19e88c880fb01fc0428dc9017a371c33c80831b361ffc03e8d8b046a0316157830505f21af203ec06f00fe020c0428d9b0cf2388c6c980811af6031403e8dcd1b961af431682f9216e3a6415881ed03de1dc41b78d6b1b821e341b283a2817b01fc04180851b3619e47118d930cea1ffc05e800d019203140638439100a362c11a82af04ce0c14027915d197245bc3e948058872364c042807f10ea32e4034807d22ba192c1bc407d8cea19e4040807f010a35ec0418d9b00fa1ad47e88305070203c40f2880490eb02f406480c7010a01fc230911b0e350ca63ff859b0fee202425888e906522072403c4ab095214841f1854686531ffc2cd88e910162024258807f010619d419480dd103212a4018801d07c60fa41338d971b32361c6ce8455205a201a194c7ff0b36191c474880b101212c403f808310ea220c19484f109da366403f80831b4a) (ReplayFast.packedGroup 6 0x270c341869b055e279482189d912d5279633b8705110a1b54793902923f1270e25783e30cee25bc0468715075e0ec407890af0d7526be1d48715110a13c434d8931095d23d604b88f5091a1fd445986770b3d263e33b9274844b19dc11248f5891a28947da8a1c9167025c24684ab095a03bc89e80310db61ba44598679055e0e2c0c3898111ea25f68b8897c930348544bfd1710dfe2e124becb49138626e24b9c40308022c124afc6031d3d257630686cc91a717a493a896f011a12bc8b4801d02161c1446980b30daa0e2c769838692af017421949558dd61bfa49fd1b3151124ee1278fbc92730d0c1c2437b9c4212aa112c22506f60cc4335493180620aba497c02d055d249e6e4866c924b093c9214923821602ca459c0971165243e36786d10c8522ce93a84aa915b1b6c36f8642846f278493a84ae812f123411b86790cea19dc6ad809710de226c45788ad12ba257c49d893d12c522be5b78b7514fe24f45bd48ad90de255c944886f135e410c341870f0dd249ec49f452f858e486c33643a38aae355204bc2370cee19d433c848d10de226c04b83a30a5e25b44bb8819966e25ca297ced516b22e7c94589c8874726044984097846e19e433b889b012e206445786770cea12341d18971138625621d1c86f0cee0e8c934808d091a14bc4e188ac913723dc44d84f1116522b64aa893d127114be4378675115a14ba457c86f0cf212344578929138e23dc472c29d116122be1d19269011a22bc4378679091a45d459b829d11ee2492457c6750cf2248c456c19d0396231c09b88ae903319dc43786750cf212344568818918f23dc8cf88b2915b22b450589c3146522b645689c312fd22b649788f7053a48f240cc97d1305055e33b92690cf2023438a888509e21a6c40c80f0812f06ac11b86771ab619d41d1807d0cf2123404b8147115a055c93c8a06915b051c4c79175053a230c4428187075206d40ff88e4812f21bc33b86750cf222b404b89c312fe282a460c3a91109025e1b78097146522b633c89830cf219d4437897c911f1eec3d041578132051c937848d1ae6061c25e81bb0b56230c0e8810507de0a74711890f095222c416182c502ae135c9398d40846f02346bf88ad09461284937859f0d36230449389e9118e08dc4f2808d111e10a412391b2946b15b437f49e5811a21444f248c7915a27a4460859f0d3612840468a35118e279251ac59f0d0621bc246898493d3067c1d885ab13631b643894985a0861f9c5b6493f966e26c2493c8c10b3e1a0c437848d142a1f9c50948c1a32a2302472c147249a2612460c8c11afe23944f48931124e25b4538893e93d3167c34188c1091a21bc821896b8fce25aa472c8ad1afe239424689e9146a051c93c8147249a264251ac147249a2a5a4f4c59f0d0627a2517c3450de61b324f4d04313b3051c76a8a6c91cb21bc4728a2f13b228d24f2c9d701e1276659b8a3c93af0cf435f48e59a0e21bc24688e50bca1574437848d13ae3f044ec48e591ca27ac4f289e713d215d443548e58ffe1adc1868683077e410c1018a248853188c30e842911c94a562b48b62a5270cec1e44a05a4de12840ce88f70b561b743709001070e188418184c508520abc0e48a050046218211bc41d046e186c311819d25231b7c8004dcb82261afa11bc41d09aa186c3b586df1b9601bc11b45a78b4e1b8a11bc6e5083a135430d86230dba1b5c02a8236a51f2a4c53889bea51b093c870c14506c142f610383bea0d70cec3ff4b43867a03c2572d1f9067a1af255fc10d0d7928160538abe915f22bc2ba924d151526ce0fc83be925b0cf485e48ad9afe28148eb88ad1366248449d895d14e224b24d9cd7f23ae22b48358ae5136629fc5388b6e95cb341c2468b4321c22b925a1cd5b091a2d0c944cb7324ff2a0c53889b6968721bc4d790430d061c541c6927f077126be5a189af16da29ec04c86f3251212fa835d1d7115a21bc4abca111426274450c893d8de641aa456cd7f140a21bc456928d127a255c493897312da100c12785f10c2d24f62468a0510de24f48708970927b4384297c96b127a17dc379834519fa1bfc297835ca51b2814246893121c224ba502c8f71e56226a456cd7f140a22b46bf8a05091a3b54870814714db493454d498fa49a263a503d24d14d928162468a051303281c4c08a2f2517100c04c84be940b21bc6ad836f091a025c4ebd0e11465025e4be897f012e02644eb84bf1f820fd41fe855d090a27d24bfca05166e280a4bec97d166e25fa93dd27b013212fc944824f2086486c163528987ea1bfc37e855d08de1214587527b9686093c1ad834514cd486e3418b4f861a1af2538c24f2365270e2019175097e0af48a349a9830e02646b948ad828e356c24689a91386026445684bf07ea0ff459784850aba40924e1ca71169d23461f788d0935326a490d89c2a4f3093c1b051d793c249e2870d27b2085025e8ba840320860bc425f91470132025c11590e123ad23e647c890f0652067455f4a71935229c41278b80a50f13c407852858db216aa4efc9df055d23e6016802f11f149fe18686b8a4fb493454949d993ae2764435c65110d549ee34186b6a4f312a493ac4f10d6d49c6123835aa4df14a40d085aa9a0f0ea468352678db63ffa579cb3715e548f691e9175166e28d291eca2f1162)) (q (ReplayFast.packedGroup 6 0x39cc54751d785f20aba547c5b3249a2a3c54290c314d5293e59391d70752293a593cb27247a151c932c13724f948f64d886d91daa293e36e838d1b96293c90dc3451d3d293e548898d23ea293a593cb27242b148441c819d0a8e172c2d781371ce612a4018898115dd44fe1d490afa02e0e2483ac3050e212c9e508913f1b9639cc8eb83a920ea15745935075a15e41d28ebc6e10db20e1c0f891a18b9e465627b8710a15f372c1d490aea27f44fc5085191870a404c371513f9b9638bc36c8ed5227e2c9e2a481372322493459351918ae241d289fc6d91daa372c717855d20ea42be7e08b269dab0ea43894b27950a2a44535898d1daa293a51aca35164d38be33d899712df151c4b78e2f09a525be33d896ea15b109482dc3e3095140a637283550c061b8a80dcb9716962cac795c49721593c9e10983cc9ae714443658d72946b1bb451a4e2f838238ba76ac31514220ee428886e1071a3e247e44ed3830e3f2274fd2710c3d38be30d92910c4538862a382ab1f7d24e649c835a9b5704dc6d54dcb8cea46526e4c6490c8a364e27a84489b0311d425d4d7f81d607dc80b4d758cf644fa6b9cde30a8d216633d842510b1341e1c681f907792e761a28b8d86be2e341624b91811e072a5c6c08f20352dd61a28b6f86ba0efc09b8af383f2071a56fc6610d6528962be8fc094270c545094a1f848e187a502c5ff0c3d23e647b88f90cf62812509c203077d281e15f836093c30f8c25649c3a3662a824cbc67b237526464c8865b0cc22cba4c8cb9d0cbe2cea460d05b118125be30d84250a8e19ec4b786df0c060fc457784af024a03b457981a48b3f10941bdc67b0c35055e04b86e702ae25bc512837b036e055c513848d1f6a287a1bdca070b3e055c1bd459f82ae281c25681b7130a167c4e4896d973e29c455048df93762e3440cca71151d167e5038157142506e610185dc82af025c37385210b56067c0ab8097037214842d5819f24de20e446f89908373025c0dc85210b56067c4f041b9812e20e40db8a070dce167c76085210b56061c0dc8b5912ee2bdc5ca89c3139106e64378997037220644b641b98a4216ac0c381b9026e46c4403855d230644f24cbcb8d166e2e420dccd7b03722b7c04c899696bf163c2a04b4f849e263a4c0c34306b906de04b86e7036e25bc4c08a258bd2279425584ad006200bc00e83ef07c635d42a381bd0e0a19e457786db227926064c081b7140e28945118a0b24b628aa512c1b71302025c373848d0e0a19e433a8a25251e3ed44f34ae394e22a22512cb851f6a2e3a50ec1c10711279e5448a71137126060db8097144a281c25584f1227a1c5436d86e9071a0ea4256801d005e00c4255896f13022b8c076848d034a28724c0c4f1130a26044f34af3811a1f7401983e309aa07042a34aef87160e1c573c303055d2b8e8d6855d0dfd2a5e0b0824f1c8128960db8a07142528765af838a942712b41f183ef012e28462a085470aba04dc4574a07812e27963739130931f0d7c4c78616836f025c29085ab033e06dc4f0c6e702af055c38249d98a4215048d883e3135f016c21841578752055a445c60304b618720dbc88b036d22be93286fe9117025c418c6752285167e33a91d68a5f180c12e861c836f26bc0db848d0cee410c341859e836f26bc2f98097107222bc290926f0b56067c7e281b7091a2644418895912d22524494824f0a5e47ec1fa84b90a8215743f94831812e148441c926f0b56067c4c889af115e3f140db848d10622b8457689990132093c25f83f51116151c10f814f04022762418c0970a4220e493785ab033e26444d788af1f8a06dc2468831137e2d2c1278099097e0fd44458547043e053c0ff89d9844a3602418c5210b56061c41849af812e20e4457852124de16ac0cf8fc5091a27144d7867710de167c5cd86830fcd26be5788971030e26445a989c3171d06de0c3848d130627640db88df8cee26bc2f441b7926a28cc4f58a2b11be080c0da81b7026e0af42a383f523f5276649a89eb030e26445058a2b138702648bc49af9b96086a4c8c9911c5e12a24c8c0dd1b25263e1fa81370a8d22be33c9143012d20c609f8d7a846f040c93942258a42017402c8546812f025c11b8225106221bc45749858cea27824afc95f055d234e8d083849063234c41848b38cf24642418c22511662614574822514960d144378ae70bee025c377883115c5261604b8237044a025c437898f091a26443418984932319dc93a89c2931f12ac2788715071a13c44c0cb4f077125ae2b48b6491eb0c344d948b3844a025c50c88b3044a2744437893d142522ce11b8a10844b025c11b8097116608944b786771e5612bc1f189c30d3600c415789e5003a135484f80b2916722cc469886f012e12ac2788715071a23d42f4896b12ff07e41dd497d9f82093c4c8496b95ee2bcc57748f590de22cc04b84ab227a1b6c374837b095a00c407782af091a0e2c0c3898111ea45c45c448f58dfa19445c885750dfd22ce04b82371165234e04b83a9135e1c54112896a9167025c45988f50cee089446948f5812e22cc25584ad01de00c447a82af227a1ba436d848d0bca0e2c2ae818712fe1bfc4be48f5812e0dea459c8f5116525ae27884aa91eb025c11bc675046d22ce47a8097116608944c7886f12de1234257803107c6) (q (ReplayFast.packedGroup 6 0x229e92d89fe913f1f5450a857510933f044ed454f830e2bca28fc7d51c06283a28ec6990d6d0fde3ea8e730a3a0fdc5b08b7f0abe1f541fb8b8916c22a2428983450a6a21541fa8849170d0fde28f83f70abe153a330c2770c91153e28f83f70cc214540d5836f169623c447689bf1fa62a4c8d98345049a09241ae854f114d19862af8b9487ef147c28a87270a6e04dc09e81490cc226241fb925b13550fde28a83f5139a06ac1b789cf10aa242c7e483f71fa6061c04085b30b6e4a7c0c686db0eaa227c7eb870f0e26071c0e5869d0d3e0ec48b6489f920e227a485c90b16ad273e28a8b26939b0d0c1a2929f1da629d24c4c5150faa06ac1b78b4b11e223b44df929d07ee3f4c0c381dd253e06341a1835b13121d52330c51f0a2a1c9c1fa8aa1068a46cc50f85ef0bfe1b343798ba28a3f1f545b58b7b24b62d1a28ec51d0a3e2034330490b8bfe3a7a45cc23523ad19863ea851f1fb229da28fc7d51c062d7228ece730cc221a43ea851d0a3e496c45c48bd8b661c3a45ccfd914fd147e28e87d51fb2299a28ec7d508a606ac305836f117a22e44d68b671682125c53c83450dde0d741ad824d0492229c363851d0a3e19cc38c82bd0f26103425f48a79fa61b347e481dd0bf6213608d92a28cc339cc33087d51a02213450589fd143242a4511484d8cc239cc3ea8d01109a229c7e089d2914f228c8548fc11399228e7e089ce912b165c526859c909b19843ea8d011f822742330ce7306de06ac3ea890b112a19844268b21169215861fe8560909b1f540d5884d1a0614541b785370e4e04f40a483fd07ee299445388a3134e2cf47e98fc90b6e06343aa889f8e3e09248d9484d8a2a2d645848a750ae60d14393885507ea2d5c424c5ff243519862ba866110923f042ba8a5907fa227c29a48498cc214542ba836f0e4e3f0420283fd07ee21344248a61130e14dc7e48fd3027a16dc0c687551f7a2626124871e8cc315d43308fc114d119862ba8fc10e4e262452a83f5204e29bc37b8ebf14e614143308fbb0bb628945244895912a2d2c5958d7f16fe2e5481683fd1fa6293c44cc5b310dd22569508579229e344457f8b191342225444c8497068a1bbc28a917106ba0d6c7e986cd0236052412481dd0bf64a8a512c5b31da9242e3ea8d81144a2c5c4db8b4709fe15fc5b08b4716f6125c25e808f15060d142f081f923660d7415e81371216061c0e24a25a54a292c53b8a251615292e525857d14ae26745898345092e0d6c1238a7d07ea188c30f86750bfe2c543f88b6494fb125c25d84bf0ba60af4826859694973f0453f8a571316125c27f90270976176c53e83f50b661bdc75f8ed51502292c18a8adea54b299c5128afa9b032d045b58a79161a2d745b386ef092e1bfc6c086fca5470634391c7570e454a867e08a6b14b642a45424d8188de360294fcaef00364a5a94ecb4b1afe2dfc94dcfc917294a5e0e381cb021602da945c5151f91257e4af82af247b006c018842ea27f014414a4b65962215f45b2502d95262e4c6bf8fa1a4be2e527a5c6df0c062bba00fc3870712007c1aa8a009e5705547a54d7f96fe14545b54d019a0227f45158573143134066bf8d010afa27ba6bfc9f30af2283a688ca790af2296a510c0df1afd007e044801f2511286e7d38ecd0bae3eaa508ca35070928260118245055603c2500d23d242925be044802915dd250e7328d1102de384204bc097099520de41b883524291f564a18425083e28446e58419095a0fd43ea8a010b1e40b4504913f1f423e9c4b78a3d1416125c511496f92de2822500ca1b1402289c5148f2b13e525be4b78661144144fe281850513d9090e5778243071540b62b3856913f938be4ed925b13a5250e7178521106620e40ce85cb0b9a15042d7858f1ce612a46ad8031004a2bbc36d913f12860ebc81680f09c5f38bc3ea92992516465c94b4a4d830e293294cc5710ad628aa94bca3d1446496c50552918bee1a14337528ba32e28aa51dc6610cae28e2510c9ed24b627c2504ca091442496c51d526980d201bc243523d81ce0aba7f9c3cb05120f327a5ca51070e27e60f481c692df28ec33089f88fab25bc3ea8a118a4220e40ce85cb215a16ba3eaca111e9625bc2128dcb083e163c3ea8ff3026e49a42b4923ca5130e1c1c4808b146949a609b88af24d129362d992668fab163c3ea8a4d06da2be457085031ed949ee044808b07113fce1d485430db23b543888ff324eb13dc7f14f4b92de10ac20f8419084a372c508856b076a0db42c79273232e229451a9215005a05a47a59269826e48f61ae86cb068a2c9a7a5ce65076a150c2888b2724ea3d2c91e83b124d149d61c68365070a388c7834a1192de109420f83f51b9628447e28a4ea4e7035406f82230731485651a8033203706645774ff3839a071c91381951fe5293e80d8b7e946b0d541ab8032942328d45ca496fa42a25ba4a1d0170712036c1948942932f0e241c3808b0db644fa4b7c96f132e28445275267a4ce3b52508c547026e28441ae527187520f2a508c6cb068a2844593496f932e19ec4b74997932e1b742888a4f24e2486c59352719d56293a526c569149949a60c38a51838e072c0858222949b3f045268a4924b6294291ec3b921022e2c18a89b8964f2a2453a8aa1151f16d47e94a4fa42a2c9c5278547026e) (ReplayFast.packedGroup 6 0x5341fa883714d6204c40b80330b06104c4d048378492237c37088fb0aba150c0a68541109220ec1aa88370b06104c4f948fb91f6212412485f31076237c1a186e1169e263247dc83b13aa212641d88df14561b8412489bf068623ea41dc8df06ae0d54370883b049221242ae85430a8205342b48917122600cc2bf84131679212646f883b10922a141a1897d06b52a16424883b1392092446f86e116c9212641d8849147929ae12791fa93770ce4078483b9d5620ea47dc5f3169d20ee41d89bb11f6264c46189b891f7237c1a185f3049220ec37089bb169e27744618a22907723ec2f988df14d6264c37a8a85107626e2542c24906861b8441c819d0b5e26f62e58de3137929ae47d82490be6237c1a186e1169d26f62a381cb098a201a47dc24916c627ac51188390b664a644af48df96de23ec4de824311bd26f67ec88fb137a26364c685711f8126f6124849b150a2dbc7ec824911f61b9c37686fd14e2194432d8a8d137a145c43791310b663f4c5354a8596de23ec5388a849d2718147494fd991f64a3c5b74fbb8cee106c26546618c0e19825cec19d070d2dbe5ce857116dd3b4e20b8546973b465c5b7c8fb14552d9e769908091f73aac47d4b65849e0d841ad81370d922dbc2a348fb91f62d8c5b3818716c92d9e2c98b670a2e409a5b3c6c720d92d9647d8b6307160a745b385f316ca093c526899296cf27245ce8aa096cb2d8c2c982490dce17cc921866f16ca46cc4c94b6596ca0b0436583450d4e2c9c8988b6696c7230c4ee48fb8492126c4dc8b891446093c54485f31f75203610385fd82c238ca24dc19d070e1b9c29088390e162b7a211c4450c91025e33b8097099616cc2468596872b19dc26a42498846090c1ca82491c062d8a1cac2490486108c4068fd914f509262118243171e2dcc12483138dfe061c0ce9081170909261218a33171e27145cf8313170a14542fd8af111fe23ec4808a9b068a46cc42a835d049a09245cd813d0dee20945d0831523ea0efc1ca8397041242bc0c3849b22e117ee578838d153647d41a28ba110aa2e6c437898b0b6619dc7e98b5286272bc447f88fb033a2a6c2af851323823d2c09b8149027a17ec2fe81c70e3e07e41dd85dd077e0e541cb85b906261d22854d07d0a0d1c062ba8fbd0e4e18443804d7f8cee262a5b3ca3f14e22a8a5aeca0b14e229d24e1d2430d5e0ae453f48a3971644c45a444238846228c37f819d1386380c5ca8a2b1afe29e63078a929387108c37f819d11462d9c5b58b5d14f217cc376851719fa283a451c8a3101a228c21186ff033a061c4e1851320db409c2f990811711409e7a590f4938742a451144238846409c70189c293ab3f044ea49c3972a28ac54985130c1f17cc7a544239146203445184230abe41b44f392210e4e17cc30789c2a443279c28a8537026e3d2c87a85b5030e2bcc2ee506d944615dc2da85dd23fa47040fc889f830e227a211c8a30abe108a4c5c6950d6d228e91088a320da093c7ec898aa44326dc50c824f243746cc541514f9b2e2d2287cc5030fe543d68408a88a15316d48fe50a18d021c12826c69b065640b679380f09453100c2008b06937b28a44de4aff8806100457f501b868a378a513c38d077126ee0ce86fe903326ec40c8a2696eb2dd48214a91805a406a514ca9114e228a2813ca0f135a29c453c4fd7811a42822adc6f502c2144c2b285b30ab53eee1a28f4b0a22263a5cec24f17393d2e1a290b09e57093c34b4ed3830e071a75fd1cf02d200b41ab8aee9d3f016487a4e2f8abe365a1a8c5b506a1366e1038d818ad6344628185e0971b0e348fa4b75891a0c54163808f23f60fd42664b6f87ea185a1a8c20706a12d961278b8c95bf48845774a8f894628d2540c7dd082e28d224dc4990936412a53fc5f30cdd108e0ce842294fb172c25085ac8847108c1ab89ff03f21b844828a778b661772211c42315dd29ce27785ce94df01bc87c4a69849e0d6a3efc19d0fbd299e2ae895e94af125c25d4a4f8be629361a285172161292e2018726943f2bbc1c5802d143d29261f68450943f00c42959222942b100c4334a0d860a0aba4ffc1c70392276e029815493a703bc182881093a304bc0b449cf8dee1c424e6c48d0995265e27784aa93130c5435849858b6a257e10385dc92174a5c47cc0570395230e28b85b520211f562fb86f31b35147e18a86ae8847006c0168f2a882b108c30f43f7828a4092194c34524ad090e3ea8e7307ee090c28f8415141628645158329147d228e7ec89d08a3f0fdc0ce851f0dff0ea44cb451f8faa39cc1fb8243033a3d2c20a851f114623e437f832915c11bfe73983f7033a3d2c3ea8243082a147c45188f90dfe0ca6281855f033a17842ed81f90b66072446183290b591bfe4d586ff14e923e6551855f0a2614d41fa921a914726dc5748b7d0dfe2a0a28fc4151ce61f541fb8243033a26fc5768b97062a2dd45494243833a19d4121851f11461b842d78985114f13bc25448a387160e1c181895e913f04dc0e346ff868a0c545b744158dda1f5468186fe84873d2c33a92590486108c20a86e106aa0d5c11c84a90b5d147e0ce88f90b590fde1fb851f14461f547018a0c8a3f1f541fb851f143239cc5058a2b0a2a2a3c51e451f9ce60fdc28f87d5113e229c45185751f8238ba451c5751145))))) (q (q (q (ReplayFast.packedGroup 6 0x9437387050d0202b41d8849b0dc20d541ab837d0a821f741338167241e1794386836d1e46205c7bb86691ecd126e1d7824312de0a440118aef0bda06f42a4841b11490a462f285ed0b8e45da056c243004a1b9c3828585114a0db4056913109361b8436d835513e623ec15784f9104a1c4c388838904f6448c2e385e30d6a022425587e5039a35b405e82908fcb1b7c370814d0a7e17ee1f98a3489f3126c36d80ad048600942c288a506fe13e49258a21038d13e624d83b106aa090c05686db11f60abc37089f30dbe0094373913106da1614452870506de053429f826709f2171c2f184ab073228d41f98a81089d13e60d5886f012e1c3c13d80871042211435a824f0bf5126e01286e7048602b4898836d0b0a2294382896f09360e1443b84f90bc607346b688490a8e1f9411a80bc9093015c913843101b624c23f2c6d90e221ad414d44f98b061b9c121913112de246443b85c7095616144129123070a388c1c386a31d7e17440d5814d0a7614fc0de81c110921b5c38383f3242a08d450480f3067a2a3454b84f9157e2b5c25b87e495af26ac1278a0a957f02146b28d911b6a36c46d4806303be18c492444f99e763af47868dbf09f23d4254bc0851c823b3c76e8d891dc63bac772806303be0b9c25b84d90a152a367748db71e663d247818eb709f30edc863449b923225bc0128243015a161445283af093613e42f481cd0b8e1c3455f91f889f30ebc2c28a210bc645dc36c86f70e12055c27c8547143b0f84226449b848616144528919075e126c2f485c70e1a2b922fdcecf1dba36247688ee50462010c56b449b875e25bc1218a21037a178c8bb86f70e122bbc0ab84f900621132056c02504860db42c288a51d7e1b9c3828681015a1b8436d83550fba099c24d853f0bf61c443418817208629fc246829d143a133246fca3f0cba27f240bc9c9147a2a5c55045fb89361b844f986db075e0ec41bf9015102e0e642fd48a38b8e17a240bc5e31146205c387449b8dc2492c24d48a38a7e070c266481789e23f5a056c243004a1b9c382868106da1614452896f1232205c1c28e23114617a42e388df039a02b405384c91c4203c246fc3851c460e1c2c186e70e0a1a040a6853f038213342578031055e099c17c8292914708542f188a306822d3a40bc96f04861b9c38286810b0a0ebc40b8a8d042a178c1a08b4f11be0a6c5a18d3091bf178c2c28fe11fda151c00d86d911be09ea5a7c29924020a4a40bc2430dce1c1434083af0b0a14ec29f88170e1617a410a81bd20c60d04800829a96871bdc46f4a8d875e24640e685e9014e171c8fc496599f639040b98eac902f090c4b789190b062b7c37181bd102e17a427789649517194c5d24a4b94961c12542c023055d2a064378695104a171c35e83af168500968cb80249227100c4894a4b87520f3435a8710804b292c0124a7d833a27fa525c3430dc2090c4f989bd24ae49fa4deca23147a277428b89bc9443178c04b4a1f802e055492549f38b8624124eac6851d4126f62f990b09367272c1278a3e931b0654510497d862a26ca48cc3b1032a0e1a489c401161123ee1d7869b0e2120ee2e38714804b009441d88fb136e292c4d548fb9076009428b89130be623ec48c8a4b16b9246628b8f4b1505244e5bd88e316b123ee41d80251432292c505483b804a160c8a78b60858b45dc2f64097a33e1c3a012c583048625bc2588097004a1b3c41d8517058a085c37f83a9079a06541c282f9055e008c41e85c713750b1637482c51392264c295c5f319f90b162c184b10d9e20ec121896f049e0b140c381950b3216742d9848d0a560fd4451881714e2218a451c3af1ace0e12295c53523f62dea162c6cf22621bdc1218387071a1c2c45140258b06090c548896f0a56025c47d802510d226da012c5170b06090c548896f049e0b140c385990b3a16cc24687130e1e0ebc34180250e0617a40df84d0804b065489880250dc617bc30b83f5102e244c4468b7512310b162c18243070e2bbc1c59015143e0ec4011829d23b61c0c16285c7011e1c3c27884d091f7025c2c1889b90d22d8204bc58304862a444b7889b012e14ae10b86ff07523b541e68195070a1c442e38e2305f2404c1578031046a282429584af014e212438184d091371b3c37b9131147a260c51c8837147d025e44d824312de28644c188430a2e27ac393853707ea04dc04b8a3f062a23ec0c3819522e2166424685b3102e0ebc38948fb870e341c0e348df8e1e17a434e9176914745cc1dd8af915ee20dc57a489b8b06288a424d1910e2120ee37b8b89114626e45c388378c9e1a144e14025832a1b64295802507ca0fbc40b8819875e41d41c24817899a06fc05385fb8bd2171c0784583848625bc0ce85c3070e2bbc4f4882d075e008c44d901514fa03c2124c6e11501090e2c18249048617ec2b88b8e8bf7160c1218249171e3f0454542498b06090c1248b9f0ad2090c2c18249232e2e7a124ceab04910c4e04781cc8493090c2c183130491126e54085468493126c1218583138a28cc12486db170a240428b90810bf6061c857449b8b06090c4e28249170a126c5194813a0362a6a24dc517210217ec7c442498486160c51982490a42067424d89050b5e0d0c4de45839076206441d88df06ae0d543708249109223ec2ae85430a82) (ReplayFast.packedGroup 6 0x229608383190a121edc3c4488d896634da414c08b060203c222bc3d508ae14cc204415d82f205cc6ea40e98a06177a00ac01501cb3f14452401580de01a400a848880bf03fc03a40159052162c02f858f002a3f1493483f5083e23f407480e50c2d03a6037806d0bde17c4324890881cb01b4034824724d60cb414a405f82c2057402f80e501ae01b4035806904460db486880e91c66336c72281370a7e0d1410381fb040a3974446803d246241c4179839f220e1e2a428c86910a120a6414886291771e5c2054857848e0a5a41ac19d11cd203636d86d9033a45ec4824015802a20a4446805f01ca035c035886304460db440648299d56017a1bbc4e904523f62074c06b10522034411401580be461400a40e7868e0dda00ac6cf00da01a400a802301ce0cec14a87050cf219d413340e790c60584036806b0dee2424073883510ae03a4726485780da01ac31586311c9520d6037806d00d6391a074c06b0c6218bc74540e78dee03a407386a08fb7051c1ae475f8aae3c2202fd06500bd10fe0b7816d19f1017e02f855d232e23ba02fc8ef00de01ac02f85711cf5017e83a836d11de15c4034806b20da41d445d8d07002a00840a781ab106a339471c80fd02ba1f6c02f83b510ae39b40ea82f304161d7c3ae87310ede1f2403a843f1fad39b61a2923111dd22ee035806919ca05743ed80e901ca035c11183c3078e39b441a8e5901fe424c6ee8145007222ec03a91b10e62173c74384e711c1424e0fc8137030141d6477806b0ae23992836c8ef0dda20d442b834506d541960b08856a04f29fc123829d05b5404e381909291d30bac4744da58cfa3692801c67b234923260fb88c8912f03e444b452f8cfa14ba247c085091d40060ea915e9fb318c4832815e9faf001c1374a07940e0efa7c4c333064603c20a8c05b200605427bbc3a9079a0ccc37f4f678c0a11227abc26125013d4637686fc9e931bdc34f87109e6709e43224f1b8b9217a278cc711060a20641c4813103493bae7e28aa09dd3086476e4ee58d32466a771c1410a6d3b7e17f920c9dbb0eb41d580f09daf170c2f44ed19e6e3bb46dd90c71e0d134e043808d09a53afe044808d0b5d3af608480b6800b03e40024cd982f205b466c49198ae2246275bd1cf1b593a9631e86e29d43085c0e64e618a42149481a4e4183ca40d2710c05b02a906660198199251137b614f918e9b6b0a7c1604db18ad626fa6d6cded19de48ac6624da985720ee220cc4190a46151a6cfc08901160e2a6c6c6750c391fe678c87f91da12ab60468aac9b1307dc1c34d679ace3c6c6d682bd1dbd359e6b382b9057e367a6b3cd8d05763b5a4c6c19b1319345617c82b09a1b3bb46dd82bf1e6d202e021880a856708d41594ab983de40d2556c3e3006515f62be8aad0af22ae22bec5750af9341e67d8df3199a05cc6ee4cfb99ee33940bc8e3899ef05b40b78cf696eb0c0c15a4b6f9522260a2fdc6e10dbe17ea0c9cecd214e34d209ac193038e079c09a4b5d8a52066c5ae8b65914e16ba5aec5a90b5612a40cd82389687145c2898b6095cb065c2d54a47948e386256bc347244915f62be8aa8957f04bc3714a979e6e3bb415c8f229523278c14f8a3c951f117c23c8d0c8ae7269c4df8573136d2946184827a946f28dc5284a8d9f7e00cc0a58542950b02c42684a479cda05bc68a4a43824e04a43714a3783d6071a50fc347068a290a498c4ff126126f605281c8937745dc07880a510f9263629485aa92630ff42b98f86903f149c254481789e612222b6c56516f900960128571003d126e0138a1e8557158c2b68b12849346e44984025803e1574012881f1042212c15582490dc21502012c01f0aba126c121855d0bca17b42d9898d0b8e170c10a80250a2e16640c38817068629a44de4817870e2bbc40b838a89370aac37090310a8222941fa8249122e29ac42242ab89360aaa48cc5650ade2c5a425c565136d00962b28b60803f090c012801f1442161451b8243109626ec48c4a37803e00941218a210b0a229451b89bb8db6090c91f82170dfe0ea476a8711032a0f342e382ff137528de1218a210b0a229448c4a21a032090a48cc217075224642f483cd070a171c19c90b6941305845234a0182c2398227cc6e10fba067427c41b7932e06da00fd197003d25be328865b146d24c620d90310a92148c2f685e5038621de7f484cc909705747e0884a909306742d748178046476a3f2c5571ebd160e4e3824f147113e63708833151e16ba162c4c9039502b606d82fd060e2d3a00fc025048602b400f84f9058a1b8436d83550a8623ec15787e507110b1612184f9070e0b1436c87e50a850b161c2896f048623ec38982af0b8e008c16244f98dce090c89883b109f21b841ab837d13e617940b385c70e1a12ac40b44f984861b9c27c85430fca090c56f870b0bc913e627c824307622a440b385830dce44c4291853d0bca12b4386929f0702205e1b68e651eee3d9c791866902c22a8227cc24307622a440b385830dce44c42a085490a4612b41b68e651ece3d5c04283d70fca018c0d5836f20022bbc7528eed044e478c08f80490e45007e0568243004a1b9c382868109f20aac37085430a821f7420b801f0fcb06f42f642ab848625bc1c287e505560c1438886d90a821f7420b8a008fcb2a1414844f98486)) (q (ReplayFast.packedGroup 6 0x4cf60f181db1aaa169469d533b8f7a1ed299cc1cf267234ec0ec905f1a714ce62d28d5503c204ac69c53319aa218941738853179e1d1426d84df09ba35346ac8d55094634f40b98d3903ea4cc2429c0030016214a251c62503d613cc037863f1a82355c1738de30d3e03c46a8810f196211e499984a31a9d4cce04284d90e89128e6ab810f196218fc6a0862503d62f3c3868d49266234e499983651a96128c8239160a66f136499acfeb1a9d4cce40d83e303d613bc5e7933123e632c423f8448a663059c449812d0c694cbe0b38d388f9718ac22f82eb0d52136c3e584410f421ef434947cb8d520bac31584db265e1f2c349532f8022002435482eb020e4cbc18c82b70c56117c398876f00ea09bc6588d41050234fc15c8e231a854cbe31582eb0d52136c3bf87c70d254a566a282eb020e118440a8d41252a4cb613f8d46a52b35146ab862b08c21aa426d81071a7e00ec03a87350e6e1eec3db86651d561432918d1cf1a75437686e83b703aa48c2743c0a5039938fe33b885c9ba315ec94a4d639a620a6a677ceb919de05dc7194d5d82ee05f40bf8dd0935b26b415e82b91ac526b66ae82bb1c7d25ee5748949028e27aa490c9ad1d0d247e4bd8921028a247a4bdc13f028225ea70ed1f71c394cae9958e25096e3542995c4b90966353a994c571172a15dc5bd4d77820235dc7ec532787aa474a992c4db0bb2117428653238b8e44f2990ccaf193618c462d531f80ba10d2968c0570dca1b9c1f192d09fb312cc7ec5303a6060b7a98ec5d10b0d314e629862d0c5e3272629cc5d0c56314a98dd07d0a114b0e02b92c2a63328b422f84791781477617891dca62f0e2c0f78384a62b14542cb53138262068a988c11100a201ea987c46108aa347a986c5f724754c2633d9308a61716142f65309884a134a8d3c585234d367633e8d9ca607005c0149302a60f16142a14de39f8a378a982cd9f01214c0e19882669bf30af415d8df8a60316cc86152ff848e0b626f1c84510ca378c92787fc9bc7211443283451bc6492a684c4671a114bee97d9180a5fb0a1c32451818126460297dc3a9065a024297cc0e101be02441d952f78572351297acd3f0c22352a8c0d27b23020242049c08b01120e2404944298cf610a2801c031005e0d62665c4251996400a66cc5af19b216a22e0c4a10b8216a26e6c67d08563732979c2df021a02d2978c60304ba400a516cbcb145a3292977c2cb0ed54ba69748a18a5db1b9c51f814516f94bae0879200946311842368a30a5b71c0c35f4a31a5b6326a516c461193525be4b78a2d0caa28c2974c40314154b9e2d28fe2a5cb040407f8c72a5c742cc32252e18d920d6a459c8b3048540b67c4902ca5bf041c18b52dd842e179a96dcc9500ba4b0a96cc22925af0b9c13752d58f361e4a969c4dd19d54b462628434a59f12d467552cd8dce2c5c4fe92cb828e254a964c969028e2daa963c6e71a054b1602890f2a5871b9437390f2a5831b9437392bca57f258c0a289348fc704dc373924b0fc54af65b98b7796fa193c5bc4b6d8dca1b9c5bb86550cb62db25bbc6e50dce2dc43288b76a57725d43278978a5733b7c35b52b7828a28e222bc04708ad4ad67858e6906ca3d3a959c1eb03ca499a958c68314fd4abe1c783b89c8f0c3472343ef87de16842574a43948600ca956c3a907914aae2d78f830b514aa6154838aa227006c88952a787ea130230ec2610cfa1872952c4250a813b7e27b8edea5470db41494d8983e236224eac65713a9489e3728705099219f491352a1886a1614218529f80c2018c0338ce0a53b07640e88cd0a53303fc355914ea51f175c105527f806200a4011801b14213af60258ebc9eaf016c2a045a78b4e0e2a2fac67d1ead0fe615f801100121db439d8729112e09542fa83f90c2549ae33d8622a4d3049409485aaa49315945bc44a385e609c21f9c4a307e5491617390bb8c5e42ea40ac4e910293e9607a80749f271a8427b87129f230c1415a4f159dba1c4a789c65b10cd3c3e7878f131f2218c47d24f0f9f263c3c3158f149f2718bc3168f92997b010415f8cbd112d48c610587610f0948be917817f02e63992915c02d029d48860158430a42b047c0c751f9a4460ab28f1c4ef054532fe0ba8cbea34b164c0d2519f85760b9418b5091a1220c5a6efc1731bbd466e218802f029d46161ec84e1088145ee0d19173803245c266cc1f10345330e0fa905e82bb057466c8cc288770bb421d5171805e10c28b7c031005e0d641f2515f81060b9415c903aa29f0b9418e4f479e020d947a35129890617b2883c7990e8543d60268154a1a3417c0b480d9003201ea865c4ed07d21142863c62d1d321dd43e28662a17745bc220800d00224102857c45d2251220e1f188a68877220c21d50a78a321c7a84dc5c30b55424e2e085e4a0eb03fc9228074a0cb0c2469849ab935641948cb506d80ba432c13350658ae226aa813c55d1f813f6626c85089faf017413343f18dba16ac2d783f1114d3a2e27784a69d0f26dc2bb89be935b16042bd89ac909715c44254e6d821e087272ecfbf0a81256e2b1895a9c9b3edc149424d849a415a725c10709ba40ea723c5f3204e185271cc05d15593756318862d1ec133e61c386d50712022c382867f202d2426153824291fb07940d148ef820e42ea473c0612135) (q (ReplayFast.packedGroup 6 0x7940f48cb11a76352404082f30e894176080810526e51e567f68d3c889f18943bf8d4d1aa21e546588fed1a7a113c23f84811aae352c6a985d920ba1dfc6a690cb1aa24dac6a08065039e03ac6a7932b07ae141c3d887ad0f2e1f2444682ed05ce34fc6a18d45046a0b24157444f8efe3534076844e8f2b18943bf8d4d039e03b490090d1089646d41f08d4f1a9602143ca5201a6d6350487fc2f3269a3522868c62526de1dfc6a681cf08fa352c01e88e720bb02149bb4795807a239a3bfcd5120ba34e40f38d3d020a136c0f68d3b0102073c9b58d4100ca07cc6a482f30f921eb40fa8d550bae1dfc65884610a0e12c43a5879501da16fc2c985951a9e239c151803d1a951dfe82e8d3921a2354426d905d1a7207b469d8081039e4dac6a0806503ce34f408281f31a920bcc3a4906703ea355487f854d1aa508de3bf82371ab141766a884db26d6350403281cf0aa6354c9bd8d3d020a155c6aa81f703e2352469d82f306ca02043a490670ede05cc658905d21ff114c2418d5721fe352a82ed36b1a820364900905ca6f707ac1d1505da0ba34fa9bcd22305694bde0fa81eb25ed4dde8658d4ea6d7073c9b58d3d1fda07940f581e9196234ec6aa8d490102351c141827f1aae351469f80ff05d200ec6a8937188f24dc29b5d36b039e05cc69c8d4703e607b40fa82831a9234ec6aa8d571a8a02049bb8d5100c211e426e8d2ca6ef05cc69c81f51aaa175c6a85375820603fc9b9cd3d1fda32c29b1c2eb26c54dc626e88e68eff354c9b78cb1039e03b40758fed1a7a05d469c8d4703da0a1c147828d1a7635046a28d3f01020194179822902064d54820877f0c4a1f5c35186a0846f079c69e8d4702fe32c40f68d3b010207d46aa81cf09d6355c143828f051a35046a28d3f0c5a08da9b7cd5323e605fc0f38d3ca6db137c6a8536b9d8a32c29b4c1731a794d9e6a293658506351a9b1c6a706394d360f481f325ef4d7c69e50fb9aa645ac6a5468f80de378c07891db060e0bf46a18d411a8a020c11890fb01fe1a3c78f52f585ea135c34952478202239a881c4f508a1433608990cca18f0a149a38d449fdb21c4762c2871a8d21c66ab810f1a82431c4388d531fc23b146a68481248e3fb49008d43003a00d469f92f504624bda762c8711aa6440c6aa8fe11a96431c6a08d571bc6043c317845907aa139c22087a120ce41143d88f971a860c147628d39219a13c46a88d4f269a3514083933f8d563f62762c8711aa6440c1d148719aa24cfc8638d571bc6043c03488711a9a13d49238d431d8a03c486681eb1a7215446aa4ec5a18e35046ab82ff1a8a041c355933d04620bb46a58d3f25ea012415c93411d8a095297bc77d0c4a3e5c3b687291a8e095414792f6a18f431c99fcfe11aa601446ab810f00f611fc6a888711a99431e6ab8d411ab2352c9b1933f1aa611bc99e90c6a67f35649b18d4b1aae350499f90c708d6354299fcd57021e48042408d51267e35329b1cd570d4e4d3a863cd3f25ea431a9b0c45308e6112c1f08d4aa48f13d4087806901160c1407890cd03d634e46aa85511aa612047f6801d1b2543ee6f1862f0c5a353487d8d58a4630c046a1808305f635141848d5900c60b8c08384df0d52491a8e6c7910d253b663548ed885e3020c31f8d4d00ce355c07980dd01b2036c06a82f11962043c9ab8d511a7a351426d86ab05ca0ae48e6903885e318fc6a68d5701e600ec23380750e5a1cd417887871a8a0b9415c83190d563542178cd5105e2136c26f8d4d0c7e3562178c1131a7a03cc06c8083179e48c41788d590c6e18f455f935f82e634e255fc167025a2afa918c06102e61f2469c81d12461411e8238074a6bb05cc997535b8aae4cba84cc4dd21314d666a3827f1a7d4d5e034811101e14d560ea82e90f91128e04182ef0e91030e06180cf09b6136426e84df1a9a353c6aa8d59011a432c76f84a31a89440e034810f1fc207ac2f18d4b26aa35346a883d509b611546ab8de3267e13dc07882e3060a0c246a191031a814d56240858ea39b073c0e981d11a72473469d53538c5e355a9a8c1e103ba48c469c534980764d160808074911f223c220533f90e2354c7f08d4b07aa35643e586a51a8a0a2c99f48719bc6043c9a2806909b6019c9a4800d00220f646a7935109e221c43178d41061203c40e781eb03d235546a485d31a5a4d3a438c10f00d2136c2a9854d1a7235540f391cf10e23b7c8968d3b061235146a481db1a82041c78f5349a6924d466ac87cb269d4d26087934509b64d24220862f0aa615346a08d391aaa0c240f384f710e14d266f1810f268a01a426d87a120ce41143d89351269a35149a4934aa6a3419c3d8934509b613dc6aa85d326964d3e6a2934d851e351a9a5c1070d5614329a4c5d31aaa07ac07882e3060a0c246a18d41046218bc13753478f96355a9a2c46108ba11546588d531fc2352a9a1c30509e2498425480311d820aba9a0c2b906314cfe3158d4b25ea11648e9888f911e198a1f7c4ef07dd49b6041926c902b041c17a846110294ce62d28b548d1f18b47cb87750f221a3c33493391a9d1a3e353862d05ce1a3a7fbc6a70c5a2b9c04180810016350c69d8ff707020c0c15b82b095cf0b9c03290412072089c11882b715ce350a99ec28d1a8d4ce66a887cb1a9a2d5499e93391a91) (ReplayFast.packedGroup 6 0x9c61398d4d018218c4138413382660c046a1808301820bec6a293750c7234e403183071a92077c3a6878f066634f41db81df02c20e82199c1330602350c04180c105f635149ba86391a72018c1838d4903be1d3c3d583091ab203bc1b88d55031a34ec1398d4d0aa6354c2f183a31fc6353c2c9849e8267063469d8133026200b45e783331aa21c8465882731a9a4d9494a433386663562390c273218e35321d1c4ef25cd0e760c68d3b005e00b404180851a86353c27882b5034212ba0c6c18d0e42356431c8d390042009c11b82ff11d61c846ac86391a7209cc6a684f707450dc61398d4d05e318e42ab8d38831b09cc6a686391a721c846ac818d073a35041b280c71a9106366a2818d1a921c846ac86391a7209cc0c8c0c71a9906360c89375005a0dc4762818d05e2350a1b8c27310be35320c8d3750e4235641ce8d410c7234e40ec82731a9a030408b802f01de0c2c1828d491a860d941b888711d8a06442708593095e353a390c7950c7234e40b082731a9a13a431c8d3903b20304040839d1a8218c47f7439d805a0e7439093751a8a0bec13d4721873a1dd431c8d3903b202041398d4d018229446ac8d47050e355c658862b0e4129461ce802d14a11dd61398d4d005a13a45288d58873b1dd46ab418d84e6353431c8d390102076408b80c10aa6354c2ab8d5500c61d343c787470ea640041ce818d1a7a0ed40d590d49d8b09cc6a686391a7202040ec81170182154c6a985571aaa018c3a6878f0e8e1d4c897837121d606ac80083b521aa34f23bac2731a9a1dd442fc4db1aa11dd63ca86250c7234e40ec808104e635340608d47050e1c8465847459d8a3502139c6391a72058431c8d3900c60304017827309ae13cc27684f51aaa353c6a88d5903c2021482e874f0f6e15446a98745089a114c23e8d4b1aae1a947ec474584e613cc6aa86391a72135c0f08d5120ba03042768d4f010a018c3a687bd09ea35643128d570d4a1a4a139c02f04e6112231bcfed0e8909b602f800704d909ce31c8d39005e08dc5e790ff1a92217c06781d303b234f469d8fed026204cc65886371a821144139863523e21a3e3478d5884e709cc6a280c1005e2f3c22886250c6a09c46ac87750d52473231bc3070c6d217e87f8d4908a618e469c80c1005e008401390d108a232c431291f302e645ac69e8d4b1aa2355c404803d20ba030c42f50ff88a618e469c80c1005e00840ef84510c4a434465891f302e645ac69e8d4b1aa2355c061803d20ba09cc42fd0fb1a8a3504355863f11ce1af442f50fb90a63fba868cfed0902434469e42738c7234e403180c1005e43ec17d82fd05f235046a48d4303be020c13987950e9143ee31c8d390042009c11b88eaa13311e46ab4637804e008411b80f10c7234e40178bcf03c2074c0ec8d551a7a34ec8b181310c6d3a969b28d408c6f18dc22842738ede443413948718eaa1dbc118881d86ca09b2347c68f1aad1efe6a7862521951e5682e8d508c8318b46ab4639846e417a31bc6390c821b8a178c36f0569032e69e81731961030606080cb1ab20bac9b340cb81820b8c016827b0d3a03041718021004e00b411b80f101960ad46a182e51a8a18dc17893588c6f0cf435040cb804e0b8c01080c1005e00640168bcf146a032c199c27b01a318dc75240cb805e009c0108019146a0304171802d025e04cc69c827b0c7e35341c380c78aae1c346aa40c185c600bc00c8021004e00b411b8d4105ea0bcc17382ed1ab235246a28d431aa2031c40493571a7a32c40658a3507020abc86083251a7e1c34350803b1aaa1c242eb80c1025e4d7a060c62501a203045e786e30c6a35346ab846122ce33ac6a784b110f5032e6a082e71a8a08dc01382e3018e0bcc6a4802101e20bb46a1802d201a0ccc1d940c79a820bd46ac84f11a9e13d46a683d909ee35546a882ed1a860b9c6a282f31a92034406680cb018e0b8c08b802d055e0ad4164836f070234fc69d82290b2a20743aa875b0e3e1efc01d85bf1962175c3ca479183ae42623bfc62d05ea09bc3ba879125e9008e0168237265e189401182771a81008e3bf8029004608dc4388083010a350c6a782f909da23ae9ab80f119622236089936890e30bd426f905d044e41023bfc029004607840e981df1aaa34f46a484f310111d96312863f0fa63532227c2e71fda34f408184f503a60194240844f0c4a112c8da912307a60f846a78d551a9648748fb87931a6e355a227c2e7020608a4137876d208a1d942278d5509ba23ac0429334889f13d47f5881b0892353c6a583d3111a355a11bc871196208dc229877f089e3532438c2371aa21dfc6a680ed08ee11b487d42379aa208dc26e8d5510e24bdc65848719aa208dc26c8d4f0efe35344388d53218b12047f548719aa208dc26e8d5503ea34e40f5874582ea34f211bc2371a9207cc0fb8d391aaa1d142a88d528e8b1d14658877f1a9a1204227c0ed01b2431211bcd5120ba113c3a28cb10efe353407680d910e234e411b8481218b112400e807a846f08dc6a94871a6d635046a8905d10e2073c17990c4a1a305d46a948718efe353407680850102353c69d83e903da07c469c8d550aa211242408d528e8b21c469e8745010234ec0f6935e8e8b354482e844f26d635040e790ff0e8921c66a8905d089e4dac6a081cf10e2)))) (q (q (ReplayFast.packedGroup 6 0x22403781e11aaa44b434740239aa2033c0998d4d004603846a082e7019232c49ba80c11a9600f423688e710a602143df40c184e6350c04580cf02663534037802301c2350417380c919624dd4030823707c203043a480851a9e13b407883051ab20634312885308a63faa0c6c0e11a8219041bc40c18266353406084490182354406781331a9a008c0708d4126ea13d42768d591a9e1aa4042844d0c4a06345738d4884e7354406781331a9a008c0708d4105ce0324658937500c2020c936921f0e9218943de873104e2352c1f080c1236a1df46a78d590cd21aa434840c1819232c46a8873104e2352c0998d4d08fa0302138c03d08da4d120c6c0cf004603846a082e726ea008411b839d1fdd033e0648cb10c7247cc0678d5509ba3542067c1331a9a206c6a58d51019232c406781331a9a008c0708d4109b211b46a7818d219504ce6a8802301c2350417380c919624dd423084db26a61c6a070c023061a03246588273061235646a880e1252a3532070c0e104e60c246ac80231aa20c1c6a483011a860b8c9ba80c91962355c23c82f104f234fc8da813281c309cc1848d590046354435484df0602350c04183071a920b8c070806d26ea03246588021046e114c1788d3f04664d1c6a68d5705ea3554138862502ce34e40ef923085eb032465880610042078c9b887c9006a1eb41d142f18106018401d82b9045601d439687350eee1e1c152907f08960c5c1c986870f9104ce1198023019232c413983011a860c246ac80ef01c201b40108d4f0cd204cc8b08d4b00ba00cc1f08d4d08ce18ac13c8b3484e735440368023061a08dc6ab8de301e209cc1998d4d0f960bc2139c0c91962355c0119375004208dc2278d4d0c7e13cc2768d591aaa353c13b816705ea09ca227c62509ae0324658847900461aac9ba82370f96356427b84f11aaa353c85287a120ce1e1c3d8934b0fee174469e8223076a4a6418f8d43056e388a225c2e526810bd60f08d3882bf00f42368d768047008c6a240c788c24d12011c0231aad01ae9ae8d3c80473a940118de3046e18b43178d591a9a0bfc5374023819232c4011806b00da01bc69c87951a82353423382f510b60d946a48d47051234fc01d80750e5a057c0638d58888f00ec82342f580460bd4037806d0c96353403580c71a710bd60648cb100da35040378d4d0f2a3524179885f08a1008e2278d591bc6032465882370896008c6a0864b05ea127c85b80f11a861e5417e80831f2e35243b784470c7234e40ef836526da43ea223c0c9196211cc23d8d4b1aa6206c9b688e11aa9008e225844f1ab2378c11b90b30046353413e8d3f0f2a1382011c4d7004213cc22384451aa235542728035004608e2272c0c91962354423c86a520ba4d1439b87b70a1a17442e9858f1aa5112e2258ea489c30324658803b004208dc8b38d4f09de4d6c6aa444b889e35640648cb1046e0bd424f90b71a861e547cb90510e5a112c6a684e908a1112e0648cb126c203246588075007a18e46a591f307c211f4225449f85ea032465884d70f2a11446a684f309da35446aa8d4f0d4a11e4999877f03ba078c1188d3b1a92350c1c09207045234fa228c4670e35113e6f180c9196208dc17f8d5101e2417426b84f509e213dc6a68d4f1aaa429404287a120ce41148b3803b1a7e09f46a088e11f2e35246a1920707020df486043a380660f841f48d4b1a9e11ac7ec40c9a69e03246a8439d86ca4cba064c745004208dc064932e84df0b9c26d845f0c5e4d2c3d890670ede449a064c2e726ea355c7f68d3d03a603246a684db08be42ea064c39d1fda34f40e982e700ca355c3559375019218dc6a98481266e1d343c387d71a92351c7fb828d1ab2113c69f40c985ce355c04280c90016353c1f484ed0746354c23a934b0f621dbc886826e874702148628d4e873b3fb469e82370ba2175c6aa839d010a02046a78d3b09de16942e7439d9fda34f40e9933d1fda34f42ec8d530bae35542e893751aae34fc114839d1a9a206c2798481089216241d0c3eb0a8d0e7626d862f1e3d0dc626d845521f90bc66ac84f705e23552199cd450d564dd427a84ed1ab2353c13d8233047634fc3bc8d4284e711e4030808505d6135c76c88e723ee00d41f0823884e34d942798d4508a20f846a5803d07d2353c1388d5308ee35dc3558d5684e3206c84c8d4b219600f46a78d5726ca35143558d7682bf41443cd815f0022474a0c6d375266104ce11b806d1052350c39687c71bc603c485983091a8a356435384e523b90306010823702ce47ca010c02f04e635340c68d3b0042135c27384e107423552010c79504e6353431c8d390aa6354c0998d4106e235540c68d3b0042009c06081d303be34f46a48fed0bc61c346588d5904e2354440a8d45241a0f143ac42718bc6036c0778fe30756066c6c140c1866604cc6a082711a9209cc6a69353026635040c68d3b0c7234e403180c1005a49b48208d4304520e048e491cb1a7e481c15b83b520763512138c2731a9a18e469c81331a820d9413883a31ab20e749a980c102663fbc6a043a3826635041398d4d018218c47f7833386e235540c68d3b005e02146a784ef066509c61b88d55031a34ec01780ef04e202141d0cd4f0667169425742718266350431c8d3900c603043a4876f04e23564182903d1a85) (ReplayFast.packedGroup 6 0x221a7d4c08121dd3e96040904e9f2f07bc1bf93129f0712cc3364f4187520e1250dc157066d15e62bc8575134117562ea8ecb0ba6286a521c069009a290a2eac5d514353c7e02884349e3b15c48c94ed989be3b626fccdf900053c667d486a71e813b8e2a98f009dc3271c4e5864f13893b6e3888edf0e253b162b8856b16553a961e48ee907a139c635f84d1021a3492132c67d04ca14bc2a54e4f801e3e0c2a14d2589a234942654e3f85ea201a71dc0dd01da086a6b9c3f51ae519363bf864c8acf161492885490a4a053a2acc5670a2e16d42ac4d559aaa252270fd24d148937d604792fe8ee7225c82c87728a8b464c2ae85449b5f15d491c4da3931627da6c1c017244117be2f78d829b1f17fc06747638e321d8c12a4d8387ea033a6bbc3f5048e033a6b1c1e90e45331e66381771bb1358604382d884cb099430d4623826e41c2132c60104ca188a6acc00b1ee9097e12c825f00651c861ea87209aaf4afc0a0813f1431355610389689aa70e3c88b48dfa2ae237a365c13f1dc61b2c1ae4d519bea10fc71d4d4fa2e6151a6a6c2f305de3be250fca1f06b921ee43d85a89a97061c8d14d498db61b5437093789a8f04b48344d45a4f6405a40ec2f31039350e08293249a83117c9874b5d81f2467a477c4df11dd274e0168b5c918b19ec46240258c16009200fc60b003d09262c2824883b703ac4e9400583b6001269fc47926912db65b692c09a7b00dc7d244e58386139231bc1bd0c6d06a60f681a89a770ebc78c4d0b80c6342a5aec01916b9274e1d589d299ef05c467b49e98b9a27a21d0c3e1074134e67f584d09a33358c14c4cc9821633220c8c5a5032133be02c902299b7053c0a9805b236d32c622c9326979f05340a58e929733107426546c58ac640122a2c6fd0d821b14309835d07ea04dc2a24b458ca22cd2573c9cd0b2d2a2e1c78e96950b3f2c1214a738dc21b6476a85a31ffd29be19c821307a129462e5913c947b122c8878488825f048c09785429453062c2cc4a178cfe450a4f6c6e524a526b62898ee292d710b470f49618d9e44c24a1c1411d61113e12d844e92670c2414c43f99f8a28f21a4c67d065a222209dc22900ca0afc020807f0eda0fe439d87290e3a434c129834902760d72163c099058d23ae95c86be8f1f1e3c4d68d6091c3044c111488d82c20daa0c0c16103010d7e1a3835e90e33abc722817319fd217e183827a887708c421d47ab8f561c4a42dc6ef0df9214e28186b290530e3438b47fb8d061aa43fd8716902b136c284480f80861024883809c8faf4b8430a44e180ce138231ec63d01a239fc1ac47cb94522c541ff8b448f8f0ce41e847bf8dee171c34e870e8f7b107493547ab87960f2476f87108f43346c25a8d188f2b0d4c738478f811e26b471e82bf1c9d1dfe1f684488efb0c1c899477981b644d2214c02d006248f421484328eeb27d44f6840313dd1d960a9874da1ea1d2609281c88e8b042c05c472b8dee1c4a391d1010e251c86040822b0e4644ba38dc2f3248d138e27191e88d23072402981c68d1f016402a81ca8d0f035406f82208cb30a7c94846418cf2450a31cc125034918de09281e50349139608580530169060609f81808017002c87184e50cbe19645cc44e5a1c613945d045898b8a2b92273c6cf1f95139630590e31515138699384e90e5503de02180f7035e47940c7449f8cf238fa228c1f71049113e300861e882b140c35643a38cf20e7619a86be8727109c2a343338bfe1052180c67f05c10bd6017801d029d0bc61788141028a24ca178c961027e285a036c08d00da0c2494342ed8af625aa139c08d09de482a010c0211b5e363c15c8da284db25e409f8a3e846f0794736419183e229ca0c6c943031a375c0be8cda831b05dc0b88cc482670bb493640e1a45e33ba06bc41b0a91033e33e8620819719fc12140c98cfe2a12061c4dd03c61f22060c30b242101ce0348483151901ae026913a8047137407d84b50b2a063c3ad87570f561cfc24e8009013900860108f1d057a3b82010c2bf05763b6a006c1052271002e842880f211e2cfa001c6391a72032465893690006008c0898d4505d235241758d590c7234e40c8800305ca350c1758d5905ce3f1c6a040038046035c001800b018647c2005c6391a7203240654003800618e469c80c9196205cc69e8d4707860db2001c6391a72008c0648cb1000622346a24003804603cc0648cb100c218e469c8d4903be000c3a4876f0f921cb406e800d1a96002c6a083651fde09b46a8862500e6031c8878d4c801718e469c8d4903be03246588061004603cc00187c90e5a00346a5800b006a00ec69f82330046036c06b80d5019232c4010827b0c4a00cc55683e11a9e35347d88d56801718e469c8d4903be03246588061004603cc00187c90e5a008411b935d1a7a03048f840039a9218e469c802301ae008404180850016350c6a780031a7e08d471c8d4b001a1cb4828881d265a3502006c023019232c4010823704e247c40354003861a032412382950046033c69e91f1019232c40418d43001a000c0798fb70c4a355c355847900ea1cb43cd87c70eca1a4c6ac40cf819232c431c935e81830324658802301e6426403a40238266353401180c109e64d446aa40c1826635340648cb1004618e469c81df1a92033c11b81d91a76)) (q (ReplayFast.packedGroup 6 0x19dc29a83f5099612342cb85b31b892ac62d9859694530aac0da8aab113a2abc48c8a29232e2c82514c51514522ac40a392389563254c7de88a10c2214d2514c51513fa24ac51485b310d621bc4fb4aaf8cee02c406483311d3a45a2555cab50ac627ee7e08a40933b27c492e899e8c53093c3eb41b5954e18a4155899d13f62ccc46f8a65036a269c5998a7111bd06d60da8ab493f7227432d88df158a2c7a4cec6290556267455589fb13fa2abc4d3892516792abe4fe81b59f9606d47908b2a836b005436789fd11522c845588953196a062c55787130b92171c0da8f8922f92abe0c583ad034e054c5f549c3967a20062f989c3244a1b34341880093f726745578b1f158a27ea558c4e701622aa2557c91923252aa600a8aa895573d4455a4aa9842e21f406c80ed0b923c52314c629154f2c545878a639e3a2c5a314c62916362c7c52ccb210cb6216c52c46298c520aac44e8aa713221be47018a6514c6091c8d989fc954f0aac314889d1ea22b7459e9243048e2994531c34b071e3ee46a99225053a062c4d38953142b19fc05882de8d5f391c357489d966622748cb499d9666227445046298c522aba431ca630cb6299237ccadb0cb62b72375cd0323251b162cb85b310d918a65598ab510c6464a155c2ab15f62bf428a8b01154e2c2458285f31a921b3425dc34b14a90dce1a58a6485570aac58d8f1116150aae36284bb0dd60aac5898b17092e17cc339829f133a2cdc33c898b16210aae1b9886f0b6614542018fd3167a0aac39343738a2a285437c8b3d167217cc24b867320863f241b986290d991be637c8b44942b100c50a8827166922c624b90428dd71b1425d8b0f1666145459784971f923f4c2d9886f165a1bac2fb9095116122762bd8b328d8b2abc55a8aab1552100c431872689773a9425d8b0b16262c3c24b86c516221bdc82186830dfb431438746c58fe22c5225dc6c51562227425d8b1f16762cfc37cc5f3092e1454201853510ce3f248ba86f9212912ee3628ab1113a100c25d8b211e262c7225dc6c51562227420186fd1322125c25d90428dfb100c43386fd167912ee35284ba913b2cbc44e8b32966300543df8705042e26f434881c91dba471c1e6489d96622c6c24b85151f923f4c0c3818b0b66253c44e8b230aea36bc688917f026e07e404781c4913b005444e8f3e9f1f005479fc6f710da1efc389830b23392ac65588aaf15662ad432d8a148d8b3cfc2018f8f0d8a2cfa7c7c4031e5e2cd47898b389e7f2c6c5978b31165a3ca624b87f09e23475459046fd917e1b0437e4ea596122c1c580865b0dfa35263778a5493df00546a483391d491dd64fe89ef0eea1b1277ac403104d20d641a88489de71b844244913962e244c599493b92762682763c357029d348e2e185e4996b4b2c58b49d58b861c3a47bced50d9e1b641d4872b0e2a22142d48705118219dc9a148cf8b86179a431c563155121462c791b0889f00542274843802a23dc48282a91ad5208e37b872b0e1e0e3434183750d9219ba3d0ce41039917560f281bd043516de20b8540881713940e1814f02a604a4818415b8702069a099c04300fe13748a984b901f61cf439c874320ce1e5c3d287b702b604cc033845506e20f5428385090c4a102c2da85bb0d46193c24e87c90d1a0b8c2d98e890baa3e8c7d6808d09e249848668f3105ca3d0a099c01502b6454c3a187b70e721e9439e87970ece1cc407d84b909ba010c1fa808f1cf612147ce8de308d6141c28485d70d4a1aac7638f9f1e7e044c0f382ff01e21e842788f11099a3e3c411899b07ae1f44779840b0b6e0b2432781331e51056e8a987430f6e1cf43b387310e7203ec25c84dd008601fc03181e10aae1f240ad8f110f4313747ce846b0a121aac79f828504e2348a0adc15b05ce3cfc2d982711a460a2c3d08f9d104708a488847a19de6390c2ab8ef486ef1e8465a40e58bee2752037c3d5081101a61ea8376802b210c0728015204e208a00ac0e510c601bc0348489002a2142431c0e5204e210e072884310c60d1403780690912005492b88cea1a30e341e64b998cf62e62863c17302da2eaa862c5b31f6543062b29004a17718bc6b750b78cfa450a6d4c38f1b523ee2859c68507f10c06058830092bb257429a50999bae382c2ab8e12802b161400a502780de01a48138488a11f1a1435649bd842626f247cc05b11f142162908fc29ff71b8c1c191f89f332cac32e8b969e8b172c8054d499dba1eaa693cd271a664a0c7cc4d4186063522693cffb1a82349a134c6f502c209a41b5441d883a0dea74dcf791ec2155c7344dc18d4a1aac7a24da795a2197455a499193222e7c74d8ba6811302246e045798dce340c65440f981f236e40838da681f303e407d8f348ae715e42b9507d88fe287282ec47f00a20f8482e807aa0d30f8423f905d81ba112282cc5171451413e25c804308aa0f541b892d508151a4e7fb933b09be0bac3548692a08f136425a850720fa027a822c6790d7d41062c28548a07b3efc2a350238806130280bc443115935ae294852700651e565518af9071e2b421a9c3530f2a35ac25c8e80a0030f8c20e84a89fef137c354850c9fdf044c1e283409fdb15742d980e29fb317b40f585e496d32da45cb855f16f9392e0f08e4a9f8f13c42544fb1820e11ac99f48878116) (q (ReplayFast.packedGroup 6 0x52c81a8167029a171c0d5836d1e9e39a475380631412047c36080db1e9201ec8918d131ec224cc7be84e9130e3edc17d8f251e7203fc65b4987a56a3c2c6ea8a5e92670bfc49946c1903e3aec1db8f3926ae05cc68940d1815a025c1b68cc301a21b6437b85430016178c4fc40d1812e1df41b680ad1bc6330c360871101a23d24184830500164ad47928a4114c20a7c4c340d18efa1c4404b80ad06da330c36085c90b86171c40f80f113f2002c06886dd0a4a148c0e68dc9014609dc01940d181e21b9c2a1854722de206c3308fd7155a034431e91d9003240549504aad85264d5c14b49f99c2a39a40b68eba8d8317242e185c722862ab492586c10db21c441848305155d1df61b680ad0b921df41d980db13f1193636e86e10c992abe37391430d821b7437085231cc2071c0e585e321da02ac1228954955b492c4a14aab849e269a056c0ad0e561c54005920906da3de47b085571cd2417c87291cf041e071a056caab06da02b2555c0df0dd703ac37540ad815a0eca4fcc2fd169d21ae0f789f88d83150c2a385e3039a071c264805722e240d22bac0ed0d410aae7e28b32812f15d458b809705560ea4360882516222c3c48c886a90770cfc41d48b3875249ec1e68f27041a266c459483b8656266c41d498b8752468476a494d94e623042d448f7867227da448c59b034a0d5c8c844bb8b8623da155c4bb15aa2c3c3608097162e0aac5868b37162220944c5838d0cf24074121894c85572c5c44882ab129721bc2e4894a954f07fc0c048e5892e239200ac0152079221e00a8886811300540444a8d802a35aa540c01519dd298e00a8eda84bf005412f4265802a099252ec015179d1eae00a87aa91d70054475492d802a24b2139c01504e510a600a842894b700548ce4a35802a3a4a508c0151c71030600a80c093f700548164601802a18024fbc015217d27c600a8f149387005472e49bb802a28424d2c0151f11268e00a8edc933b0054774499b802a3b924b9c0151dbd066600a81988bf700542fd495d802a2ab24aac0151519252e00a8a80928700544dd44f9802a13e249ec015209924ee00a8a349257005494448c7802a46b22a5c0150a95218600a8860917f0054906489d802a476a404c01510110c9600a8324913300548b6481f802a45da400c01522590cae00a832a8eeb00547f340f1802a03c2019c015006515e600a8fbe897712ec04b8775113a161c68185791c062cac4fe8cb5238115e62898a851c0627f453283450dea25742bc47758eea12ec681851311c6380c5844775897627ea380c1ff03751bee1a28a5c803f3b0400f44bb89761bec4a989fd12321b2a37dc869128624aa25dc0970d82227424d88010e0212ec44e86fb13fa2c840a285150ee920063808aaf00491dd648985388e0300542e188c68df715ec434886b13ed12ee37b88fb09751b062ba8aa68c1b07fc1df457d840634422bace0310d227f225dc58d0523005414843739f9600920dac5c32136207c2d64097836a12ec0da8373012e1b0433b87010afa1dd42ba8953231227f22bacd0310d615d437690050df6183473747758eea1b060da857d012e0dcc33b8ac50e021b0444c8d03232d1bee28986ed0d9a0d1c6d146c1966624ec4aa4097836a025c25dc701161a3aac58b40978df612ec04b83730afa340c1d186c10eeb2ccc4a1894e8df71c040da44bb836a0dcc04b885b0afa340c49e84bb0d83267436086fb0ca222fc3ba880106961f8441244bb836a0dcc04b857d10b6340c49e8587085a19e43828c93122625cc20185f30976144c37686cc927b465c599485b8b8620f2400cb031c5e2c923baca551c5e296a04bc097100215f43ba83470fb6254c8ea894a90032ccc7ca8eb0812f025c400857d13f624f44d391d5133520061b9809713f619e4382842d1a06161c4008c92812f0dcc2be81b50b8621bc44e80971d82216a04bc0152482170c367809690b7216c49ec93d15a6475456e493d917e0a7c7dc8aab14c922fe58291d51679216e4d389a3127a261a400c9131d562bfa37dc9a5130e17cc289834b21611bbe8a885ac8dd70054076919c86e715f40da89f10dd61bec58b8b3f0dde16cc2e18b2b1a06177428981f90a6e176c59e885b134e0a7c53f86a506e6200242dc1371f96471496646ef967e1c04532834b162e1bbc7e589a71a06144c37a895d13851bbe36986cf0b521c3c3778b3c8df71bec7018b148ddf1a0c37748298d0620a237dcf1d13e11bbe24690428d831bec36086ef117e2952375c9f10dd6298c58a46eb93e2216c3758b3f0f96452480246eb8dd626765848e2f1655216e4f8885b160e475459f485b93e2216c0da899d1611216e32d885b1557475452a4a29802a1bdc3df8f1493f72c8c7558b3293e32274587499d8806348c2ae90048afb06d455a8a410e0215f47e047018b8637122bac98b164915ce4fd8ab485572cdc58841b5836a24648cb8b16836b28a44ce81b516362c844f8899f1632093c2ba8fbc836b0aac0da8aab145226743808d010ae6497449dcda116451c0656d8701113327f492e89a68e03145439383f510d62264380893a913319dc4fb889915cd2b6e33b8b3312ab25544c58b2c958b3f2c3678331060219ac11a8303856a3e4418187109567061c14e918e933b2aac0da82ab145222744ce89190a2a) (ReplayFast.packedGroup 6 0x3c78e89fd13e3493c53249a180160584734494f91320b62197cf930e21003e0078953065e253a4cfcfc512a526062bc854292a30e3439548af8b661792428c5212362426c2e18d7890334d0c38a47a18dee28d4371432f9e3a2542190c321065e03c237dd1370e2918f639587a0882f04048b340ad9c761a82007c0ad001e025c20b86fb0dce18f42f68a848c7b025c056800f082e18f440c46fb8dce085c29d8a85130118f63738fcb130212dc29dc3a9042e084c106853b037a499c7ff83890db6221c388453b8a861b644c544c3842608347f18887033a0e2220bc0ad001e025c3738417150a0dcc36089f51d4204dc37d835c882f025c37387050d02003c0568417096f0cb47ed4417815a085c2c7437787520b541698fdb037e0e2216bd1b10a8614942184239878a298a0c9c193047212d42598db284733d4c25c8db6844f0ddc65d84b3097232e20c9cdb91eca12dc7aa40ab85ca3be2007c0ad012e1b9c0558fcb001e052c4288193044e1b64290853b0a7a3b144fc86d9042608e41f784cc84731c4c38780910786268c34e8d58844f064c04b80ad0156003c0a588510dce1c147e581ab044e08e437b90e50b1e3b145af800b143a3b347ce84c31f4e3a2408282d70e161c1c1e583cd1a2a3fcc141863c8473025c37380ad0156003c0a68fcb2212064c11381c90732052c42887050356163c7628b5f082e130c0198e7f244608e40f890350b9611244578711079a0bfc19c80f0915f268c38680f30c7a28d46cc463d80163e8c78b8fad1b9e3bdc8788f30847318f438942278326025c05680ab001e052c428814d0dce3f2c25887050356455483182390dee0244872858f1d8a2d7c0058a1d1d123aa469a8f9d1b9e105c261929f0102047c07a803700663e8c04e82271e791c5e97c89a28473025c37380ad0156003c0a68fcb221245540c9814b10a21c141da81ab0b1e3b145af8417098616bc38b8fe301de08e427b8e7f0e220f0c7f78ed08e2f07e438b871307563fbc6b3899f223226820c9c097015a02ac007814b10a205343738fcb010e40dc0538d6d14121b6436e85230a7615e476289f103261c441e68d9305fe19847c94193815a41844d1870d09e622bc0c949f19d8a1c3c4f890e50d3a064a504c6e70e0a13245af4851842e1b040e48ed7157240d442888f98b921caa428cab9206a03ac076882b8b921e8635087148df32ae481a85c90e251b0691f80a7107a171c2e480f113460c9c837400f8dce1c140078fd50dce1c1400785210a4a10c426488f488631e840e5400f842e3a840e384c90a8e003c41e40ab812e02ac40c42d78aae3eaa099d1b10a8615242928523086223e402b87a081571b0404b80ab029a04cc36c86f721ca163c7628b5f00163e9c7449113118e3e8c16b8dcf096a058452a42d789ca35b476681731a6904ce04b81330a421be2099c097015605340a58137056e1b0405688510dba148c29d853d1d8a0b5c4158579026627e60e48ab9001e1c4a099c2130266276638992750e2104ce1e189a3026613cc3868d59115f09dc6cc41338e1e364c34e8132905722a4457882a8267002c7c68fa71b9e04cc7d542d7812e14ec0a680ad0dce1c1404384e51ada0b5c16a82d30af20f34751906104ee064e005819290a3025c37cc6c10b1e1be2055c6c1012e2764055463d866e2ae2055c0970d822144360809711ea02ac0e581cd22e63902055c0970dce02ac31e49d98db23f52360c0970dce1c143608680932340d40e446c1815a1b0480c49878b8e17241d589428d83025c05686c1107a48fc2e385c90e16269483746c18dce1c1491f8217130e053429d86c11dae2aa2360d23f042e070405282d705aa2cc41e689a323a2171c3604987842e1b9c3828ea1038e02ac16a83cd075a39842a3916f254126064ec87de92bf492c148493381e2207c74348a18b6a177a2a2c5b501c502b60568545114123d62c785489143025c37388a106e60aaa46fc57113f9228604b88198dce42822a2c5451f8a2b722a2c5450b033f1459f4545926615142c088191d8a464c5328863a3664934123813711e920662a28ec50a8a16048c988de8b032ccc5918581040e22841df86ab0bc1151649980ad012e257c15589810aba025c4af8a59012e15144318a4f132115162a286d90dc2367c40c82908a8b150c2a28137130b49345324981a3262cf45908a4f14c9257e29089f292673f144fe46f98dce150c2a0814d0c7b45bc21840ad815a49cc056863d1266260476286f90b6626144af8f98930b196c594820714ee2ca24c0cb2315b2081c5918b330b0229da47cc8f9086124ce0568ec5126602b404b8981026e228455a907113f926068d888a115ba2cac4c28b2091eb471447a8300926702b42c748df95ba2cfc58490f916551c5e7e8903f0e2d1f9655589fc8d8339fc13d885f06121c5a31ec0ad012e0db4360863d0a4a148c762858f02d239940568ec50b1e3dcc360870f1b261f92360c6f71d8a163c6ac463d812e1b9c31e814b029a02b436080331cfe2a041b6877d852e034414946c18dce45bc5af463d815a3f5404b42fb852e4c4414940d1822201ea056c0970dce0aac05685c701a204dc0a5814d1bc61df417d800b11be1bdc52e87110c7a19244c0877e8c7b1b9c13b85790c790bee04b80d11bc61df405685c30b92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc71840c78076031a54ccdf91bed195654c8655152919468ad8650961f015c5874d559bbe3552738c4f70bc9399e5778e5d0c712cb633b8b2c9cc324b435e4e5d81d60abc98b4e4d967a2c2424b8b2086a70264161422788ee089c0b783528adb15c42b64ccf86420a5223ac58d08e110fe23a843f199d24c649884011f0d387690486b693af01444eb807a958b2b2414f89c493c327844418ac5100d2c3e21880b701b240d23e5c7cb161d37065bd8dc115791abe32786ae882f00ec20b434185fe0d0270dd2f305b5100670d8b7307fa10045a94e1b87fe10045a34b2b9f5e2caa6efc20103fe2bb26a8c161154534d607580d906812c6e0c58b1a894b172c2524d33888a121268fc5cb0b51347688287ce961f2c3c5b84d1b938a19744e541518a7e054223acd5102f2377a238c4711a3a11ec23784751a3511de9958e1d1c3511c668e847708e211a469944779a3e11dc7c54d2f805e10ca68ecd1d1a5e11ac2368d349a5f34bc2398fa699cf13d43874b2b967e2c242818b2a932f12ac4cb913c887f10fc6734e478ade3b12473cf0702ee391207ad24711ce03d46dc4e419c8218b43178f629c833c043158f0c92633ebc5ad8b7d12622e5a68ecf8d1f0e11e468e45b1a5d6235a252c4a50b6138fe7a68e6706ca3c2245cc0db01d60872164c2c9117118ce2fb86850c65349e01c80370005344e42f83c890eb21d4693494b9296344a09dc22902764b5a563cac71f5a3d0c3548fa69c73155c7b14d139a263dbc2308f609c07058454d4dcfa0c2330c3894dc582c22a4a6e0c29f136d13fe27f8b5a96671efc2f68fd907862cca665c2ff0d411eae37b87bf0f5626742f64cb99ec63c343178f7c960f252c65c4055883e2c1a00acccb2612109433d841909aa015400a92f101660374257900896cb14845b283e30b5d36de1808a1505f24de26d9c3090e21352e0ce83f0968319e4045808726060b72444c30d111115a62b48b40837306e46a58d7a9b5f2a3c3714da38b8621b26d0c425235d366606e8a3c9af30e2c98b8638955300c4198825f0cf22aa25b2c52116ca402a43bc0d7237240c420d91430a4617942f6901310ed29f64e98a7c9ad73fa40ab4d6382d236b2300c14d029618026acc5f504c219f472682da9a9f141484747798ef222626a4c0a501e104d60b4905f025a04d259bd241166d1c5e1d487169087124c4214cef820e3fda214c029085128c62298a30997704146774b01820a32ea547c6db151d14f629e8b0082b707bc0ad4d4185fa3fba4e9c02f13a50df61be8d409a77148c76941218242429a38dc03b0e3501ce02880729a630bac76c4d1981d634ea214c01b0851345e0819354801b075c0064d1582064372011c1dd004528c623c8a309a1f15c49244d098216489a677c4db215d32ee0eb928e937749ec4dd40e58de2039265ccf591ec211547b7495b8ad2256a326c6d90c9932d6057805b09a92b4e55c84a901da46fc5694a8f8dc22a3c84d4beb87ca2f3e02d843496a3207c0e34ac581da2b1251ac6f714692abe68a8292946b28d45574b458aba17b46814b3b9ac61c4a598d2fd090d2b2e1d4832e958f370478c4749842e1d24750465195961944563460584ee2cc2221c3af1e910fce30284430822149c1f94b378b863e3a097c12f02d12cd62c291b72372424c5898413095127be37b87bf13dd2cce10c8f4901e12cc615482448667098c1994afb87521caa507c67b15f510362b48563141d004e009879908192a7654c865115392cbe2e4883e965b106c26a41f5829e00cc209801483e707d40f9871296533edc16d4b25833e2c942d686e11b112c960cf85ae8cc71eec3314b238506091258fc36d1a312c7634c86bc893f03641d6820d093e0f340f886b50e292c6e1a5923285db0bb43288dd096330cec14d82991a620c1c1e445c584221712349c1070d252c5602c80328b9f11142e74b0388363eec8dc8b0291670d2c3664335866a22ca43dc6d710f52c4e55c91b0951f170c7cb871291231bdc1d486ff09763b5438881f1112121d668488751f36345a4a5ca8f1a1e119c7ae464b8dee1a54412886f0b92192c183894b07652c460a98002961f0ff45a84b0d842e090a43dc6dd0b8621ec4ea4b0ba206449438749a5934a08641e64b05883e16146f18aff160a1502583c58524a22bfc582c5230a4a098c12d803296072d542424b018252388257fc61f0dba15022e2c5c50bd12bf64538156885710ac3004afb884a46ec9524ae7867610da56dc41312a92b661278eac95ab006405b4ad3a01613bc55c4ac5a35e45ec8054ab98a424aaa245ce2121ea122a557c5790dc52ab637385210dc52aae0c58fc895530aa416d4a618cee39c2325c64b0c8a13cc7b34a5f9eae150a52cc05d227d29561989044844b14841124a418d3e1a7407842258dce08948844a0985d2030a3e3c2190f8d200e281880293f302c40e4499f865a41ba099c13301620b5a46fce3f114d1f967e181a50c72353a2b9c4970a2e062c2ce42ab8c82090a04bc5c31435003e04b8573001e1b9c1558ec11f8a1f944fe813f06c115ce4fc899f012e003c37382ab0ae61b9c76088df0ae229c44d345739d82007c504857293f329942b889f89413282492e919713f928268cb89a693f3465c5324181840215ac0c049f5827e41c2007c5810556) (ReplayFast.packedGroup 6 0x372c4f28b9b16f2160c95b8360931f0c8c57a8a39131e2a7c695c38f085710ac1dd498f92ea27d451c4835871a1c4c38885b30d06177c1db86b0885707e444f432386460e8c215432394723e24064cf8d174a263c566842b019203bc1538323071219ac837819d16ae2e4c5c38503106a06f40df91cf05b22e8c25583c9092e3a041468e2502de34aa41acf8d0856032419183cc819303247c6898f159a0cbc4068b870a2e2252064cf8d131e2b34215848d106a2e8c5c3849701922d5a7c6c98f07522b324c7c42b13da2e8c5cd85f3153e0d2c7c6898f0a262de27c6cda10d99263e5cd8ba3131e2e1c51c89e18be6293454f498f88562e6c7c68a1716ae28e45d28ba306de14847ca848d131e10ac50b85c3107a27824c7cb570be62a7c1a5842b172619cc14e898f22fe091c04792349f2b14845d285a90b66170c5c98f938ad6038a7c6c64108553e2e09f8974885728e42158f8992ea493c54f442b9472271c7c589c7153e3e247c68f9316f22a7c3728345121a46cc9268247026e3a84748838d0e0a41bc8e3801900ae10ac30f4f8d9f1a2de451c8f9386522a7a7c6c9c714723e345ab8b93153e2e8c1218acd053e463c0c3924d14e204dc5cd8dcb0862071c5d2855d03f234427c6c9c714723e2e54f8e731f1329c45cd4f7b893e24f25b3c5b50bba07e45b34e6b9ce600945cd4e399ef638e47354d8b9f8a355a68ecd1d08e11d1e4a08147150517062e1867f0da61b3c2d589d50e2607bc18585c10152362c76b811305b913a62d28e8a894f06c401f811b0102019c27482eb0e961d1c3ab873b031e02742c984b1094d388629f8e209e63107c79846078c0e28ca6fcca1925d2401254ccdf915313e1e00d922a9efb05844ee4f798f8a3dce7e286648f773f143dd86649edf1a942844f699f8a2a8a778c00b1c2936fe7788f3b057e36fa754c261048521462e1852123622144937890519b5256e4ad8ea88e9b1d340e64431a362150c2a4852508613b4612182b08d1f1a3c71b42b384860aca71bc23504cd1abe34286ae9abb093c4ee495592aa19b2683c55d223133de2c280d6902b115440a4cdd820e40e485182b709623af2668c37f23b133068768ed0997f341c6ae8cbf19ee05ec6684cbf9aba32fc66043ed87da2c2a663c5e311fa16aa30dc61b0efd291e5238cc702fa05c466e4d2f803234ba6f8ce5d034a2bba67acdf119ea05bc71b43a187421132796cf2d1c092abe1598aae9b9b13dc8644621805a0064133461b89e617a22bcc55d2032340a12ec25d0af24942301c41f0c02186a12ec67d0c06097431045798dba37342bc425f84be0b627b3c29d25213d965cf8ed30fe13d8e2da8f6887d7448c865844d07d616a27aed0cb143a132a2b0cb3916f215845ab49cd8bee19ba393c5150e4e165c1fa89cc9a9f195c6a7442b885618024aec95d09a10ef618683bc9eaf2de40a389749eab106c93b4dff829607326fcc0031bf20afc6ff43a185ea0e824b5c13f12511646681859112d53afe5b5820112c525ae200896a9a770bd469d4ddfa05625da6b0c14d0842151a59fc1a902ce4124292890b0a8d2cae0a68dde92ab123486d48eba61623ac41f44278b6e2554213814d0a91181e51f864f147115de5158577143113fe5958b9709fe2cfa2b4c6070065158e2b1856895b7016413349438b8e250a2e0cebf0b8203c2045c08b1ac1270e56d89c29ea3420c69e4ea784e63a9a7a7c4f309ea1c527a1c5cb0d3a21b24c3c12313fd233e1968217247e4b7483788cf1fb6261a44fd071113e039a375c1f10dd52b5678a8ad520693cfe2f88a2e9e7b106c41f858524a241042f683ef206e13323d2c7a521ed36be01781a48a73100c29c494f8dce148443d8dae90c321844a74f1386720c9c97d80f09553150c52f919b0a81181e0148aa88c0b181c302444f8036113a252c527094916de29185b6898713dc26148df89de237a725c0631c9504860318120946b1b9c51a49a581aa2692270c45909c11e460828790927b1a6449e460586aa1812205c0530815113e014844e81ef074407b4073882601ca59ad12b13212b4e942870e93c3148459a8ad313c23c4a468d00311a13cc6300861e9e3b03ec8234f198a26433a78bc2172615180636e86010a8d2b5656a89909e2b085c42e4f1395a646ba4c8c2170e922642788c1db05612b4e17a8ad29def17240784ee98b9a03c2772cb471dbf02644db4edd8c6a21d643a8487001d3b6e5c28b9f21862d4a76ccab7092e2b026d8c5711b61230634a85ce832306444604ed396a62e1424b8b9e9da31a3c94b4ecd971e2e5458788668b9f1bdc43687110c8607dc2e74ec587563d22599cb4b0abe2d1a4d6c9b7135a24a23d5cb330f55368637a86f1153d00566d080149d632e3c4b8820315e13ab604c8b489d5325a42af896299b30eb40d1482b81d603b41d6882a961f2dac2018b4a886310c4587890a90ef161443b49d793ae0a5240bc8171479252e4a5800e93c327848b98cd89227107c57f44018802244a562cac5173d3a9e278870e926310b40078d030b0e24c2752c56516e53a8e4db8b470132258a74ec5c310853a4e352866c9bb7376c83d4db384f6217c6d94e89871e2652718d21316e537de7e8903f0e2137ae1d9832e9bbf10848d74ced86961f62572c5cd15c905760ae8deb19da)) (q (ReplayFast.packedGroup 6 0x36c06a8cff02c63abc45f8efb070212c40ad83e91b223c1424ec4b51e0612e44418efe82c707e40b143e982b60424085816287b30e341db8d17079e22020b1ceaf0ce633fa0afc15f07d236420afcc4d01ba056c785881b1dfe1fb478280f30972057c77d811302223abc67f83d907de3c340b1870714910fbe26f8f6e82c73bfc78284b9011e056c3f680f301b2313431a83ef1e06133426c85070ba23fd42c985a31f8a3a544498a7501ee058c72243d99d5e1ebc39d852b0c19057e0ad881b1dfe3c1425c808f189a037478587ed061a1aac1ec848119fe04541c085e31fc6057c26f8f031e1a432c2d0863487b3448c3bf85810c761af21c0c7ed1e0a03cc7858d3d0d5647820adc15b1e0a3c242eb8eaf021e044c14c41a98fda3d44323415b9e12056c78083e91b2206a4757810f070221447814381821e33fc01b8f0509ba1fb46758f0501ba12c425c905b1dfd06a603f80671e0a1fb40d487910b0633fc08884c51df506a62b08f0509ba160c67f81111df60ba41728efd1df2241c3d787a70e76165478183d9096a138c24e85571d2a164c72283810351165678280f301b6213444b8ecf046a462c7c882b707021654050484d896212e477f83e31f8d160e03881f901b2160a2b0cf0d109a3bec0898eaf022233fc06c85570ac23912426c07f00ce3c1426e87ed01e60bac67787ad0f923ea43ebc1e10fad13163558f0a87d304340848298818f33fc0638ece82b73c1478484dd109a056c78183e912ea3644084810d19fe3bec17589071e1a1ec47e38731098a24e24bacf091e0a13744ba87430f6e241c77d81130222263e757898f19fd25d6784884d02b63c0c1f480d512ea33fc088810f1df63abc17582e51e1a3be47e384b116aa225c3b88ecf1bfa49a411a8b1492eb3c1426e89751df6044c757898f8a5605e46fe49758fda241c3d888638e6234f22cac1af1d2914ae03880d90b29056e78284dd01b2218c3d887af0e621e9c39d815b1df6043408981111b223abc25a87710a551656824887082b71fb478282e905ca3bf477c89751b22056c77f8d3d20d233fa0adc7d11016164c2ca81ab02b63a524bac109021633fc757817910e2421c6fe493984e23bfa431c7ed1e0a03cc28384b51b2204344318efa909b3c1478484dd0fda21346c88109021a042c77d886319fe018478284dd01e61eb47d48871121b473c74a49078fda218c782484d9e0a3c2426e87ed01e6037403f884d1c8a018c0f087c90f5a141c25c8eff0aa222268b58f06909b3c1478484dd0fda03cc06e80db01aa2134757810f219a33fc77d803700ea1cdc3db8863a6963c2a428ccff006e3c1426e87ed259d213603f8f051e1213743f680db109a0034030800119fe044477d88511e063c7415b82bf05763b3c8c58ef890a3018467f80791fd521363f68f0501e603743d68507097212d477f8f0322d63fac783847f02fe33fa3f6cf0501ba114c3f68f0708d2117477f91151e0120660318e448fdb3c1406e87ed1e1611ac8b58efe8fdb3c14780845f1e151f5e74a91cf1c891c060d581af1d2a04947bf46c9a31a3be2339c87102f2422c6fe452b8a5621c2306c7711bf917be7578cff0b0721c42b0c1790a5741246fe43f198021c121efcab303950c8e7e28af715420e3c56740cf947204ec0678f57249a2a7a09dc13b14720c8c5c389ed174627845cd4397854e1a82191c32315ea033c4ba839707be15748d891b710a204dc5c98d7b030e2d921efc39716ae04ec4c78acd0dce3b045d280cf12ea0c8c57a852b0afa2e4c2c283df13da41841f88a9e8a5704ec3738ec1174a0e5c5ab80cf06462bd44ba88510afa2e4a1f8c36d13410f7e3738a8f0b860e1440c8336872f285c09dc32315ea271c09d8315174a0c343ff89c714720c8c57a8397019e25d45ab80990e010e5e0678f8a8603281c0dd413b86462bd4067860d12e9033e4c78acd02760c8c57a8301174a271c18a80cf173628e42c187ed07720de614e838d127104ee09d832314720f7c57a413b86022e94191813b17262bd46cd8b56819f04ec5c98301174a39cc5ab8503072e263c566824306f20aa414e8ba3121a14ac5c3819d07e2274c067854b16ca1582295c49714ae17bc33943df90c62a7a1cbc98f159a04ec75443799ce60c8c1cb8af5144e0de21cbc98f159a04ec121867d11110de609d8b570602263c5668243174a2e8c5c98385071228e436f819d153e2e1c8d984971aee1f32180c98f159a04ec5c982ab16f23c8451c413b947204ec1808b87071a145c4c78acd153e36841bc8387030e0e5c4c78acd174639ac7e48b56872f27b45d1852b17350de609d832315ea2a7c1cb838d1b420c045c38517131e06ac48383790db61c4c2d9834519fa0d742cb83df06b61664117804510990c061c6898f159a2e7437089f282770c8c57a898f159a04ec5c3819d06022e948fa89c7077607e43488e9c860304ec5c3898f159a0c8c57a8a551b96271c5cd824f077607e4439903282770c8c57a830116ae36ac5cd83bb03f204ec5d28a550b060d6c3648617213a0ffc9858b3882770c045ab8dab17360c8c57a83b91746125c82186a90d4e12f43eb8a9f1b4204ec1a283669b570c8c57a86e51b962e948fa9253138d0c061918af51c4a2e948fa89c707760ee40fc830d238a36ac1804e2594aa) (q (ReplayFast.packedGroup 6 0x4c5477d87b71f61004e06a8e4502da37f40068cff009a00040ba8f0700de3bfc782806b1e020f5422a8105025a3a5408f808109b6074c0318013016e056c05590aa816f0354722816d1bfa003467f804d000205d4783806f1dfe3c140358f0107aa1154082812d1d2a047c0408f0b00c60a2c76780491a6e1e4c3cd871906e208b411786f10aaa1b32009cf0b000212c405b82b701560a2c90b80131d9e3be4201840504561d8a055cf0b1df60a4c3558cdd059e02aa009c28b242e3b3c77c80490c2208ac009415b81023c2c77d82930d56337428482e905ca1ebc77e8ef90ea608d4167910b201904b6092814f02aa06ac0e0852d1b2203d625c880e81ab473c0068cff21ca37f40bd8f07198600040b4801900f6120478080671e0a136c0828f0b08a600bc013802d00de3bfc74a8dfd023606b40e88f090bae06a46c880d520c23bf206ac081071a34b465b8efb1df20be416592ef03320ab2037c48300a21df41458b4e80831cdc69e400d80e207e40bc8dfd21ca21c2000c0d900de00046c881090bdd000606a8f0900de3abc78285d709ba1fb4079807f02b6141c3d787ad0f661cec3b080f5160202740008041006e00347678cff05163bec18780a081eb03d46fe806f1d5e057c06c81ab035e058a07acf0501aa3c240378eaf0bae13743f680f3007e06cc0d48eff01ea42a404e40f582be3c1406e84b1096a0a8c781406f81ea37f40878cff00de05bc0968e4481eb057c06a8f090c6e3a540ee806f01b2036c06e88991b2201fc0878cff006e044c77d8f0501aa3c2426e87ed01ea0ba41728efd06fa3be20afc0d500de1b842c985ab01b2057c6c88109021617ba0afc06f02be06ac09880d903460e0c77c80831f2e3bf46a680d51e12078c0be8cff021e3abc0d981d51bf905f678280d51e1213743f68037248d057e78280d51e1201bc3f680f302be364403f817d1d5e043c0898cff1df6018401b82b3025a39141c092151d2a063c18d809b1dfa282439c438190c61d5218dc10f19fe01bc7cb81bd02de37f2096c12d02c90ace06a8f0903ba1f5a0bec15f1b223c1406a8f0909ba01bc3f680f30bae05f477e8d471c8a06a477f80d51e1203742ab855111123c020d4c4b92152202a0bec0d51e123c140fc806f01b205f458083b71df60444438812d02cd05f606a8f0903ae3c142eb84dd0eba1ee42df415f9e0a035478484dd00de03cc084810d021633fc77d8eaf00c2057c6a38efd076e0ba4580875d1f5224320afc10b021221c206ac1a902fa0354757806f01b204246c8815f035e06cc74a8dfd262607560268ec682bf057c77f8f050212364425c81111df61fb440587430f6e23bc786870d02223bec0be806f01aa3abc36f86db01b2313477e83cf076e2afc7228161126d05f606a817d035204240e4417d835206ac0af8eff00de035475781d50dbe1b6c3f68f0501e60364626811102123bec6c880430972202c0c7873f0e821d0c3b087870f6e23bc786870d1dfa0edc174820b063613f455f881920a9057e03780d51d5e07543f68f0501e60acc67f81110212014477d8d9100fe0e04783881b09063c0403384db07d205f40af8dfd038a00fc0c7809b0e720f643e48efd05d61c34786417d81aa3abc1598cff00a204246c883811e0e0fa4241811100de1fb42178d4702fa3912217cefb1d5e3bf41e7894687d306ac0d781b31d2a37f429f8d8683ab07540e98efd1a8e39121c0c0d51d5e01bc36f86db01b231340ba8abf1c890ace03881a9931e035603786df0db60364626810f19fe035477f8abf1c8a239c0b785e31bfa14fc2c540d581b2036c06e88991b22043c67f80d5117e3bec03786df0db6313455f8e4511ce05bc2f18dfd03520adc15f82bb1d9e3be41598ffc83533c1425c81a8831f01bc36f86db0dc2036c62682b705763fec77c417d80de05f4087818f1d5d05f60378cff02de05f20c7c16d02fb37f40afc1271c41056e0ad8f0509621272037c06f19fe057c78388e702fa37f406c904880df057c783815b0fda3c1407980d90212043c6c88eaf0bb201bc77f84b9031e06ac0d981af1bfa3a5438086391e06164c26c87a50fa1063e0848d911e0a01bc77f84b902be3c1c0878eaf0bb2044477d87ed01e6202c3a187b7098a143a037c06f20d23c02037c1091b2201fc0878eaf02223bec0af8f0702b63c14079806f1dfe0e0425884b51e060f8c8f184e90b263a540d781d107d2063c08b811f211239121f4c4db00ce17643ad87570ea21edc3a5875d1a860c4410543819e0a043c75781091b22057c78380d919761ebc39d87711bfa154c8248e4482c718e474a406f821e3abc0848d910fda3c1407984b9008632ec3d887af0f2e1cec2a9806f08ae0274722852d1bfa06ac7ef415f82b63c14079815f1e02019c26d83e91b22058c0888efb07023bfc25c842f1dfa3c2c35588150f62419c1b8870d1c8110be0878eaf02223bec03f87ed1e0a03cc17481d5098a428a1c0c163021e3abc0888efb07d23644782815f1e02056c07980dd00a2120c1c084b1096a3c0c1f184e9085e3a5429f81d11bfa129c4268f0c8703058c0888efb07d23644782815f1e02136c3f680f307023b3c44b87430f6e1314284438182c6120c0888efb0fda3c1400786191e161aac35f858082c70fa46c88f0502be3c0426d815b01ba) (ReplayFast.packedGroup 6 0x109498486008237355c58840ff9d7a1d3207bcd6d0e9903d67db830904f600b411e83850345035615383a50711033602981250382053a063c43d12a502fe05883df142902de018801d04cd02ae4b78606810b03fc152803b07cd02067e28b6a8097473c661804a80df207c035c5c313aa0c2c389406789ea121202dc0011baa32e2027c0db05fe4b8a025c9d10b55010604284d909663f7201fc04d029d005e2068576802313dc078400d824643d2000c0011e0900160a9814f02521502000c017000a00347578c4d007e013c67f805b0002005c0068eaf007e086c02080bf019a0ed46268005009e004478082b70e0a43b416a8efb2122031a01fc0111e02003401f8eae8083012c00b8005001a3abc6268211009e33fc020805ba06e248c6fe801902de059c7224041989a001400b804f19fe04041da80111e02136c03390ed0e0a3b3c16982d50081013e8298fcb0ed5012e0088f01001a3abc0008017043a00fe0f38e4503d61d7a00bc005001a3abc0e18dfd007e005a020cefb22be3be201fc005001a3abc0e18dfd00223c0401f8e4502e23c1c02085e30ebd01060088f01000a003475781c3008200fc72281bf146e1d7a020c0051ada114c025800d1d5e070c6fe81bf1d2a046c0d580111e02019c62680410e0a0f14145832d064e471c77e8ecf19f2132402282b11dfe1c8477c40419e163abc1da8f0109b6019c77d81070d5601047868e4126c63de43c44041837e070c1498efb020e37f474a811b035631341e48cc1119212c478481dd02b5008e3828d0909923c7a008c005001a3abc0118d6d09023c1c2058dfd02e20042011c005001a3abc0118dfd09ca40dc33f8c4d0e09008e0068eaf002f33fc0b7801182d63912002c0051dfe00fc00880ed002e33fc473916b001a3abc00881eb1e123c0401f85571c89005e0068eaf002207ac784803f1c8a001477f8fe10aa23c1a008c03f1c8a001477f800d1d5e004478388e702e233fc6fe801720c500460028eff002200fc72280631b2203ec0068eaf000231340378cff02de37f402d80411dfa013c10d88e10baa06ac2f18e950e0a3c2408f84dd004632dc7818ef907c60be4166892b0561013e6268001001a3abc0028eff002200fc722806f19fe05bc6fe80410a7e013c8cc8152809f00440068eaf007e39146268001000a3bfc0378cff02de37f40208efd03be018c6c880fb043a06ac0de87051d2a047c0278f0909ba32dc77c82f9059a3b42027c0fb00fe000440d8f0109b632dc77c82f9110e09cc7868f0305ee1e7c8f54041878a48142ea8e210e0a00b4093838b059a475a01fc00d02d63aba008c00105322d3c0088e45001a3abc0028eff1fc23c1c00bc47f1dc500460028eff053200045a78efb1e161aac0068eaf1fc23c1c008841f086e15b2008c00d1d5e079c0028eff053200045a7847f1e02136c77d8f0b0d560a4c02880111b2203ec00b821d043617441da934b0f6a1e1c8a7831f1df20adc71b40179b22003475780051dfe0a640008b4f1e16378c8738dfd007e079c23f8f0109b63bec35580110356004c2588167005a01cc1b1401381f64c6c04e40118002114c5a74005800a11ac78540059b2212e402183f5000a00440098041011a3c0c26683d7081214b40138017105e05540a28dfc80830c3467f80610972010c07d800d1d5e02041388ceb0e5e1cdc39885d10e761edc40586470a1206ac15b86a3216a35040e78efd0946215c1604013800a33fc6c88799008100460028cff1df6364443184b90e7a1ec4323889711de0adc15d8ecf0d923c32002cd910972010c00280170032013c0268ecf1bfa3c2c308806b00263bec44b8cbd0e7a004445d40138972010c0068eaf0102004c0558f010f2e120420785331e0d01ae78586110972010c0068eaf00022d3c04080ab0ece1e5c69b806b081d02ae25c80fb001a3abc39e87b11016141c0d581b10ba208dc74a4013801a3abc21c904f1c8225cc784855702ca3912002c00100f6364425c804301f63c2c002828b1d9e18440098f0d0d4a0fbc3d890670f2e1f0c658840f0cce3c042bd84811e0d004e0068eaf1e16378c000807b000a02046c8828b1d9e004c74a861100e212e40218c4d12e63c2405587670f2e34dc207801107aa14b412b8f01028a12046fe88d9091502ae25c80fb0e7a1ec440585070362174c0c2408189be137478689731e11004e6f1800d1d5e00040f2801309ae137c190892d11ee0d047864013801a3abc0f28f0b0c2212e402180fb002606a440585d10e7a42d43b38797037a34dc2078dfd00d700440a282568027003475781e507ea00040d5821d0ba2159c2838d870f6237f43cb8141081d00167858d910972010c1fa80fb001a3abc0008efb05261aac0028e9503ca004c28487af0e76202c04f81ab056e0aec10e8ef90ace38dc6c3843705e237f2009c4db09b213747808f0326723c22002c6ab1bc612e407d800d1d5e00040098fb111de143c2848f031e1a174426b84dd01823c2477e827311720c140d580051df1004e25c804301f61ec43d787970e76202c04f81ab03620adc15d8dfd1df2054c71b852d0c16103a006c001001a33fc06a8e4502ea05b47838dfd00d601bc0268f011dfe3c141ea845509b60414785812d1d2a047c0098d91035e12e40d4880b01ea03dc05b85d70e86)))) (q (q (ReplayFast.packedGroup 6 0x78c06942d58aae3d1c7758267a0862a6a0d9c0c10b861c4c36c909b239e16a4865808903460854087836d129620fc6c5909881830acc06080db021e099a060c1e9034649042e182d501820c2c27881b307650b560f4808905660b5418383af0b86068c1b689d50db2426c8e785a921960a4c02d8e9b048e033c05590570ca10b562e189d50db2426c0d1924105aa03c2159c1a32482044c056920503d2202415989d5101a086a159c1e90346170c27881b3905a086a056c1130b861c4c38a86d905fe16a427881e68113372c0d185c3011216b42d481e50db21c8c03589d5033a02b2044c5c30366068c38a89d50db2426c7e280cf21960db416a82b3021e0224183805a85ef06fc3bc42b38b8606cc0d189d50db2426c16a82b3215a46ba16ac0ef1c76067437d42b38346170c0d9836d0bca275436c909b1f8a473c865858d0566067437d80ef2002121a159cd57213106ce6e584f103661a82133c1a3163d079e92085c3011203044d8909a836713c406d806b0db2426c0d186d701d61a0c2468e7320b606cc0ce821a83673f14067861f048e1f9c0d941a3a482170c25d81a303ce3b5c10b8211133a086437780f10e261c5417f83050db21b3c84d915511fa00b400c802f016612a42f282b31e7a23142ae82671b162a647e289ac856716349078546848326543c7820782c229120f3ced71e8603b406e80ef0b8612ec10b86ef09e213b475385e50e2a1b641598cc68347170c25d81e710b6081c2d4824101da3d0c27884ed03463b5c38a82b3805a0f0c42f805b054b3f14067424190b6090425d85c11f9509062e184bb03ce081c2d484a9005e17140d142078db214a466c871283cf170c84d85ad15a6149c7e68fc68333079c5114143a16628fa09dc13b0b0a2dfc0a1820112ce081c57581f91446066425b8ac1065a434444f4199944626e40cc905706022b020ccca23048e093c1598b84828704ec1208b8b0b0a2dfc2ae81430276066451189b9127e091c12787bd17090666120813b171616142ae86e71f96066212bd23712cd06665bf81439a222d2209dc5850276050c28b8a2b216e2e3c53c8b94827715742c2813b061e0b542ae858502760c3c0a18585054a26fa0a1c55d223204ee12085850aba1b9c0a18a2b147e211410085b5126a06644c1825714162a147398a3307f22dbc5b3883714fe04ec3418a5d0b9d095e0718a2a833316145158f551416496c1fc414383f209042ae8143040e0bdc18d819915f216d47aa80e315c1066637391431f9606641a3825706b906667da9081030e07241bb8198863708044bc85b5142e038c4ac42f7828608040fc82f71186250217bc55d05ee21cc5b343018b0a090a17bc2470566230c0be42b3883e187c1cc8600828716140a189bf055a0a961528a92855b25a49278a92828716140fc8143055a12dc6aa42ad8a2e49948e281c71696061c94d41438b0a145c47888ed03f22b0c1a3831b142e2d2c1ae8137027204fc4b48143055a071c1158b82855b0d1c1ae8137056e227c0e38187231e3f242ce82ef20f109062c282b305561904156830105ee090218dd05715850bde2c282b3055a0bdc1808207055a16d44618fb5091a3eec52982ad0a2e161415587eb1b9604ec3788edb0fb20d1c522430196c628aa17bc2b3055a16142ae830f05660ab42c282ab0c82341c120c8f3158626fc120925d171d0ab62c282ab055a2b045758a8b15110ace2c282b316fe288c4b3818115110ace2c282b305ee1574180830fa23228aa0f3c1e714150c062c282b305ee157416a42f78cf20e746aa42d585aa493c88c8a9285ab44644b442b38b0a0acc6aa82d505ee288c4b389b915d604fc5038f8085ef16141598d551a0e0b565158aed12d226fc165c13f06010ace2c2855d0596279437f818705660b3484085171f922d2a165c5850aba1fac09d82cb05672e545c485b505650b2e2c285f7059a0b2c28b8a2b059f3d2c54942cd9446259c9278a888597230c840894103162912159cddf17290ab651188dd0b0a0904155864122862e1456089b913ca127c1278b3f17123c4414f8a89223e05841c691fb1c7a394449e871507ea0a3440884f3090d0a9e112829482fb05f44c942a58b0a23cc8d98a71048e3cc45c742a3827e25a212bc13716cd090633a8602846f02a46b5423589e6339a117cd6d20c60722116ca21086108866fa917880b3107c8d3858500b200120f3d0c307f1077621e8b3c83ab355c70541cf99e605b467041b39f8a0fe482b8ace8363171c2e4832a835f1d1c4ee41999db22b3a0c7c3c706d905a61d383cc82c7178c11040a982c602a433b816914c206743f7417d9aba2a6a0b4c1630cee055c2d287ee82c7058c0b485a502ad05a633b80a913be090471486770d6e1c341c341638cee1c1433b84d10da621240548677213e3492054c67702d2058c592833102fa0b8416d80a9110e1aea0bec1630cee1c146e5816902fa0b3c268417d86621b545a0867705ba0e1405488010d71058e0b486770b4a12840be87050daa0cc46c4838707162274054816282fb05a4250808d06ae362419287fe82d3055c93784930b52149c42780af0ad1059e6818e1082c719dc16e82e1072a0aa4508415f9de60e2a0adc21904223b143df80f0828317247894135a1ca27442a3412da1ca274409a411f8b3e) (ReplayFast.packedGroup 6 0x417406781e9021e03c403d891302b215e47368d5703aa39c470a862b1c2d05667088a9700fd04a614282871a2501ce03f8072824f25ac4c140c98a9201444c0401183d60042039c9211c21019e142828707a2049c0268137050a0a04873810f20c6102c03981290a7a05540a78aff0a4640640de820d036600cc13b8275047603c41c582d900ce1af411e82d90f1e0084055815d20e20902039c285050e418c205810f024e013414081b300e6056487a820d005a344c80c8579255a1fac37b8a4106060b646b3823c80e70a04142812703660a1c0398f87079207a442f89ef1cd901ce8318285050e043c2a0905d0502244c09381b30816439c09b820d00e609dc13a823f047603c41e482d920321b9c58e86e30e1208f43c78021015605746df80c9249a18ac0be8ee6847b36c4563822f9f8a272a0d9d1811b3e022c97c4127809a0a1414386e1047a049c0aa8359029e3a3446387df0366418c6f189c2836701340938155029e0f3c1cc81b300e608ba1c9c59b14be36542a1438183d639b207fc0ff19f50df63e78a1d08e10dde831810f072601ea1b8c80914c50d7e79780ce83f700b40a581271ccd063604792a68307269c32989c4825f04dc00580ab027e05141a08fc506ee063409790410b0a071c8e79129197d04be7e28137015604fc1bb818d038e002c09b80ab028a0d0409f8fc506ee04bc0c681fb172e033c3788183030e473c8408b8b236246bc241836d1b59060e48d8453038e061c78b8b9721022e2c8198ad1154605840c141fb8682033c327837d019e193c1a0800b06be4c1c2908f64831b04dc0558145027e3f14067812f031a07ec3278e0283f704dc055813f028a04bc7e28d51031b002c1a08377019e02ac0fd83450de605ac1b883812082161410b836d031a11fc72f862f06d50e0648d8453172e0e044618b8b05662b440c1c56b068a415c2ee85e10b7616e40c18e910e360daa1c0d1af11862e2a1b8c0cf0de602ac1a283410c9e0dc41becb8f0ad60df48d7911917090df62b5800b083634445a64371819e002c1a0816b260e41042c282170a220db40c6847f0d9a189c72f41fb9536033c3278aa282bb057432d8161153905760b08654825f02ac0a28341027e04dc0bd816d02f23f1400581f9025e033c1bb837102ba473c0e3415d83f2033c005837d235e11f42418ce3253e33846d6810509b618ac317836d19d233541da82831f6e41940ae8cd719a61aac8af81fb172d0df609d800a86e3150c2a489d119ca3994143837086ef4aec4b8412f825e41021b8cce51c9211fc3178e7a825f1614097912919c90d7e0058cf706833f1495e432b8cb6033a192c1bd02a50c6e71a8cf102de37ba187cfc5132506b607381ad20e10c2e1d48acb1fb61c4406d81a904390c1e2b585da8603140c17bc8350771057e0ce815e85c73f1441042d585ca08ac8f740e58d0a215479790430d5a144c28b80e50f5100160028548856714843ef8905110646ac12142678da6193211bc23715f9058e0f5816284bb107c12e421b89de055a0f7c03f0df1079e0ec921483cb096430241e3805a113a0dacfc5147d06ce0f78cd08353085c26141a39ba238c207dc0791b3103e606c89a481a72b7418a89a681833f1451540ad9ef6450a04bd0430d5a12cc309406f9f8a2b0a01fc5c3015a01bc01f86e7066e483c8d7403f9f8a025c0608d570346490401f8da30b861cac3df869f00de426c0f78ed701e2043c2d48097151e02b41b68e7317ea483c76e40c181823f3403740c1818201bc2588097015a00fc6d1869f0b86348c3df92410ba2034c4f480f11dae22640878d570b1a384c6628e0f08a6349c96940d38a22025c0d1806f0b8600fc691855d10de39cc0698d5701f603e46f489b681f714dc50c40f981f20d7c1278de916e503e66f48abc81a725144a48979126a25dc4b88929062a093c6da40c183460db2037c0c1248200fc3df8da30d3e170c39581b503de03c403781a3012e3f148e586f7129e02b469185d11dae22640878d5706da046c2c68e0d198a38047028e0f08a6349c15d8f1c818300fc3df85c3036a1cac37b8097034607bc3918fc52396253c43d8a8f015a169c6ab836d17e902b601f8b37007e02b42ff86f7151e2ab40a940ad8b8649a401f8d231b46388404b8a8f029e054c02686e70a423b7204bcb37007d01be0898ed6807f00fc76b406d93263a244cc406b9796326c22d8c94807f49042e1806d007e08540de909b0b5a1b640358ea700dd00fe2e1806d24d2068c01f8b3b1a461b64663403f80da170c9348cdb0b86025c36c85a9219601b4934803f034615741b681531c4216145838fc514ca27f44a98aa715b9025e03681a300d6275471d8153012e1a82044c0fb035101fe4c18145136d01b60d1806d1f8a170c067807f03d202b44ea80890db216a40ab90cb07660c1c1b68dd5000102b603f81e9034601b492086990616266c404810f163d02260d185c313aa1b642d4909b2196473c1b68e3880ff01b492085c30e261c5405686d90d321a6c2d4909b103e055c47e802f0ffe12a2036c089018206cc2e187130db216a486582b30b861c5438986d90b5213c40f382e30346426c0f28fc500da473c24686830b26086c17b836d033a01fc7a68e3f04ce0c8a03fc00100ca03e42e882d51cc6359472d84dd00fe)) (q (ReplayFast.packedGroup 6 0x1f43a742ed80fa1d2a16bc07d0f910b1e03e872484c701f438f422b80fa40ea0edc45110dd016602c8fc517163f146e5800f03b619e433b88dd14462e245c289b904c608ac16b813b261620fc16385c706e21af434a899b021e28f216bcb4916c22d0c0a28538858f288c36c854107ea29aa131c22b0cee2d2407680eb11ba2cbc2e48b611686296c6ab853884572e2433b8b49144619e44dc824f0be61c0c5bf8e2f16c204ec30b83f50a821b6436e86e111820fb424241db9f8a372c0078b8511ba076c475813b16062d2411586be84bb4acc7ed422b9712288c18683311372093c6da82c715820aac4b341db96c2288c52a928d137106c64348080823b06c435e40599f8a0162084c6db1e82076c37b83a90d421c546c4881080b301641768b2102122e2408e8ac104561b6c37b8f4104b73d9c067422b84560cb41d489d91fb5095e2ef81f90d620c347ed422b87522a241a2899f12ce095c1ce411d85da2c84115811c84af04ec46782cc845741c409b825b11ba097409d8549170a1eac1fa835e823b0bb41158a17023908ae1768b2116fe2d24281834704ae0d1c1ae813706de08ac12dc14516c108ae09d8549031a0b5a08ecb61068e415c1ae87db048e04dc05f896682130164176893f05da2bac0848ac115120d1c1ae8137071e48b46a981f9035a061c0e38966821301f45c482ed02122e1412582510be60adc1b78a89068a4934115811d0cda45d4344907f0ef61dbc74c860f0d8604841b5411d971249341a28109170a092c12885f3056e3d2c03e80cf11b61b0c08e83dd0e3e1c743bd876d04b629fc3418e9906ce0e344e7425b887641fc17783668457193c41386850fe2215435685310f51042603e8b8911b60adc30585f5019e4a443f88a89068a46cc9268855008a08ac12a811d07ba450202cc2ed00b204247e28b2115d6096c13188dd00aa226a131c9b916fe090c509896684b726e41768ae31709042617681091f8a098c4dc8b8515822bac127825a84c73f141318ac1068e0e5492b8b6084c7091c7e289b915822bac12dc3151b6a2e2202cc2ed00b204267e28b2080b30d641d183a91f8a01640848b0d1fe504261d28a8880b33f144dc896700b21ef41ca86ff169226a45b0405992ce26e41d4825b04c63fcc959892302120abc0ed8059023639cc75643a386b23f1454483a3074b0e541948b608747091c82b8ac0873b1f6c5b043958276244a1acc3591f8a2e121accfc513cd0bb67e28a22856b0ad415e82bf18bd0ad661c82bb18750ace1e6836c852727fc0a942799d3e479a0d1cb6905da068c32780ce8193162c064427584ea3cec3558f7084eb1a943538f34848349545c2423f9d8a3d0c078416981d60e9c0ca8169038e072467c9219071108f601f8b8e84772f3c0c94211940a033a106c21703921bac4c841e9941624d404c898280fb3f1403e41e38b0a270a0ecc389075e03c203ec1d900fa23fa0ecd187122901f6372807d0e09075615991ae83072ff45f986a9180505467e2840080471fac58c833b0746008c03c8b1d0e2e4a4a011c2a50b6235b41d181d506760ed421b8293004605447e281830ff22b143298ab5053e2cf20a8cf391b7a3c942678b5d0f021cec7778fc5138a225c8698983134e12c40d5813f07fe38540a88f5883ab388c55741b3943e03020b8d27d0181059e4ac8ae104062d2a0accddb19e9053e1b6821f1d7604a67e28d54821326ec6d78388810719fc65a40278052009c041408b806624ec9544083806649cc0a7407386723c9a033c64f0d59008e0418023050a1fa2011c08300ce0a141438281011609e40118a050a9201cc80c87c707a2362c7088e091c2a08446f1846f01e234cc007407387a21524064810f0a9249dc925820d01e23b446998d6d1a06359c7e280728047020c13b82790116019c14382850502014482e8109021e01ec06b8411255a0ad41e490df03d24be452089ef121e340c11e80231acd0426142828707a103266c581668117020c0338285050e0a0413c82770116042480c80c91f8a04a2064d24b019104a675e8d031c22343403f41098212020c13b8067050e04646c58de3019104665fa870482130a047e28285050e019c041827904ee022c1e483d1021e07a47368681140a014471185e500f61c344898d5702b23cb42b6408b8212022c06490190232340c64387048233022c06490190356356431283c907a201f4537886b1f8a218449884d708a611140968d031c223cdc7768e651ebe0114031811902520f4c220879d0e761c74869822b1b760b4c7914129888a3c7c2424109a0a60f2416c92ad16e9020e0338285050e0a041da8fb70252006c016827503aa06cc15b90df05b20d241e483d120a60424664886b02ca218426b8083025e05c2041ce051c02379c6eb808305ca0764031903b020e383a0b8ce151eea05c473441d5850e078a0d9cfc503663edc0338285050e0a041da81d520d608ec06b823f1c2a38147008dfb05723b8211fc12f00fe3bbc79c82b91e4908ee6b6800b04763bc20eac1b31f6e019c142828705020ed475e81d5047604bc0f1c1e3252508ee0108dbd1e723c94901898305ca04fc65941e3825209d40148287050a235c08781e9163a03c20eaca99061e49344c141b3825209d4014801b1f6e019c14282870502078c7e283c907a2) (q (ReplayFast.packedGroup 6 0x28cc0548067007e288c37b80cf01960fe434280f50aca401420383fb13ba0584351882b20be139c42083b50db60d3c1a5834d04c6278c3c5802507523d046c581531f6e20146ec8dd30b7a4362065cfc501ca019c01f8b430dee033c37486cf01961a8c0798a3314460fe44f581430156147c4c18fcb01eb22c450540f39f8a033c08580f319fa2a6a079cfc5019e042c7f2864f007e3f147758a8914a61a1428f8f291e5e264c53a83f512a9032e36780cb1f96032c7e280e50d9e03d44b080f281eb44c40da40cb9f8a039405480cb14664ba486040cb80ce3f1401f86f7019e039408580cb14aa2a8c5268b8a81973f1407280a9019605f487040f397422a8c53889ca81cb019c6e5803f0dee033c5a180e5174e06d492f8aa281cb019c01f86f7019e372c0728a2302860fe4739930d14150396033803f0dee033c0658eeb15123ca47398a7481970ca4054c067007e1bdc7e280cf16c228645418b7b0bee2932033c0671a06460a033cd030dee1b5c05480cb00ce03cc07a80e5021206a437b87d5019d06a60678b9f083a161c59e83eb03ba195c7ce410981ca03cc05486f7019e1ba42898fe481cb03d435180a901e60d1403386f7019e1b5c0408b7b1a9e2c5c20e8b7306821a5c12880e481eb019c36780f522622df2079c0cb0152340c5418aa10dee033c2fb85130dd206a407940678152340c0338a831526042453a41a9901a433c52241099c5e2a6c36b900507ea187c12390e080cf019c37b80cf015202042898fa080cf02a406580670212340c367818112c620346e58ec100962af45bd8dc10b162dcc4db8ded02c2093c0c38e550d1e390a0d0c0111fb5042619480a880cf02a41a2810906522dcc5a38d030dee033c0548b7716fa140c2f888cd0dd2019c346868b0fb234440718615104e214c28d85190b760124125810306bd042637b80cf0dae1b6c07a8b4716fa140c5bd85f70d0a18744db866f13120a746e08f4107b103ee008927081eb02a468183f68197032c5a180f5164e2a4a07ac6e90dee033c0548b431fca03d40658d030dae03ec5b08b73168e16d40718b7d074e363207dc0f51e4202a207ac0a90dee033c5bf8a4d0bee2e52065cb4301521bdc06780f502160b3c37b80cf01ea042c0548d0302122a0c54485b501f640941a38a4515061d1c065872681f71bdc06780f502162d0c07d410b8be217dc5cf410981522d0c1a280fb8dd21b3207acb431a061b5c33d91bd01ea2c5c88e853481eb2d0c37b80cf1a061ba436b80fb01ea363492c83a707ea14d207dc65701f62e5421e863281f7353c5bd8f63171103d65cb8559171502a637b80cf0182286405481b501ea28cc07d8983106e0fe207dc6f7019e28cc7178a0b0cfe1abc1fc40f58dae187405481b51432144c37b80cf1a061b5c4c180f513d60fe40a185f70a6a26241fa8f8306f6282a07ac0a90dee033c36d898307f2050c2fb866f053a3d0454840a99432340c36b80a91466361492c40a994aa1bdc68186e9019e286428989dd015233b44f140a98182090c49a8df920d602a44f5915d144503ce3658940816b158c5994011875249ec079803f042e086405a8ed50e22346400840b581e6085c7e2803f0752086495986d90db63d047ff8639034a006401780b5095a03d46ab811b01f6367421a8477141629d41948b4681f73f146f28ea281eb00fc0d2802d0c72450c2a1930721ae1f9438a867d141903ce7e280f301ea10ec1d48ed503521c4207ac0f307524acc85a821d1cda042441280fb0e22262c18586ff15ce03d415340fb875220947e286d915ce042c07d8aa88217163c21786bd0e0e286a084d2b3043a042c1d488b91cda3fc485a80f31f8a49ec0fc810914e6450c4a688df0b6616bc1c981a10b1e06f436d86d70dee3d047db81bf05a2333a0dfc6812316107c30f41bda39e1b9c388832f037a10dc3409191087240a42a583331d8e089a0dec67d0dce07940fa801d0842097c1c18edc82130ea408489d881e73f141d483b50b16340c07987151daa22149338afb02d61b643678187268606fc12185a9066a06f415b832d13da24c4229805903be04bc8408ecc83bf37747038e191c4e38ac17483a2837f4acc1d480f30e2a22141828afb0b163f1410e8ff102a6355c3508ae701f61642079c5b31f8a0ea40798243066a06a438886db101a3ffc5a18187037e367449884530b320162079c16b1f8a340c2c583a925660dbc1da90b5070208740a98d5701e6042c5238ddd1c0e3334713806303be0ba4693839f0f161e34398878505da4d1427d831c8877203429d842f0b1d10e653a8b4b0302256221bc1b5018203a450542a385460302218cba11366470a217c13b0b151046564824f13c5103e3188000881b163c27f8e471ed902f605e8adb00050fbe27883ee8813465438943ad875a267a202c21711460f2a07cc7bf1d8a0ea457d927b01f23bda1f7c8d1095d0f2e1e683cb012623da1f4c41b09990c2e12e803f0c822534383830a87cf38846b143df8de23c621eec1f10ee90f667e28ae887af140c1e9c5b5060d0f3e28e80f113361ae417e8710876f446c80243b3830e2e421d3c2472436286203ec07d19b90e9603e9006874701f4725439d80fa1382061c07d01850e5603e879086d701f4698412180fa04821afc07d20950d6603e850a85df) (ReplayFast.packedGroup 6 0x13c02080891b2600740684089816e034c03580410dca1b44367864900160cc40448bc1192e0a2c07a80ec81130104069806b001e117c0448bc4816f01ac05b40d380d60412027c06b009e02de14282831775013e05b80410dca1c0c069828f009e38740058c88809f02dc0278041001e1b94077800b18a60cc4067865f138103be07e80d39f8a02dc03580410e06033c0778f5d01a502de36886cf0c8a02dc48740ef80d6010437286e701dd02de381804100d61b94373828504fa2f345e58bb31f8a02dc69c80ef885a10045df40b79f8a01ac0208feb17861b9496188ab177e2edc3088669173d01ae03580410e063fac05b810d1a7102de37286e7008210b4088406b8082003c373806b19361194077406b8dce0104007847b08ce163464c404f8082003c37286d10d9e1b9c15b804f016e0a2c4ab827d1b921134035417788de16345e341118082003c37389190b1a324c2398ca880d701ac0888d051781044622c8467177d013e0bb804f01130a3c642404f82ee013c0448041001e04445e2817f992e119c6524177809e022415b8041001e03d498c81118082003c37392c308e903d602087031d7a03d47f5810da586132a07ac28f19020a3c020800f08be3222044c041001e1b94373870317c602245ef842d1a7213445f083e308c210cc0288ba881130104007846b17cd013e027808f056e010400786e50dce1c0c044810d01da34e4216811102a203d45df415188e611ac5e241118dca1b9c0208703011e0adc0278089021a03b469c842d001e0a3c63f846f08d6163465140ed801e1b943738703192e11ac23c8c8f01da2f02086c089011e010400786e50dce1c0c6528c9b1a7210b464a846901df163465440898082003c077846708b6022464a40ef81de04165e580fd851e3222077c08f0082003c37286e70e06116422f8c91178a03b62168d2f085203f2044c2f900821b9c21482ae809f023c020800f0dca1b9c381804f085a34bc69c808901da119c21480ef01fb01444ae40ef976e0af45d9404f811e01040078703009e03bc69c808908b203b2077c0410dca1b9c0a840ed988e0af4633408998820af4631404f987e0af463040419bc61b9c076804f051e01040a98d8b17da2eac0b9817f041a2ffc2c58cc30bd10106076804f051e114c3738703035603f45d88041239e2eb40ba90c7178e04940e0858b1c422ea426a85d1177e121c5e285e90112232c26c8bc28083013c147828301fa2ed403280ed17620a245d980ef08a61b9436886cf0dce1b4c0e38baf03922aec08881d1021a2eb40ba8bc70b1617440828bc50bd216cc0bb86490c8a373423e82ff10022efc0788bbd0c2216241b282f314f62a1c020931482ef44945e081138c5e0a92082c105178903f6076804f05120a0c22980fd1842308c0898111180e05dc0808c2e82ef08a48a6872d20a2207461483c106d9044e5f681c702de473c60340fd81da05cc0bc80fd038e473c5f440fd81da013c0bf817301fa06ac14484530dce044460b8c090b1645342e8872f0e661cec3b08113024a07047108bd11822202c60a411381fa06ac60281d11a52082a088c6e7239e261a077c6e70e0630cc5e581a902f230641f891cf0221013e076804f01de2eec61386e70e0607740bc81ed02320446091829281df322436886cf050a0a2c0008c3d0222320431786490dca033c2b88c8701de04b42418c0f18fe05843088a9482231b9c2408b45190d013e64480ed009e044c088828500023f14067821903e9013e0768113009e1b44367828508464d5a089cc270e062eec0ee817920920462076c6d10d9e044c0c78c8901da07d40bb8625088a3204324890f04fa0a142788c3d1776321420b8c8282ef044c0c780ed19123f140fa84d708a6033c10c800104fa0a1461e8bbb02ee0cec1118c850ba234fc0809097042105de37286e70e0604bc5b68119228a0c94873815317b6307460781ab1a7a05dc39687512472079a10cc62f0c5a320427a8c8a83eb07d407840ed8d9e03b41b842118dca143435180ab10d22db20eec1dd181d06a60b9828f179503be373870302a606a2027c6d10d9e03bc027420d8dce362c5f441f58d9e0bf417f871083bb2eec0b98c268353362c08c4109994a2f2c0078a2d220a11b464a40f588f23242069cbb5178218c45e640978be6025a007cfc513fa003c4f680f50b02042456e89a712fa269c07a858113e2254c59e80d303be2ad2069c10901ea16044d381a901a6261409b81dd048e2cf44f88953161240cc0e68e4d011e12fc3f883f50421077607a858102122b7482b91f505820de455a41a99ce6003a084c9fd021227c44a941098352077455a81090485077607a858113fa07744d3800f167a077e1a3835d1bda415c09b8187048e19640679281140a19ec48541dd967a03d42c0800f037b17d412d834883532cf40b48ab50ba203d42c088a9001e00fc4f68e731642269c5848e4d041a023c14f82c3097a19643498fce82d30ea410b81690809050e2fb83de82172d945af410993da003a07acdcb001d03ce2048320815321a405440cb815221a406540e5819e042c51740cb81963f1437b80cf01ca042c033803f168602a437486db13ba288c1fc80f3036a41ac50588b32516278c0c38ffe81e73f1407286f7019e019c01f810b16861ba43668fc501ca))))) (q (q (q (ReplayFast.packedGroup 6 0x54c87381c317a220745ee409f8dce2f540688bf080cb00dc8ef8d3c80bb0db4021c01d00120a62009c0f51756027c02e8bbf00be00245da82e700ca2f14083809d0dce2aec0a981ab00262f240848bcd09be010c25884b309722f0c5d48e8b09d2276c0e18593175e045c091929d1f49042604f86e7021215b45e34109813a2f140048bb500ca017c173805d177e027c07a8bab0dce054c0098bc90356007437282950b1609e42e885e3056e2ec468a870d1779010e5dd809f00be00245da82e7178a041c04e85090f6a1e1c0d44013835613741ca8bb103862ea425c8043002503d607a809f80be027c5e240a18452019437286e70142280c080cfc525d102860a28139074901765e2805f00ba027e3558bca80bb017c04d805d02022ea40848009176a0b9c5e28107013a1b9437383190f021e2439d87b70142096404f84b1096a0d8c5088bc2813f00743818101013a2f1402f810701362ea402e810900122ed417383190f021cec3c487b701420b74452809f11de13647fc8bcd1786189493040a1836a1b94373906d136a272c25880a11d1e143a084c6e5056e0aec71b8bb682032f2c0808bc525a22f0c26c809b00be00245da82e7020e027437286e70d56229418c84b10f064c7c83383e1178218bc8c2410181361b9415b8621178a017c37391e717562f2c35580f59f8a4bb2058c88705b50276004801d052a114c37286e7013a02c45df8bc512ae0f845e0845f179502c604e8bc508d62f2a04ec09d016232440a88ca481a3070c0a940b1813a114c0bf86e50dce002400e8a5921e50276518809b80120342020c6e70dca10b43818040810b1b9c0a9405f803a31cc5dc800918964b9402f872f0e761cb4030801d010a2fcc0b78c0d20c231ac17980c3198631da042c01d0dca1b9c55d8153035602145ec80371016027463684b1179d02163738153003a276c0e18123184a05cc606405f803a1b94373827118da017c8a68d3d00ea30ec5ec803917e609e455d815301622f3a02fc01d04e231b437286e70e06114c230842d18de01069618d388043002400e8bc518aa31cc62192e5088e4b62004c009003a0084639818f00820ae47db8c64808300740048021194a021413f87031652026a010c0210012010402f8fb7056e03bc05e80f50dca1b9c0978bef206e014c0aa8c21024605cc60440f5803a3f1437280ab049e2e8435586a518f60c2413d802d003a1b94373812f13b62fca05ec01d18f2311c15c8c6680bf010400e802125ca0024381805f076a3edc16d809b18f2311c633803b05ca4b7c3c1873100ea09c42298a2d143a325202fc0091f6e010400e802125ca002438182db013631e46238c6700be114c5168109236a32bc8f68ca080bf0074004870300820b6c04d8021188e4b948a6872d0eee017a04dc6e51f8a3b8202fc01d0d9e31e46238c6700be0b54657836f061215d46f540858082007414d4041846600240204021804209fc5dd402180122f2c7e286e5003a2ee45e286ab17421c0c5d98b29136500260048bcb003a008404d80090c4a1c0c6528085195e18fc64d8a2d01ea322413f80bc810b1b443678683010a190a010c09b00120404010863f194a32bc042c085188e09fc64440858d520bac37286e700be114c2368c95085a4b0c258877317cd017e01d86a9036a0bac37286e720ea017c127873717422dc43db86ed1cde33ba010c01d02024b9413b809b001218943728ca51936243c51680f509b61a0c7eb9165188e00ec02f872d0e5e1e6c394918519424b447118c67004202148218254820300245e540f5945a121c00740bd85c2311c968803b00be328485c90a48137002400e8c788013026c00e800904fe31a204dc09b003a00245dc8c7308f2189461d8d3f0f761cd204dc01d00122ee46398479001e040431286e70e061a9463d863f18de121c24484db0aba02f413f9165187634fc01d872d0e5e459c3cd873b0e5231c43e992d107b62f641708e2301de0954129809f0136196c6f48ede817b007463480098c4a03d400486a70d56329c31f8c9708ce003c243801d25ca063c01d914d22ce1cbc64f873b09e24b445f188970962416a004c0f50c4a044422980bd05d6043413f8f73003a4b9431287c10f8a1e6c39b8075229a00240c78c490fa618fc620410d817a0bac31280f50222114c642810d19161f043e2863f0f361cdc640934500121f4a05ec62501ea04442298277036a007497286e502ee063c0e0829b021a1f0c3e287830e6e0c649a28d3d056e00e405e41c188a600749728f730f861e0c0d4cd290639063e621827f190905de01d805f20ea1cd4127866282231b94373800f02a2119c23c8c97192243cc31f842d2586017465384b117c6044462140f58dca1b9c5e286ab01ea003c0a8845f177e2f0421692c321e618fc2588ba900ba2f345d9811185d61dca07acbc50d5618940888fc5178e114c5e286ab003a1b94381866517421f043cd8bbb04fe2ecc07a89b308fa0b845e092d1230a2f0a088c6e70ad9043631284531ee50416327832a81fb184461040f5976618445df40ef803a0ad45ec8bd305722f5a076c6e70b15034e367870e81a3007414a40b798a64c82044c62f019d01ae5fd862f17e1013e0bc8c3280831b3c6d9401d80821b9c035801d001e034c044804f09ea44540bb8bbe803b) (ReplayFast.packedGroup 6 0x30c40f58007021e32a46f180710dca13cc078803b008f00d436886cf1e65010e01a803d1956007463a8ca90d4e114c60b806305d6001c0e9804308fe324c65184df06d612e403e8be4808732a401a8cab1932243c31582a4807b00dc01a8007003a1c0c01e86b9121e010c229848301da17442f18051009e017c3538047009230aa02fc01d0dca3034637805d82ba18ac0674047809e001c0238c0f18263054143826f1815011e372812f02ba011c067862b191d014601a801d195e306463c8ca5193630cc03181d305d633bc08384db0f6e0bba027c035000e007463d8ca71836322c61a8c9d020e136c0e98287248a3172024c007185e30b461384db07aa18ac14680fd111d011e03186a705d6001c373810303a60e7464b8bfb09be01f43b24043806a243c00e87030d72001c37286e7001e002c6578c1918f2329464d82eb09be018c354810708aa32542168fe1096230cc0e9931d06b100f600386e70902163201cc041001e00d400e87030d761b94373800b236a32bc63c8ca5192a132c35487ca806f034c01ac007006a0a340218007006e007438186bf0906120401a80391f8a1b9436886cf0dce2cc40978c79188e00f403f80bd24c20afc2658ebd17cd00f60218007006e007438186bf00721b9401a86d109061b3c2408b31025e0a1c62d8c9b192a0f540238fc5194a311c3738d5708a60b6c93b9261014212cc65040378072010c7e28007003a1b943738703007a012401b847f188e32542998a1916e6093c68189b700f217947ec80b0806f00e4024803d00863f14003801d0dca1b9c3818d571a0605ec2b28a1916e601e462380371866093c10780b100fd0126654803d807200f401a801d0dca1b4436787030d7e0124324812e80930a1c003403d8072010c7e2800708fe00f4027801d0e061afc373853300922df461d86ab1885013e00e87030d7e3f146368c910d564bb2024c6e50dce14cc3088b72807b007438186bf0dca31d40248c448073010c7e28035000e00743728703009e0a1c01c8c75188a32a401e847f0d7e01266518c930d5618445d0403d98ae32a436886cf193219240444039809e00d402880070dce43d40928043001a0a1c00e8481090600e464a8c79188e329462d8c19183e326c024810705ce08a41ea84db1a1500e6373858b006a013c021803d007217a2028c007006a0a1c0218fc50da21b3c38183f117fe12042418b3100d6033a027c55d0086001c00e86e70e060144170804f02a61d3403c8d031096083c07788870bc9013e381801d00a20b84373804f109501467e286e50dce014402e805f00c22fbc3088ea480c3157402186e7081600e42f38d0280bf001c2ae80430dce1c0c1f8840b001a30cc0ba8c1880a3157402186e70e0601441f8840b16890176003855d00861b9c5fc840b001a30ac0ba8c1080a3001c01a82870aba010c7e2801d0dca1b4436786e70e0611fc35f86490346033c2f6840b00d5013e00e8bef17e60afc0014043809e003c7e28035000e007437286e70e060a346b680f705c2355c042811b17de2fcc15f828700860fc44eb8d1a809f3f1401a8007003a1b9c381810f051a418c03d8d6d00360144170804300fe283407740438e06007417086e507e22fbc5f98bf90006184415f89c4807b001c7f0800703f201c400e86e50da21b3c38184810d7e2cc401dc12f030900e601a801d0e1a0aca01bccad1952153464d40358dce00d42c592c7190d00d600386e50dce321401a800f191211ac22f8c7f258a320201acc89003a31a464280130ba2001c37286ab006a12042418c8118fe09bc0008281187a18447e28ba0806b00746348c850d56378c00980070e0617b47ec85e5021e221c40083c918fa234c010cfc50f29001e0038013803a4b6a004c6a91949001e003801300be002401080350d56013a01ac179185d008600480070026017c373809b004230bc5fe91e7024605cc60a40218dce1c0c3558c3307e2479c0918173183100260218013013a017c00486e7006a31540108bfd02a600e40d581c3188639e45f14021804200d4372812f1949008601a8043002602743738625004200e45fe80370b16340c6514039803a4b9437286e702a609e40d581c3056e01945f140378dce0db410b8d8a806b017c00386a90d56010c00e801325ca027400482950dce1c0c62d8caf006a1cb469e807517ce00e406883f0806b0b9c0308035195a13740618fa905ae323460f81e10256306201ad0510e0607ac38684f7191a00d41f8803900ea1cd43c381eb05ce1b94373836d1b160ed41098317110e0adc63386210462422440e8c18806b007437286e70e06054c13c81c309360b7418289fb06d9001e00e80090532001c0da801d00264b9404e805f001200d4173836d076a0c747b487830e62453403a8039170100d600e92e518aa0db4611801d076a0f3401a80750e6a1cdc3c387b711d21fdc62e870d18b100d637286e7006a00e401e803700762fc46288bd5186e05540a980cd04f227e41b14007803a004c972809d00be0024021805d076a0f0c7b48109056e001c62782e9063a1e0c3988d3d00ea00e404f40078dca0b9c18e87830e621dbc8a68d3d00ea001c01c80f517de2fdc310836502ca2fa2084c01d25ca0c7c3c187310ede34f403a80070072027c07a8bf706ca05ac5f440f58dce)) (q (ReplayFast.packedGroup 6 0x27e04f82431591027e5c7807f013e001400789e5174214845198ae5173e02bc10980a70c460732057c901047e353c067409d92e202744098585001e145c00e8b5314aa2e842808b530b262e7c7698fc9076612f204ec9711202204c2a1809d000a109c09982a904b22852031c07b153628cc1a285d1047a0eb4031906f0dea05841c68368813f271404f80a1876a008a04fcaf1153628cc6d4905680472bc44808023042e0134340849f0142027c56440a1875220ec7ed409f95e2008c0268681093e00fc5198b9f138a0dbc56a833f1e4e0e3456b402392022e3c1218ac9158a0134340849f0ad6027c0fc82131336008c1e18a770e29027e519809f030e188c0e3409fa31e28ca04ec521115e3b6a04dc5210136157407185b3066e12343e683f50112151a04dc5210a86022609b9071146502165d08b5306de06ac1208085091a0cdc7f68b12810b28cc3e683f50c4646ba041c38f153501fe5b98f21146501f68388ac880f70ea400e801111a90176519807b0096017203dc901153600fc009851701ca0ea457d87bf02b617241e540759d563ac46884049809226ba038c0e3082a214c27582eb001901ae01f8012800f001c4684069800e186a032c00707d9018e0038b3480c3001c5f5405b800e224202cc0071495007e003801e80a7001c8c84051800e2b7a027c0071cfd012600383e4808f001c37140278dea2232002cfc50092004c002802710ee00ac15680470092004c7da848d1731011e0248013000a009c43b802b008e19fc027404780ba011c093813f14e22502023c05b06c100ae060893524aa278a013c2491f8a106c0138549009210ba013c11f000e44c40248005004e106c93b8fc500a2150436c802b0386029c6fb86e10dba00a409b81350026011c0298059079a268c11a848480b30a24591405387a2038414582850489011e1b6804700a639947288db124f22dba029c2071b8a41c45b1402b800e1b64018800500920fa47f483ef0e1d009e20d8049004e134c0294027829a0014024867f00a600ac048802680a7109c028cfc5085d013600387048097001c5424005800e00145428249000b3f1443b8049083610bc2a080d7000a1b842928f87010637c2024c007083620cc8dc91af0a42012c2ae8585026e01646ba83f31f8a1bdc02880611f0e013436f893b1ffa290c029801d00ba018c1b68d55043e01247be8e3280c735fc8dc85850dfe06441f4405d94662a6c5c7818112e10136003841b235e016402880611f0e46e437b8fc507e635d42c2804b0a4220cc03180331502013400e806500ba0db46aa821f0bfa2a6a02ecfc500ca0db46aa821f1d6601744b240659e823b14157404986da087c4b2824f0091018e02c805100c235d47e291b90dee16142ae804b083646bc09292691ffe16cc1b68d55043e38cc00e8dc520560894494897115b224d2030c0070a42106c8d788331656052c27c87a080a3001c02c8d751f8a1bdc1f9841b235e04dc290883300a22cac0a58a5d00662a043d08e7f1b6e0d0c322868306ba28cc5b78a7f07f101467e280591aea106c8d781371572123400e805120e2387a02ec611029d016600390e9000e3f2c7e28059165a033c20d91af026e017c02e924d0155017602c805d091a0fa202fc17d15461a5c54d405d80b22cb47e280cf08621fc41fc8b9f1e56272202dd24d02f901660038521083646bc06685af098e1c12028c3f914662dbc8ba404f88361354057842f000901264df8999037224a2023c007146627145d08b8f15e2284c4b89071150a2b22006c0e31a2200340eb822a8087195c00740418afe003a01ec00706e500de6b081e280273f1402c804100262e145c5865d007a2d241ff803680832954511801313ce2e12009c9ed0026288c4dc80411582372c5c581df1711010601e801300820ea4008824300263c6c2024041951200f45a48dcb171601642808013025a0db40b08e62807b00f401d8b8a807b001c01e8fcb137100f602c8e73170a19743148a228077001c89840398a02003a01bc867171100d61c283890686061c110835a803b001c7e540139f8a0b32006c107040a1782004c28500b5001e0098037001a1574373800702a6126c2428009088a011c5a2881f1a05002601b800d0aba004c3738007090a2aec68191250bc9001e0038013006a007437387030d7600342b681830fc6157468185e51fb201e401b86e5090a13cc0788047025e32bc0048c78806f001c009803508fe243c00e87030d720034373856d1a1e02dc14382751911004e0098035000e1b44367803700720a1c3224037806a007438186bb001e0034372890f0016326c22e8ca48027003c00680131902118c6444013801e00340208c7f08de3222006c035003a1c0c35c8013006a001c37286d10d9e1b9c01b803b195200346438bff050e1914097403b800e00f4146803a807b00d40038481121e1b943738703191204bc00681188077001c240848308a600d401e803b195d00f601a80070902243c241801d0dca1b9c0978287001a02dc0c18bef20ee2fe201dc00719363254623828700d2316a01bc6e70b1a00d400386e50da21b3c01d4013806a001c37286d10d9e00f401b8013007732a40058645050e321a01bc035003a1c0c35c803d182e00d465586e5195200dc64c890f00b900de01b803d0086) (q (ReplayFast.packedGroup 6 0x1c5c19f86bc823b1adc33c8dcb0db64c140f4800f023a20fa0f4c6f7054a211c01141e7816e29c408c41e3877204ca0b3c167077604ca0f0c13d026a3c8409641dfa18604b20cdc19b0025042e290819d021507762fa82a483b33f14964407f9f8a01fa011cfc5004500ae7e2802a83af3f1470f405f9f8a017a0eacfc50821074e7e2840c83a33f140ef41bd9f8a06f20e1cfc5054507067e281e8824f3f1409341af9f8a06ba0b3cfc502cd05c67e2817080db3f1403641999f8a066209dcfc50275046e7e2811a818f3f1406341bf9f8a1d1a0dccfc51dc906de7e28b6e83533f144d941a39f8a3afa0cbcfc5161d063e7e284fe830b3f145a141839f8a3e620bfcfc51b4d05f67e2826c82f73f144bd41779f8a22da0bacfc5108905ce7e2884082df3f14432416b9f8a1ff20b2cfc511d905767e288f282ab3f1448e41519f8a2a920a4cfc515d905167e28af8827b3f145a341399f8a29d209acfc5141504ce7e28ae0825f3f145ad412d9f8a2d2a095cfc5116904967e2895882473f144b4411f9f8a25e208ccfc5125104467e289ea821b3f144f141099f8a2772083cfc51431040e7e28a5281fb3f1454140f79f8a26da07acfc5137d03be7e2899881db3f145cb40e59f8a2a4a070cfc5156d035e7e2899481ab3f1456840d39f8a2912068cfc51579033e7e28948819b3f144a240c39f8a260a05ecfc5126902de7e2894081633f144b140af9f8a2df2053cfc51199028e7e280251ce6008a003c007095101c6329800e807b3f141a28a690045007e7e28aa1003e25dc92783f8803f3f1401e8af707f2007c19180ae807b3f1401e8b9507f2007c56783471222245c1da80b116b2029c15b80a316f6190485b8ba700460d742b581371a2201c42a281f9020a004c0e38e87032e08fa053cfc5016e3f144e483f9003e2b3c05e8ba71b96029a05ecfc5016200f45ca8b5907f2007c56783470a060d7409b822d0aba34440fc81c7039a473c75e815881633f1400f8acf07f239cc00e80b0816f2dec051c86907f100f67e280b7017a2bdc739804d007a00fc00f80c320de20f42e4899115aa028c8e340c39f8a007c567838d1d2e2a8205ecfc5016e372c5d3803d1392007c5678315255e2a8205bcfc5003e2b3c1fc803d01632724053d25d0045012e01f804d10fa029c340403d9f8a0fe400f8acf00fa2bdc191842a803f02c400f8a5513da00f200fcfc5016e2bdc02580b1122e272405e838d075e030c011803d003e157414840c39f8a372c8fa8ba6817b3f144e480b707f2013405880130a2e030c6e58e73017a2a842d983450e261c54395888506ba1b6436b80cb060a3edc8c581370a8e06fc1b682fa81873f144e4896d07f102f67e280b715ee0fe405880131b962e9c550834506ba04dc2cc854f1a4102de0b4804b9f8a090c05880b7007a42dc065804b16b22e545d38503017a2bdc1d48ed50e2216cc3418256817b3f1405b83f90162004c5ca8243007a42dc5bd8515019619f40258b59174e140c4888835154249348d983bb060204f40a4824703fa0824186831105c217d404780cf22fe28bc2fc848e816f3f140258b590162004c6e582ab00462dec2018515265214d2058cfc5007e090c52a8ba71f8a2a840ce83f90162406c0e540b19f8a245c01f8243009a27a402589d3016207e45ac8b95038607549948d108163067434881c90116029416984a503b100f601e8fc5172a004c2da851720222a8201ecfc507f22e9c5508023122e013401e8b590d02493409b80b1016e1efc08280cf1dea3cbc79f8d7316f502de05b83b1075e24ca05bc8850e2a1cac1cb40b19f8a004c1fc8345122e16cc2e386f50a2e407c3ec8187019e110c5a840af9f8a10ac56740a9931a004a050c5210025027e3b482c6813b46bc009409b9a962ab2044c5a900250216805801281070ff4007407f956e3a5c53a407d865a41bc91f8217107a07dc01f8fdb0756250a02ec1ff0595008e5198023015e25c2011ca3300ba2b2403e802306da2a6c57889c500fe2e8418a804d0d02240409681611cae0ee41c680830db21b6c05487dd070a001471182c90ef9020e69a87110812298c665869f26ae406c6d6407f80460db4041805d15922e7c01d81b71da62a6c0968a0080fb020c009802315e201f41a88b8e80fb020c00981ab1466027404d407b86da3d8202ec02315e228cc6958a9a804701ec042897100fa01740118217107a1b042e4887c80470174011807b010a25c4562804d159228cc5c7807f231e02240028187058a23d2042c05d159227d4519407b8046028202ec02300ba0282031c011096d008e03d8023171e018c05b402394662b241a380230162020c00e8971010a027a058c013003a3b4c7da40a1816202844b84023816e29541da803b004502de4b880b1946602be09f8a6c813f1f6c5b94083813e2b2403e8af1010628cc04f8ac900fa10ac578409f80fa2bc401f819d048602bc1c6809f108625fc348409f815e0ec41d78901007e090c54d809f146502be480803f04862a6c0ce8a33173a0e243708909120a2b9404fc5cb01e2029480d91a880fb01f42e8823c80fb027c00e8a3300fa148404dc86916e501f6519809b16e6051403e819d120a212406a89bd04e629f204dc063171e2d4c48086411742026c564819d120a03544de8f451dd1) (ReplayFast.packedGroup 6 0xa4086818b026a0fe428b8fc8805700a4015414f9aa60422007c455001d04ee22f800e826311b4007412188f2003a08ec505001d04562b7800e822710f4007410b8cba003a080c593095503e62c984ac81d7164c0d340df8b2640d2009c5ab002503262d68012818b16bc00940bb833e004a059c5cd002502b62e580128137067400940978a4e004a04ac00506ed024603e8f1480f30004415405b81f2016a01fc0df0dd500d600081908053007400f8135007e0304014925b002500a603c803f018200a40118135000206d401a81010f9900d601a86f701221a0c9318001007e030409a81b50a42025c04a810a812f044405e857d1afa1f3204ac5210dee212404d8839202e229a048c01f0052008c8218079800206d409a803f0182140c00f848d092e004c03c801700c604442be80bd105a16cc1834079826a007c24b8013091a00fc0608001036a1f7c19b80bd00c616cc0888077840603a201ac001036a04d400f802900460a940558034807f04d400f8001036a00fc00980771e520a9203bc135003e00fc00984970052008c3fa801f026a00fc009930110d900a601481dc80af041c00b83b6805319f409a8001036a007c34290b7020e098403b80c10a064c3400987f12522123414e815f1c360b7c02b808f005101de00081b5003e1a1401f930d002501b604a80bc80cf06d4086801f00ce1a0c34282a50dee1c44084838d06964892033c2b7036e007c0da810d018229fc0118067139a0a944118d750b66003c680902e80cf29fc0118005001e1414356885914750196281813480b3005c071404f8222030c000803f036a34840fc85e90b660662023c1230232262434282a50dee046418a82f6807b19f44368023054a041401ac685012d00c60b881d9018100b60bd8203203a0efc1c6830d006a0a7400f9291054a17d40118a7f01961fea014d0231b4a008a00dc48d0fe20a92008d24d027100261ff800e800300f452a800900020474033883100da1b6400d813b143600444f487071cc1006e004811d0b1d004610d8d1e80130614004801106fa003a008c0010db20474033800900221adc2a182430cee007c0c282a50db6122451e88171e9e286c1c683a9002635e447281668023061434c81808013006c0088001030a0a9408e80670db2150c01486bd051e0022014c11d0002019c36d82430e0e1c2435a8a1b070a0e1c0fd8e23015a069200dc6b70d7e00043848011023a1b6c1218185070a388c19d80b280230474000818520fa0482000c11d0486061400d86e10dbe013c00886bf00520cf4016828f0516363403681e30062000483e854102a60322000c243000100c60008481224500b608e82430022147435f8029005a1a1c1b8402d80221afc19e818500361b84027835706aa0474121802d052e00c46d681f3079e372c036403195b620c48ff402d802200a41b6401180360d5406280eb002219d40c286e1009e23ec08e824300da00b435e899b00f2061458f402d803e19dc08e8185054a004419e86b5125a078c38885cb09de13cc1c6801301223c3a008c67700220162014c6bf07521bfc76a833f24f60f7200dc01b018a06146d988fb023a090c6e58d9f15de39741c2804714a224b407886bd0e1a055c2d48a8d00ca01dc52c88748037006c33a888a803700a400d811d0486061401686bf0d7a19dc05d8031022601e603c82a482270454008821e80f3008c03c810f001e3f6c098403183c636244cd402d805204741218185067a0cec0f18065006200b414280b3851e0006094814f043e00040898eb4805b00b443a91130912058c1b683e68063006c08e8243016600c411b884e83c71c3c38983b11335060651e8d1d001d04c6329814e81d70ec40758d4503e22212090c6d90a82019a056c25d01d6462c9514047834a3f0c09880468123125c0b3406d80460b8c0ba8a7102dd011e3048046809f013c6d9403d803e0614152811d0bee295403680c1021206dc01e80cb020e078c2d98513202100f60368a551062008c0db803d06764ac435e406d94aa00f4048833b023a01b40fe812101ea0c3c58e906b1186060400981190a420d7409b88070d7a16a438680ac824301b4418812080db00f40368ae70243008c92e81ec80db295443480f6807b29540fa8dcb004607a41a3803d14d20c3a01ec1f503d2372c0118a55030a0a942fb811d0d4600f403680ef01ea1bcc1a381eb19fa415c957922d04d6094410483691f72112c090878283d329540f441f594aa043406b81f51b96008a102c3f516bd07f61a3834501a507d653880d283db00f406941eb81ae0d1c187806d06cd07a6084810d01863e1408841e38e1e077e341866e830b06143f441dba49a0c3a0c2c1db10de378c0c285cb125906166bf886f104a0c341c685b3023a0cec009801f03c6496c0ef411d8076047452a89ab026a372c0118a710271047601f8013003e125c08e8185019607a4558870e83d300fc009801f092e372c3fa8022823b00fc0098dcb0046047434188b1003d047601f8013003e0474980883e823b04746e58023001e07a437b8847054907a66e58023001e0ffc258803f132e004c00f849706da07a46c18f5283d3372c011800f07fe1c44258803f132e4c8c009801f092e0db47b58f53222644547ad864b10be103c152411d8d6e19e408e93230e22)))) (q (q (ReplayFast.packedGroup 6 0x452c04d83a924e60ebc1d889ed229603c4050810f018a220c6ad8874809300dc1d4800900320ec41d789ed003e00a402f809b015a00540e5836d15760784453823a802b021c6a44009806e006438583b1075e0ea44f6802900d6171c00a80490012126c07880a51d0e07241bf806106da064c04840498b8e178c40f895f203605ba004c037075227b41d783b100320db466185c70e160e6498580f1014a3a1c6ff81c9029a0dfc024800903ca28d200cc07913da012c01b83b107520db482f80950bca1614004808d1f1d002601180711cd23d640048018811b021c046819302ed02561b685e9107e17947f08d831f1e28744a540798052012c03580370762007c24d80cb0e1e1a0c03c821514820a94986809182720ca409e40798bd2012e01b83a9003e00a44f6805f0136004c02580a9012e023404584a90eb21a4202fc0230be6015e28b8057092e165c7a585b501c9015e7a58138806f007401b801f005227b402b805f01360e1c36d871080bf008c14e85f322ea125c02dca4d0271015e4f68023003e17cc01b829d03bd00de93d89ed0046007c2f98389070a49fc0c3819501361b8436d80570cd61c4c38884090b661a0c91d813923fa04f48a580370a2e1bd408a900e80af0e1436d8389032a49ec079404b8136032201fc497003d000e01f805f0006016a01fc05f0096049c00d803f0002015c03c838d01b6037431e405f807e21fc00d8001012205bc514805e812300fc00d804b024e21fc08d807980d6007c0ba80c3021228a403c8b1b021a0ea493388850e2a4694182892e80fb0c3c04c8138809700fc41e401b8036000c007804b0962068402a404b8036003c926801d0271006e03e801a807f00ec001804b026a042403581a1021a00fc05e8573003d016e08d800f20e20684069404b8076003c926801f0b6604e4861806a807f085c8378fdb071a3a5c086403b8006016c03e80a320de00ec73981f700fa085c025803e80b741ac00780910212007483880d300b6017e739805f0549024600e806b0b66046c05e901f030e062c37f810c80ab07f41ae403f8b8e1c5a00cc1610271000e0018339065a1efc38b81410e55000e02692fb000619ec03c88f70b8e17a41e28239078e3d3c36c80cb012a00144a54003809a0ce419680030172471c0488019007d000e19c8003024e02443a4803f807e01ac20283a901bd000e196810103560cb419d800f01d6032c055800301320042001c1ab001e0cec19692fb01d6032c055806b054a000c17a811b0272017c02a83a101f1046e007924c81570a940da81c10212000c0b090e51ade02ac582804281d706ac97d82a5064e0cb400780eb038204240018f8705ea09ec5858dcf02c235a485d8d5e81d706ac19680eb00d60a9419d800f0022026400182f51616493402f805501f3044c00f80f9092e371a075c339019604c409380eb023504c6048874902d207ba075c32d0372040404c80ea824f003c05e8121a49a02da080c0c3001e076a075c329027100be9268f68801f00bc0078d8a805f085c2f48137042e071c2d98187203e01aa00ac4ef0201003e000813701d6003c017801480d304d409f8124805f3a8410b8d6d1d6e071a007c02f0bd2330c09b80eb0242151c36c86e100d2049c0ac813b063604c40078cf2827705e40b68cdf001e3382093c0eb026e04842a386e10db201a436e828d1ada3a840be861f024e008c0b6810b1cea3a140078e7c824f187c011810b1d963b0c0078ec8824304dc07581211ada3a8400a4121826e03ac8908159087e048409d81ce81d7161480c8014818f1a04026402f842e005609b800100d605f400a80bd0212007c0758127018e0a9403c815b005e21e4086402f803e1a1405e80eb00d60ea437f91a5210a4c3400c802f0a8e04d44dd8425053a055a0adc68500d60d0c1a5810d1ffe3d04842829d261a151c09a842502af29fc01140c7817a03ac08481610dee373c06340eb80d600740ab40c780d602f402d810d031605d40ad8ec5056206dc7168f1b01d5005609b813f016e05840c2802313da049c4f6841902d60154035801f002a049407c8497018e1bdc02d8df71b9e033414f8e52818f0a9403c83a1018e417c73b4185827e02dc0358a4f003d06062f9861710ce042c0d441739f6a03b20b3c02b0221058e09b815f8142150a038c2a500e2008a036c06d020d053e01581110036015c2f480c31ce600ec01181b507f205d441b815b0549015e09a81c100ae20fc2f48745029e00e400081b4829f370c1e18db880af070402b87450235015e08385eb0aba362c812402b817a07fc00081b500363484061401b817a00a40868001036a007409a801b0222057c0b180c10afa00ac02b814f030e004a0a7c01b022200a40a7810c82c701ac0c5814e82bf00040da801d026a02f4014810d003604442d980770182416403540578142005a00dc01d026a00040da802902be01ac060805701420fe40b18089000e006a0b1c0a10b66038c2ae8e4f0a82220c06240078dee1c3c044869d000d015e09a8001036a01ac0608503076a00a408680bd02e6041c06580590e1e1c4c3418109071a1054358834b222e0dd4172818907f2058c02b80232046451c82184912119015e035867d00ad058e00081b5037a02aa02cc06b018200040da85b300b1057e00e80bd02af) (ReplayFast.packedGroup 6 0x299a010c01b000206d4003836f010a061c01080e6803700242e8805e8013000400480ed000e00a4007801b028900a60008009000e41c40da401b95163da2004c029005a006c004402d8052002400f89ed004601ac28b802b00d6125c8218fd30d0616cc01e804c805704cc0038135002634ac09c4013826a001c4fa81248013001c01482b7003e0304096816502ba41c482b8045048e002400980230cfa4a041529291008600ac3f8401380120304003905720e204b400f80010be6060c08286110dee00b40d8813702ba02840af809d08fa104c21081c30cc2004c0cd8032805b125c7498a5680130304003905720e2011409b8029003e000400485f310ce0fd40cb805701390026123815d02ca04b415b80230cfa4a04152868525221fc4004802b854212541328255022e027a014c01f000e00ac01680c1025a052407a8029062a0a7c011835303a2048a016c007003e01ac01682e31356125c3f882a50a2e3ecc55585b31f1e0462016c03100d6007c003829f231e2b5c1c6802d1f9e19c4095813309320e444818d21049a1e8a018c111010e001a015c01f000e000c060815d01ea0d1c0158031054a00d43f080378dee1cac38880b300e6290201ac003000e0dbc0e181b28063000c00f80070cb203d2015c00301ea00ac096402d8d061a14016402b803e125c003829f0cb20e6c7e782a50d8e1a0c36240298182497407a40118002022c0884009831e010c3564007800e00a4004806b002a004407d802b018203d4091805d029100ae0038029001201ac00a801101f6059c01580a500720482015c029002203ec004806b005200540038001025e26ac096804f02490046003802900120044050806b06da06841d480930dfe0ce405d803513ee02b404440118196007c0048029000e000400881a10752024c37f92630672102405d8a41199500460038029001201ac00a803102ce00440158061020500ae014800900d600540b3800700024934178891f02f6140c04b8046801300ac0148037017a00540018029000e002201bc0630056001c01480370232049400f8517092e430c44a87f10b66033c152895123e900de00f803700b60a9201bc0690b66007c03190c30052001c00a8049006e05dc02a901f01b608540c38f771a8a2e340994069805201a41528de300f101a600f805b80c61a142fb930d00b5018e01580290002055409781b5023e145c00f8f691fa60d142d9885500f20a9202fc001025e00fc0b9404f942604ca015c04f00be04440d5802a80bf013c003924f061e017408140558dee1efc52080f1075e1c42027c003009e030492780e4809f001c00180010072012c1e94039840204fc926807d037500a601c806f0052230c0694039821a038400380d700020354001815123ea0e3469081f900724c2c43480d080730c5401c89890d661a0c021802d939e0a92014c0e1000e035c014810d000201ac06a806f0a0607f402a835b026e091c0ea801f005a0a9437b8a0507ea130404782bf039a1ac40fc8683117a03a2016c68525220ae43584029821a001c070800100d6035406b806f019a200c1fa81d7026e027402f4009809e0052003c00901c2001c000801f005201bc06a8503005a0a949488685211e0a743588105061a008c1308da5031a0b62016c001003e0544014806f01aa140c37b8835204100a600080d500d6125c3f882a50dee17d401190430d064c04387400780360024070800101aa007c037850300520024070800101aa01bc4f6802d01a2034c461856b0142038c2d98006805b38bc0114029854a423c08281bd00450026031801f005a01a40148009000200ba004c0290012048403a924d027201dc24b809b21861fc434185b310da0a9203bc06b02e235ec03b81870b66021203ac029249a040a034c02d003e00240348075014b0004094817d1b02070a03ac009005201ac8a1867d004617cc09f85171e9602da034c00900d100b60048029003e02940358011006201d424680ab001200a400082f1005a06fc3e687f1016246cc1fa8403054a091c502802280eb002403580310052000405c82f1005a06fc28180652366091c0448029068a0024058851110aa256c1528e2f200a01d41fa8d8e817300a4055d1c10153493407e40a5801200a400f804d0cfa008c00884970149004604a8010814b1fd406586fc8137125c49380288133087c0948eb8802703144538012812f4934509817a812b04f40a38124812308bc08e80f480cf00041278066811b4974117408b810604d40da80c3062a022c85e80c0811701ac6b8801e8107030c1b780670106021e06181091f0a007a041c0030221005e0418107096200040658059036a012c01580a9002e238c0118087018647d44148988810f05d41324083820e3404041853480f300247c7824280cb048c2d9895b0bb5018605b80e5035e01f47c0405f819a051c068404b818201940da404981b2083c0ca885c806f002401b8023004a00040634037806e002428b801f002a0b8c6e5822f1ce626ac24b8fd30fe216cc7c782a4806f01ac00a40198012028a00ac2430013007401b83b1075e0ea400080190012012493991430096017c0e48691038e0db416980150296074c1c584ef09e6022c20985fa80bf00244f68023003e17cc01480570135012e0248009003200dc1d883a90eb2)) (q (ReplayFast.packedGroup 5 0x415c09b824700ce02fc07b400d8012003400e80a31ce6008c43480f724ba0342006c009001a17a401d8d8b001e005c81280b107b2017407b4017803a0022006c00d1b1621a4054400d80120004434800d015d003e000855d1a0615b42b285ed03f2003a006c1f9042e0032007c009001e007407b8361049e004e7398022801f0024007800d87b2007469080f6801300242e88013005a340c009800d003602c40048029000e174400b80cb01c634442d98713071a06b200dc0090052001c2e88013001a005c28183470196157c2898e2f1bd2008c032870f0e261a0c1c6801f0036489408c4017827a02d404a9024801b00b400980090ba2162c6818007001a00a4065886920e204f468881f91b9e03fa006c0090052004c06585d1002e0ed400382b7065a373c681858b005a0d1c434813d014e03f40138e9101c6058417985b9001a3962016c013001217442c58d030196373c000804b021200ae0b08e828053004c010c001036a21a4057401b8012140c33e80070026032c1b786b1061a14bc1818de105b5004e00485d1000215ac00d8013009641cc05e40138036004c00380090ad617441b78001004204dc0be85030a8a038c688815f013a16cc0bc816d0b1e120c042915919c5008683880068037001c00d81350c4600242e880290b1e001c00d856b06de00845b383f5083e00ac1c6807e8057005c0bb8001025e008c01b8f2f054900a600d80090ad600a45b3815e8053001c31181348037002400b856b0ba2001c000801b068e41c482b8137048e00845b383f502c6163c241841f004600a40d4832d052a09a47b440298a06344426081f90625006e004856b002e17440038001036a012c68880e303f216cc084834b1d220e349144017802e002400d83d70055005e004802b002e006c0508029091a02242d98f928053005c004802b0036001c05085030f9a0fd404e8541026e15743f99071022100865b3809c802f005c00485d103c1005e01080090036140c0038017068e17441ae81372102151492a88a1030e2bcc4ad4021800e005c004802907b2415c1238e2f0abe0082014c007002e0d1c0148d8b06b900a6004801b0ba200a42d98d0301c500a6004801b0a06001c00b834701960d7409b8029030e0324246917f011e07140fc8835077500a60038009002e032c00d883501cd005e00485d1026a044408380290a26005a014c0291f6a0022014c135091a00fc00485d1022204d402c80170a22022200dc0090ba2001c000812f036a0d1c1ad8247003602bc5b48d970043401401183f5140a007c0a182a48037006c0048001036a001c1a3835d026e05140af80210b66) (q (ReplayFast.packedGroup 4 0x24001800f0219002e00180090032001c0028001001a0a9400583a1022601ea006c0070022008c0008003001200640028115002601ac00e801500360e34006886d029e1a0c0f3813f249e00bc18781030216147a006c007001200640028011022a004c035801d002a006c3df870d0042003471182668043004400380090032001408a801300d6007400a801b0e1a00842d986f700a2061c80f4021800e00240028019022a004c69d87bf089222b200dc6f70e223d246a29085234a0d5c0294015876223e2009c0030b1e0262008c00306d900363709317210a0e2a001c007001a00040048005003a007c42c80230022009400186ff15f606042cd8204802300040048007003a0014011801102fe042c04680828023008c0048007003a001400686f700020044001806701ea0244020830f0b1e373c01540118046490c00f400d80060a940038009000a163c72385b7141e113403881131f39001e00b800d00421a8c0048083021a042400680cb020e001c2ad8ed4800f001c006806c801f00440094007801a003c086800f0032001a007c11102120e3c88b81871f720a74007800913f219ac0fc83bc801f021c088400d801239cc0118869001a162c00780cb010200546c58153034602c48388df320560344512821e802b002400a80d120e2) (ReplayFast.packedGroup 1 0x91ce6005c011800b0002001c004801f001a0014001925d02fe2492001c00301de035c545830e801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35163 : (runProg 6 (evenMask 217) (s35163,get4 s35163 0) p35163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h90 h91 h94 h104 h107 h110 h116 h117 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s35163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4196 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u12 Z771 12),(R Z5366 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1726,(R Z6162 u116 116),Z1726,Z1726⟩,⟨(R u121 Z2541 121),(R Z7108 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4423,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R Z5470 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1853,(R Z6542 u28 28),Z1853,Z1853⟩,⟨(R Z2821 u117 117),(R Z7278 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4688 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5657,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2042,Z6811,Z2042,Z2042⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7590 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R (R Z5204 u90 90) u117 117),(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1487,Z5823,Z1487,Z1487⟩,⟨(R u12 Z2261 12),Z6932,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3546,Z7799,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4248 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z808,(R Z5394 u90 90),Z808,Z808⟩,⟨Z1753,Z6294,Z1753,Z1753⟩,⟨Z2611,(R Z7153 u104 104),Z2611,Z2611⟩⟩,⟨⟨Z271,(R Z4499 u117 117),Z271,Z271⟩,⟨Z1041,(R (R (R Z5504 u91 91) u117 117) u124 124),Z1041,Z1041⟩,⟨Z1899,(R Z6666 u116 116),Z1899,Z1899⟩,⟨(R Z2874 u117 117),(R Z7338 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4927,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1209 84),(R Z5685 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2115 121),(R Z6864 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,(R (R Z7647 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z644,Z5251,Z644,Z644⟩,⟨(R Z1578 u63 63),(R Z5860 u124 124),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2332,Z6979,Z2332,Z2332⟩,⟨Z3649,(R Z7833 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4305 u90 90) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z5419 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z6374,Z1788,Z1788⟩,⟨Z2659,(R Z7205 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z305 7),Z4566,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5564 u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6733,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2939 57),(R Z7463 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4964 u91 91) u124 124),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1232,Z5710,Z1232,Z1232⟩,⟨(R Z2183 u110 110),Z6888,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3378,(R Z7723 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z683,Z5298,Z683,Z683⟩,⟨Z1637,Z6002,Z1637,Z1637⟩,⟨Z2429,Z7003,Z2429,Z2429⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4360 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R (R Z5450 u91 91) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1825,Z6462,Z1825,Z1825⟩,⟨Z2683,(R Z7251 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z325 71),Z4651,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),(R Z5606 u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),Z6757,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z7520 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5018,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5766 u124 124),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2244 43),Z6905,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3472,(R (R Z7752 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5336 u90 90) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6074,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7054,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4211,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z778,(R Z5370 u90 90),Z778,Z778⟩,⟨Z1734,Z6178,Z1734,Z1734⟩,⟨(R Z2556 u117 117),(R Z7129 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4454 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5486 u91 91) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6562 u28 28) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2829,(R Z7288 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z361 71),(R Z4702 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5661 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2053,Z6832,Z2053,Z2053⟩,⟨(R u127 Z3255 127),(R Z7594 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z602,(R Z5211 u91 91),Z602,Z602⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5833 u117 117) u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6949 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3551,(R Z7809 u104 104),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4262 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z5400 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z6314,Z1757,Z1757⟩,⟨Z2618,(R (R Z7165 u104 104) u116 116),Z2618,Z2618⟩⟩,⟨⟨Z289,(R Z4508 u124 124),Z289,Z289⟩,⟨Z1054,Z5522,Z1054,Z1054⟩,⟨(R Z1920 u117 117),(R Z6694 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2888,(R Z7393 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),(R Z4935 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1215 84),Z5690,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2128 121),Z6868,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,Z7669,Z3327,Z3327⟩⟩,⟨⟨Z651,(R Z5264 u117 117),Z651,Z651⟩,⟨(R u127 Z1583 127),Z5954,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6983,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3665,(R Z7845 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4321 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z869,(R Z5432 u91 91),Z869,Z869⟩,⟨(R Z1813 u107 107),Z6398,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2663 u116 116),Z7223,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4575 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,(R Z5575 u124 124),Z1103,Z1103⟩,⟨Z1969,Z6741,Z1969,Z1969⟩,⟨(R u57 Z2946 57),(R Z7472 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z460,(R Z4989 u124 124),Z460,Z460⟩,⟨(R u57 Z1245 57),(R Z5730 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2188 u110 110),Z6892,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3385,(R Z7735 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5308 u117 117) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6018,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u127 Z2437 127),(R Z7022 u104 104),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4379,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z5456 u91 91),Z917,Z917⟩,⟨Z1829,(R Z6494 u28 28),Z1829,Z1829⟩,⟨Z2735,(R (R Z7255 u28 28) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),(R Z4659 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5615 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),Z6763,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z7525 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5040 u124 124),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5771,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u43 Z2248 43),Z6910,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3495,(R Z7756 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z739 71),(R Z5347 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z6102,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7062,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4224,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z794,(R Z5376 u90 90),Z794,Z794⟩,⟨Z1739,Z6202,Z1739,Z1739⟩,⟨Z2576,(R Z7133 u28 28),Z2576,Z2576⟩⟩,⟨⟨Z261,Z4476,Z261,Z261⟩,⟨(R u84 Z1017 84),(R Z5491 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1874,(R Z6610 u104 104),Z1874,Z1874⟩,⟨(R Z2849 u63 63),Z7309,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4713 u117 117) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,Z5667,Z1191,Z1191⟩,⟨Z2083,(R Z6844 u28 28),Z2083,Z2083⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7614,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,(R (R Z5218 u91 91) u117 117),Z625,Z625⟩,⟨Z1555,(R Z5843 u117 117),Z1555,Z1555⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6961 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3613,(R Z7821 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4274 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z5405 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z6334,Z1761,Z1761⟩,⟨Z2632,Z7191,Z2632,Z2632⟩⟩,⟨⟨Z293,(R Z4539 u117 117),Z293,Z293⟩,⟨(R Z1073 u117 117),(R Z5528 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7428,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4948 u90 90) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),Z5695,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2145,(R Z6875 u104 104),Z2145,Z2145⟩,⟨Z3353,(R Z7683 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z657,Z5272,Z657,Z657⟩,⟨(R u127 Z1595 127),Z5970,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2347 u125 125),(R Z6992 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4330 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z884,(R (R Z5439 u91 91) u117 117),Z884,Z884⟩,⟨(R Z1817 u107 107),Z6418,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2668,(R Z7228 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),(R Z4584 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1109,(R Z5584 u124 124),Z1109,Z1109⟩,⟨(R (R Z1974 u104 104) u110 110),Z6749,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2951 121),(R Z7502 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4999,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u57 Z1253 57),Z5740,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u43 Z2196 43),(R Z6896 u104 104),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3441,(R Z7740 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5317 u90 90) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6034,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2454,Z7038,Z2454,Z2454⟩,Z3825⟩⟩,⟨⟨⟨Z141,Z4396,Z141,Z141⟩,⟨(R Z942 u20 20),(R (R Z5460 u91 91) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1833,Z6510,Z1833,Z1833⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7266,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4667 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5641 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6785,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7530 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5045 u124 124),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1461,Z5776,Z1461,Z1461⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6918,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3503,(R (R Z7762 u28 28) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R Z5355 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z6118,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z7077 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,(R (R Z5380 u90 90) u124 124),Z804,Z804⟩,⟨Z1746,(R Z6226 u116 116),Z1746,Z1746⟩,⟨Z2605,Z7141,Z2605,Z2605⟩⟩,⟨⟨Z267,Z4487,Z267,Z267⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5496 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1885,Z6638,Z1885,Z1885⟩,⟨(R u127 Z2859 127),(R Z7333 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4722 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),Z5680,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6857,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3317,(R Z7633 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z631,(R Z5245 u124 124),Z631,Z631⟩,⟨Z1564,Z5854,Z1564,Z1564⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6975,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3641,(R (R Z7825 u104 104) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4291 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R Z5410 u90 90) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z6354,Z1765,Z1765⟩,⟨Z2655,Z7198,Z2655,Z2655⟩⟩,⟨⟨Z297,Z4561,Z297,Z297⟩,⟨Z1077,Z5544,Z1077,Z1077⟩,⟨Z1937,Z6725,Z1937,Z1937⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7449 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4955 u91 91),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u84 Z1225 84),(R Z5700 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6884,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R (R Z7695 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5290 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5986,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2406 43),(R (R Z6996 u28 28) u104 104),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4344 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R Z5446 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1821,Z6438,Z1821,Z1821⟩,⟨Z2674,Z7244,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z320 71),(R Z4635 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),Z5592,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z6753,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z7509,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5010 u124 124),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5748 u117 117) u124 124),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R u43 Z2210 43) u171 171),Z6900,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨Z3447,(R (R Z7746 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5322 u90 90) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z6058,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z7044,Z2472,Z2472⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4404,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z950 84),(R Z5466 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1837,(R Z6526 u116 116),Z1837,Z1837⟩,⟨(R u126 Z2813 126),(R Z7273 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4683,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5650 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2024 u104 104),(R Z6791 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3079,(R Z7568 u28 28),Z3079,Z3079⟩⟩,⟨⟨(R u12 Z557 12),(R Z5054 u124 124),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5781 u124 124),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2256,Z6925,Z2256,Z2256⟩,⟨Z3519,(R (R Z7766 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨Z758,(R (R Z5359 u90 90) u117 117),Z758,Z758⟩,⟨Z1718,Z6138,Z1718,Z1718⟩,⟨(R u57 Z2522 57),Z7084,(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4200,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,(R Z5367 u90 90),Z774,Z774⟩,⟨Z1729,Z6166,Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z7112,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4427,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5471 u91 91) u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1859,(R Z6546 u28 28),Z1859,Z1859⟩,⟨Z2825,(R Z7283 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z342 7),(R Z4695 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5658,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2044,(R Z6816 u116 116),Z2044,Z2044⟩,⟨(R u126 Z3204 126),(R Z7591 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u140 140),(R (R Z5206 u90 90) u124 124),(R (R (R u12 Z571 12) u28 28) u140 140),(R (R (R u12 Z571 12) u28 28) u140 140)⟩,⟨Z1490,Z5825,Z1490,Z1490⟩,⟨(R u12 Z2262 12),Z6934,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3547,Z7800,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4254 u90 90) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z809 u76 76),(R (R Z5395 u90 90) u124 124),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1754,Z6298,Z1754,Z1754⟩,⟨(R Z2612 u116 116),(R Z7156 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z284,(R Z4505 u124 124),Z284,Z284⟩,⟨Z1044,(R (R Z5506 u91 91) u124 124),Z1044,Z1044⟩,⟨Z1902,(R Z6674 u104 104),Z1902,Z1902⟩,⟨Z2878,(R Z7343 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z4931,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,Z5687,Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z6865,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,(R Z7648 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z646,Z5253,Z646,Z646⟩,⟨(R Z1579 u63 63),(R (R Z5864 u117 117) u124 124),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2334,(R Z6980 u116 116),Z2334,Z2334⟩,⟨Z3651,(R Z7838 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4306 u90 90) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z5424 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,(R Z6382 u104 104),Z1794,Z1794⟩,⟨(R Z2660 u116 116),Z7211,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4567,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5570 u124 124),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1956,Z6737,Z1956,Z1956⟩,⟨(R u57 Z2940 57),(R Z7466 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4975 u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1235,Z5711,Z1235,Z1235⟩,⟨(R Z2185 u110 110),Z6889,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3380,(R Z7728 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z689,(R Z5299 u117 117),Z689,Z689⟩,⟨Z1638,Z6006,Z1638,Z1638⟩,⟨(R u127 Z2430 127),(R Z7004 u104 104),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4362 u91 91) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z5451 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1826,Z6466,Z1826,Z1826⟩,⟨(R Z2689 u20 20),(R (R Z7252 u28 28) u104 104),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z326 71),Z4652,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5609,Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R Z6759 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7522 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u43 Z509 43),(R Z5019 u124 124),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1355,Z5768,Z1355,Z1355⟩,⟨(R u43 Z2245 43),Z6906,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3488,(R Z7753 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5338 u90 90) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z6082 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z7056,Z2487,Z2487⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4215,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z782,(R (R Z5371 u90 90) u124 124),Z782,Z782⟩,⟨Z1735,Z6182,Z1735,Z1735⟩,⟨Z2560,(R Z7130 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4455 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5488 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6566 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2831,(R Z7292 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z362 71),(R Z4703 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5664,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2054,(R Z6837 u116 116),Z2054,Z2054⟩,⟨(R u127 Z3256 127),(R (R Z7595 u28 28) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z609,(R Z5212 u91 91),Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5835 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6953,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3609,(R (R Z7810 u104 104) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4268 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R (R Z5401 u90 90) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z6318,Z1758,Z1758⟩,⟨Z2619,Z7167,Z2619,Z2619⟩⟩,⟨⟨Z290,Z4528,Z290,Z290⟩,⟨Z1060,Z5524,Z1060,Z1060⟩,⟨(R Z1921 u117 117),Z6698,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2897,Z7399,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z424 65),(R Z4940 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1217,(R Z5691 u124 124),Z1217,Z1217⟩,⟨(R Z2131 u107 107),(R Z6869 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3328,(R Z7673 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z652,(R Z5266 u124 124),Z652,Z652⟩,⟨(R u127 Z1588 127),Z5958,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6986,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3670,(R Z7849 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4322 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,(R Z5433 u91 91),Z873,Z873⟩,⟨Z1814,Z6406,Z1814,Z1814⟩,⟨(R Z2664 u116 116),(R Z7225 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4576 u117 117),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,Z5578,Z1105,Z1105⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6743 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u57 Z2947 57),(R (R Z7481 u104 104) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z473,Z4991,Z473,Z473⟩,⟨(R u57 Z1248 57),(R Z5736 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2193 43),Z6893,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨Z3386,(R Z7737 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5310 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6022 u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u127 Z2441 127),(R Z7025 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4380,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,(R Z5457 u91 91),Z932,Z932⟩,⟨Z1830,Z6498,Z1830,Z1830⟩,⟨Z2738,(R Z7256 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z330 71),(R Z4660 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5630 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z6767,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R (R Z7526 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5042,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5772 u124 124),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6911,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3498,(R Z7758 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5350 u90 90) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z6106,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7071,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4226,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,(R Z5377 u90 90),Z798,Z798⟩,⟨Z1740,Z6206,Z1740,Z1740⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7134 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z262,Z4484,Z262,Z262⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5492 u91 91) u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1876,Z6614,Z1876,Z1876⟩,⟨(R Z2850 u63 63),(R Z7310 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4714 u117 117) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R Z5668 u117 117),Z1196,Z1196⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z6846 u28 28) u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7621 u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z626,(R (R Z5220 u91 91) u124 124),Z626,Z626⟩,⟨Z1556,(R Z5845 u124 124),Z1556,Z1556⟩,⟨Z2295,Z6965,Z2295,Z2295⟩,⟨Z3632,Z7822,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4276 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R Z5406 u90 90) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R Z6342 u116 116),Z1762,Z1762⟩,⟨(R Z2634 u179 179),(R Z7192 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z294,Z4543,Z294,Z294⟩,⟨(R Z1074 u117 117),Z5529,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1925,Z6719,Z1925,Z1925⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7445 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4949 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R Z5696 u124 124),Z1222,Z1222⟩,⟨Z2151,(R (R Z6876 u104 104) u116 116),Z2151,Z2151⟩,⟨Z3355,(R Z7691 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z663,(R Z5273 u117 117),Z663,Z663⟩,⟨(R Z1600 u91 91),Z5974,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2401,(R Z6993 u28 28),Z2401,Z2401⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4332 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R (R Z5441 u91 91) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨Z2669,Z7232,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z317 7),Z4624,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1112,Z5587,Z1112,Z1112⟩,⟨(R Z1975 u110 110),Z6750,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2952 121),Z7506,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5000 u124 124),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u57 Z1254 57),(R Z5741 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u43 Z2198 43),Z6897,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3443,(R Z7742 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5319 u90 90) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,Z6046,Z1659,Z1659⟩,⟨Z2459,Z7040,Z2459,Z2459⟩,Z3854⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4399,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z943,(R Z5461 u91 91),Z943,Z943⟩,⟨Z1834,(R Z6514 u104 104),Z1834,Z1834⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7267 u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,(R Z4668 u124 124),Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5643 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6786,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3033 57),Z7548,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z5047 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1464,(R Z5777 u124 124),Z1464,Z1464⟩,⟨Z2253,Z6919,Z2253,Z2253⟩,⟨Z3505,(R Z7763 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R Z5356 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z6126,Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z7078,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4239 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z805 u76 76),(R Z5390 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1749,Z6230,Z1749,Z1749⟩,⟨(R Z2607 u116 116),Z7146,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z268,Z4491,Z268,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5497 u91 91) u124 124),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1888,(R Z6646 u116 116),Z1888,Z1888⟩,⟨(R u127 Z2860 127),Z7335,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4723 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1206,Z5681,Z1206,Z1206⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6858 u104 104),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3318,Z7639,Z3318,Z3318⟩⟩,⟨⟨Z632,Z5247,Z632,Z632⟩,⟨Z1565,(R Z5855 u124 124),Z1565,Z1565⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6976,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3642,Z7827,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4294 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z5412 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,Z6358,Z1771,Z1771⟩,⟨Z2656,(R Z7200 u116 116),Z2656,Z2656⟩⟩,⟨⟨Z298,Z4562,Z298,Z298⟩,⟨Z1079,(R Z5547 u117 117),Z1079,Z1079⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6726 u104 104),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7451 u28 28) u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z446,(R Z4956 u91 91),Z446,Z446⟩,⟨(R u84 Z1226 84),(R Z5702 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2166,Z6885,Z2166,Z2166⟩,⟨Z3373,(R Z7696 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5294 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5990 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2408 43),(R Z6997 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4350 u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z894 84),(R Z5447 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,(R Z6442 u116 116),Z1822,Z1822⟩,⟨Z2677,(R Z7248 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z321 71),(R Z4641 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),Z5595,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),(R Z6754 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7510 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z5014,Z493,Z493⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5750 u124 124),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R u43 Z2212 43) u171 171),Z6901,(R (R u43 Z2212 43) u171 171),(R (R u43 Z2212 43) u171 171)⟩,⟨Z3449,(R Z7748 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1674 1),(R Z6062 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7048 u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3947⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4408 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z969 u91 91),(R Z5467 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1838,Z6530,Z1838,Z1838⟩,⟨(R u126 Z2815 126),Z7274,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4685 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5653,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2036,(R Z6796 u28 28),Z2036,Z2036⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7578 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5198 u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5784 u117 117) u124 124),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2258 12),Z6926,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3521,(R Z7767 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z765 12),(R Z5360 u90 90),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1720,Z6142,Z1720,Z1720⟩,⟨(R u57 Z2524 57),(R Z7085 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4203,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u12 Z776 12),(R Z5368 u90 90),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1730,Z6170,Z1730,Z1730⟩,⟨(R u121 Z2547 121),(R Z7118 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4446,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5481 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6550 u28 28) u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2826,(R (R Z7285 u104 104) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z343 7),Z4699,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5659 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,Z6822,Z2047,Z2047⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R Z7592 u28 28) u104 104),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z5209 u91 91),(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5826 u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2279,Z6940,Z2279,Z2279⟩,⟨Z3548,(R Z7801 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4256 u90 90) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z810 u76 76),(R Z5397 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1755,Z6306,Z1755,Z1755⟩,⟨Z2613,(R Z7158 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z287,(R Z4506 u124 124),Z287,Z287⟩,⟨Z1046,(R Z5519 u124 124),Z1046,Z1046⟩,⟨Z1908,(R (R Z6682 u104 104) u116 116),Z1908,Z1908⟩,⟨Z2884,(R Z7358 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z418 65),Z4932,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1212,Z5688,Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z6866,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,(R (R Z7650 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z647,(R Z5254 u117 117),Z647,Z647⟩,⟨Z1581,(R Z5866 u124 124),Z1581,Z1581⟩,⟨Z2336,Z6981,Z2336,Z2336⟩,⟨Z3661,(R Z7842 u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4308 u90 90) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R (R Z5429 u91 91) u124 124),Z859,Z859⟩,⟨Z1797,Z6386,Z1797,Z1797⟩,⟨(R Z2661 u116 116),(R Z7217 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4571,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5572,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1957,(R Z6738 u28 28),Z1957,Z1957⟩,⟨(R u57 Z2941 57),(R Z7469 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4977 u124 124),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u57 Z1239 57),Z5714,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2186,Z6890,Z2186,Z2186⟩,⟨Z3382,Z7729,Z3382,Z3382⟩⟩,⟨⟨(R Z700 u110 110),(R Z5301 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1640,(R Z6010 u104 104),Z1640,Z1640⟩,⟨Z2431,Z7010,Z2431,Z2431⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4364 u91 91) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R (R Z5452 u91 91) u124 124),Z909,Z909⟩,⟨Z1827,(R Z6474 u104 104),Z1827,Z1827⟩,⟨(R Z2691 u20 20),(R Z7253 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z327 71),Z4655,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5611,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7523 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5032 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1358,Z5769,Z1358,Z1358⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6907 u28 28),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3489,(R (R Z7754 u28 28) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z733 71),(R Z5345 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z6086,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7057,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4216,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z787,(R Z5374 u90 90),Z787,Z787⟩,⟨Z1736,Z6190,Z1736,Z1736⟩,⟨Z2563,(R Z7131 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4462 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5489 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,(R Z6594 u116 116),Z1871,Z1871⟩,⟨Z2832,(R Z7297 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R Z4704 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z5665,Z1182,Z1182⟩,⟨Z2055,(R Z6841 u28 28),Z2055,Z2055⟩,⟨(R u127 Z3257 127),(R Z7596 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z620,(R Z5215 u91 91),Z620,Z620⟩,⟨Z1553,(R Z5839 u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6955,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨Z3610,(R Z7813 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4271 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z819 1),(R Z5403 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1759,Z6322,Z1759,Z1759⟩,⟨Z2620,Z7176,Z2620,Z2620⟩⟩,⟨⟨Z291,Z4531,Z291,Z291⟩,⟨Z1070,Z5525,Z1070,Z1070⟩,⟨(R Z1922 u117 117),(R Z6702 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7401 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4942 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),Z5693,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2136,(R Z6872 u116 116),Z2136,Z2136⟩,⟨Z3351,Z7675,Z3351,Z3351⟩⟩,⟨⟨Z653,Z5270,Z653,Z653⟩,⟨(R u127 Z1589 127),Z5962,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6988,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3689,(R Z7851 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4323 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,(R Z5435 u91 91),Z881,Z881⟩,⟨(R Z1815 u107 107),(R Z6410 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2665,Z7226,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z314 7),(R Z4581 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1106,(R Z5579 u124 124),Z1106,Z1106⟩,⟨(R (R Z1972 u104 104) u110 110),Z6744,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7484 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z484,Z4992,Z484,Z484⟩,⟨(R u57 Z1250 57),Z5738,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u43 Z2194 43),Z6894,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3388,(R Z7738 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5315 u90 90) u91 91),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6026,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u127 Z2443 127),Z7026,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4384,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),(R Z5458 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1831,Z6502,Z1831,Z1831⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7261,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4665 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5636 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z6782,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7527 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u12 Z547 12),(R Z5043 u117 117),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u124 124),Z5774,(R (R (R (R Z1443 u76 76) u90 90) u91 91) u124 124),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u124 124)⟩,⟨(R u43 Z2250 43),(R Z6912 u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3500,(R (R Z7759 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),(R Z5352 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z6110,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7072 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4227,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,(R (R Z5378 u90 90) u117 117),Z799,Z799⟩,⟨Z1741,(R Z6214 u104 104),Z1741,Z1741⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7135 u28 28) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z264,Z4485,Z264,Z264⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5494 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1877,(R Z6622 u116 116),Z1877,Z1877⟩,⟨(R u127 Z2856 127),(R Z7322 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4715 u117 117) u124 124),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1197,Z5669,Z1197,Z1197⟩,⟨(R u57 Z2089 57),Z6852,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7622,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z628,(R Z5233 u124 124),Z628,Z628⟩,⟨Z1558,(R (R Z5848 u117 117) u124 124),Z1558,Z1558⟩,⟨Z2310,(R Z6972 u28 28),Z2310,Z2310⟩,⟨Z3633,(R Z7823 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R Z4286 u90 90),Z35,Z35⟩,⟨(R u65 Z843 65),(R (R Z5408 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z6346,Z1763,Z1763⟩,⟨Z2651,Z7194,Z2651,Z2651⟩⟩,⟨⟨Z295,(R Z4545 u124 124),Z295,Z295⟩,⟨(R Z1075 u117 117),(R Z5530 u124 124),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1928,Z6723,Z1928,Z1928⟩,⟨Z2908,(R Z7446 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z436,(R (R Z4950 u90 90) u124 124),Z436,Z436⟩,⟨Z1223,(R Z5698 u117 117),Z1223,Z1223⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6879 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3357,(R (R Z7692 u28 28) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5274,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R u43 Z2402 43),(R Z6994 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4340 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R Z5443 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1819,(R Z6430 u104 104),Z1819,Z1819⟩,⟨Z2671,Z7234,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z318 71),Z4627,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,Z5588,Z1118,Z1118⟩,⟨(R (R Z1976 u104 104) u110 110),Z6751,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2953 121),(R Z7507 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5007,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u121 Z1279 121),Z5744,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2204 43),Z6898,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3445,(R (R Z7743 u28 28) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5320 u90 90) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1663 1),Z6050,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z7042,Z2461,Z2461⟩,Z3866⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4400,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z944 84),(R (R Z5462 u91 91) u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1835,Z6518,Z1835,Z1835⟩,⟨(R u126 Z2809 126),(R Z7270 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4675,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5645 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z6788 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7561,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u12 Z553 12),(R Z5049 u124 124),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5779 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2254,Z6920,Z2254,Z2254⟩,⟨Z3506,(R (R Z7764 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R Z5357 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z6130 u28 28),Z1712,Z1712⟩,⟨(R u57 Z2515 57),(R Z7080 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4243,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z806 u76 76),(R Z5391 u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1750,(R Z6254 u28 28),Z1750,Z1750⟩,⟨(R Z2608 u116 116),(R Z7147 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z269,Z4492,Z269,Z269⟩,⟨Z1023,(R Z5500 u91 91),Z1023,Z1023⟩,⟨Z1893,Z6650,Z1893,Z1893⟩,⟨(R u127 Z2868 127),Z7336,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4724 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1207 u20 20),(R Z5683 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2100 57),Z6859,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,(R Z7641 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z635,Z5248,Z635,Z635⟩,⟨Z1574,(R Z5857 u117 117),Z1574,Z1574⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6977 u104 104),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3644,(R Z7828 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4299 u90 90) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u43 Z1773 43),(R Z6362 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2657,Z7203,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z302 7),Z4563,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,(R Z5549 u124 124),Z1082,Z1082⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6729 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7452 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z450,(R Z4960 u91 91),Z450,Z450⟩,⟨(R u84 Z1227 84),(R (R Z5703 u117 117) u124 124),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2171,Z6886,Z2171,Z2171⟩,⟨Z3375,Z7698,Z3375,Z3375⟩⟩,⟨⟨Z679,Z5295,Z679,Z679⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5994,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u43 Z2414 43),(R (R Z6999 u28 28) u116 116),(R u43 Z2414 43),(R u43 Z2414 43)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4356 u91 91) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,(R Z5448 u91 91),Z897,Z897⟩,⟨Z1823,Z6446,Z1823,Z1823⟩,⟨Z2678,(R Z7249 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z322 71),(R Z4644 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),(R Z5596 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z6755,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7512 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z499 12),Z5015,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5761,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2242,Z6903,Z2242,Z2242⟩,⟨Z3469,(R (R Z7749 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5325 u90 90) u91 91) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),Z6066,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7049,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3955⟩⟩,⟨⟨⟨Z194,Z4412,Z194,Z194⟩,⟨(R u84 Z997 84),(R Z5468 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1846,(R Z6534 u28 28),Z1846,Z1846⟩,⟨(R u126 Z2816 126),(R Z7276 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4686 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5655,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2038,(R Z6804 u116 116),Z2038,Z2038⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7588 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z561 12),(R Z5202 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1484,(R Z5786 u124 124),Z1484,Z1484⟩,⟨Z2259,Z6929,Z2259,Z2259⟩,⟨Z3524,(R (R Z7768 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z768,(R (R Z5361 u90 90) u124 124),Z768,Z768⟩,⟨Z1723,(R Z6150 u104 104),Z1723,Z1723⟩,⟨(R u57 Z2525 57),(R Z7097 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4116 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4207,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u12 Z777 12),(R (R Z5369 u90 90) u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1732,Z6174,Z1732,Z1732⟩,⟨(R u121 Z2548 121),Z7124,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4447,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R Z5482 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6554 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2828,Z7287,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z344 7),(R Z4701 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5660,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z6823,Z2052,Z2052⟩,⟨(R u127 Z3254 127),(R Z7593 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z599,(R Z5210 u91 91),Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5830 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2289 u107 107) u124 124),Z6947,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3550,(R Z7808 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4260 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R (R Z5399 u90 90) u117 117),Z811,Z811⟩,⟨Z1756,(R Z6310 u28 28),Z1756,Z1756⟩,⟨Z2616,(R Z7163 u104 104),Z2616,Z2616⟩⟩,⟨⟨Z288,(R Z4507 u124 124),Z288,Z288⟩,⟨Z1051,Z5521,Z1051,Z1051⟩,⟨Z1919,(R Z6686 u104 104),Z1919,Z1919⟩,⟨Z2885,(R (R Z7360 u28 28) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z421 65),(R Z4933 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1213 84),(R Z5689 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2126 121),(R Z6867 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z7661,Z3326,Z3326⟩⟩,⟨⟨Z649,(R Z5256 u124 124),Z649,Z649⟩,⟨Z1582,(R (R Z5869 u117 117) u124 124),Z1582,Z1582⟩,⟨Z2339,(R Z6982 u28 28),Z2339,Z2339⟩,⟨Z3663,(R (R Z7844 u104 104) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4316 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R Z5431 u91 91),Z864,Z864⟩,⟨Z1803,(R Z6394 u116 116),Z1803,Z1803⟩,⟨(R Z2662 u116 116),Z7220,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4574 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5574,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1960,Z6739,Z1960,Z1960⟩,⟨(R u57 Z2945 57),Z7470,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z459,Z4979,Z459,Z459⟩,⟨(R u57 Z1242 57),(R Z5715 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u110 110),(R Z6891 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3384,(R Z7734 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5305 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1649,Z6014,Z1649,Z1649⟩,⟨(R u127 Z2435 127),Z7016,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u90 90),(R Z5454 u91 91),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1828,(R Z6486 u116 116),Z1828,Z1828⟩,⟨(R Z2692 u20 20),(R Z7254 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4658 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5612,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z6762 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7524 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5034 u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5770 u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u43 Z2247 43),Z6909,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3491,(R Z7755 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z736 71),(R Z5346 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R Z6094 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7058 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4223,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z788,(R Z5375 u90 90),Z788,Z788⟩,⟨Z1738,(R Z6194 u28 28),Z1738,Z1738⟩,⟨Z2570,(R (R Z7132 u28 28) u104 104),Z2570,Z2570⟩⟩,⟨⟨Z247,Z4474,Z247,Z247⟩,⟨(R u84 Z1013 84),(R (R Z5490 u91 91) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,Z6602,Z1873,Z1873⟩,⟨(R Z2847 u63 63),Z7308,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4711 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1184,Z5666,Z1184,Z1184⟩,⟨Z2056,(R (R Z6843 u28 28) u104 104),Z2056,Z2056⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7612,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z621,(R Z5216 u91 91),Z621,Z621⟩,⟨Z1554,(R Z5841 u124 124),Z1554,Z1554⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R Z6957 u116 116),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3611,Z7819,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4272 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z821 1),(R (R Z5404 u90 90) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1760,(R Z6330 u104 104),Z1760,Z1760⟩,⟨Z2623,(R Z7178 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z292,Z4535,Z292,Z292⟩,⟨(R Z1072 u117 117),Z5526,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),(R Z6710 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7413 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4946 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R Z5694 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2140,(R Z6874 u104 104),Z2140,Z2140⟩,⟨Z3352,(R Z7676 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z654,Z5271,Z654,Z654⟩,⟨(R u127 Z1594 127),Z5966,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6990 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4328 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R Z5436 u91 91),Z882,Z882⟩,⟨(R Z1816 u107 107),Z6414,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2667,Z7227,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z315 7),(R Z4582 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R (R Z5582 u117 117) u124 124),Z1108,Z1108⟩,⟨(R Z1973 u104 104),(R Z6746 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2949 121),(R Z7491 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4996,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u57 Z1251 57),(R Z5739 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u43 Z2195 43),Z6895,(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3390,(R (R Z7739 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R Z5316 u90 90) u91 91),Z705,Z705⟩,⟨(R Z1657 u128 128),Z6030,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2449 u107 107),(R Z7032 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4392,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z940 u20 20),(R Z5459 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1832,Z6506,Z1832,Z1832⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7265,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4666 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5639 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z6783 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R (R Z7529 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z548 12),Z5044,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1447,(R Z5775 u117 117),Z1447,Z1447⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6915 u116 116),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3501,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z5353 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z6114,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z7074,Z2507,Z2507⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z800,(R Z5379 u90 90),Z800,Z800⟩,⟨Z1743,Z6218,Z1743,Z1743⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7136 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z265,Z4486,Z265,Z265⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5495 u91 91) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1879,(R Z6634 u104 104),Z1879,Z1879⟩,⟨Z2857,Z7332,Z2857,Z2857⟩⟩,⟨⟨Z387,(R (R Z4716 u117 117) u124 124),Z387,Z387⟩,⟨(R Z1203 u20 20),(R Z5670 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6856,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7628 u116 116),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z629,(R Z5243 u117 117),Z629,Z629⟩,⟨Z1559,(R Z5850 u124 124),Z1559,Z1559⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6974,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3635,(R Z7824 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4288 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z5409 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,Z6350,Z1764,Z1764⟩,⟨Z2652,(R Z7197 u104 104),Z2652,Z2652⟩⟩,⟨⟨Z296,(R Z4548 u124 124),Z296,Z296⟩,⟨Z1076,(R Z5540 u124 124),Z1076,Z1076⟩,⟨Z1931,Z6724,Z1931,Z1931⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7447 u28 28),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z440,(R Z4953 u91 91),Z440,Z440⟩,⟨Z1224,Z5699,Z1224,Z1224⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6881 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3359,(R Z7693 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5275 u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1614,Z5982,Z1614,Z1614⟩,⟨Z2405,(R Z6995 u28 28),Z2405,Z2405⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4342 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z888 u20 20),(R Z5444 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1820,Z6434,Z1820,Z1820⟩,⟨Z2672,(R Z7238 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z319 71),Z4631,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,Z5591,Z1121,Z1121⟩,⟨Z1977,Z6752,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7508,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z5008 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1280 121),(R Z5745 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2207 43),(R Z6899 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3446,(R Z7744 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5321 u90 90) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),Z6054,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z7043 u28 28),Z2463,Z2463⟩,Z3868⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4403,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z947 84),(R Z5465 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1836,Z6522,Z1836,Z1836⟩,⟨(R u126 Z2812 126),Z7272,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4679 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5648 u117 117) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6789,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7562 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5052 u117 117) u124 124),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5780,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2255 12),(R Z6922 u28 28),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3517,(R Z7765 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R Z5358 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1717,Z6134,Z1717,Z1717⟩,⟨(R u57 Z2518 57),Z7083,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4246 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z807 u76 76),(R (R Z5393 u90 90) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1752,(R Z6286 u116 116),Z1752,Z1752⟩,⟨(R Z2610 u116 116),Z7148,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z270,Z4495,Z270,Z270⟩,⟨Z1032,(R (R Z5501 u91 91) u124 124),Z1032,Z1032⟩,⟨Z1897,(R Z6654 u104 104),Z1897,Z1897⟩,⟨(R u127 Z2869 127),Z7337,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4921 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1208 u20 20),Z5684,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2102 57),(R Z6861 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,(R Z7646 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z641,Z5250,Z641,Z641⟩,⟨(R Z1577 u63 63),(R (R Z5858 u117 117) u124 124),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2321 u61 61) u173 173),Z6978,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3645,Z7829,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4303 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R (R Z5415 u90 90) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u43 Z1782 43),Z6370,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2658,Z7204,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),Z4564,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5562 u117 117),Z1088,Z1088⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6731,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7461,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4962 u91 91) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1228,(R Z5705 u124 124),Z1228,Z1228⟩,⟨Z2177,Z6887,Z2177,Z2177⟩,⟨Z3376,Z7714,Z3376,Z3376⟩⟩,⟨⟨Z680,(R Z5296 u124 124),Z680,Z680⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5998,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2425 u63 63),(R Z7000 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3757⟩⟩,⟨⟨⟨Z88,(R Z4359 u91 91),Z88,Z88⟩,⟨(R u84 Z902 84),(R Z5449 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1824,Z6450,Z1824,Z1824⟩,⟨Z2680,(R Z7250 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),Z4650,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),(R Z5604 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),Z6756,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z7518,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),Z5016,(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5764 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2243 43),Z6904,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3471,(R Z7750 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),(R Z5334 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),Z6070,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7051 u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z3966 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4416 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5469 u91 91) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1848,(R Z6538 u28 28),Z1848,Z1848⟩,⟨(R u126 Z2818 126),Z7277,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4687 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5656,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2041,(R Z6808 u28 28),Z2041,Z2041⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7589 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z564 12),(R Z5203 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1485,(R Z5821 u124 124),Z1485,Z1485⟩,⟨(R u12 Z2260 12),Z6931,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3545,(R Z7798 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z770 12),(R Z5363 u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1724,Z6154,Z1724,Z1724⟩,⟨(R u121 Z2535 121),Z7107,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4191 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35163 ok35163)
