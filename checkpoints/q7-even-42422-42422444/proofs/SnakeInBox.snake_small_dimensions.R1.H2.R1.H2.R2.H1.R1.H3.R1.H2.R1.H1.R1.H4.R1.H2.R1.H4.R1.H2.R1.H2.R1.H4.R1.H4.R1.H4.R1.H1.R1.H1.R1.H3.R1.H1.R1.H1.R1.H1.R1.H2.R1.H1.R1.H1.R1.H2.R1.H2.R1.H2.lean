import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29826 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080989262411497483) (lf 155653) (lf 155653)) (node (lf 1433767) (lf 1035933474525855808) (lf 1433767) (lf 1433767)) (node (lf 99740291233317385788735498) (lf 138003608961118) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 7453376411968333201450) (lf 2056371) (lf 2056371))) (node (node (lf 42334217805837) (lf 1117019159478976536) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416605713) (lf 123152416637014) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 6494019600652427411464) (lf 48933972254741) (lf 48933972254741)) (lf 3293455)) (node (node (lf 99516339626131) (lf 981890277923356716) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581241) (lf 134699302060040) (lf 1581241) (lf 1581241)) (node (lf 6376054863) (lf 8191093036038052151308) (lf 6376054863) (lf 6376054863)) (lf 119856096296984)) (node (node (lf 4228112407) (lf 981883681927544884) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 138002265882650) (lf 5033730115) (lf 5033730115)) (node (lf 7047274597) (lf 7969732112650693017622) (lf 7047274597) (lf 7047274597)) (lf 102263910219834))) (node (node (node (lf 1597575) (lf 1117024658312331376) (lf 1597575) (lf 1597575)) (node (lf 101166882275464) (lf 981896876067078220) (lf 101166882275464) (lf 101166882275464)) (node (lf 130305886871749) (lf 1130514570432561222) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130791) (lf 972885284000301124) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 7084387479601361141788) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 8855446081551400173658) (lf 1466419) (lf 1466419)) (node (lf 65427317907479) (lf 7305766411889671651336) (lf 65427317907479) (lf 65427317907479)) (lf 3293473)) (node (node (lf 84023517438318590189256710) (lf 116555346772012) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015911276715) (lf 1103489670241091596) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101313184) (lf 6124994653782087483412) (lf 15101313184) (lf 15101313184)) (lf 918820095219302428)) (node (node (lf 87046200935750735069642768) (lf 8855301948771138011194) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6778691653) (lf 1130494776941264932) (lf 6778691653) (lf 6778691653)) (node (lf 16175177933) (lf 765702099425329178) (lf 16175177933) (lf 16175177933)) (lf 1026926277485690944))) (node (node (node (lf 9463472261) (lf 1035926877187244056) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 9150666036628746534988) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 6272523563778688778248) (lf 7449731147) (lf 7449731147)) (node (lf 2056381) (lf 891820485338775620) (lf 2056381) (lf 2056381))) (node (node (lf 139277) (lf 8486457122796149047324) (lf 139277) (lf 139277)) (node (lf 29140480991253) (lf 1117015860944126048) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332377) (lf 666609712409772044) (lf 53332287332377) (lf 53332287332377)) (lf 3277119)) (node (node (lf 50031738740763) (lf 126450951569452) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592287) (lf 1130507970007253012) (lf 4362592287) (lf 4362592287)) (node (lf 57731139018789) (lf 1071938082556821524) (lf 57731139018789) (lf 57731139018789)) (lf 116553870049291)) (node (node (lf 2617548835) (lf 9150566947541339553850) (lf 2617548835) (lf 2617548835)) (node (lf 6912925767) (lf 1130507971215212582) (lf 6912925767) (lf 6912925767)) (node (lf 1080995317645164718) (lf 828755800930730020) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1026937272601968724))) (node (node (node (lf 1237127) (lf 1117009263874179096) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 1026937270387376212) (lf 4228243495) (lf 4228243495)) (node (lf 7584096333) (lf 675614717875765256) (lf 7584096333) (lf 7584096333)) (lf 3252619)) (node (node (lf 1812127763) (lf 1035913683316555804) (lf 1812127763) (lf 1812127763)) (node (lf 12416508055) (lf 1103472077786349576) (lf 12416508055) (lf 12416508055)) (node (lf 52232909840411) (lf 738667307118837772) (lf 52232909840411) (lf 52232909840411)) (lf 3219847)) (node (node (lf 103914654638229) (lf 9150503893848021368884) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362469408) (lf 1130511268676403222) (lf 4362469408) (lf 4362469408)) (node (lf 65428391780423) (lf 7453250299084138692628) (lf 65428391780423) (lf 65428391780423)) (lf 981883684142137396)) (node (node (lf 10773132750418740527108) (lf 8412670166292385923136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 729157) (lf 1130534359763107882) (lf 729157) (lf 729157)) (node (lf 974899) (lf 8781442903887011250214) (lf 974899) (lf 974899)) (lf 1035947767908483083)))) (node (node (node (node (lf 286739) (lf 1117018061242564708) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 1116998268758081600) (lf 11208532105) (lf 11208532105)) (node (lf 120410416439491) (lf 1130511271360757822) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224480056518695862450) (lf 8191264189316566958122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112710479126669) (lf 810733698323677212) (lf 112710479126669) (lf 112710479126669)) (node (lf 11215908654132681342992) (lf 125351439925334) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734747664404) (lf 765686710423339016) (lf 46734747664404) (lf 46734747664404)) (lf 3162391)) (node (node (lf 117108525670533) (lf 112155958018092) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184565) (lf 1130485979237498892) (lf 136902151184565) (lf 136902151184565)) (node (lf 123710025195679) (lf 8781442889593360089100) (lf 123710025195679) (lf 123710025195679)) (lf 126450682494987)) (node (node (lf 12819112095) (lf 1008905279691817012) (lf 12819112095) (lf 12819112095)) (node (lf 13356277955) (lf 1130493677161185312) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 891813891356016662) (lf 66528037642341) (lf 66528037642341)) (lf 1026922978950807610))) (node (node (node (lf 1335443) (lf 1116978477548142616) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 8486511192379956658252) (lf 58827026571307) (lf 58827026571307)) (node (lf 129756131049668) (lf 1130534361642156102) (lf 129756131049668) (lf 129756131049668)) (node (lf 66528373178456) (lf 1071965575314260038) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1433739) (lf 9150422815860589019164) (lf 1433739) (lf 1433739)) (node (lf 3959840803) (lf 1035947768177016922) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348821) (lf 882780300735184904) (lf 53332287348821) (lf 53332287348821)) (lf 3227943)) (node (node (lf 18143619768341) (lf 123151745466412) (lf 18143619768341) (lf 18143619768341)) (node (lf 1126003273486450858) (lf 1130525561656688652) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6913040483) (lf 7305586274501646270484) (lf 6913040483) (lf 6913040483)) (lf 981870490002604060)) (node (node (lf 123705863954589) (lf 9150503897146556252218) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182403) (lf 1130500274499485732) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929895) (lf 909820588183601178) (lf 62129856929895) (lf 62129856929895)) (lf 1116998268757737483))) (node (node (node (lf 10000375941) (lf 102260353220632) (lf 10000375941) (lf 10000375941)) (node (lf 26391299309604) (lf 1035944469373567060) (lf 26391299309604) (lf 26391299309604)) (node (lf 13893198023) (lf 5534689829625983565832) (lf 13893198023) (lf 13893198023)) (node (lf 137455329968316) (lf 8781560015069509140550) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 3288604689) (lf 1026906483659030556) (lf 3288604689) (lf 3288604689)) (node (lf 3557064724) (lf 1080989262411546724) (lf 3557064724) (lf 3557064724)) (node (lf 8120967257) (lf 6272559594774731063308) (lf 8120967257) (lf 8120967257)) (lf 3195211)) (node (node (lf 85232590957989897477251082) (lf 136347495776300) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405487) (lf 1130525562193559572) (lf 106115691405487) (lf 106115691405487)) (node (lf 57181383196708) (lf 7010483405318030360596) (lf 57181383196708) (lf 57181383196708)) (lf 126450682658823)) (node (node (lf 6644129827) (lf 1035930175990972474) (lf 6644129827) (lf 6644129827)) (node (lf 126457193447558) (lf 137999850209318) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856913457) (lf 8781442902787499622436) (lf 62129856913457) (lf 62129856913457)) (lf 1117009265149542484))) (node (node (node (lf 9739988966106397196292) (lf 126450683002904) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 8855473099850629562452) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 891787497707880456) (lf 5839167571) (lf 5839167571)) (lf 3350935)) (node (node (lf 12013707411) (lf 9150666010240467468316) (lf 12013707411) (lf 12013707411)) (node (lf 16577454247) (lf 1103478674856214536) (lf 16577454247) (lf 16577454247)) (node (lf 51683154018330) (lf 855760899175301132) (lf 51683154018330) (lf 51683154018330)) (lf 9060057112)) (node (node (lf 103364831715476) (lf 8412670159695316156468) (lf 103364831715476) (lf 103364831715476)) (node (lf 106115691389089) (lf 134700241584150) (lf 106115691389089) (lf 106115691389089)) (node (lf 4353927054535982596134) (lf 891813891221798932) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1035926877187244043)) (node (node (lf 12148056197) (lf 1008911876090413120) (lf 12148056197) (lf 12148056197)) (node (lf 5973254153) (lf 1130514568956166192) (lf 5973254153) (lf 5973254153)) (node (lf 64877763379250) (lf 891803992664358950) (lf 64877763379250) (lf 64877763379250)) (lf 1117012563684425818)))) (node (node (node (node (lf 1106053) (lf 1080990363735162982) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 954875278302806092) (lf 12416589989) (lf 12416589989)) (node (lf 981896882577490058) (lf 134702925938750) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 1071957878195994672) (lf 2007221) (lf 2007221))) (node (node (lf 918813498284261508) (lf 1035913683047645212) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460911) (lf 1080990361923141718) (lf 12953460911) (lf 12953460911)) (node (lf 117112149942421) (lf 8781442887394336833544) (lf 117112149942421) (lf 117112149942421)) (lf 3195163)) (node (node (lf 954848892909928580) (lf 1035940071326973996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115739) (lf 1130493675819008012) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269275294) (lf 101164465848332) (lf 123160269275294) (lf 123160269275294)) (lf 131950724382744)) (node (node (lf 14966841503) (lf 9150611980239078457396) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 138001058627616) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801099) (lf 1071957876451164182) (lf 61030076801099) (lf 61030076801099)) (lf 102263910383674))) (node (node (node (lf 1089541) (lf 123151745122328) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 8486529206778466173004) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129756131000460) (lf 134704670769240) (lf 129756131000460) (lf 129756131000460)) (node (lf 136905775325369) (lf 118759604682840) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695879) (lf 9150449837458353291292) (lf 1695879) (lf 1695879)) (node (lf 12148170915) (lf 1117012562409242714) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 891787499989942280) (lf 6510288983) (lf 6510288983)) (lf 3195179)) (node (node (lf 48930482233367) (lf 119853881704492) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685107357) (lf 1130485979774369812) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 747678904554307604) (lf 15369789635) (lf 15369789635)) (lf 85771235967004)) (node (node (lf 123708011454621) (lf 981886979388653626) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 1130514568150859812) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960551) (lf 999917870841004058) (lf 7449960551) (lf 7449960551)) (lf 1026932871938015243))) (node (node (node (lf 13221666949) (lf 1117004865827602456) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 8265123246295321624660) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 666607518621007880) (lf 16040714439) (lf 16040714439)) (lf 7449862207)) (node (node (lf 10805715085) (lf 8486484144393913319452) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 1117019159479009382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930389) (lf 7231790286609372577804) (lf 136904298930389) (lf 136904298930389)) (lf 3178833)) (node (node (lf 18143888236557) (lf 7822284277342989189172) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325103) (lf 137998775828502) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260004) (lf 6493992585651732906004) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 131948911886347)) (node (node (lf 15235063971) (lf 1116994970223198266) (lf 15235063971) (lf 15235063971)) (node (lf 5973270597) (lf 138001058709546) (lf 5973270597) (lf 5973270597)) (node (lf 132507192107185) (lf 7305793448880598712356) (lf 132507192107185) (lf 132507192107185)) (lf 126452897726550))) (node (node (node (lf 221195) (lf 1008926169741606936) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 9150666041026793046100) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 720650714149552136) (lf 6107619411) (lf 6107619411)) (lf 3178765)) (node (node (lf 945853788350218387) (lf 98963160465452) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1107989974287270054) (lf 1130507969201946632) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 137453853434058) (lf 6051252709085342334988) (lf 137453853434058) (lf 137453853434058)) (lf 105562176487448)) (node (node (lf 1302559) (lf 981883680853770292) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 137999715434522) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846534) (lf 1071957876316946452) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1080962874132037643)) (node (node (lf 1026919682161262724) (lf 8412697187890150195264) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 860169) (lf 1130534360165761072) (lf 860169) (lf 860169)) (node (lf 2007251) (lf 891813892698193962) (lf 2007251) (lf 2007251)) (lf 123154631311456)))) (node (node (node (node (lf 1597573) (lf 131948912394251) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 1008918473160179788) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996941) (lf 1130512371275055172) (lf 5167996941) (lf 5167996941)) (node (lf 8121147479) (lf 8191327243009885143088) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 8043591149838238384156) (lf 385055) (lf 385055)) (node (lf 16174817457) (lf 1117024657037197398) (lf 16174817457) (lf 16174817457)) (node (lf 1098995421161226388) (lf 972878683709308936) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326235)) (node (node (lf 954862087519248516) (lf 981901273039798316) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 34088820293658) (lf 1103478675124649996) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332622901280) (lf 7969903243938975268876) (lf 53332622901280) (lf 53332622901280)) (lf 85771235459100)) (node (node (lf 53328528777241) (lf 9150666023434607001652) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 1130514567882424352) (lf 15235375299) (lf 15235375299)) (node (lf 60480320978986) (lf 765699900402040858) (lf 60480320978986) (lf 60480320978986)) (lf 1116994971498381370))) (node (node (node (lf 1409392645) (lf 136347495268376) (lf 1409392645) (lf 1409392645)) (node (lf 95668988559498) (lf 8855473095452583051340) (lf 95668988559498) (lf 95668988559498)) (node (lf 778319) (lf 138004682096744) (lf 778319) (lf 778319)) (node (lf 136905573990584) (lf 891817186803892286) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7600842271574581133446) (lf 9150503880653881835548) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466515) (lf 1035951066711900256) (lf 1466515) (lf 1466515)) (node (lf 5973401625) (lf 8191327221019652587528) (lf 5973401625) (lf 5973401625)) (lf 3211569)) (node (node (lf 48929945329673) (lf 1117015860944044076) (lf 48929945329673) (lf 48929945329673)) (node (lf 864795044787683484) (lf 1130493676355878932) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1035953273856082082) (lf 855765297221812244) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1116978478823964700)) (node (node (lf 1008911880453079196) (lf 8265123232001670463546) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026937276495052932) (lf 1130534359360454692) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957436235982) (lf 101165808025632) (lf 131957436235982) (lf 131957436235982)) (lf 1080976070084001868))) (node (node (node (lf 188423) (lf 1026937269984591896) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 9150566961834990714964) (lf 7449485359) (lf 7449485359)) (node (lf 794703) (lf 7305586267904576503816) (lf 794703) (lf 794703)) (lf 7382745150)) (node (node (lf 11879587985) (lf 1008892085552283676) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 1130480481410842632) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16644776148) (lf 666609717644263436) (lf 16644776148) (lf 16644776148)) (lf 3244399)) (node (node (lf 17594132414476) (lf 8265060178308352278580) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356162593) (lf 1130496975025029142) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 7453223277486374420500) (lf 1892455) (lf 1892455)) (lf 837768496066019380)) (node (node (lf 8338730055520019054755) (lf 9150503900445091135552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 860231) (lf 1130514568553513002) (lf 860231) (lf 860231)) (node (lf 16175186096) (lf 828755801064947750) (lf 16175186096) (lf 16175186096)) (lf 136348502523990))) (node (node (node (lf 1400971) (lf 1117015860944044056) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 1080983764853276758) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 6272640657369000624136) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 46731190542357) (lf 981886979388424236) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989973884518550) (lf 1130512367248523272) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332690034775) (lf 7453205258689818394636) (lf 53332690034775) (lf 53332690034775)) (lf 116557292929048)) (node (node (lf 6375612447) (lf 1080962874132316212) (lf 6375612447) (lf 6375612447)) (node (lf 869299194305052832) (lf 16845832218) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108016365720617126) (lf 765694402843852822) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 864793392365174842)) (node (node (lf 1324114368157466630) (lf 8412724209487914467392) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 58829979607107) (lf 138001998348358) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 1071957877793341482) (lf 2023635) (lf 2023635)) (lf 1035953265466703883))))) (node (node (node (node (node (lf 286725) (lf 1080989264223535204) (lf 286725) (lf 286725)) (node (lf 1892519) (lf 8855473088855513284672) (lf 1892519) (lf 1892519)) (node (lf 113813212455107) (lf 16443179112) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 891806191687614506) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 131948912394264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 1080987063388209238) (lf 62126769446957) (lf 62126769446957)) (node (lf 48384216547396) (lf 828755799051681800) (lf 48384216547396) (lf 48384216547396)) (lf 3326223)) (node (node (lf 117108525670547) (lf 1008911876090232876) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 137997836943368) (lf 16711688377) (lf 16711688377)) (node (lf 6376054815) (lf 828755799320117260) (lf 6376054815) (lf 6376054815)) (lf 123154362794008)) (node (node (lf 6375596055) (lf 9150566944242804670516) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 138003608223770) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 828753600967917590) (lf 66528037642343) (lf 66528037642343)) (lf 981886979388424199))) (node (node (node (lf 1204363) (lf 918820090991050776) (lf 1204363) (lf 1204363)) (node (lf 101166882259080) (lf 8855419052257054507084) (lf 101166882259080) (lf 101166882259080)) (node (lf 112713566560397) (lf 1130525565549002822) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040055) (lf 107764488405060) (lf 2040055) (lf 2040055))) (node (node (lf 1433745) (lf 7527109337371195686940) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 9150593986731289870426) (lf 3959857203) (lf 3959857203)) (node (lf 4353854988144777773126) (lf 7453340364479616499720) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3227941)) (node (node (lf 10256777031044682629126) (lf 1080980466318344236) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150620029098) (lf 1103490769752735756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958062240) (lf 6272568606372032331796) (lf 123709958062240) (lf 123709958062240)) (lf 954848891969896476)) (node (node (lf 87046201075363972919820304) (lf 9150449853951027707962) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55531042086981) (lf 1103475378200330276) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 972867685371379738) (lf 15906676941) (lf 15906676941)) (lf 1035933474257109003))) (node (node (node (lf 10000343173) (lf 98963160465432) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 981901273039814740) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 6493884492663606050824) (lf 6375989319) (lf 6375989319)) (node (lf 2007277) (lf 7969903274725300846660) (lf 2007277) (lf 2007277))) (node (node (lf 2214731785) (lf 954848890023739420) (lf 2214731785) (lf 2214731785)) (node (lf 3557179428) (lf 9150666047623862812768) (lf 3557179428) (lf 3557179428)) (node (lf 8120901717) (lf 5903624713299868942348) (lf 8120901717) (lf 8120901717)) (lf 3309887)) (node (node (lf 50031738707987) (lf 1080990361923141676) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341791) (lf 1103489670777962516) (lf 4228341791) (lf 4228341791)) (node (lf 57181383442500) (lf 6051252713483388846100) (lf 57181383442500) (lf 57181383442500)) (lf 116557561364524)) (node (node (lf 2885984291) (lf 9150593969139103825978) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 1130512369261789222) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407076245678) (lf 7010528450110397169700) (lf 131407076245678) (lf 131407076245678)) (lf 1035944469373550603))) (node (node (node (lf 1368199) (lf 119852807929880) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 8855464092651374805076) (lf 7449468967) (lf 7449468967)) (node (lf 925793) (lf 747672307484540936) (lf 925793) (lf 925793)) (lf 3260675)) (node (node (lf 3422773267) (lf 9150620974244193681436) (lf 3422773267) (lf 3422773267)) (node (lf 16577405079) (lf 1130493675550572552) (lf 16577405079) (lf 16577405079)) (node (lf 50033349713947) (lf 747674506507796492) (lf 50033349713947) (lf 50033349713947)) (lf 9059893259)) (node (node (lf 103914654638221) (lf 954862082821095476) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691421873) (lf 1130512368188047382) (lf 106115691421873) (lf 106115691421873)) (node (lf 65428391780391) (lf 828759098391920660) (lf 65428391780391) (lf 65428391780391)) (lf 1008905281637974068)) (node (node (lf 12148056227) (lf 954868681233039424) (lf 12148056227) (lf 12148056227)) (node (lf 860229) (lf 138001058758704) (lf 860229) (lf 860229)) (node (lf 811091) (lf 972878685722574886) (lf 811091) (lf 811091)) (lf 119856096428122)))) (node (node (node (node (lf 548883) (lf 126450951569419) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 9150666030031676768320) (lf 12416589991) (lf 12416589991)) (node (lf 8043708269824413548682) (lf 1130512370872401982) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 1071950177185366058) (lf 2040053) (lf 2040053))) (node (node (lf 112710479093893) (lf 918820090991181852) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124826914795126800) (lf 1080989262411497558) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48384216432660) (lf 8781415865796572561416) (lf 48384216432660) (lf 48384216432660)) (lf 3227927)) (node (node (lf 117110136348821) (lf 981896874993221676) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 137998104739852) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373646) (lf 882806691430170636) (lf 123160269373646) (lf 123160269373646)) (lf 126453166161944)) (node (node (lf 14966595743) (lf 9150593965840568942644) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 1130494776672829472) (lf 13624713411) (lf 13624713411)) (node (lf 7584161893) (lf 972878684648833046) (lf 7584161893) (lf 7584161893)) (lf 1035930175722176523))) (node (node (node (lf 1597587) (lf 112155286667288) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1008918473831350348) (lf 58827831877675) (lf 58827831877675)) (node (lf 112713499443340) (lf 1130525565817438282) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121139304) (lf 972888582535184458) (lf 8121139304) (lf 8121139304))) (node (node (lf 1695883) (lf 8043645193033766928412) (lf 1695883) (lf 1695883)) (node (lf 3959840787) (lf 8855473103149164445786) (lf 3959840787) (lf 3959840787)) (node (lf 5973401685) (lf 7453376393276635529224) (lf 5973401685) (lf 5973401685)) (lf 3260711)) (node (node (lf 13745439023113) (lf 7114244140) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078634) (lf 134699570495500) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181475939) (lf 8781325800401094754324) (lf 7181475939) (lf 7181475939)) (lf 1026906486276390940)) (node (node (lf 123708011454623) (lf 8265096210403906191418) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 138001058660388) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584211051) (lf 118759604551706) (lf 7584211051) (lf 7584211051)) (lf 1116998270033264704))) (node (node (node (lf 11074117765) (lf 102261695397912) (lf 11074117765) (lf 11074117765)) (node (lf 26391299309580) (lf 116555346788436) (lf 26391299309580) (lf 26391299309580)) (node (lf 14966972619) (lf 666607513386516488) (lf 14966972619) (lf 14966972619)) (node (lf 7986864223) (lf 972886378143219782) (lf 7986864223) (lf 7986864223))) (node (node (lf 270353) (lf 85769021210652) (lf 270353) (lf 270353)) (node (lf 99517816152213) (lf 1117018059967381604) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288921) (lf 6493920523659648335884) (lf 6510288921) (lf 6510288921)) (lf 3244363)) (node (node (lf 85232590957989897410068490) (lf 1117024657037197356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405471) (lf 134700107366420) (lf 106115691405471) (lf 106115691405471)) (node (lf 125909316706469) (lf 7453205263087864905748) (lf 125909316706469) (lf 125909316706469)) (lf 126453166161964)) (node (node (lf 11208532131) (lf 8855473085556978401338) (lf 11208532131) (lf 11208532131)) (node (lf 126457663250566) (lf 1130534359494672422) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584210993) (lf 972878685588357156) (lf 7584210993) (lf 7584210993)) (lf 123154362794070))) (node (node (node (lf 9731907717) (lf 7114244120) (lf 9731907717) (lf 9731907717)) (node (lf 12819243183) (lf 9150621005030519259220) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 999873890375385096) (lf 6107603027) (lf 6107603027)) (lf 3178761)) (node (node (lf 14161191059) (lf 918833285130780716) (lf 14161191059) (lf 14161191059)) (node (lf 16577454231) (lf 1130500272620437512) (lf 16577454231) (lf 16577454231)) (node (lf 50033282596890) (lf 891789696731136012) (lf 50033282596890) (lf 50033282596890)) (lf 9328492568)) (node (node (lf 103364831715468) (lf 954862084163272756) (lf 103364831715468) (lf 103364831715468)) (node (lf 106115691323553) (lf 137998776467478) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407143526567) (lf 972878684514615316) (lf 131407143526567) (lf 131407143526567)) (lf 1035926879670681652)) (node (node (lf 15369412773) (lf 105560230510656) (lf 15369412773) (lf 15369412773)) (node (lf 7046995977) (lf 1130525564072607792) (lf 7046995977) (lf 7046995977)) (node (lf 2023669) (lf 8781559997477323096102) (lf 2023669) (lf 2023669)) (lf 1026943867054456843)))) (node (node (node (node (lf 1138821) (lf 1117019159478976523) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 8855392030659290234956) (lf 11879620745) (lf 11879620745)) (node (lf 981897982089117834) (lf 138001460822078) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 7305766433879904206896) (lf 2023543) (lf 2023543))) (node (node (lf 918820095555379338) (lf 85769020866588) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174686383) (lf 1117019159478976598) (lf 16174686383) (lf 16174686383)) (node (lf 119311307415701) (lf 882806691161735176) (lf 119311307415701) (lf 119311307415701)) (lf 3244315)) (node (node (lf 954862087519248530) (lf 112157300195372) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576050203) (lf 1130494775330652172) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610177917086) (lf 1071957875780075532) (lf 122610177917086) (lf 122610177917086)) (lf 136348502523928)) (node (node (lf 999903581619609750) (lf 8855473082258443518004) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14161600707) (lf 1130507970812559392) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 891795196571336726) (lf 61030076604459) (lf 61030076604459)) (lf 1080966174479351866))) (node (node (node (lf 872488965) (lf 126450682658840) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1026932872340865100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 138003608305758) (lf 1695823) (lf 1695823)) (node (lf 136905708437720) (lf 1071975470918910040) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433759) (lf 8412634117704157593628) (lf 1433759) (lf 1433759)) (node (lf 12148170899) (lf 9150666044325327929434) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 8781541966586139164680) (lf 66526963769431) (lf 66526963769431)) (lf 3244331)) (node (node (lf 48929945346057) (lf 1080983764853276716) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953559221) (lf 137998641610772) (lf 12953559221) (lf 12953559221)) (node (lf 15369789603) (lf 765693303332225044) (lf 15369789603) (lf 15369789603)) (lf 1080949681804935196)) (node (node (lf 123708011454609) (lf 1008908577555529786) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276964839618) (lf 1130525563267301412) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449960527) (lf 130849266532378) (lf 7449960527) (lf 7449960527)) (lf 112157300195339))) (node (node (node (lf 13221798021) (lf 116554004594712) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 8486484175180238897236) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 675614712641273864) (lf 16040845519) (lf 16040845519)) (lf 7919747166)) (node (node (lf 11879456909) (lf 981870487788011548) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 9150666050922397696102) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136354476007636) (lf 7305577262904345001996) (lf 136354476007636) (lf 136354476007636)) (lf 3342673)) (node (node (lf 15944730714125) (lf 864790091615698996) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325087) (lf 1130491477466808342) (lf 12819325087) (lf 12819325087)) (node (lf 1099004218327990436) (lf 7010501419716539875348) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 131950724382764)) (node (node (lf 11476983971) (lf 9150666026733141884986) (lf 11476983971) (lf 11476983971)) (node (lf 7047012421) (lf 1130507971483648042) (lf 7047012421) (lf 7047012421)) (node (lf 16175186156) (lf 891802893152731172) (lf 16175186156) (lf 16175186156)) (lf 126450683002891))) (node (node (node (lf 352267) (lf 119853881704472) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 1008926169741606998) (lf 16040452267) (lf 16040452267)) (node (lf 14698586323) (lf 6272631650169745866760) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 1220629) (lf 1116991671687872556) (lf 1220629) (lf 1220629)) (node (lf 1107989974287270038) (lf 1103489669972656136) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 137453652033738) (lf 6272613637970259607564) (lf 137453652033738) (lf 137453652033738)) (lf 105562444922904)) (node (node (lf 2214846491) (lf 1008905279020646452) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 137999849668634) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 891794097059708948) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1080962875944468532)) (node (node (lf 1368103) (lf 981890278997311552) (lf 1368103) (lf 1368103)) (node (lf 7047159817) (lf 138001461477438) (lf 7047159817) (lf 7047159817)) (node (lf 2007219) (lf 972878685991010346) (lf 2007219) (lf 2007219)) (lf 1080987064931844192)))) (node (node (node (node (lf 1138823) (lf 131950724382826) (lf 1138823) (lf 1138823)) (node (lf 101166882275492) (lf 112157300277324) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336231399437) (lf 1130525565414785092) (lf 42336231399437) (lf 42336231399437)) (node (lf 974951) (lf 972881985465417790) (lf 974951) (lf 974951))) (node (node (lf 81605370723245044590002182) (lf 8264952078723155656732) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686353) (lf 8412724223781565628506) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070629994644) (lf 999900281473581064) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178785)) (node (node (lf 1237015) (lf 1008922871206674476) (lf 1237015) (lf 1237015)) (node (lf 34088820228122) (lf 1130500272888872972) (lf 34088820228122) (lf 34088820228122)) (node (lf 123710025179297) (lf 8191327223218675843084) (lf 123710025179297) (lf 123710025179297)) (lf 810733704162213916)) (node (node (lf 53330676293661) (lf 864793388808405050) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 1130525562998865952) (lf 1613893) (lf 1613893)) (node (lf 60480320782378) (lf 101165807435802) (lf 60480320782378) (lf 60480320782378)) (lf 918839886428602432))) (node (node (node (lf 2483134469) (lf 98961818288152) (lf 2483134469) (lf 2483134469)) (node (lf 102266259726474) (lf 9150621000632472748108) (lf 102266259726474) (lf 102266259726474)) (node (lf 909391) (lf 5460866824533992112136) (lf 909391) (lf 909391)) (node (lf 2056411) (lf 8191327250706466537534) (lf 2056411) (lf 2056411))) (node (node (lf 1140957193) (lf 8043735265026314502172) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 8855473106447699329120) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 972852293282758664) (lf 66526426882073) (lf 66526426882073)) (lf 3244337)) (node (node (lf 48930482233353) (lf 1035953265466703916) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 1130496974890811412) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 891794094777647124) (lf 1876069) (lf 1876069)) (lf 98965375057964)) (node (node (lf 1008911880453079184) (lf 8486484160886587736122) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 1130496976098770982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436235950) (lf 7453367399271520305184) (lf 131957436235950) (lf 131957436235950)) (lf 1117004867103031372))) (node (node (node (lf 319495) (lf 1035944469373550616) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 8412724220483030745172) (lf 3154468903) (lf 3154468903)) (node (lf 925775) (lf 7453160220494521352200) (lf 925775) (lf 925775)) (lf 3187075)) (node (node (lf 1204243) (lf 9150593952646429409308) (lf 1204243) (lf 1204243)) (node (lf 12819308711) (lf 1130484879457419272) (lf 12819308711) (lf 12819308711)) (node (lf 16644833497) (lf 8781316788803793485836) (lf 16644833497) (lf 16644833497)) (lf 3285391)) (node (node (lf 15944663597068) (lf 8486421107193269551156) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584112) (lf 1130500273559961622) (lf 4362584112) (lf 4362584112)) (node (lf 61029942616135) (lf 828753600833699860) (lf 61029942616135) (lf 61029942616135)) (lf 864790093830291508)) (node (node (lf 1351717) (lf 954868679890862144) (lf 1351717) (lf 1351717)) (node (lf 581641) (lf 1130525563669954602) (lf 581641) (lf 581641)) (node (lf 16175169712) (lf 7231889380094826070054) (lf 16175169712) (lf 16175169712)) (lf 136348770959446))) (node (node (node (lf 1663115) (lf 1080989262411497496) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 1117012562409111638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981901281160872082) (lf 7305658325498614562824) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211535)) (node (node (lf 46732801155093) (lf 102261695397932) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 1130514566271811592) (lf 12953526453) (lf 12953526453)) (node (lf 6510338139) (lf 8191075021639542636556) (lf 6510338139) (lf 6510338139)) (lf 116557561364504)) (node (node (lf 2080595991) (lf 1116991671688151092) (lf 2080595991) (lf 2080595991)) (node (lf 869299194036617376) (lf 138001460477978) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 792716001010728982) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 918836583665713159)) (node (node (lf 1324114368627269638) (lf 9150593972437638709312) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 99739700883462732043010058) (lf 138002266783818) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 8781505956480817807402) (lf 2023603) (lf 2023603)) (lf 1035953267949748324))))) (node (node (node (node (node (lf 155655) (lf 1117018059967332359) (lf 155655) (lf 155655)) (node (lf 11879637157) (lf 9150620994035402981440) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 134706147819630) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 8781541985277836836906) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 136347495776280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695672337) (lf 1117015860944044118) (lf 62125695672337) (lf 62125695672337)) (node (lf 48384216547348) (lf 7305676339897124077576) (lf 48384216547348) (lf 48384216547348)) (lf 3195157)) (node (node (lf 117110136283283) (lf 105560230330412) (lf 117110136283283) (lf 117110136283283)) (node (lf 2039993) (lf 1130534357481406472) (lf 2039993) (lf 2039993)) (node (lf 105784551419033653416149022) (lf 7453250294686092181516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 125353654517784)) (node (node (lf 6375858207) (lf 8412724202890844700724) (lf 6375858207) (lf 6375858207)) (node (lf 5570650179) (lf 16845176858) (lf 5570650179) (lf 5570650179)) (node (lf 7584161895) (lf 828755799991205910) (lf 7584161895) (lf 7584161895)) (lf 981886982677020730))) (node (node (node (lf 1335435) (lf 85769020735512) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9150566957436944203852) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 134703462809670) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023655) (lf 972886383511928902) (lf 2023655) (lf 2023655))) (node (node (lf 1695889) (lf 8043618171436002656284) (lf 1695889) (lf 1695889)) (node (lf 3557187619) (lf 1026940568922259546) (lf 3557187619) (lf 3557187619)) (node (lf 4353854988144777773078) (lf 7305793433487435923464) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3162407)) (node (node (lf 10671546515) (lf 1117009263874179116) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065261234) (lf 1130512367516958732) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101264032) (lf 6493929535256949604372) (lf 15101264032) (lf 15101264032)) (lf 954848892238331932)) (node (node (lf 87046201075363972919787536) (lf 8043699252721969889338) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289283) (lf 1130496975964553252) (lf 117111747289283) (lf 117111747289283)) (node (lf 131957302001868) (lf 882798990016725018) (lf 131957302001868) (lf 131957302001868)) (lf 105562445267008))) (node (node (node (lf 11074084997) (lf 1080962874132037656) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1008922871206690900) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 7305541231908302716936) (lf 7449731143) (lf 7449731143)) (node (lf 2007229) (lf 972885278631592004) (lf 2007229) (lf 2007229))) (node (node (lf 3288473609) (lf 9150539909450900865052) (lf 3288473609) (lf 3288473609)) (node (lf 3557179412) (lf 8855473108646722584676) (lf 3557179412) (lf 3557179412)) (node (lf 5973385241) (lf 6051198665889813790732) (lf 5973385241) (lf 5973385241)) (lf 3350935)) (node (node (lf 85231410240267290920763402) (lf 1117019159478976556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 1130512368053829652) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 57181383442468) (lf 6272613642368306118676) (lf 57181383442468) (lf 57181383442468)) (lf 119856096297004)) (node (node (lf 2886000675) (lf 1026922976736215098) (lf 2886000675) (lf 2886000675)) (node (lf 113263053914246) (lf 1130514568285077542) (lf 113263053914246) (lf 113263053914246)) (node (lf 1974385) (lf 7453250307880231714852) (lf 1974385) (lf 1974385)) (lf 116557561544788))) (node (node (node (lf 1630343) (lf 123151745466392) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 9150611997831264501844) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473472877428752) (lf 101164196773896) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 3293443)) (node (node (lf 5570256915) (lf 1080949679992946716) (lf 5570256915) (lf 5570256915)) (node (lf 12819259559) (lf 1130494775062216712) (lf 12819259559) (lf 12819259559)) (node (lf 51683154083914) (lf 765688905285713932) (lf 51683154083914) (lf 51683154083914)) (lf 9060401163)) (node (node (lf 103914386137229) (lf 8043735278220454035508) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421857) (lf 1130514567211335702) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 7453277320681902964756) (lf 61029808136231) (lf 61029808136231)) (lf 1026919677798285323)) (node (node (lf 15369281699) (lf 9150539929242110165056) (lf 15369281699) (lf 15369281699)) (node (lf 565257) (lf 1130507971886301232) (lf 565257) (lf 565257)) (node (lf 811059) (lf 101166210678822) (lf 811059) (lf 811059)) (lf 1080983766665396314)))) (node (node (node (node (lf 548899) (lf 126453166194790) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 8412670172889455689804) (lf 11879637129) (lf 11879637129)) (node (lf 927853687049044106) (lf 1130514569895690302) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 972878686393663536) (lf 2007269) (lf 2007269))) (node (node (lf 702640716170477700) (lf 954848888547016732) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91882494649641645491191824) (lf 1117018059967332438) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530437) (lf 7305703361494888349704) (lf 119311307530437) (lf 119311307530437)) (lf 3277079)) (node (node (lf 117110136283269) (lf 1008918473160097836) (lf 117110136283269) (lf 117110136283269)) (node (lf 16711688377) (lf 1130491476795719692) (lf 16711688377) (lf 16711688377)) (node (lf 123160269373598) (lf 909828289194442764) (lf 123160269373598) (lf 123160269373598)) (lf 9329000472)) (node (node (lf 12819095703) (lf 8486529193584326639668) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 1130496975696117792) (lf 14161584323) (lf 14161584323)) (node (lf 8121032805) (lf 999900282413105174) (lf 8121032805) (lf 8121032805)) (lf 102261695397895))) (node (node (node (lf 1597603) (lf 116553870049304) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 8855446073854818779212) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129756131049612) (lf 138002266128458) (lf 129756131049612) (lf 129756131049612)) (node (lf 8121139288) (lf 111063023288394) (lf 8121139288) (lf 8121139288))) (node (node (lf 1302663) (lf 8412580074508629049372) (lf 1302663) (lf 1302663)) (node (lf 1482931) (lf 9150621008329054142554) (lf 1482931) (lf 1482931)) (node (lf 66526426882133) (lf 7969885227341442498568) (lf 66526426882133) (lf 66526426882133)) (lf 3309863)) (node (node (lf 48929945346069) (lf 136347495612460) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559227) (lf 137998105378828) (lf 12953559227) (lf 12953559227)) (node (lf 7181492323) (lf 720657306387431444) (lf 7181492323) (lf 7181492323)) (lf 1035913683047514123)) (node (node (lf 106113677893777) (lf 8855392020763685584954) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289221) (lf 1130507971080994852) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584211047) (lf 12348882970) (lf 7584211047) (lf 7584211047)) (lf 981896878281670732))) (node (node (node (lf 13221601413) (lf 1116994970222805016) (lf 13221601413) (lf 13221601413)) (node (lf 24741830492172) (lf 1080980466318360660) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040714443) (lf 828743704423596040) (lf 16040714443) (lf 16040714443)) (node (lf 7986864191) (lf 999907975907491910) (lf 7986864191) (lf 7986864191))) (node (node (lf 401425) (lf 1116978477548617756) (lf 401425) (lf 401425)) (node (lf 101716973625493) (lf 9150666049822886068324) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769369) (lf 828743704692031500) (lf 66526963769369) (lf 66526963769369)) (lf 3260747)) (node (node (lf 1286173) (lf 837768493851426868) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 137998642249748) (lf 12953575599) (lf 12953575599)) (node (lf 130307497435301) (lf 8781370836397368541204) (lf 130307497435301) (lf 130307497435301)) (lf 7113900043)) (node (node (lf 11476967587) (lf 9150620990736868098106) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 1103478677137915946) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161841) (lf 101166076461092) (lf 7584161841) (lf 7584161841)) (lf 125353386082390))) (node (node (node (lf 79174032212100) (lf 131948912230424) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040468655) (lf 1080980466318524500) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 828750301493461000) (lf 5704933443) (lf 5704933443)) (lf 3227913)) (node (node (lf 12013723795) (lf 954862082686615596) (lf 12013723795) (lf 12013723795)) (node (lf 16577257623) (lf 134702523547656) (lf 16577257623) (lf 16577257623)) (node (lf 122610245066955) (lf 909804095509053452) (lf 122610245066955) (lf 122610245066955)) (lf 98965375057944)) (node (node (lf 103364630315148) (lf 8855392017465150701620) (lf 103364630315148) (lf 103364630315148)) (node (lf 106115557171377) (lf 1130534358420930582) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941351) (lf 999900282278887444) (lf 135805726941351) (lf 135805726941351)) (lf 98963160465419)) (node (node (lf 15369281669) (lf 1116998268757917760) (lf 15369281669) (lf 15369281669)) (node (lf 860249) (lf 134701986414640) (lf 860249) (lf 860249)) (node (lf 2056437) (lf 828759099868315690) (lf 2056437) (lf 2056437)) (lf 1035951066443415563)))) (node (node (node (node (lf 1204357) (lf 1117019160754192486) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 9150539935839179931724) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 1130534361105285182) (lf 1679437) (lf 1679437)) (node (lf 991351) (lf 891809490222497840) (lf 991351) (lf 991351))) (node (node (lf 918820095354028164) (lf 1116978477548273692) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 132504104607919) (lf 131948912394326) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098997070630109380) (lf 891813890416492552) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3277083)) (node (node (lf 954862087049461892) (lf 1117004865827602476) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 32439015923739) (lf 1103475376589717516) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 7969876222341210996748) (lf 1843297) (lf 1843297)) (lf 136347495104523)) (node (node (lf 1318945) (lf 9150620987438333214772) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1130511269347491872) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 8191327228716233981974) (lf 58830516477995) (lf 58830516477995)) (lf 1116994970222804999))) (node (node (node (lf 1409359877) (lf 7113900056) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649251) (lf 8855464088253328293964) (lf 102816082649251) (lf 102816082649251)) (node (lf 647243) (lf 1130534363252768862) (lf 647243) (lf 647243)) (node (lf 136905708437688) (lf 122058139566174) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695903) (lf 8486421093999130017820) (lf 1695903) (lf 1695903)) (node (lf 1532083) (lf 1026943867457142880) (lf 1532083) (lf 1532083)) (node (lf 53332287348761) (lf 8191264170624869285896) (lf 53332287348761) (lf 53332287348761)) (lf 3309867)) (node (node (lf 18143619751945) (lf 1117012562409111596) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559197) (lf 1130491477332590612) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 792714901499101204) (lf 15504007363) (lf 15504007363)) (lf 1116978477548142599)) (node (node (lf 864779649745649808) (lf 102261695627322) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 954875284410613892) (lf 134701181108260) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960495) (lf 7453250305681208459296) (lf 7449960495) (lf 7449960495)) (lf 112159515033676))) (node (node (node (lf 1105927) (lf 981901273039798296) (lf 1105927) (lf 1105927)) (node (lf 3288719399) (lf 981901274113589332) (lf 3288719399) (lf 3288719399)) (node (lf 1071978770998051014) (lf 828744803935240200) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 7919747134)) (node (node (lf 10805715081) (lf 9150566931048665137180) (lf 10805715081) (lf 10805715081)) (node (lf 9002839869819446395028) (lf 1117024657037197418) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034163412) (lf 7453151215494289850380) (lf 15034163412) (lf 15034163412)) (lf 3277151)) (node (node (lf 18143888187405) (lf 9150449850652492824628) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299262110) (lf 1130493676490096662) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074083391570215076) (lf 7231862348601457147924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 136347495268363)) (node (node (lf 12013887651) (lf 8265060184905422045248) (lf 12013887651) (lf 12013887651)) (node (lf 4765294601) (lf 1130511270018580522) (lf 4765294601) (lf 4765294601)) (node (lf 132507124990128) (lf 7969903257133114802212) (lf 132507124990128) (lf 132507124990128)) (lf 131950455947350))) (node (node (node (lf 614411) (lf 1117012562409111576) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 1035947767908483158) (lf 12819226791) (lf 12819226791)) (node (lf 14295916739) (lf 6493992579054663139336) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 29139004465171) (lf 864793387331960876) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986675349635222) (lf 1130511267736879112) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126021967331868874) (lf 828750301761896460) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 112159246352408)) (node (node (lf 2214846487) (lf 1026919677798563892) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305118384) (lf 138000118136858) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071983720075411622) (lf 7969903248337021779988) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1116991671687872523)) (node (node (lf 1324083581831888902) (lf 8855419045659984740416) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1663051) (lf 134703329247300) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 999900283755282474) (lf 2056439) (lf 2056439)) (lf 1117015861950873696)))) (node (node (node (node (lf 1204359) (lf 136348770959466) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 1080976068271849548) (lf 96768164659336) (lf 96768164659336)) (node (lf 5167947789) (lf 134703328591940) (lf 5167947789) (lf 5167947789)) (node (lf 974935) (lf 104465953521726) (lf 974935) (lf 974935))) (node (node (lf 1187979) (lf 810733701947621404) (lf 1187979) (lf 1187979)) (node (lf 132504104607889) (lf 8486511200076538052698) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775721031) (lf 101164197412872) (lf 52232775721031) (lf 52232775721031)) (lf 3211553)) (node (node (lf 47830836387863) (lf 1026937269984591916) (lf 47830836387863) (lf 47830836387863)) (node (lf 32438948806682) (lf 138001058463756) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101313240) (lf 1071933684510949388) (lf 15101313240) (lf 15101313240)) (lf 837755301926486044)) (node (node (lf 53330676293657) (lf 8043645209526441345082) (lf 53330676293657) (lf 53330676293657)) (node (lf 5704884293) (lf 137999447556128) (lf 5704884293) (lf 5704884293)) (node (lf 58830449360938) (lf 855771894291628058) (lf 58830449360938) (lf 58830449360938)) (lf 954868683447631936))) (node (node (node (lf 2483200005) (lf 981883680853491736) (lf 2483200005) (lf 2483200005)) (node (lf 102266058326154) (lf 1080976068272013388) (lf 102266058326154) (lf 102266058326154)) (node (lf 5302214727) (lf 5534653800828964536328) (lf 5302214727) (lf 5302214727)) (node (lf 2056379) (lf 1071961172301643838) (lf 2056379) (lf 2056379))) (node (node (lf 2214731789) (lf 8265096193911231774748) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 9150621011627589025888) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 999873891047030792) (lf 6510288981) (lf 6510288981)) (lf 3309873)) (node (node (lf 50029725442067) (lf 125351439925292) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592315) (lf 1103478675661520916) (lf 4362592315) (lf 4362592315)) (node (lf 57731139264549) (lf 909808493555564564) (lf 57731139264549) (lf 57731139264549)) (lf 102263909990444)) (node (node (lf 1008911880453062800) (lf 981886980462428218) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1026937276964839556) (lf 1130500274633703462) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1080995317645164718) (lf 891800694129475616) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 116557561380948))) (node (node (node (lf 581639) (lf 116555346771992) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 1008922871877861460) (lf 4228243499) (lf 4228243499)) (node (lf 794701) (lf 7969669054559328321544) (lf 794701) (lf 794701)) (lf 3195139)) (node (node (lf 1543675923) (lf 1026906484061798428) (lf 1543675923) (lf 1543675923)) (node (lf 12819308695) (lf 137997836304392) (lf 12819308695) (lf 12819308695)) (node (lf 136354476007636) (lf 828744804203675660) (lf 136354476007636) (lf 136354476007636)) (lf 3252619)) (node (node (lf 17594132365324) (lf 918833287144243252) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362584096) (lf 138001058545686) (lf 4362584096) (lf 4362584096)) (node (lf 61029942616103) (lf 8781397857995132813332) (lf 61029942616103) (lf 61029942616103)) (lf 918833289358835764)) (node (node (lf 55528894275619) (lf 8043735284817523802176) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973270537) (lf 134701583761450) (lf 5973270537) (lf 5973270537)) (node (lf 974947) (lf 7453250308979743342630) (lf 974947) (lf 974947)) (lf 1008926172627337306))) (node (node (node (lf 1155085) (lf 1117018059967332376) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1026943867054456918) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 747672311913824264) (lf 1744981) (lf 1744981)) (lf 3244303)) (node (node (lf 46732801187861) (lf 1116994970222805036) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515701) (lf 1130522262853320712) (lf 1515701) (lf 1515701)) (node (lf 6510338135) (lf 7453223273088327909388) (lf 6510338135) (lf 6510338135)) (lf 9060401176)) (node (node (lf 4228112411) (lf 8265123228703135580212) (lf 4228112411) (lf 4228112411)) (node (lf 869298094524989600) (lf 138001863180314) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 62129454243941) (lf 101165136298006) (lf 62129454243941) (lf 62129454243941)) (lf 918836587893719098)) (node (node (lf 10847144907794593103878) (lf 1026926275271098432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 134704671424600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 7305793452179133595690) (lf 2056419) (lf 2056419)) (lf 125351439925259))))) (node (node (node (node (node (lf 286727) (lf 1117018059967332363) (lf 286727) (lf 286727)) (node (lf 12416508069) (lf 1080969471202246720) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 138004682702958) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 7969903260431649685546) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 1117024657037197336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 1035953265466703958) (lf 62126769446929) (lf 62126769446929)) (node (lf 396363501956268052) (lf 7453250292487068925960) (lf 396363501956268052) (lf 396363501956268052)) (lf 3227925)) (node (node (lf 99516339626117) (lf 1116998268757737516) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 1130484879725854732) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195727) (lf 8781415867995595816972) (lf 123710025195727) (lf 123710025195727)) (lf 126452897726488)) (node (node (lf 10805829783) (lf 8486511179185817124916) (lf 10805829783) (lf 10805829783)) (node (lf 6644392003) (lf 138004682096666) (lf 6644392003) (lf 6644392003)) (node (lf 8121032807) (lf 828759098526138390) (lf 8121032807) (lf 8121032807)) (lf 1008908580441292858))) (node (node (node (lf 1597579) (lf 1080949679992307736) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 8412724216084984234060) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886822541) (lf 138001997692998) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 108864000032838) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 837755299711893532) (lf 1302667) (lf 1302667)) (node (lf 3557187603) (lf 9150612001129799385178) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 7969876220142187741192) (lf 1777753) (lf 1777753)) (lf 3211559)) (node (node (lf 86871553228934) (lf 119852807929900) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004373065261226) (lf 1130514566540247052) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1859683) (lf 828744804740546580) (lf 1859683) (lf 1859683)) (lf 85771235803164)) (node (node (lf 87046201075363972785569808) (lf 8265060181606887161914) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 125907840311491) (lf 1103478676735262756) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 891806189405683738) (lf 1957999) (lf 1957999)) (lf 1080969473014235200))) (node (node (node (lf 13221568645) (lf 1116991671687872536) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1026937269984608340) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 630578721601978376) (lf 7449862223) (lf 7449862223)) (node (lf 1941693) (lf 1071964470836527172) (lf 1941693) (lf 1941693))) (node (node (lf 139273) (lf 1008892084881113116) (lf 139273) (lf 139273)) (node (lf 29140413874196) (lf 9150621013826612281444) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526426865689) (lf 6124985642184786214924) (lf 66526426865689) (lf 66526426865689)) (lf 3227975)) (node (node (lf 85232590831888008332066826) (lf 131948912394284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575611) (lf 1130514567077117972) (lf 12953575611) (lf 12953575611)) (node (lf 55531914428452) (lf 828750302298767380) (lf 55531914428452) (lf 55531914428452)) (lf 123154631229484)) (node (node (lf 3422904355) (lf 9150611983537613340730) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177349128326) (lf 1130525563401519142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211049) (lf 8781415881189735350308) (lf 7584211049) (lf 7584211049)) (lf 1080980468130512980))) (node (node (node (lf 1122313) (lf 125351037157400) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 1035944469642133588) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 855758700152045576) (lf 1728595) (lf 1728595)) (lf 3318163)) (node (node (lf 10134659219) (lf 1116978477548781596) (lf 10134659219) (lf 10134659219)) (node (lf 12819161239) (lf 1130496974085505032) (lf 12819161239) (lf 12819161239)) (node (lf 51683154083866) (lf 101164465209356) (lf 51683154083866) (lf 51683154083866)) (lf 85771235328024)) (node (node (lf 87971467526284) (lf 8265096207105371308084) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115691389105) (lf 1130525562327777302) (lf 106115691389105) (lf 106115691389105)) (node (lf 4353927054535982596166) (lf 882806691967041556) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 1026919680415924276)) (node (node (lf 125906229436579) (lf 981890277923536960) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159877) (lf 1130512369932877872) (lf 7047159877) (lf 7047159877)) (node (lf 679987) (lf 7453376409769309945894) (lf 679987) (lf 679987)) (lf 1117012563415990362)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080990361923141643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 8486457149184428113996) (lf 12416508041) (lf 12416508041)) (node (lf 981897982156300426) (lf 1130525565012131902) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 101166881767472) (lf 2007253) (lf 2007253))) (node (node (lf 7526974222789667537028) (lf 1026906483658686492) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 126450951569494) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307530389) (lf 792708308187611144) (lf 119311307530389) (lf 119311307530389)) (lf 3293463)) (node (node (lf 810733704834072708) (lf 1026932871938015276) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 1103472078054785036) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 972878683977744396) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 131950455947288)) (node (node (lf 14966579351) (lf 1026919678201331764) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 1130500274231050272) (lf 15235326147) (lf 15235326147)) (node (lf 8121098345) (lf 101165136936982) (lf 8121098345) (lf 8121098345)) (lf 102261695397899))) (node (node (node (lf 7158066364012550996100) (lf 5771722776) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 9150593979034708475980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062962225558880396) (lf 1130534361910591562) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121024600) (lf 999917876880851032) (lf 8121024600) (lf 8121024600))) (node (node (lf 1433735) (lf 864776897476165660) (lf 1433735) (lf 1433735)) (node (lf 12550840499) (lf 1080983764853407834) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603545) (lf 8191246156226359771144) (lf 48934106603545) (lf 48934106603545)) (lf 3162411)) (node (node (lf 18143619768329) (lf 1035947767908483116) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685107381) (lf 1130534357749841932) (lf 12685107381) (lf 12685107381)) (node (lf 15504023779) (lf 738671705165348884) (lf 15504023779) (lf 15504023779)) (lf 1035913685531148316)) (node (node (lf 123705863938193) (lf 9150539925943575281722) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 1130512369127571492) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584211023) (lf 108858631045146) (lf 7584211023) (lf 7584211023)) (lf 1008918476045942860))) (node (node (node (lf 11074183301) (lf 1116998268757737496) (lf 11074183301) (lf 11074183301)) (node (lf 26391299260428) (lf 1117009263874195540) (lf 26391299260428) (lf 26391299260428)) (node (lf 14966972615) (lf 7305577260705321746440) (lf 14966972615) (lf 14966972615)) (lf 7986733119)) (node (node (lf 9731940489) (lf 8412697168098940895260) (lf 9731940489) (lf 9731940489)) (node (lf 103915996881045) (lf 1080990361923174502) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901657) (lf 7010429357724455305228) (lf 8120901657) (lf 8120901657)) (lf 3342667)) (node (node (lf 18143888236565) (lf 9150422829054728552500) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 1130534358286712852) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260036) (lf 6272631656766815633428) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 9329000492)) (node (node (lf 12013838499) (lf 1080966172667363386) (lf 12013838499) (lf 12013838499)) (node (lf 581701) (lf 1130500274902138922) (lf 581701) (lf 581701)) (node (lf 62129789796400) (lf 1071957877390688292) (lf 62129789796400) (lf 62129789796400)) (lf 125353654517846))) (node (node (node (lf 106507) (lf 136347495612440) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 1117009263874359380) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 7305631303900850290696) (lf 5704933395) (lf 5704933395)) (lf 3293449)) (node (node (lf 14161207443) (lf 1026919677798285356) (lf 14161207443) (lf 14161207443)) (node (lf 855785096216887446) (lf 138001058430984) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 137453853434066) (lf 1071933684510310412) (lf 137453853434066) (lf 137453853434066)) (lf 102263909990424)) (node (node (lf 846764701413179532) (lf 9150539922645040398388) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557171361) (lf 137999446966298) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 101165002719252) (lf 131407143297191) (lf 131407143297191)) (lf 98965375500340)) (node (node (lf 125906229436549) (lf 8265123235300205346880) (lf 125906229436549) (lf 125906229436549)) (node (lf 729097) (lf 138000521297968) (lf 729097) (lf 729097)) (node (lf 2007267) (lf 8781442906086034505770) (lf 2007267) (lf 2007267)) (lf 123154362876000)))) (node (node (node (node (lf 1335429) (lf 131948912394247) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 981896874993303628) (lf 12416589961) (lf 12416589961)) (node (lf 5167996997) (lf 1103490773510832196) (lf 5167996997) (lf 5167996997)) (node (lf 8121147495) (lf 8781541988576371720240) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 7822230220953321111580) (lf 253969) (lf 253969)) (node (lf 12953460881) (lf 136347495776342) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 909828288926007304) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293467)) (node (node (lf 7822230220957683957892) (lf 116554004594732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34088820293674) (lf 1130496974353940492) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510338081) (lf 891789699013197836) (lf 6510338081) (lf 6510338081)) (lf 136348770959384)) (node (node (lf 35736342732825) (lf 1116991671688314932) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 1130512368859136032) (lf 14161633475) (lf 14161633475)) (node (lf 60480320979018) (lf 738678302235164698) (lf 60480320979018) (lf 60480320979018)) (lf 1116994970222805003))) (node (node (node (lf 2483101701) (lf 131948911886360) (lf 2483101701) (lf 2483101701)) (node (lf 837765199679471754) (lf 9150611993433217990732) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647239) (lf 134706147213416) (lf 647239) (lf 647239)) (node (lf 1121531563521802424) (lf 130854232637544) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695919) (lf 918820093004709916) (lf 1695919) (lf 1695919)) (node (lf 1466531) (lf 9150612004428334268512) (lf 1466531) (lf 1466531)) (node (lf 8120901719) (lf 909801898499457032) (lf 8120901719) (lf 8120901719)) (lf 3178801)) (node (node (lf 48930482233365) (lf 123152416636972) (lf 48930482233365) (lf 48930482233365)) (node (lf 12685058205) (lf 1103472078591655956) (lf 12685058205) (lf 12685058205)) (node (lf 15504007331) (lf 101165002080276) (lf 15504007331) (lf 15504007331)) (lf 1116978477548142603)) (node (node (lf 1008894837821505680) (lf 1116994970223034426) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1026932878448541828) (lf 137999715991588) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110620845065368920025317422) (lf 972878685319921696) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080976068271767563))) (node (node (node (lf 73735) (lf 1008922871206674456) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 8855419056655101018196) (lf 4228259887) (lf 4228259887)) (node (lf 647245) (lf 7231799291609604079624) (lf 647245) (lf 647245)) (lf 7919616062)) (node (node (lf 11879456905) (lf 8412724189696705167388) (lf 11879456905) (lf 11879456905)) (node (lf 9002857884217955877012) (lf 1103458883646619656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136354476007636) (lf 8191020978444014092300) (lf 136354476007636) (lf 136354476007636)) (lf 3318163)) (node (node (lf 17594132414484) (lf 7822338320538517733428) (lf 17594132414484) (lf 17594132414484)) (node (lf 1581121) (lf 1130494776001740822) (lf 1581121) (lf 1581121)) (node (lf 1099008066820014244) (lf 7305649324896429572116) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 136348770959404)) (node (node (lf 15235113123) (lf 918839884214009920) (lf 15235113123) (lf 15235113123)) (node (lf 729159) (lf 1130512369530224682) (lf 729159) (lf 729159)) (node (lf 132507124990128) (lf 1071946878650482724) (lf 132507124990128) (lf 132507124990128)) (lf 131950724382806))) (node (node (node (lf 1155211) (lf 1026943867054456856) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 119853881704534) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 738665112659066888) (lf 14295916691) (lf 14295916691)) (lf 3293453)) (node (node (lf 29139004497941) (lf 918836583665713196) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974287171734) (lf 1103490769484300296) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1826911) (lf 7010483400919983849484) (lf 1826911) (lf 1826911)) (lf 112159514787864)) (node (node (lf 4228128799) (lf 98963160743988) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305118368) (lf 138000520839194) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108012517094375590) (lf 747680004065935382) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1116991672963498036)) (node (node (lf 10847144907794593103878) (lf 9150566950839874437184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 134703463465030) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023651) (lf 101166479114282) (lf 2023651) (lf 2023651)) (lf 1117015860944044043)))) (node (node (node (node (lf 1335431) (lf 1117024657037197323) (lf 1335431) (lf 1335431)) (node (lf 101166211170440) (lf 1117004865827684428) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336164282380) (lf 1130534361507938372) (lf 42336164282380) (lf 42336164282380)) (node (lf 7986798679) (lf 909834889216999492) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 9150395794262824747036) (lf 1187975) (lf 1187975)) (node (lf 1080969475564880016) (lf 1008926170412744794) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232641372183) (lf 1071957875511640072) (lf 52232641372183) (lf 52232641372183)) (lf 3244321)) (node (node (lf 10256524826167014998022) (lf 1035944469373550636) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105016045559979) (lf 1130507969470382092) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709958062240) (lf 675621309711040532) (lf 123709958062240) (lf 123709958062240)) (lf 864776899690758172)) (node (node (lf 87045020344130017658339344) (lf 864793390150582330) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6778626117) (lf 1130534359092019232) (lf 6778626117) (lf 6778626117)) (node (lf 16175177957) (lf 909815090625380378) (lf 16175177957) (lf 16175177957)) (lf 981890281211904064))) (node (node (node (lf 4630814725) (lf 1008905279020367896) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 1117004865827848268) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6375989323) (lf 6051162634893771505672) (lf 6375989323) (lf 6375989323)) (node (lf 2056429) (lf 7969885260326791331908) (lf 2056429) (lf 2056429))) (node (node (lf 3288473613) (lf 8412670146501176623132) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 1080987063388291168) (lf 1482805) (lf 1482805)) (node (lf 66526963769429) (lf 5534689831825006821388) (lf 66526963769429) (lf 66526963769429)) (lf 3244351)) (node (node (lf 50031738724379) (lf 1117018059967332396) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592303) (lf 138001058529300) (lf 4362592303) (lf 4362592303)) (node (lf 55531981545509) (lf 81370839990292) (lf 55531981545509) (lf 55531981545509)) (lf 105562444922924)) (node (node (lf 1335331) (lf 8855419042361449857082) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 138001058676774) (lf 1630279) (lf 1630279)) (node (lf 131957436039342) (lf 8191327234213792120864) (lf 131957436039342) (lf 131957436039342)) (lf 1026937269984591883))) (node (node (node (lf 1122439) (lf 1080980466318344216) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 9150593983432754987092) (lf 7449468971) (lf 7449468971)) (node (lf 925773) (lf 8191029983444245594120) (lf 925773) (lf 925773)) (lf 3219847)) (node (node (lf 1812111379) (lf 9150611967044938924060) (lf 1812111379) (lf 1812111379)) (node (lf 16577454265) (lf 1130491476527284232) (lf 16577454265) (lf 16577454265)) (node (lf 1794139) (lf 720652908340920332) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 88521223348365) (lf 8855355988668131672116) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738289045536) (lf 1130507970141470742) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731273252903) (lf 828755799856988180) (lf 57731273252903) (lf 57731273252903)) (lf 954862086377865268)) (node (node (lf 55528894341157) (lf 8265096213702441074752) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047012361) (lf 138000118644778) (lf 7047012361) (lf 7047012361)) (node (lf 974931) (lf 8781415882289246978086) (lf 974931) (lf 974931)) (lf 1026940571136852058))) (node (node (node (lf 42333143932933) (lf 1080990361923141656) (lf 42333143932933) (lf 42333143932933)) (node (lf 62126769446959) (lf 1035951066443415638) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972369429) (lf 8781397851398063046664) (lf 48933972369429) (lf 48933972369429)) (lf 3260687)) (node (node (lf 83418980732527781374738436) (lf 954868679756480556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622837) (lf 1130525561388253192) (lf 16711622837) (lf 16711622837)) (node (lf 6376087639) (lf 7969732107153134878732) (lf 6376087639) (lf 6376087639)) (lf 9328836632)) (node (node (lf 6375596059) (lf 8412697181293080428596) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 138001997414426) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 828750302432985110) (lf 66527500755045) (lf 66527500755045)) (lf 954865384912748602)) (node (node (lf 1368227) (lf 9150611986836148224064) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918090) (lf 138003206307928) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 7969876238833885413418) (lf 2056403) (lf 2056403)) (lf 125353654567012))))))
set_option maxRecDepth 524288 in
private def p29826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3baa58ec007163a2d3a79fc63b088211145f48e8917cd3cf605c8023024d3cee0738126963b2ef477c8bcf038a098c02d81f50d52198433e8b1b00de030421d809b16ee05fc5f5805b00de10ec13186a90cc219f4060809b02e21a9c32f86c90d7a112c2278be917ce164c20c838307f91af631d8512800f2d3c31e82750d7a3cdc003817106aa0c041018be3163a090c31f85d70b963c8e4a185b1128d001e5a78f370d7a3be413a863d1e460624774835505ce2f8c58e83570876001a791c2750c8218f416d837d06aa0b9c0c88be304be01cc58e8243017e30045ae844700b2026c33c865b0d6e3c8a003c073048602fc0034f399d12308a79bcef91e413c9e0708b74967301a4000811e851b0a3404d46b981060a2433986e10d711af659c8207167209d403b8f1f169e1af40b88191031a06241048b5d17c63cac7934b5b96b6026a79ac6dd0d15280e50385b114053cce31f85d49e631a2c36e867c9e4f2bbc02c8259018a2e445bc8f27025e03845adc67f1cf2047a35ec2751da22ce403b80630c8218f41aa80b906fa0b9c5ad428d8d020a34333c6670d793cbe3578b8303062d42357c17b02fe2d9a003c2590c760a2477286b7000e016402e865b16b22d8c3578e89045e3cb62c98b649e5701c40398b7496b7072c02580770c8218fc30085ff0bfa17b40488b8905a603c40f881d1074e153a59cc27500ee3c7c0318b4f0c7a2ce41aa835705b60b9c76880b916b62f445ae8be316f2097c0bd8071086601640668ee49e4b2dd40bd8b5896b72f8c5ad8baa971301dc0af8ed896b709045e84b558dbe1a2259cc27500ee3c7c5a780a102e206440c681891e4201cc12f8b5b17522d545b88b89176603242238b391e0e04bc5d5820f15c52ce603b814d029e02340248b3896b72d3c13a80771e3e3c8412f8073031206340c881711e4a2e3c5ad8beb088e3b7c7958aea9e0f01647834f2b841e2f8a76fc059006e030c097806901363b7c3354f25969e09d403b8f1f1e4206340c8817104820b6c0668f249e53127c0914f2584be01cc79286b70cb619e4793cb5d18020164223809a9e4b097c791c5cb05153c8616d8bd08d2b1b6c34a4ed18c8218f405080d11da13c7e31e8e5c9e3b026c78dc67d1e3319843548ee69e2f095402d8ef39de6026a78ac17b023d3c4e36f86a49e231b843484f0f8896144a786c1890c7a09ac1b58354969f2d3c6034f0b8d360682779cef30d013b4e320863d1da53c26320863d00ee05ac398822b0e393c1604d8edf0d353b6e76d815100ee2cba767c6010bea018403182f4969f3be45f08b4f1dd22e7c7678bf105ba0b6c5b68bcb00b2071412d8211042e07d45dc8b050d4a00dc061812f0cb619ac0344ee98c7a06241b483549d9f3be45f08ecf04822ee41298b9f1dd2085458282dd05b62e1c5b68bcb01c207147824f0781c2026c33c867b0cfa196c32f86610d361a4434581a1028e13e40904b4f814602a477c8be11d9e09ac5f882411772090c597804b011a09d45e581c504a20b745b68215160a3c1c5cf815f169d3c1e02d81f50d4a196c33580c51dd23c14097800100d13c1602d812f023e07d4781c68d1e031b6c3554b4f970e03840bd805b169e0854582812b006a031477fc11f00d23bf634486df0cd51a1634e86e10d093bee30e86549df318f477bc0791dd53bd605b85129ce701ec7394ef383ea3bc633386ac9ddf14ac2cb4eed8d5a026c33386809dd709c411d4ee982e62e1a773c1c503e93b961448ee381363b8635b8edf8dbe19e276ec63b019a0a2435b865b0cf2026c21a84371da93b6e0a6814f02a22d3c5978ed98092023276bc63b088610fc76acc291d1230ba767cecf0bea17b418286349da7028c06b8ed186fa0d52767ced1187218fc2c3858f0ba63b3c4a14ed19d9e251461c863f0b0a174c4a54ecf8bfa17d410185729d9b13fc4964ecb8c361952764c44f0a253b1e30a862a9d8b185432a4ec38c7a09e42e180b506a93b0631f8ebf8532176a75ec58f0c513aee04484309d730e6c2184eb7827e055a75ac6150cad3aae3088eaa9d6709f41ad4eb188d21212757c6231d5b182c18186349d570ab41694ea983220d5405b85108c6f188c31b4ea78c1618d2752c19d06b918de305830d0c6d18ce30586329d4706c42924ea18c7a0c9419382bb04710a5614e829501713a7e014802b0a713a7604481af02d53a6e13882369d3309bc11c4e978b460eac2144e958c1a1252749c4ab1d2311a42414e8f802a00ac1da4e8d864a0ca403c81cd04e208e2745c1cd046d3a2603d84490722104a743ce871d1215f42c48a3a9d1329042bf8a389d0f28dc51a858314613a1673e83d919593a0e1458e818d4a1b7c35b43298c7a0ca273fc0a5016a06da73ec3ed07ae32c273dc065078939e636d868c9cef0cbc15782d083a302ac058802e839f073c0e886089ceb019422483c49ce7112c2094e7181aa061c0da4e6f8ba6176c1368e6d88a602e2735c43508c939a606a81bd80be01b20dcc1bd014206e231cc60b0c71399e57d84e115fd143630881eb0aad142e28680b50a1539960f781e7005d398e2ff85f1066a1922730c3f709c9397e139823a9cbb074c11b4e5b87ee166a72cc619097618b272bc47508ee00ba72ac62d0bc20b0a729c4f908e21392728c2830491393e22f8463145d) (ReplayFast.packedGroup 6 0x17f42fa8b1d04b21584140822f178a2d5c0668e8900b215ec5e184451e8616dc5dd8073050a2e2c0c48ee9016e2dcc0bd80e1013619f4330868b0246127c2898bc6850b01cc222805904b218fc0ba85d5179217242ad8f611dc508be2b080070c0217d417a805b045e0a042b08b4f163a0964003863f0bfa17d414282150baa15cc1438b6515f630b42e4855d10fe04bc5cc8ee904e22f647b08f5e850f085431d8e891eb20a1c7ae465b85460b0a143c63b1d123d642db82870b923d441158bde850f3d845738bd707be2f7a142c22f05022c740038b4f0c7e17f42fa85d50ae60a145d88bb70b6e17242ae8ba51ec23d72142c5fd0bda18fc2a8821d050e0a142db865b0b9216a45ef82411eb9196e03d8f230482091c5eb8b1717be15940678041158a02442a0842317a916de03d863d0c7609c411f802d082602d42b1c30106a90a1640b82851eb90a1e31d8e89185a0a142e48f22850b090477c8bd8845f15845a78b1d000e08bc5b58b56845f001c58e82810bea2d3c31d85fd0b6e3a242bd822f0c7e1754142422f800e17d42fe863b169e2c7414085630ac20a1c02c85b71d1215ec0398259038a3b9c353865f0d6208bc31f85d51f063dd41418c270aca2b3a2dbc63f0bfa17d45e285d50ae63dd46164287969e18f4441828717b22f1403c8271047e3dbc1aa81bf173205c40c880c918562e0422380711e2d0a1e02c8b4f04b218ec2fe85f51d1215ec32d827117762f5c22285651402202c0fd8f250d52198433e86d901360a1c2db465b8c763a2403d863d06aa02d40c88413005a08fc32d8bba910718f431d8b6516b201ec138823f06aa00b405a84128ac7158400385628cb72f5c5ed8565093e2a3a2b1c3011e850a1631d8bc517923a242e48bc30ab62b3a140cb1d000e2d3c4418f730cb6164c2b180c905020da47be42818ac6220c32d81c5169e164c02d8075163a096431f8ee70d4e197c358822f05020a142ea8a068ac72d3c32d85931eee3dcc441844100ea2c7412c80071ef605d40bd8f811efa0da431f85fd0bea17542b98f830506158c5674f83940216b45014f81838a016c1178f7f8d62197c3538ee69efb18fc2fe85f50baa15cc7ba8b9c9ef7071478b465b9eee3dcc441805b169e110403a8b1d04b23be40668f7b171a05d404d867d0cc21aa432d8ae7042a2f7c5d2855d038207da32dc05b02ea026c33e86610d5219e432d866b025e01a40018bdf0aba07da7bdcb4f163a158422088831ee63ddc0668ef91e4e016c12c81891dd20da405180b7036a053403a863b1e4a2dd404d867b0cbe1a440a384e10a262f6a7bcc17502f62dba7bbc883169e110403a8561163a001c31e8f7716b201e4138823f1ede06fc5a980c916a205cc78b4f778b262dae31f85fd0bea17542b98b6b1eeb17242ae8ace9ee7001c2b08f42962309045884f71808639a2441c00711062efa5d0c03500d1220e5a78007163a0cec4418b8b06d218fc2fe85f50baa15cc5e485c906ba280a441cb4f000e2c742b08ef91776164c5ab8059088201d412c863f019205d42ea8bc90b923b8c1208ba1042a2b9409788829edf18042fa8ee905e9158677c8560902f2f142b28c208ac3205c00385611ede3dc45e246738dc219ca771cee305153dc60038b4f0c763a245e1855b17913dbe5a788170ac218ec2ae8f6f1d1230b27b7cb4f1eb315942ae8c268ac3205c0038b4f0ac22dcc2b1c55d170915865a78f59031a205c003833b0ac6164c7b78bc71ec62f0c2b086568ac72d3c40b833b0ac6195c40b8b4f1eb2164c7b7c63f0c7613842d685d5155d3d660c68f2b102e2d3c58e8259000e18ec5dd8b7500b615945eb8e891ec603345ec8bdb088205fc270809b0cf619f432f86610d921aa40fa863b0aca2f5c7448bd9088200342d884009dd7012c0464817831a2d3c58e8259000e18ec7758e891ec6205c77c8bbb17b62dd45ec844700ea033402d818d1ec63d627b6c09b0cfa198435481fa902f06347758b4f163a001c40b4f6b80e6016c0e28f41045e1a9c37086b0902f172c40b4f6783620df240bcf6304b23d9c22085930b6e1b6433086a9102e2f1c7b4c05b1e81205e31f85d50c76205c5578f4109c22dca7b3c0731ec618ec744825917022f14615805b1e82111c0bf86a90cc219f47b2c0cd01353d8e22786bc9ec318f47a38ace9ebf2f1457d8f41018a3a0a7aec9410b563c8a7adc04d01213d5603b804101193d4631e85ab13913d3e3208041008605b2775c0071ea617d42fe857b169e2c7412c863f0c7a18ec7758ef91e563d4458b8bd7017e11142eb85cb1556272c7a782dd1ea93d460038b4f163a03347a84669813619a43414f5983f62f6c354817f1eaf19847a6c67d01353bae0038b4f163a3d347a88eea8d8f1b743634f5584e22f427a7c18d0c7a0d541ab828f0d6e196c33c86a5013607ec7a74eeb80ee18f416e8eeb17a13d467a985f50bfa15ec31f85d71ea13d4e02d805d17853d4603982590c7a18ec21d85cb159e2aac4e5822b05161adc32d86790d4a026c7a08f4f82822dca7a6c0cd16393d2e0df823e9e930b746004f41838a07da58ec007169e2c747a08bbd179e071479f826300b618fc31e85fd0bea17542b98bef0aba07dc35486610db2171c4a185b71e8f08ac4e54f4581962e3a7a1c6010bea0bd27a0c0770c7a)) (q (ReplayFast.packedGroup 6 0x18042fa8b8b1ede0be24cdc4ff13353e16070807103f20512482c0b3014e18f40df81c512091a2605a80ad07b60f946058c090cdf0e241e241f98c761a44370869d0063068428a850a800704bc0b880571f52000c5b98f7b0d121b7c33580c30142029c02b8069006200cc0468b12800704bc0618171000607e45b88f851f562dd20fcc12f018605c405a80b300ae070459c866f04c61b5c5c386ad03f1000e02b812f02e23dec34686db0d561a2436f866b018602d40598fad167201a41318003006e3ebc0fcc1f90ab2170a7d7cbe11f0a2ee27d6c12f02e2030c7d5c25b16713ea67d48641032a05ac02b812f02e23eac7bd86890dbe19ac34686db0d5604bc0618171016a02cc02b8b3900d2096c131800303f23e442ac85c317c13eae09780c302e202cc59c825b1f222dd27d4c14d025e046c0b880570c762dcc03880e11ef61a2c36e8693028e3ea45e28e8907b62f0a7d4c6010bea13845e3819105f13e9e12e825317c93e9605a80b3087a11046118c350adf15bc2e14fa38b2630aa7d0c26517c13e7e1ac828e9e972ee41038c069dff02cc053863d1dce07d47a58b8c9673015c33786d70d5a07d400480031dfd1a3e7a58bda8cdf015c337868f16713e762238ed69f372e647448b968d831b6c3604f998c7610fc2218b651d122d8a35ac6d70d693a2e03c8e8a9f2f09b42e14f939f262e1a7c2c1cd1f093e56030818f024d3e4e1898be09f2301dc7c7c63d04753e3633d809a9f1709b42e94f89979e0c4c5f24f8780f23d727c2c63d1f0301e411e419f8cbe067a7bfc37305e51e3e2fe85f50f1d3df618981449ef7038408f4f7988e213e42734f7784d60d527bac07304593dce19e835a9ebb18f47ae4f6180ae030c0ba819f023e3d7e79a869e8cef1b5c33b4eeb80ee034c77546698cd21b4a7aec1d304de08fa42ec85d01ee03ec461485d90ba03f44124f438d6a003c36b86649e0b3c140d14f3388d6131c2424f318b4e15ca78fc68101353c5e15182c493fb18fc5d249418b963052482c23f17a523ee2e589ce8ac70a8c18e42a99282158c1548b7b0c8218f447d833d120a27161808374929b016c31e8ee703ea3d2c5ba49478c0217d417c49418ac60aa40f98b76906b0d9c5bc45638552253476685ed0bea158c1b382991df2251c5ba8835040618d45c289410b06252241acb7304b63dac2ac85ad0b762d3a2b1c2a9129a3c345b78ecd0c0217d431e8355031a2d442b182f5042e2b7409788348ac718f4766835503222e0c0c68b5102e2029c7868b6f040a08342b18f1f16e22b745a78b751e56111c12f8ede929b2dec4a685ed0c0217f42fa863f067a241414c8301128e0bc41028203170a15444a0857d1279253631e88fa8f1f15cc2bb84510b7d0aa63c782a90bda17f431f863d16f208445b88551138a077c17e894c90970814178478f96f22ddc154884b16f618f43c886410c763cc405180b3016e1e3c5b88241048e2dd4585823d04e6005c5c3808d0ca22e0c2878f33139e0a0c4cf81b106f11e3e154884b0c7a1e4410389fd16e62dec5bb82570c7a1e3c3c68f1716e93cc612b863d05521e3c3c8878d04762dd41208b71040e2dcc78bc1c51efe08ca425c63d1df23b345ba8b791dd20b7478b884b16de2d440978adc9e53187427e86569e4f2fcc103820b175a09045f24f25981a110460a49fd839a08f2155c1bf04790aa615589fd063a0aa431d863d16ea01e411e823b005a074c05b825104ce09cc2098b7316ee2e1c5c0805b03ea01d422086ad0dae1a040668343013527f6113833d13fa2de478b820704222b745b98b8516ee015c0628ee70d4a1b7c35b85cd051d27f65b88b790bda17f431f855106020bf44a981df13f93b4e10382f885570c6418d82ab044e3b4a791cb8906f93b4e7698add16f23c5e10b821516ee09045b84ed396f6015c039863d1d9a3b4c1aa8171031a06440c48b5117062dbc061812f023e1a3436d867f1db310e404d4ed386022de2766c2791d8309ac1174b8981a22e22733cb750b262e025eac0a101aa3b4a5dbce6715b92e86766893496d718fc2298ba483e73be40f98b6b04fa08bc13c86010bea18fc31e82f5031a0d541ab8ba108a22e962ed85be97432e940668ba0976315dc2e14ba584a609545dd4ba19ea60a2435d86dd0d522e847738bbe97433d4c5dd8bd703f6157c5ef4b6b84fa08bc13c856304063b042dd4b3580b22f6c5eb8f2703063ca2599c383001d158e1018ec283e73be413e81f3045e09e477482dd0ac602d40b881910b8616fc79585c5040618ec2fe85f516ae2eec5c58bc70aee016412980c91d123b8c21f8bc4963b033c7aa4b118142029c76c4b0796222c74583814f16152c760aa815116652c4659a8b6f02a62c320f9cb1d16223be4066827904aa07cc02d85fd0bea158c05a81910b8616fc2e285771e560efc5b58ee3151e10fc5ed45638c7a158a5b5c27904aa016c0e28f170866170c2df85590b8a3a0c7a04b1d962209e431e81710ac52c4613e822e959f3de45a8817316a519863308b11162d2a3e31d8bd91d122f5a500c07904e218f411f81bf1e2d220e1ab828e8db307142b281fc8cdb1b743544661848e090c5d2465f8d3e16de36e866c8ac318ec57d8e8915f10a1e02d8ba0850b2f147448bc28503016404d8f31024508be0038b4f0c76) (ReplayFast.packedGroup 6 0x48602b812f02413e160018f871dbb0aa47338b868803164c2004b9580063e1c5ba817100ae2e5276bcb8d16ea05c402b865117b62e560c78fb316b116be12e8fa0851b04bc7c241c9800602d405981c9051a2f94003856f17de0f7c5f3428d839202d4059863f051a3cfc5d28bf0851b000c7c381c9179e09745bb83131e5605c405a80b300ae18ec31e809b0cf61b84358828d17ce3a245f4856f17e2164c4de81c78466193427181c687f30974189800b001a052c1fc8232851b07241ef8bee839302d4059863f174a0a340018f871e5605c402b80070d1e16bc0e480031f0e001c347828d0c8218f476b8f4b1dba2dbc5c6837906262e544cf4f4b88823ea276ec18b051a000c0038f870d1e072476b8f2b02e2015c04d86790dbe1adc3288bdb1802081c76e8bb29daf000c7c38f2b02e2015c5cf8be1031630d476b809b0cf21b7c35b8f4b1dbb090414441c980063e1c003868f051a3cac0b880b5014e015c31d8edd03922e1c5cf8f93030e062c5b68c3501c23b5c04d867b0dc21a447d5814a8393015c001828d000e3e1c3478edd03923ef45cac593016a029c31d86511f32062c5cc8e8908262e5c1c583d517293e6605a80a70c763e627d4c63b1f52111c7db41c99e560aa40e48fbd971a062c793c65117b507260b8863b0626193432881c91e4e1ac4370867b01363ea47dbc44503163ce27c1ce8918553c9e31f863d04620a0c2ea89ce839318ec31e89bd0882138c04d867b0dc21ac411981c78392071c2f44edd9f0e3cac0b885af9e022e4c5bd8c1517a6303c0c38fb716be026c070867b0dc21a4436485af0b261384200838502960e1c4a0c64b062a17a22d7c1711f6e18ec6068e891816127c140428d800602d40598fbd0b7e001c14685af06b225022d7cfbd000602d405985bf000e19040ca8379051a3c9c7c3868f1e5605c402b8edd00063e1c795817100ae16bc7724f27816a02cc2df8941050602d405985bf00063e1c31e8f27133e3e4c1018f829e4f02d405985bf00063e1c2d58be104823d2a146c641032a000c05a80b31f7a16fc00383791f0e18ec31e828d1e4e27d44d08a0704562f845ba8bd30ca2050c09f8bdb031e2d647b0c12f1ec13c9e7c383591e4e2f4a146c0031f0e02d40598fbd0b7e001c3478641032a0de40b880571f7e3cac31e828d1342281c2d98f9318293efe1ac8c150876000c7c38f2b02e2015c7714fbd8c7e24142ea4fb3825e3dea5e4cc0f031e2d7a4a3c6790135241600180b50166080c2e148f586b20c4c47a468f9f4e095c5e940038006046e1f88bc880073ecc05a80b3120a170c2ac8003030e251c02b811b17062e6c03880c30d1e02d405985c30c7617f42fa85771d1210d4615468f82e2026c33e86dd0d5202cc053863d16a23d04347411b9f6602d405989050b861564001818702e2029c02b863b0c7a046c5b780c308723eec11f802d037e104c5a8807517013eee7958b751f3707145a8411b9f6602d405989050b861564001818702e2015c31d80711f76046c0638b51087e110c7cd411b8166029c31e81bf038a046a7ddc0711f6602d405989050b8615640b880a700ae17f42fa863d018615dc1df8fbb037e071411f8a8f087e3db27ddc43916a13b8604d83591dc20a3a7dcc31313713ede31d843f088630347448c0a9f6702cc001818d014e18f47d9826104b63ed611d8bd29f6702cc001818d014e18f45e0825d04762eea482c003031a24147d6cfad04c609945e04fad9796098460a4905818e000c0c3818d128e02cc053863d120a2e7c60a8c351f5a3ec611d8be09f5b2e1c038817100ae3b5c04d867b0dc21a4405a80a1014e18ec1898edb02923eae2708c2f1d12104c614838b1ddb0f5460f4905818e000c0c689470c7624145e38c0f17063bb45ed83131f5611042228f399e7230aa7d5ceed17b607145c1807102e202d405380570c76026c33d86e10d6208cc2c98f9998563a2460dc41318460e2c1ea8c1a9ddb2e0c0388171016a02cc05680a700ae18ec31e823f005a06fc2098c2b08822d442ac8565078e308a482c0c70006063477689050ca22f02482cf99031a19444824f99888e05c47b7c05700e23bca776c003031a19445bd4b61862a2d5e3258fac8d0318ec31e868117252d4e2c989bc8d032e64189859309c226f2001c003014e18f4059868104762d625a8ceed03ed1a06001894716ce3e645ab8fab16a201c40b880b50166015c12d8b5316da170c2ac868103ed2d4e0018b5704b6251c5b38f9916a201c40b880b300ae18ec31e8b6116ca13842c989bd0c96194418a8b5f1ede2d4c061809b0cf61b8436484011f5b0e141c385e896c302d4053863b1d12104c5b1838b07aa2d824a3c18f0322251a7d5c0b3014e18f40df81c5047e2d627d4c63b088211147cd468d816a02cc2e185bf0ab217140fd8e81051d046e11f8b8c8007000c08d80b31f563c043468b7b1ede2dba780c18b03222e4a346c0b30236000c7d58fad0c0217d434682f89dff1574609468d9f52000c08d80b31ede1a3412d8ef917191a3602b80e10d1a2e6421f807102e23bfc340c6ad0dae1a04063809a8d1b05c405a80b3014e18ec31e8e8908262e5c016849f047e048c5c6868d04b63c047734fad981e3dbc5cd4fab823618042fa833b05f119de04186770d593ea6001811b0166))) (q (q (ReplayFast.packedGroup 6 0x2e41c589fd08610a76270817f00e2015c0638439013619f436e86a9053a170c2ac83db184215bc7a08bc4853b138422883db18410a3606d8126827b13840bf8071027a07240fcc3db151d04f631e8bd900f23d7411f83db037e04f20a1c141027e050c14681f9120a09e414e8c0e920b2d9c001863d053a303c1aa83571ec22e6c7748c0083f307e4482827916130f6c7d549058c7e241403d863b089a103c209838b0862008400180b913fb034c4fe490583f213841468143027e000c31e8b47181a09e41aa83571ec22e647748bfa851b050c0a0828d053a3d24607468980e210d41e28bdb0b67096c78e43c58c7a0c5603c823a853b01c431e831317b601e47ae8273039208fc5e38c2b037e07341308bb3006e015c063843516a2026c2ac867b0b861b84228865d1666308a146c63d00c207e41ed8fab04f2000c1aa82dd09c218ec31f823100f611342078413017216fc1c5829d1da210c2118cc0d05ba2fea0fcc4e1028201c431e831307b63ea403c8f5d04e608fc0df813d039318f403c8273047e00b431d844d082504f602b8c21178a1144063843904c2170c090c55916a1000e063800280630c4c24f89b08007000c05a80b30c760f6c0188b7f1d1215bc7c2403187b6000c7c38f2b02e202d40598057006204f40c38189031616bc7c1809b0cf61b8434886b10d9207242b7863b03923a240908193120a03840a58313062a303c6068b570801064e5b68193182907265b18bd71816064e0708313029504f601883db00063e1c7958171016a02cc02b863b0c7a07240c8818f0b5e08c409e81f91d12064c1e286910dc219ec04d8b451e4a0c4c4de828d0b662e7a1e2c147029203841898b5e832702cc05a800307b6064a09ec2310392064401883db0c7618f41e2813d0d123a247928313137a16cc5984689887630a209ec3c5046202cc05a800307b607240c885af031e00c47c38f2b02e2028402b863b013619ec37086910d621b2409e8b111d122414070814b06261a22482cb5f16ca0fe420043c5846202cc05a800307b607240c9c1910b5e3e1c5848192846302cc05a8003039215bc11881f88393000c7c381c9120a02cc05a83db0b5e2d3c12f8f208393241400183db1f0600c47c38f2b02e2015c04d81c905b62d3c5d78b410c763a240018f871e5605c402b809b0cf61b843648031078a10045fd43c5816a02b41bf83c4975f0f6c5fc4b4180063e1c5e841c98cf61b8436486911e5605c431d81c90292051c00581210626302c60a8e89080230320e4c0a1014e18ec0a68121027a07246058b931d12053c0a88c0d16822c7c2c9804907fe105404741c98c7618f41898b11137a3a243288fa2827b3b6c5cf41219e4e2f4a018c3db0392000c7c38f2b02e202d405980570c7600c40c4818b1f5616bc7d48f83013619ec37086b1120a0484744813d16922e563288c2a96930c4c0e3c593038d2d1e5b384e116c904f661a84e11da904861058bf880630f6c0018171016a02cc31d81210322063c09e85af00622d240fc8e890ade3c941898b45051a2d1a5a2cb6d08822d920fcc18f03220f6c0018f871e5605c45cb8b63168a04bc0fc4b499f0e2f5c2b78b088b5f16bc12e825f181615bc60a45af9f0e2f4c5eb856f0b5d00c609e8121031e06441ed80031f0e3cac0b880b50166015c31d809b0cf61b8434886b1168a3a242b78b490062051400480e104663cb45b64031824204f45a486790dbe1a6c0c884f702e218ec189803117252d2633e86dd0d16000c7c38b9517192d165b18bd7181603847be413d827a08c45a24b479e962e7a5a2c3db08762cc621a8ed496132a3c2208be084630f6c00180b5016615bc588413d8242063c0c880031f0e04f411883fd8b5e2f22118c1210322063c09e813f029a0f6c0018f871e5605c405080a700ae18ec04d867b0cfa1b8436e86910d621b24345819316223a245848b9f1e022e641fc859307fa08c420a808101262c32584c14d031e05c402b814f02a23ecc5848b30962305345cb814f02a22d145888b248327000c7c38f2b02e2015c04d867d0dba1a2c76b8bd2827b05341ed81c900063e1c7958171016a02cc2b78b9716c62f5c605815104ba2c947758edf175d04861ed80031f0e3cac0b880571f523e0c7d281931f7a2d3c12f809b0cfa1b74345812116ce3ecc5cd41218242000c7c383db1f523e940c98fbd169e097c7c18f2b02e218ec2708b471d122e6409e8b64968f0f6c0018f871e5605c45cb8b63027b04bc7834121829a2d240a680031f0e3cac1ed8f8302e2015c7d48fa503263ef45a7825f013619f436e868b0c7613840908e891732053c0a88b4716222c9a090c13d02e22e5c5b184ff02413ef6001819305b60f6c05a80b30ade2fe27d2c00307b63e0c7c38fa91e5605c402b863b031a3eac189825d01363efc33d86e10d221ac44828145001208cc7d28c23186a3a247d14fa587b63ef27c1c0b5016618ec7e08f9d18463e947c14fc18ade10e46114fbf829a0f6c0c689051f7e2d265cd814f02a22d245888b289f7f3eac7dec4e10ca23b5631d8ed49f6f15bc613c3f1184d3eae31d8c0b181e3a242708c0c9f532a3c2708bda97932f4c12f8c1480632f2409780309f430f541c58c089e4f3c9c5f04f9987aa0e2c5be4ed79dae2f8259dcb8d029e2cea584cb111611) (ReplayFast.packedGroup 6 0x1c03880570c7602ac05b84331dea303c605817f1d1211446068fad1662026c33d86e10d221b24200800b070a0e1c0a58f8f12822f4a200c40107f62f4c20c8b09163d3bd621983db000e01c402b863b02fa3bd47d6809b0cf61b843648f011d123c1c78e8f21172b10045ca4f218ca230ac5ed83fb161210645944f1d87b6015c0038ef5086601c40be8fad01363c04787867d0dba1aa4058837f001a0f242ac81f69e0f19ec37086b10d2205f40388ed516c60fe47834f0f978e19445e54f078cf61b84364869102fa10cc05280ab000e01c476a8b6307f60c4c20a84170832052460f8b2f029a01340474f01984619446144ef582fa10cc05b80ab00e218f4226845118422f0c130809b0cf61b8434886b10d922c941fd83f9183308ec5eb4b25814a02ac20a8417083230647ad8b249de71abc6154ba58a42001c31d863d186a2e7c5b185171f712cee058812702fa02dc05580710c7a00a406d80e7047e052c0a3831316752cd631f82791749001e003863b00062cd42894eed82e62b3c1738b929dbf18ec209c07b08252d962e285ad13952cd65b28007089e114c1ed8c0b045e000c05b863d16ca001c2278b349db7272c2d689ce939718f47a889ca96cb031c5b24ed79ec62e5a768c06304d202e25d8c5fd0bea2ec20e3c6b1038d2d9631d800700063c3c5b249b580f618ec209838b0042103c31f8269136a02e25b2c007000618ec5b284330a2515be13b856e9d830d644cf4bc98bfa17d413685c31ec615da5b2cb6504ba05f400380710006015c31d809b0cf61b8435883db1d82071c5e44ec187b6001c001863b182a144a5b5c27716d63a061348fb69837015c0904b4182fa01c45a04c15889e114c61441c78626097403881c6981309dc5d24bb184da2ec25b3c0030d792d960038b6516cd2f267648c2096db3bd41e24b67800618ec1ed8ec917ad2d9603c80030c7618f428980b704752d8e33e86dd0d522f8403c8f5d17960cec7d680571f5e07040fa4b5f84ae09845de4b598c7e09cc5d24b578c76000c5a24b498c762d1622985129683038414041f98aca2d4209ec63f0c7a172c2eb85b1139d001e003813d0c763a240fc413d818e04f2588c56513912c261338f90827b001c6158b09181e04f4003822f0287000c31e826b02860d52584c13d000e30d4220807100ae05f4132809b0cf61b843588b091f0e2d245ed4b09827a001c61a844100e205f402b8265013619ec37086b1178e2c245ed8593062607141194b09800e2f1c09e8c35088201c40be8057102d16462c885e8902f01e4132823d813619f436e86a90c7a08f40df81f4853b01e431e827584ce08ea003c13d053a09d440b8b11000e2c22588c13d053a09d440b8269168924162e68c3884eb04f414e8275120a01ec31d80b708260e2c7608b411f55241603d863b016e104c1c58e89120909d60638275027a2c4431d829d1d122d5c5ac8f9d00e205fc598825f00ae026c33e86dd0d521b641178bc096b308bc6054b5796220a745a2c63b1d12000c31e8b3587b6302c1aa836717f12c4609e829d102f194440b49b581a610c240bc63b1d120f6c6144275827a3e740bf8071000618f440b8b3116223e1c7d48bd304ea0d5400380c705ce0d5c7868b59171a038424f8f61050204fc2da89b49623205c14e807b0c762c4459a80b704e2104c7d08faa96830f546044b3596220a7403d8f8e966716ac2d68f51027e2382598cb4f18292c4640b863b053a3a2409e8f9d02fe01c402b8be117762f4c13180c71eae1a2c59a8b5905ba2f4240bc817016e04f431d829d1d1201ec209838b120b19444824a8f8aca3db2482ceed1851205e09e829d0ca201ec31e8fb0853b04f4270829d120a3b34606429d89c2031c09e8c2f1f3a05fc0388057053a205c5ec825f013619f436e868b0d522a3c3578c0d000e0b9c7868b471f662e62547c25f151e2f1240bc0570c7a01e47ae823f178a007c01681bf04c62d442ac83c7102d0a7627080c7027a30bc7ce817f00e2015c22a83bf053a2f6412f809b0cfa1b7435489051f562a3c5e282db17f52a3e02b8ee6920b1384357c651185d0a76055813d09c230bc7ce817f00e2015c31e8f5d047e2f140df82631de504f631d813d053a01ec744844d18350a7609e8c2b00e2015c0638435053a094413b827904e62f1c6078bdb02fa3c7214ec13d018e000c02b863d053a16fc2e283c517b6241404c817d0d5e05cc6078b9b06aa3c34173835717d62f1c4fec28f1d023b9a482c5c30ab204f46158435018e01c402b83db184615bc5e3825b1f350a7609e845103f30f6c611414386ce300209ec13d04ee094405b80a909c205fc038863b028607e4744841307160f6c1f28c1883f3015c5e280c7039310e478e4143827a09cc27081f8827b000c31d863f039204f403d829c827b07242df8143027a1384001863d181a0d5414a8f0d046214845cc83158a2e1e1a14ac63f0bb508c614a83671d9d07260a1813d039213840bf80710c7a10cc228844d184230341188b47018e038424f84fb050226cc12985211e1a2fa20e4c4e1000618ec31f863d120a16fc18a807b0392104c5e9802106aa0a542ed43158c7a0c545ec49058c7a02ac226823b17b104f6001863b0c7e04f403d844d053b103c2098021120904f609e825d053923d612188f4920b)) (q (ReplayFast.packedGroup 6 0x18ec07183ff04d23e1c20082850ca22d4a142c00b04d23e1c1fe807100ae001c1ed800d0c7e175c071840102fa026c33d86e10d921ac4348863b0c7a0fe2134c3ff000618ec134800b1f5a038c006863f0bae0f6c003807100ae18f41428b31178210045ae80790ab20aae1558b50850b002c7d6807100ae026c33c86df0d6e038c006863f0bae001c31d863d050a172c4df833d051d0a16005800707b6003431f85d701c60a1403283ff07ca19bc60f43ff81c6003431f800b0bae0f6c003868b1f0e0ff4200817d07fd100631d8b3118162f4c2e58e8908010ffe0388057013619ec37086c90d621a447c3800d0c7e002c2eb83db000e18ec31e8a8f089e0ffa547c63b0c7a30a45eb85cb062626fa345c0e3001a18fc00585d707b6001c142844f028618ec00383db0016003431f85d701c60a147448fad016e02ac31e868b166230342e58aaf0b263ed2345c00707b6002c006863f0bae0a1422780b7015618f4345823f037e3dbc787468b80e2015c04d867b0dc21b243588691001a18fc00585d707b6001c31d863d07ff2cb432883f99daa2f847c983f9137e117c1fd42858bfa17d4614857b16b9038e006800b07b62f945f38bf101c62d9c34540e3801a113c345400b87b6003400580e30c9e0b6c54740e3801a038c59a807100ae114c2288bc3184609540bf8a0101363c6c5eb40e397ce114459a400b87b60034003807100ae18ec31e8b6100163e1c327868f08a6113422881431842308c60580e317ad002e1ed80030c762d8c13483db16c22d8c006800700e2015c31d800b18162f047448b5904aa30345e9809b038a19ec60d86e10b8616e434886c90152028c2e28ee30486090458f8bad009602440468415029a0ffc11581488017003431f85db00e2015c1ed8b6104ae026c33d86e10d921a445b180070c7618f42dc8b910626052c4df800b0012117c60d83fb05092e461ed8b630b7e09cc5b5c3f117bd2d8e03880570c7a02ac05b845308a2050c5e18c0b04c2026c33e86dd0d5208ec7738bd696c30034038863f17ca2f9c0be845116b215bc5e78bbd16be071460d85db0b712d762e58386936b2fc4345c65117d5193e31f8c08880330342c98aae870f18ec55785b1155508c62ed85ba801b000c0068231086610dc21d84351daa15bc4da8c2081c70c4c0714231801a000c31d8387046205f47768f0d04d3144c0a14231880200341c3823105b62d9c60042318802193c006800304d218f4173835505b63c3419d83871f0e001c31d84f70d161484598840f0b7e08c43f185af84561d12200c387001a000c1ed84010b5e2d746078f6318152d767c38007000618ec5a9c513165b18ec31e8c2317b630d4744831316a630aa2d7c56f16d6308a200c07100ae0e1c006826907b616bc04d867b0dc21b247c380070c7618f45ae8b2d17a62cc46058e89080230325aec3871d020032596c387001a09a47c38063000e000c31d863d165a036405c87850ca23e4a596c4f70ca22e92592c4190f590e1e0068f87070e0cec78682db1dda0b9c1ed8a8f169e1a2e038805717a2097c04d867d0dba1a2c5ae8f7b025e2e42547c45117f126c67af81a48c9f3cdc006459589fa29da207c63b0c7a26e427e89b0870f0f6c1c3817d0286113c605438787b600347c3838707fa001c03880570c7618f404d867b0dc21b242078bd318162cc4744844f181a303c200c59308022d844de440f801a3e1c1c383fd00e2015c04d83db000e18ec31f863d1e0e19442078313137a16ac2e989be881f2f6c2278bd6870f00347c3800700e2015c31d863d08a61134228814307b6302c5eb8c2318420c4c12e80e3937a026c2ca864f0cf61b8434880e30295050e0be817f181d0036001800d086610dc35e811a801b0e1c31e800d04d6000c1aa8f0d000e18ec35e852102862e2c5e38517153e1f7411885bf154216ac5a741439e1a0e1431e826b00060d5419d814316620f1e14c85be870f00340018f0d078e0e1c0b98ed707090e1e1e3800d070e2d3c31e826b00060d541b38bbf0c7a09ac001835506ce050c7b18bf882872a3c7868521081e050a547c00304d618f41aa83671e1a2e42207c07100ae098c003863b0a2e2a7c2d88f6c878f0034001826b0c7a0d541b38f0d078e05cc5c843c7870e00345a7863d04d6000c1aa8367177e01c402b8263151d0e1e00684510c7a09ac001835506ce2eba1c2c17f02e62e6a090c25b1dcd03960a585950c9e038e07280e30bd10036090800d000618ec289844f07b6302a090c00d000604842198437087610d45e48ed482430034001863b0242144a1bfc07b081d064e1898784824300342298fad00e205f402b809b0cf61b84364844b089e02dc05580070c7a0f6c60a8c21164a0ffc2c98c18801b0f6c08d800d07e2304a08dc63b087210d479c400d870a0f6c08d8fad1e023c3c31d8e8900e205f402b809b0cf61b843648007001a0e1c5ca817d00e2001c33d86e10d220c4c0a580db00ca000c0938192801b0194038817d00ae0dfc0068121078d0e1e33d86e10d92001c0388f2116c5046e31d8bb104da170c0328e890ab20f141c3811b02fa001c038800300ae18ec31e8261013619ec37086c907e230b45ef83fb08320c4c596878501a602e21c3c3870235250606c81b6870f00340be807100ae09845a8438587b6) (ReplayFast.packedGroup 6 0x190431d837902e22d140a4c0cf00b605f4038823b06260c5433d86e10d223d5414e814d029205140708b46862b10d404d80cd1e890a76067805f0c823d5479d81688477148431d8bcf171a2f6c1ac84e10a2e27ba0b8c641000e0de431d863f085a05ac5a2863b0c7a14840b88313078a138445289a51372267447c808103362c320b8c521179e2c5c5c68bdb08320d6428b89d4812f2d7c0be807100062b945738aeb00b6033421a8313038a026c33d86e10d221ac4116824304822b6457180770096025c5c480d115b6023406f814d0289025e189863b168a0c52003c63d000e029c059809716f605c411d8edc82e32dcc130805b170201d40b880b50166029c31e85c30ab210d414e8b09047e2c2c0df840e853b2e0421a80b3016a170c2ac8b7300062b740b880a1015a0a740608b0b0b230104036429d84c2016c7dd4097853a025a207c0c116a1100631f85d3165e30e420c8e8681cb138407243ff80062c143288afe853b18042fa82f9000e02cc053863d04760a721e2c63d16522e6c0a8841911450c5629080030c7618f45db8aff15be145c4dc429d800e063c0c385210c0217d4178821700062edc57f8ae70626103a04bc003012d09d603c827484d311c47304007853a17f42fa863d000e0c5476e817d028630345e08bd316623d8c2c9857b181609a42b2814113910c561e28b7b062a0a121e2c143062b3d8c41a4097812e2bc2117c31109c619342c840078c0217d400382f8812f085c5f94007800e025c76e4193852202e208dc2930171039629080e4812f001c08d8315012d039631d863d062619444dc8517173d025e001863b0bfa17d431e8ae515e22bec58283130b2626f45db8f630af62c4457c400782360184001826d000e036404b8bb101723d8c18a8add000618ec31e8bb703262bc204bc003012e0c5456e409788a6000c0728097062a2bfa072c003062a2bea04bc0070236025c79580e50dc21a9c11783158c0217d410b82f0845f11447a980031dce2b92072c4e108a210cc05580d90d9208bc0728c0b07060fec20a8419163e010404840e58d22138431d863d062603944de422f8d621a44270800315ca2bc40e2831301ca08ca003c26d00c2025c001863f045e0aa45c08add16de035c0658007176202e47b180770d1614845c1842d07ee145c3d7422f84da046c04b8f2b045e2ec42e18f630ab20c545e38c2b1736016c0e2843501962d4218acf630a420efc1368061000618f41e28bb71f56138406b831317320c5405c43c59ec614841368061000618ec207831315e22e4c06b85170fba02e2117c11b012e114c003822f07fe0f140658b9a87ff032c5cc43c586261484270840e845f032c5c941c98006032c56f411b80062b9c10b8bd0812f025c12e825b1781025e2008bd2800f11447a9845308663cac04d8007086611447a9809b0cfa1b7435480ab04da025c4a68b72812f18042fa82f1086611447a9809b0cfa1b74354867b0dc21a442298003012e0c4c08d821703ea2b9208dc009038a052c5e284e1178d02663c785ba812f000c10b8af0800f19ec370869117a62f645ba8bdb09c22cea001c11b07fe000c17380071e1a2b3a003c1c90236000c1738f8707fe2b3c79789bf1e1a08f2001c22f078a046c0038b7316ee3be400383ff012e026408d80030c7a26fc5ba827906aa0d5c07185c50cde16fa41ac45317610ffe1ff822f878a072608d81c9045d0ffe08d83ff05b6001c5bc43ff818e0ffc31e811b000609441aa800716e6095441a8b7687ff0f140038b7717022dcc21a8007170201d408d80570136280433e8f1916e90f1608d8007000618f4135883506a9046e003811b16f508f6229864e823718ec08d8e89000e2dfc08d81c9000e08f47cc8ede847b112c1e241c98c763a24003844d1dbe0e2c5be83d516fd046e0e48a8f03923eb408d83ff000e000c5c389bf16ee2e045bf8b7300ea110411e8f63050908f6062807900ae08f2547cf87137d27f65f48bcf0b262fc21a1c34313950ffe00383df1709072608d83ff0c9e046c1ff8b5f000e000c31d8b8116e6144c0038b5916ea01d45bb80c500ae0a140e48b828d1f3e9c3478bce8cdf11441ed8b7e8237001c5bd866f000618ec289811b078926fe0038edc8cdf0f6c08d80b70156001c154863b0c7a2dfc5c38e890476399a1fcc4fd14e90f160038b870ca22e0a08dc00716f60ffc1fc800700061a2c4df866f17620f147b1811a8cdf09b433785be878b09b41ff85c30ab2031c003800300ae2ec47b183c5050a2dcc1308fba937f09b42df83bf0cde2ec2345c63b0c7e01dc03d8b0b085a2c945c0466f80060a6c768440184c22eea1fcc00716f60ffc00383db07f215bc5bf43f984da031c1ff85c30ab2100412e8225000e0aa402b863b0c7e18f45d88e8907f201dc5b98b81085a10d41fb877d06863eea1fcc63b018e0ffc5d88e8900ca0f6c13685bf0802097403980070006015c5e480b9050a046c06c809b0cf21b7c36883f90b8a031c00382a907ee39ac1f88c330a2e2e72200c26d078a2daa1ffc45107b6309a1fcc00717010a160c28b82800f031c003426997822cc431d85fd0bea15ec60585651551038e02b89fc801b0d644ce400b9e7e2fc2003c007086e10ec21a811b16ae3b52003c00d001608bc006863f0016175c1ed80070006)))) (q (q (q (ReplayFast.packedGroup 6 0x19ec0e4809a8017001c005820d028507de06580c11619050e0018af907b22c0a0a0c20d15e1025e1068afa801711442b740078c7e001c0058b7b17022ddc5af80750282025c21a80cd045a175c5bc8b8716e6016c0018add0bfa17d410a8b710ae62e140e0855d06862d4204bc14100162e0403a800716f62e0c04b8651170d025e5c1843916f60a145b9805b16be2ddc0018add0c7e033404b8b79042a2dc42ed81c116a2103c2ac80b30b75025e5bd828516ee016c5c1894d0cf21b7c35b80cd06ae025c147414180162dcc02d8b8100ea001c5bd8b5f16ee0aa431e8b6f02ee03240a081431dba2e1c03c8441013619e436f86b71f3e16a4155414381922dec1ac8b7300b6050c21e8b7f0d1a3d8a0a1c075047603240bb805b1dc10506003800b16f619041bc8b7316be2ddc5b780c9170201d40bb805b170610e404d86790dbe1b441ac8b8316de03245c082a90c76148428b89ef07ee39ac04bc5cd1709002e003863f00e2002c6068bc117ca025c0a18b311e4a07dc0c585d7019a050413d8bf282832cc45e085fd0bea3d8c2bd8c0b16ba15940a089ca84f7000c5788215175a070412a805b1dfe2d420fbc1f70287050c116c18b1691050e5e080710286303c21f8bf317ca000c5788215175a070412a805b0c7e03345a88559045a09cc118422d97ca03345d68bd304823b8c2e68c12812f002c0038c0d1726025c7928b3117ca03240b98bc104aa016c0388c130aba3db20fbcc0f09c22cc45f285fd0bea18fc2ea8573182617241c3409797e62f945c980c91782095402d800315e218f404b8453042a2eb40e0822d0b8a1af405380b30b8615640fb86a50dbe1adc14582411f6908b6229863b045908ee229863b0b8a08b62df80b30a25025e5c9817300e22f94064805b04aa303c21f809b0cfe1b6c36a84e10b4e145c77d8504801701c4003800302fa2d7c04b800b04f6062c1168afb178a2fa4617805b087603342e5809b0cf21b7c35b840f11062fa2116c007001609ec0c5823b000608b42078ae4845b001c04b800b04f618fc2eb823b0316138c188822d0bfa17d42b98f631eb20a52116c5fd0bea15cc116431186222f8a271c003160a103e06a805f036a3d3c03643118c7e175c00185ed0bfa17d45758bbd042a2ea42b9855117de15742e389cb158a0e1c188864d0a7a0ffe27185e8862b000c31e8ae70626164c47d428d889e15ea13dc0971de609ec0058097000e0a344da8651178e17f42fa863f0baa15cc61985c90aba280c14ac33d13950a365af817d00e2000c30085f5160a2f2c61a805f00b61384337821505f22ee40c38e71038205340fa86ad0dae1a5c146814684f7001c11dc641138908ce12380bf1dc905c612088f88017025c30085f5001605c435788f5185505c600586010bea23d40038097046605c44da42338c82001c1bc809704760c4c119827b173e1a045cd427b86b226d2119c63b0c7a26744cf84e10b2630d2005c007012e18ec00582330d5e2db4615423397d22e641ac8c2f0c820de431f863d17b20c4c4cf80e58b56175c4d0400b800e025c31d80e500162db40b8c007012e0ffc11981711e1d08ce5cf8651173505c60b880c90882016c0be8071102d05c6064805b16be05f40388c351f3a026c337867d0dba1aa410a81f503822ee2005cb5f02fa01c431d8bbd00162fc43288beb02e2144a0fcc05b03ed05c602d8b8f00f218f405b844f047e2f9c0df80cb03f10396320800706f2025c5af817d00e217f42fa863f04f60a54072814900be05c403b80cf0172113c2eb8f530af60c54189868b0cf61b8434886b1046600240e2814b038e2f2a119c63d0466164c5cf8359120a268218acbe1171a0d64116c5cb140505c600380970c820de414a863d02d605c42078007012e19041bc829502d605c418986c9038a016c5af817d00e208b4370867b062908b618980710d62071c1168243165d05c631d863d17c22e3458b835902a222ac450822f115d0526001863d160a2b9c56f859306263b02072c007012e19041bc823b02e200345af814901ca2f1a14acb5f0c7618f44fe8bbd179e3e245f8878d137a19440e38beb0dc21a9c7b186d917cd025e31e809700f2397a04bc097016a02cc14a85be91eb063c17c440f971623d45894295800e0a5211dc641000e0de411d4097800e2d7c0be80710006025c57d8bc517b2016c0e283131216103c47b494d819a3b6247bcbd917d218fc31e8b27048602fc11686b10dc219ec04d842d08ae23da485cbd906262fa4320863b06f22e641ac8b450f1f18ec31e899d133630aa1e2c67f013505c6320863d02d605c418983c50d9213845cd88f516511b2631d863d133a23e41ac824316190f1631d863d171e2c6c5f5815109c222920b8c63b179e2c5c5c68bdb02a20d6427088aa801b000c31d863d15ce2bac56f8bb70626003204bc007012e05c45dd8313078a103c5de8bbb0c7e18f42168b130832090c47b43c582e22eec1898007177a190431d863d06f22e2c1ac899d09c22d145e34171800e025c0b88b4907891a2e21a8f64878b0f14207c0411cd10f1631f842d078a0c4c207863b0c7a2c6c59484e111f2198410a866f8c0217d4178440f8c7618f420c88f7134a090c2708bea878b18ec30085f5179e2c5c5ed84e10832242c330821505e105c6003809716be) (ReplayFast.packedGroup 6 0x19ea33fc02b1cf519f60d080850ce61a7231ac4530c6919ee13c8e6c8cf3113c14a4677893619d232fc65f034119be1c4844f1cf51996151831689c700cc2714663871239ea330c3890769197630586488b9309542ae85c91d0607e2326c4991e1518d613c85c08bdb012404645c7839e07c22dbc4510712050a2d7c04b0b2303440b1808c8adf00a407682d303e111060908f03088115862db80688aaf0e241dc4555871e0e3430444e380d23bf422041e183c2138c359454f84aa00ee05f803b048e153a2a9c0e7024d1546235839d09050bde228829483eb19b40fa42ef85de17ec17b454f80de1ae204bc06f012d08ce03782328a7b016c5a840e384aa038a282c2571f3d13d61308b4089e718f4746406d82ea01b2278c25b1ed513be1f78e7c80d3015c034414580e205120fac05b03e9021e0378086828f01c40a3414b80e2052a041c06f01050f0e02e83c283f7016c0fd412380b2048a08fc059023d0fee03a83fa810b01bc04244e38dba1a8a24dc6dd0d0d126636f8946892f1b14369425d8dc20972007c665001d1256331800e84bb1974007419f8186015c0cf417d862605f412e83448243016c090444181c2016478a443f80f23a6221ec0791d35102e03d840a812b01dc04a409180ee0242208c60d0aa10b5630882d485af184416b440d80f61032207c07b082108de03c8236847301e411c440180f23972192c63d06490ff63078496879b18ec27743cb8c7613c21e4c63b09e5023e03b808e812701dc049412780c2049a1e3c60d0a9d0e1e3068556870b18342a943798c1a15521a1c60f09350cae3078494864f183c24c42d38c220b4a16cc61105b10b4630882d0864718f419543158c7a0c9a188c63d06450aae31d84f4853b01941e4429580ca0f2a005c3f50015000e00185608517188431942878c2239da142c3911ce909ee0238e6884d7000c57e423f80062be211ec00315e908ee0018aea8463000c573422f80062b62116c0031605082e2d18648833f067c03441fd818a0a1a0fbc6490b460c1c0f841c981a2023603b808c838f071c0a8814f19a9071e67c81531a9505c602f80cf0b2105260c5851b036d050e03283cc8283062c289413d9cfe1442072c6d70d85026e35486dd0d7d02660c08b388017001c77c813d0c7a001c13585f50c02002c17a818d06aa3c3432085fd01ca05ac04d82a901323d8c41a857b169e0a6431d8143028204fc59988e4828318f476d4099855218f4135818d06aa09ac31d85fd0bea0a6410980990ae62d3c0a084e102870e1c2d68aa882832f1c5ed8b29176630cc12d82450aba3daa072c0070bea180417a8f0d000e063414e409b800e17d4300800b05ea063478686410c7617f431f816b01363d8c41a857b169e3b742c98bbb171a2c5c5eb81510aca23441fb842d1169026e0038f0d0c7a18fc04d8b6f17062dd4585842d0a42145c20c89a70456243204dc0071e1a18f413585f50c02002c17a818d06aa026c05580e5171a164c1e38b4e81cb19040b5863b0c7a039427087290f0a05442d78b1681cb2f6c0728b288137001c7868385027a035c2fa860100160bd40c68ecf04d601d405c843302822e2c5cd8b8d161a016c12d84e10b262d3c22881f7172e026c20c83830d060fec36286ce8283001c31e826b0bea180400582f5031a0d542fe8141053202642b98b4f0b560e1a0a0c26b1e1a0e142708bc71652016c05e8688827b002c00640e582a23c2438c400b842e002c003863d04d60d9c1aa819104fa0cec001863b176e0d6c4f9400b800e3be4003863d04d60d9c1aa80a71e1a0b74567821700062b94573825b0b26002c582409784aa02fc77382430ced01b606e8129023d00360018aee801701d402d80030c7a09b40e48435013619f436e86a9001607f40df81c5047e2b9a005c26d000615642e184511606157c57c40078006001c0058add041e2de2005c0070006003400580071f0e18fc036809706260394107820917f605042ed823d028618fc2ed818b0bea17f47b18571180e04f44e541438c7a2fbc4fe8bf10b8e273a0a0c3130c7618f45f18c0109c223e41208baa81cb025c189806d000e3e1c00180e50282050c1038aee8287000c575863b0c7a05c45714141800608f45db40e580062bac57d863f160a175c18a4097800e3e1c0018ae7041e2f42036c007041a000c1058aee8017002c0038003001b2bc41078bf2801719040058379000e3e1c31f863d001a2fa45cc8bd906b20c4c4cf878f047a0394617400d812e001c005864106f200347c3806302920c4c0a0843500da001c7c3800b0c820de404b8149062618ec31f863d085a050c3c1878d07ee1dea0a1c641000e3e1c0058379001a08242f6820f0bea18d404b8149062605f43478f2b0406050a036c0cf00d9050e2fe85ed0c7e1544216840116ca050a0a4c63f0bae18ec31e8bcf17c22e341ac85cb140e27d411789a08287050c0a48b8f017e2c320a4c0c9017a2c6a0a1c09b0cf21b7c3388143171e2ea458d81510076091404141438cc23b8a0a0c63b0c7e18f402180411e9e011c583842f114a229c1fb88a2812f001c13b800b0c7e080c118400d9f0e000c575800d047a0522005c007000605040038003012e002c0038f871e5608340be8f8707fa000c31d863d160a2b9c2208593062626f43c681c70dc2)) (q (ReplayFast.packedGroup 6 0x392a5e3cc4f07e235ca5e2c52f08212e3600e8011022a04442bcc611171915d62bc85f70ae92efe056809f037519de0aa8676976f2efc1f883ef176e046403284db1c952f0e2f385e109452f0630a8652977f04645df84c909621f625dfc065176e017c5deccad0232136a5ddc1c117092ede08c8bb69773008400885a10b3e0eda5dbc05f07b20f6c1eb84db19752ece19e8eb4975f02c40108bae9763077c2a44677810a19dc07f4baf8b4210325d6c06500be32541ec8c9c97570c147534ba980ca018402f8c6107b231625d2c06500be31c41ec8c6e973f0cc40b44b9d8a52150a5cdc1950a312e6630e86568f970f6c1ec8cbc8e071c0c25c84cb0f951c0e38184b10df92e5e2df8578972b186c2d68652826332640988c54972702b404f81bb066a06da5c8cc9b1b1a04ac6b64119860a04625c7c32f0c912e3619b864897171c1c1e086fc971301940318b878a5e15da5c2c2550a792e0e46484b311ad2dfe05a80a503752df605280a30b852dee1c5840a96f3037c0a9814696ef02345b9c3310c91052e270814a96e305ec070812296df01640c18f1e96db0e643044b6b836614825b3c3f507952d9618083768e5b0cb43964b6387ea165a5b0c0611e792d7e040815c96bb18f4196864896b3162476344878742121c2f1854696af0e845aac52b0a852d4e1cf8b518b1a150a5a7c18913412d2659c85e30b2d2d1e5a782790b752d1630a86289683191c0b581690092024259dc52f078d1dee20883c700a61dea47cc8f905892ce627d84e4966b14b42cb4b33809a0252598c4c90c592cbe6fb8d110486383a596c0f915d52ca61238d02964b01ec1e54b1f84b6126258dc4c70e192c4e1d185429623167c3244b0d83be196a585c1eb08212c266a38d3702a23332583c5a115fd1f3e72c87ce95f30cd403b8af8960b03cc0b64b039a8605446624aff80f601dc2164afd8a56151257dc22b159f01e45678afb02a2054c6a24afb959e01dc03c8cc9029e33ca57cc1b102d52bd625f883495e30fdc2cb4aef80f62b7237dcaef15e21bb407e86fa95e303e407b875e95df1b9c38d80fb0e492bae23484af09092b9e11583f71b892b96295822b07ee1672571c0fb09092b7e03b816a95bb11cc1e44acf80ee01e46728d9902aa34ca547cacf151e35240a98cf6959f2b3c6ce4adb80ee366c67381551a6d1b0630886c086330a8c18c4ad988d61212567cd3902aa33a2547c14f02a2333a503cd6b1b56054c6874a03809a0242500c5b11d9527f6115831693df07540eb860893ab18240eb8328939f108432449cb81b2062c05c49c984ce3a2a4e2c37306d2384a4dfc045037926f629585469373268419449b585060d6a4d3c25504b235724d2c17b01c205124d0c07904e202e24cfc0dd01c233024cec1c3048a3dd24cdc535129b18943044947814a028c2df490d88922432409c2ad066e0b4a407c59910170cec3f6c22506211f0e2ee86528e5b0d1c18a470988d212a424246cf8a52151208cc6231d4d044e08c8015022513a62d58654863713a4396807100de05640ca831b101614943f6431b80de13a4396807102b2056c18d87090fd90c6e274872d0636204c26886cf0f85202e274872d00e201bc384815889d30c6c40984e90fc3188c31946d18736120a362c603078d13a636287e100e201d436884e90fd91b4618d88130d8a1f84038807509a21b423c5c50708191da6239832a8d8b1b140388073066e0cc43b485630f151b1631d831b1026182c405880f0d8a1922384c1990e1124361c8814286170c2c31c43bd8b3e176a1d9c3b300320ef2485c5fd0c91241602684230ef70e2c1da46cf81f21c2218dc31b0d9e1f0c45084a70ef60ff247dc47307f91b3e30a86cf0c5923e62f2854291ef0abc19448f588e60c9a468c3ab064d22ae14c85d4902f185436d47d38c0610441e38053071a0ed23c7c1e5005d1b3e25687d28d830ccc32444eb855a0b5218ec3ab06f10c6e18d87e101e601c403a806f0d8213ac0ad87c30bce205c396431b8636202c367431b91561e3c3f680f300e201bc0ad872d06361e2c18e8eb509ee0f32405c07500e6202a45ac4a70a3922be2c4862a915703cc23384730f861f4c25684849017202c3d1c5ab0b350c7619d863b06620c942f98648863701c4039831d06360a8c19d833d0ed21e8c17d8337114f06c41bb478f8f1e2282452c533005d228e32385d289d313ec274477b80e201d423384730ef5228630a862c91070a641be4835890a177c316481782160b143b447f98a6614c4017478f89661f4a3c6ceb909051e0e23982aa8ef713ac3f046e18c3218b236fc5210dbb06bc0d480b88db7129c31646d9832a148236bc10b05ad1b56141824a8da703f40ad46d18d821f0a367c6c5101d1b2603a80730d851b1603a80730b3e1fe440586c38a561672360c46b09d51afe32384288d7b0dfc209838b08611ace01c8059017a1acc03686b996aa19c2359c15501051ac667c841d1b751abe30481cf005e14c40f846ad8302047a354c60f0c911a9e0c681268ba3174414f46a5808606f21cac5a1053d0e4e1ca83930c111a8e19b82d08d2f15541da437186e21922348c1630c911a3e737851c8d1b1b040be468b855a0b42344c66b087212621b6c36d0c911a1e1aa83310d011a0e2d086488d030ad4194467b8322) (ReplayFast.packedGroup 6 0x11cc1e641838c121554091c537005d04760e9843e818f16e405b85ba810f01340464065895e12d425d8a5e807b00f45d483db00c900f603283db007a2fca02ac46b090500f603282cd004200440438129007a0edc5c68b8a807b0b34043812908b61b8c065817500ca0f641ed8be3175a018c02f8415018e311c63e8423084e32dc08e8c8f00aa00f41088c76823b04a412a811c80ab01941c1805f07b60f640318c7d059a04a411686e301ba2eb402a8c8f06da08443788c770382125473c86ad06b5031e01c867c810f01941ec83db175a021c0638ba5013e017c0088b9302460244623412387e62f8c02f8649084e311a063c08700ca0f641ed8be3175a017c0fe83f30246311c063842703621282091c06507b20f6c02f8459188d021e03283db17a20b3406e8bad0072048c0438ba50a36030403783d9086e0f6c057806300be015400f823918fa32dc64487cb0706096c12e81831f19021e5f180210022007c0fe83f3177e2e4c1b98649047e0edc20a81f701820f641ed806300be31f4647808718ed08fe06083d907b6018c02f854d18fa32dc6478c770832021a0fec3db1749048e0fe8123004202c476f806517c619241ed8b93174907f6058802108421032091c2cd00ca2eb45e880c100720f6c5f180dd0162017c0108ba50a361f2c24f81230819021e0e0825503fa021a091c02101623b7c20a80ad013e017c28d89cf06de06d40a680850cea3cd45b88123030631aa08ec0cb02ea10dc06e805516b5026618f8e8a80cb04740328bd901322f9c08e4099859a047404c826283fb07d433a40c7813e00440464099847e110409586e301320da45df851b07e204ac032806300aa37a470a8e4d04aa031c0fe81830d110266220806500c60fc46f48e151c720954063809888830194030844088cb0a0c1b0423f89ea119411f44f586e6019427a856187ca2f5a27ac0af013e2ee414f43958422104211fc39506e6019402f823f015e02b404f801f036a1924198823704220fc403280611b26374c7018d1702560914374439586e6019402f823f08b20e5423284a0872b02bc04f8394894302b404f8691036911960328be3184a0fae1f58c1688b3027c008809084c70474131806507e236f2220c3f11b25098e22d811d07e2110416680c3006a098c22c445b8a2a2eda22cc06500c2364a220c2cd023a0fc40a780651b5d098e0ba865e8343158434f411d80ca017c1668c95023a098c63787030a2a017c032806118b204a40d0428182aa0a0212ec073038a0972140c0bd0109098e1318bbf00be01940308c5906d232840318c7b06e63234066828109ea31a2140cb9300be019457b823f08b210d422d8cab0fe62ebc324426380be01940308c5901ba098c656851b195e060c23286e50fb22fcc1408c8d196216342c3858f0f9a1f443ea82110a5e2ee4208428180be01940308c59030610e40318c7b04aa0334140426380be01940308c59025a1bf208ec05f00ca04742778cac82c700e40a980fe823b017c0328703059a018462c8c9515ee08fc2208129023a31bc28d8caf0872058c324843900c6019402f8c7b015e027c25085b304aa09841318c8d138a174465945b38c62018c032805f18f602bc02a801f1e9a19b409085b28c6302bc032805f003e01cc2d9c23919091286057809f00ca017c00880c1019a311464680910b420dcc14f416380c6019402f8c7b015e02b404f8055003e0dbc0da81630662311411b806f018216cc642446580be019428d8caf0872018c63d8af7047e02bc056809f00aa0084008801f09a22fcc5e983b50c9210541b781b5029a058c1988c45046e01bc01c80c1010a321458f86708883129c02f80650e0614540318c7b00c2316464a80af015a027c02a80210022007c3718c090a3632bc0c184a10872110431884d119622fcc37a86f9077210541b78b89036a1c1c0b183310b0a311411b80c1190a096c232444180c6019402f8c7b00c2316464a8af7047e02bc056809f003e1c4c387864906de06d4198823718d21104642470f80ca017c5de8ca51d7a2ee43874c09859a017c03287030a2a31bc0d0c0cb03411be602f806515ee08fc5f98bd30c91068602f806500c231640ba80550df2068434f8f3500d91be6032805f029e31a233ec1550cf91bd637c806500be008400886f5076a0e746524bf98c060c9a5f0c3ab0d8a0c9a5dec39b17e51c0e02f80650e062ef2166cbe1059a2fce032805f17e632941f18cb097e7017c1e783d919512fc627b85208cbf04bc32f806897c30f945f04087848e021a5f0c3db059a01945eb4bc78b3e2cea5c6c62517110b365d68bd1004200740088bc709262f841dc8115059a10442fe8b8c978f2f1c02f83db0cd30f6462844658cd211925e3c06500be2f1c032805f047e2e345e84bcf8b5a159a5d6cbcf07b62eb25e7c05f00ca2f6464a43f3816202bc0108edf1dd2001a1f4c3e91c7e0fcc72043e987d22f3a1eec3d507be0f747224bd180ca017c2778bd107b62f9a5e8c06500be2f425f7c1c50a792fae0ef82c897d3096c7b44be780ca2f225f2ccad194e0f4c65d4be380420044307860d07712e362498b8d17c3124c5e94bdf856a0c925edc0ad0a252f661f88e2697af0fc47204bd3804200441dc85a307692f467428cba979f0fac7254bcb8bc20b125e4c3ef07e2))) (q (q (ReplayFast.packedGroup 6 0x2eac4a98cb78232265a4a9c67d04fa32dc6448952996f30ac4c48521032a0d8208dc29b02352eae1fa867107ea32b44c68625196e2eac4c84cb78c4e185465b8991185626120f0c1e11ddd28365068081083e34de31683e70c5528365068a0f1dde345e2d38b929a073bbc1278cf78b4e33be13e85d8938b077c1d189c511ce33ae2a385e30a52120c47084a7051527162a385e3138a120a464cceb19d223244504ceb9166077c5f588a1090226f2674c3a30d86107c12283f299c70cc437a4b6d872e2db2489c913127a0e8c2448469125532f623383cc946328dc6288a30944f32dc07e87b70592077c5134cb7916a18b2656c52d0b62165a12fc44d1145070e0e186c283c3169c45541c387463bbc12f841f07e6020403f81c303c22672647c3f50ce3318477744a1894213d43388c8e99370f342f88648991f0cc45d24c8d9856235a644c32d056a0d1c19245b98c4a16e263ec0f310691bf637e8238988f0204126495d879a0e5c62344a1805200ac25048f191e2263c4ae83a318f7020420f4c339866292a5a4cb49106931de101857698e3076c1c34c6f81fa1b3a635c27d06bd31862d385d298b316c47774c518516129c3724c47881a311622685d28e1f1c3c1bc4c399a8235340a88cda986b11e41e648c9895a2322367c6cf091130ce25384b30a3a2972617c4a70fc130b623483a3090530ae25f88a0985318f415a899a984f13f428c4391872211242064c23889a170a4f3cf2913cd308613c85d6983f12e44424c1b837a087260cc07b1cae0cac1fe838b182b040c0174c1389fe1392607c61d09fe195a5f1c07b17c600ba606c4cf10ed302e22685d897c70e2c5f14c0986020bba5f9c1b50a412f9e25b8a8097c7043c1934bd9875a10c25ebc0b708252f4e27f897694fb12b425f8a7c97a303cc2424bc990e62ef630a84c70c592e2e0108b8a977309f41b04bb78966291a5d6c2250d852ea62568a7c8d132664344898a974b04540b64b93840615d25c6c02b003204525c5c0b108252e261cc841296ef11a453c4b7181fa3c5a4e7c399139d1bf613386fc969312fc58fc4ad15012bd62558a9695d70cec32a4a7f8b5a3b12534c4f90a31273e1c583c6938b12b446548e584c62ac2446c263155d1a263448982900314bc400488b89ca13fc5404819833605722a1c5290afa150a400c6210ae11ff647280fd14d91fce2d585b114d11fae27d84fd1485098e2358b3884bb098c12e47d989fe29fa36fc2710dbd1f5619e86548dc312cc37047d18782159a3e6c33d138d1f2e0e683788f7f0cf479447b781fa2bd23d9c4ad0dc11ec63d18acc8ee33ca44bb476d8916120c07e846911951d962f282c48ea316b4765474d875e10c23a0c1db05911c4e07e82c48e1f149c2ce470781fa0b22381c6170c591bf613985d48c67135431946e98966214a372c4850d9f179c16246c984e616fa2b7c63d16ed0fa6073856e812f016c04b40e3818a038a0b1c0df02c50f761ee83e88d1316ac5a4414b82fe052a33ec5a10bb514160648504850300e41404187830e049a200c57d0d9d01b602c806c813309c404c426f84de100233ac5a10ce219d405280910df2006420746758b4219c437c837e8ce31b8c27a80908a2f012c0f8431b8a2e01c40378075063633b232fc37f081a11cc1c5832686370c6c28b806f00e601c467244f5802e0064250c239016e103218dc4a10cbe047434484f5082a19c405b8273081a0e4418d4671823a13d420a8239005a10342268449063701d403985750d5a0c6a28bc4a10cbe19f434484f5082a19c433a86e901a21484069868900ea01cc2cf86e51c1236d428b86c90fd51b96051811d0472073437246e989ea01c403a80731b5210540488017023a08e4133841501220104025821c8ce3128432f867d09ea105433880a506fe10341cb83cc8ce31a2427a84151406024400b801900961ba420680b7047219c433a46f98c8e1bd61e68607065119c627a807100e6167c37a8da10ce20e743df467183be19c237ac07500de107a344c06f00e61a22378c07100e6158a374c019009223d420746e38146029411c802d081919f632f84a100de01cc33e868990321d342cf85bb0ff919f6344867d00e201d40398da88cfb1a24250865f0cfa047437180a30472073414d86e580e201d40378ced019e0872371c4a10d121b8c037807500e233b2371c11d09ea105404880170082012c11c826704391a2625084f5082a191c038807308961034016801907160e641c886891b4a0f3c6d346ad8a5a1672344c07100de04747c08239014609c41398091064a33bc6758ce30bf615942bd831a8cfb13d420a86758ea2169403a806f00e6093420f859d03b60e6c29383848cbf197c250467187461d0232fc45f09e918c607982c88ba306c429044f580ea01cc27a859f0b461ecc3d187b689eb13d43d885a110021ff403a80730f4513d627a807300de16ee0ef824c8b730ad417845b381f62baa27ac6c90e9913be30e8652894312843b8859f0eda1b243b244a180ea01cc3d1876c88b7188475644598c422eaa220c6050aed10fe30382f4884f0abc197832487e70e8c4de436d8c4a0a721b4c4ff04d10c7e2c585850b1e2b1a166c3db0ac1098e11f8e8484bb08fc2778cba847f0f6c5e441fd94d60e8c51d41f79116223c1d1888c83a7) (ReplayFast.packedGroup 6 0xc6a237c1df15f90c6e20986bd0c920c6c290446d8bd617bc2b843958c66308a18dc0190b210786150832883870fd433881c283bb228c34041c380fe0fd40e181cb939e311420941c392fe11ac27284ff12e901fe03f81cb0b42167c32386f90386078450888c31242020453081df03ba09320f0c1cb0b421be403f81e10b3e22fc1fa8eef063616c4460431b8b3e22fc1fa846d1ddd07860f081c3039601fc2cf83f506360e540ef841f0b42046450a43958b3e0fd4777839508db169c391431b823229920f0c07f039616842cf81e10635107e0408d0283c307841c883f50c2a18ac2bf8a0c8637167c2d081e107220fd47778d17072907861c883f5123a18546568a0c8387072c2d086f900fe23b44ab88970102167c4b485a112ae0fd41cf841e80ff072c2d0859f07ea1be403f81c311ba227444989c5116d070e2d0859f038623c407e8beb01fa244a0e1ca33131e24f404080fd02ba2a240ca870903c101fe1fa807f08da33a40e5859f0b421be418d81c300fe2d241fa88c8863711b40e1807f0396168437c86750636191c04080fd186a0fd4369815d079a1bd40b980cb072e089408e84f5081a1ab4125824d022e10cc5dd8cc688db01fc0e181cb0b421be4236859f0b4222cc0ef82c901f6208a236c1c300fe072c2d0859f1b1a03f41fa8cad14621854513407f80fe072c32383f50d86077611286f480ff072c2d086f9038601fc2cf888f01fa2ea4628893e80ff0c6c1fa86e3111201fc656889080ff0e8c18783f501fa107c03f83a31dde1b0c2da85b10e920fcc24481dd133a11b42378f4286070ad439683470c460c0c08e82f09113168462c89108dc7167c656893a8387070c0e585a1056a2ebc32387230dea0c9422686e306a626820e1c8bd0396168437c81cb07ea0c3c2cf85a1111223bc0e188ea92b713f432946f989421be245ec1cb0b42167c1fa88bd07ea072c4ad83f51669256e2d0859f0b6222f64ad8ce913191c8e2d083911725101e25b862c83c3148455a41cf8536176a0e5c95d186a073c0f089630f1a072c4628487102e22f20e5c723080a101c03d88a50ba6176c3198eeb0b8610c42978621075e00bc0e586630aed258e0f081cf07ea2e944618671117d231e29685b10fa1078646381e092a313f452548c780f6257461a8407007a22940a685db1dd6231c21843e786c20f9c12748a5870e10441d788a4923f0c442ec833b1d65121e30a8b3083c3073c0f081190a3a129c1fa8963114219c453241e1823207821f3c15505910e5648e8c59123d07861fa895d039e0e541f383f503c2261c4a883f5090e30ca4c3c8a112a334e44f248ff85320dd2243c48703be3bbc4de85a7073636742ec4487975a27820f0c91d1242078447f43e787ea073c1ca8d3912a10e561ca848707ce30cc53743e7890e261c6358a6503be2bf41f389bc98d7185431584c9169f163452d4987924a246c2598916890f121c4b1c8a114dd121e24388a114ca077c57e83e31379121e4508924872b25ac4b4896712de066c77783950966258a1cac5a70a32194463585d8839f121c1ca81ce8c673e2c2ed41cf8c66073a3c7c5d31f2e176a0e7c95d090e1e340e7878f098622823c7c3f511ce32b4471852f078e0e6c74988cc872b0e5428e478d866230d42028ce3079a180c30384f3064a0de41388423075e08e40b58089003e2d3a3b1c3c7070e0cc430284f2839f073c28e8487072b13642ed83cd0bf2180c1ca8ea68517189417a41cf839e1e3c243828b0c660fd45608cad157a134c5e2828519d50a2e07e84bd051518ce3118632851732f424241cf8c7a25743c7807b186a121c306840707ea1e344c589890ec632b44c38bc50516188459d84a707360ebc241802f08ce073a3c6c4bd196e053420283f50ba6176c2d3826d0b2e170c2f18bc51dd61e32638c4850916179c1cd8c71058d1e3e3c780fd098620d23c7c07b12ba30d4243840718561d8c2618b450b0e261c5e281ed0f1d33ae2ed821304b9231e1d7878e90bb14bc3dbc62518ed121e3db88c719d62e9428e84a707ea2d24338889d1126077c42e84869a732d742f883cc99d7231c3db895d0c7a34e46c98ceb066219741e68a9719362b02675c89d1126239c0ef8ceb073619f46cec43104fa01f41274d938c7a2b2c46e83310cb934e646387b7191e34e26b9c98b1e5225ea69cc63d16920cc432e83cd151a2adc64dc6070c3a13f4646c32518fb0cec32b4b498232237a463c7b712ba1014463881716912eb614c867c969330d45d6833119c60f34303832504e208e400b801f01122d3c0b480f316912eb661588d8918f1edc4ae88c7102f205c28e4ba58c7a2e92463c40507ea31f44638bad19c5231e45084ad097e231a63ecc35191a338c1e6860714fa0cc419282710472005c00f8089169e31f40b44ba58662326a4a9c0d30bb102260448ba48f6f25744a98d390f6e35346b98d8d83be1c1a6b9c119129135b65608d5d8e122a5a6a6c11915951ede07e87b7106a129c256851d15013526218807d02b934e64ae89531a720fd43388d49191204644ff4d49856a0fd46a480fd05920b142f2859d044a09041ad8d4b86760c8a6a4c119127d34e64ae895301fa34e46a2c2c9058a179c2f084890a8218aa69cc95d12a62ea607e8ba9175722d441a4ba981fa1edc5d4883492a7)) (q (ReplayFast.packedGroup 6 0x292a472c52f07091e3648188bd19c612842d1878c917b0c6c48188bd1276254c1bf844d1d120fd444688eb11ca20042ca48eb94de20044754953917a168c1fa8b3b111a165647582630b2923ae52a88eb14cd22364468a6c927b163c763493b890e22f2481c1d3120524c627e88ca923f091c164491d957e2d6455a491388c22882481c31b117a240c2318aae92070fd459c847108c62a52477c61b0b5a256a475c4fb1729234e2308a3e8b2b2aa430d85ad0b2a194a45ec3f511672a7c540889388e2304a445c58f0b1a2b2241ac6050a66227240bc6190c5513961d583d18b460f1a18dc07b00fe22f45c583d10636072c45e898907ea222c4c0431b917a13942078019005a072c44d81f111260dfc2078397073222cc052801901220e2c7448835156225245658a3f03be0c6c27d8816916720d4560489389ca22f4459488b9ca625da272c07f117a1392412c8e71196396441247cb89b60caa0e5c8bd00fe072c272888a8ba3077c44944e59716183c2d084f5188a104c016802b00320e5c5f141cb80fe01ec45e8b8b03960f46272837f081e02dc05a802d005600641cb85d107a22f8a272c74909c914de31285370c11072e0e583f50f95192e02480d30119077627f84fb1509072e0ee88bd07ea072c5538ab71ca62a320eec8bd0c960772467c331056a2272456c08b17b12276194832504e208e2325c3f500fe1d2432588bd09ca072c44e87cb8d86089477782b50b4e1f2a44ec97f130a394c4ba464b917a01fc44e864a8ba317445f1489d8e92103c016838b072e00645c5889d11d6306244ec749081e00b41cb801900562e2c5f147498c1e16845ae43d1866208e41e8464b917a22cc447807f117a192c272c5a10c1e13d4272464b80fe1d2445e864b113a0cc41fa88ad13e227e427d8eb506762ce42f188d3062922b62d083ab0c2a23ea44ec1cb1159192e45e8749113a01fc30a88cf0c2a0cc42d083ab0c96273c20988ef089a181c48f48fb8d8a23ba44ec1cb1139192e4e78bd70c9523be36d832a91a708942ce4749917a1d24459c40f07160e5c476807e8f97228c1944749829a22f4272807f11a622f41fa8eef0b4e14ac2ce8225029a1d243e588ef11660e6c5a848b38b4222cc21848ef87ea119c4778b390676279a459c3270092254c04647cb9166240a3a4c3f51dde169c295859d044a1f2c3a448f186760c52477c607064523b619588eb864e129c07988be91bb2c7421848d3917a234a46bc19b06c1234e46981dd881e00b41bf80b7047211340ee48d3829a13940e58615119f121c606862c89cb168429084e5112f02d444b4893858e224c2a348c988e60cac47d838b00a20eda460c53303ca104245fcbcb0c5922f60e9807e916b0e6c4de48b38b1a11ba44ecb831141225e0528bf291270e6c07983268dc7129c1954183995a2af208bc625030501fe03f81cb112e168403f8893022e1b8c530896b14de24840ef86150586179469b8546912f01fc20788971137167c4e74897822e1b8c03f840f07320e5c530888f106a29ba447c58d1d8d1b8e44786e300fe1684449cc451112104a448c59f0ba5223e03f86e31117103c444c397073220d6305863d056a188c304464b8c9608e240bc41d1a011d26677835a8dc701fc0e586e28e47167c4e7840e8dc71b8c03f81170e92205c1fa837f089a3bbc2d88a6b0e46174a3a4c07f022e1b8c3a488178b42323a3a4c52b1d120fd41bf844d195a2e4c5a98a0e8dc71b8c08b881714c91b8e08b807f0dc60fd43a48a5914be394c5274823856a0c8a3a4c74907ea14ac2ce8eef044a208c5a78ec69047169c27d8eb50f970cec45183148e93294445084cd10a91b8e08b8a6514b618545db862c8dbf11c452746818b42174a338c46b0b7311a453d41cb8b3e072a18dc1df1ba20f642a441e19456098c510411780fe045c2d0840f06fe02dc01682390c8e1a0208bc07f022e16e431e831a822f01fc0f085b90c16045c1fa84f511b2098c46945b980fe07842dc867108d6205c4cb851d094e2b8c442467197922ac22dcc1e100fe16e2325c5330f9516e61fa856f08d6098c445459198c2194a2b7cab118562a7a0f0c1e1022e01fc31e81cb0636182c1fa84f50ce2235c13188ce89eb18f45b941e183c201fc2908c4509cb2e2c03d84130d7a006406885910ade02342f983290dbe0c92240c0530771078603f81cb03c111fe2d8861b0ca50b0610185b883c3045c03f83f50dc611fc23582c109ea14ac77786c3044a098c27288db0c960cc40f085e8858311ac30a84810a56351416088a0890329f4450447f9d120fd423f84f51dde169c2d88b93155911fe30a87490a563514450847f058317a424082c113791d266158a9a8dc71b8c3a4826313151d26235861504c6226c4c283310a5616742f486f9844a0782371c97d1856260a33ac1df1ca90f463438ea0838703ec41a411780fe072c0a681c300fe18f433a86e3188a104c016802b003207c408b8c4508260e2c31380fd1d120fd418d8d4d0df2077c6ab8d55058e179c1e884848df324c449b8e5312551b8e07e83f50dc62ac423588e5158222d424246e381fa0fd43718bab17d61bd64988263126d1b8e5d585b48ceb0fd44c0846b17a613922dacaa504c62ad20e1c1c301fa0fd42e985a70eca165a27acab704c62a9a18dc60b188a) (q (ReplayFast.packedGroup 6 0x23b60b4816d01a20242470c017005a0ed246cc60d0a5e2532439c1ed070d1d3626288728117168c045874c9187045447044bd9186262c25e896e91871324261896690e721e425e886080c70b6c03147a38aca2e122dac0a70b691d8e20284288037006c461406380c6047415d83108dc3007c0ec82350171079e0f384bd099201964308065149d079e37084c303cd1b8652284b714bd1776012889c83cf12ac5424183824e0bba04fc09f07620ea41988183055e042c40782d703ce00f44394183813e0eac31e83310bba1edc0c187628bbb11cc0e983c908961772344c983096625c2233c52d0b52166204fc3310dc2027a1fcc44b0a21027e198868907f2119c157810b05a60c9c40782d7061211d423b81ef1cca027c5df88d888cf1a240c1863d0662119c1fc87638ec6118c22e895e8ec725f44b9895906d22622344c18311da042c3b187a30d12228441fc8f1107e12ec4b948f1899a12cc41d48ed89b60d0a475c9791cb22112470c33110020c940c481688d13265c4c1896107ee1a2246cc09102dd230e192831500f20aea444c839096a24b2439c3310576227215ec4cf096e219215dc2bb057a00ba407c07702d920060b4816d01a206ea3f6cad5050625223f3c26704711ede3068b1083070cc40c186e188e62bbc0e983c9089616d428845dd875607861c5840c830707841d581830dc21f9c3db85dd08ba0eac2318a228bbb13ec19885df07ee1fb42ee84b1075628723f6c4fb08fe118c1d58a411472287430e84710ca6128c2d383bf10011ede198863d08ce1edc22e8a248f6f13ec2ef847f07ee1edc51d47e78dc207841d581830fce11741d5846314791f9e198863d08ce117451f46e1890e060a230c52d0b62203c76541e18fda1b840c188c303c21f9c48985ab08c213be27e84ee88c3118450b47e790e629e20f0c1e10b4610bc045811900ee1f9c44448c3866218f45e38467155a2ac4364c52d0b621b2450047ed830607843fe84fb06623a5c46185df08fe0fdc3f685dd8b56194c32c85dd0d930cec36447ed947214bc1c281db0fd9230e2318a9510e70dfc79447fd8662183431e8b108dc3060c3fe88c310e61b842d58bc109fa2284469c4cd10c51b863708a7890e721cc26688a0918713ec1988eb50676230a465c625040614bc2b948c391da181c19248b7894e0d0a459c3f719591d8e2cf8762880f186420347ed89e60a8416144678b3e19720c1c7ed08ce060c55085ab14e6223630e8aeb0add22261e386030a6614c460a832688cf22241d587ed03060cc444683ab08cd22263f681830f460cc4444888d8b56223450c889389fe13ba446c5ab07ee396c3578302911328b41fb889315051e8e2d187628b2b0fdc3d182250b2a0c42233ca2d07ee119a3f6ca9f1502187427f837f0cad060e198863d0b3e19740c18aa311121edc54e46c98b320ad43f6418383c23a5c19886c90c7a167c32e818307ee28bc44487b7145122262c38ec68ffb18542cf88fa830718f42cf865d0dea060c3dbc2b50b3e13cc5e2476d8aee15cc2288e7a8deb22841f68ec68d9318f4198859f0cba143e5608be711410786198807b03c2112c28785b58166064475041e1857e07821bfc33b0add07862da837f03c1177e27d8b390bc6177c2ce86570d5f089447843f986621aba1bfc1d3056a0cc4306863d07ea19242d1837f081e02dc0168397073208e461486090622184c19d8cad0cae13ec1fc45b5863616d40f046af906a13922dac3f503a6119c1fa856f0b2b0cec18144678c1a2a846568abb0a5e18f415a86250c122a0c2338c128adf0ad4250c3310649112603e824a87cf168c1d58b3a860716ac2cb85dd0ca9078618d89030d5e078418183e71856046449d43e7926e23646c68ab4860729b449088c314c2077c1f3830316b229ba1f3c9e307230a0c1f3408980f611241c880890171098e163824d00fa2c120f0c9030d921db413184a1072e0f3418d86af12060fd444685950b6a0e8c0f0426392060cc41318c35080a0f343038325113a005c00f808906a626e2131c3f50636240c364876d0ffa1bd4131856f0f6e0c0c4f947b784c60a0c1b0819d10e51656357890307ea1bd474483f50b6a077c2a385950a4e1eda3fec331111a0f3464d8a948edb23ac19883cd1936292a364c31b0d5e240c55a891d15821b2444484a08d9324dc0ef83f511662afc364840115711b263108ce3080a0f3408e86c90c0615ca357c7fd0d5e0e6c48188b70636232c25e839b0ed9232e2318a6c916f297463788d88ffb1abc1c5890309421fbe30685a309e9128620784a119c51e3614188d68d5f1e34481831b0d5e1fbc46587fd185622dc18188d2916f22dc07e870911c211844eb48e1833605744958081143522de23088b68ffb1ff4465ca6d08c2284245ec4a9184d1fbe18d89030f1a1abc2d187ef117a18f4465832d0cba239c07e8d5c91971abc18d89030f1a22f42d187fd1676238438488cb13d6066c6a448e181fa23844988b949277239c07e8d6c8ffb1ff43848a94917b168c5368b3b14ce25445ca47ef8b461fbc25f88bd0b1e2d1245ec7fd18e11fbe49e8a6c8d5f22f418d878d120601ec52e8abf11b21abc22f8a2a8d5f168c61a893b1582168c3f7860d0c7a0ad43118431078e0e1c02586030d5d24ee07e8b1f18e123ae1fa8a551ca6) (ReplayFast.packedGroup 6 0x260c134896086db123c19882b50bba18f403f860f0c9227842688325113a0ca44be835306a2007c016822506da1e2c1a5840f08aa1f445a044558a361b7422a89198b4e25e23c5c1d30f160f2247dc2b511f524060ef892d0dd224d247dc63d0396183c1988649120216923b8c8fb05b608740ed8770920301fc19884f3113a0ca474e8017046a047414f8c1a91f72ac44eb8a9691e30e2414e48d3844226fc10d47718ee22bf43f6c58115a51f4646185208dc31b840e547718b162bf2370c2af141d11ae2358b768cbb01fc0d88331068e2d92310c3071105072e45081ca8bbf27ac16841cb856a072a2e7c5a90fa10d264a581df1331075e2ee8325113a0ca416d81d70dc1072e0e58331113a25744a941cb8692072a224c3310b690d2e54b86e91561072e644833103962a5c50486e91562173c3f6894900fe0cc444e8329046a089436f81a9089205aa0e5c63d069616842bc85cf039618f42d085790c420ffc32e85df149d197631083310dd1188603e8331126a260c0ef8329044a09322efc5a109060e6c4f345cf8b4201fc1988621003e22721a5c3310bbe0d2c31183ff0b9e1ba454c45cf8b56224c49685cf13d9188e1988a7b156618742d5865506760c4411289788b9f261c24185410b9d0d2e1988325065209c41a545df949e29c430e85df14b213fc49841cb8b4210b40e5844b0d7918861988ba5064a0ca474e85070a1226822efc07f06620c94194822504e21b7c2848a1c88f716ac449434b86a61b7a1a4c3490c46137c305833108f50d2631e83310cba1dc41a48ead0c2618841a58a77155e2aa42c583c10a522f3a1a5c34b11a6177c55548d3907e24bc2be8b5686970d2c48c48c3814a144a1a5ca57013e116c529434986620c941a4834b0dbd1dc631e83310cba1dc42b7833b06a20d4c36f88c311e2234c53b48f191e2249c49985ab1df523c64da8a7911a711a41d08482918727d44f98901107f16ac405c58b0b9d1dc6198863d0cba15bc19d835106a61b7c52b8919136a277236fc3310bba01fc44e8e9d003e02e420285070795177e1d0858116a90ffe23586de813f15f42d485ce80ff01fc1ff809f0bbe04646068ab68bbf01fc1ff809f0232228455b44878a5a16621ffc487056a01fc46143f990160d6a03fc2b500fe0fe42ef8a17153e0cc43748a8087f31dc403f83f91252396441843f98ee20ffc2ef83f911411fd630184750ed9048e29a81228ee3046403f85df142e2a8c03f811903ba2a14250861d18f91ba64788c0e8bbf1ba42ef807f0ee11ba645085de87ff1fd41ff883f0dd1215e29b802e8feb0cc44ad83ff00fe1ba43b8c9e3148a12ec42b46e991420ffa344c3a5064d0ffe03f8119131601fc08c83310bbe042c16b87f50bba27e203fc3ff00fe0cc447d43f9894e077c16489bd04c703cc50c4089860223fa03fc07f142e0ffc46988a080ff0ffc30a868900fe18b425984bf148501fe1ff86e913aa0cc41fc8325113a0ca42fc860306760d441a98017003e089408e807f114212cc25f891680ff077c30a833104c6195c2f284f709fa151432a83cb0afe16242d3807f011215ec548468987fe1ba408c87710d1222823b8c3ff0dd20cc41948225064a0cec75a84f70ee228765b386c29437077c508c2c9058603cc2f28985064d0ffe50881190dd20cc41ff84fb0652089419883250676303c32b892d0bc2098a50cc39b06850ffe4cb897b0a560ffc7294a118bbe046419883251422285e23983f88dd3283c2ef8c2b0dd1283e198895b8216256a469c4b311a527e60f481e31cae136c1fe49eb83c607a401746e98bbe1ba445045df856a177c461c119013e2adc198832506763ca454645df8232177c49c89f91316077c56089eb074226f22efcc8902320cc44618a0f129224d429585df07fe24b2507c2b5141d284619d8f2914f5283e08c89f911860cc41948225064a0cec7948a7b09f6195c2f082631ae5230e461860707f1230e4fc88c2941b1684218495d866225724fcc33113e30abc4aec4f312b927ae08c833114de0ad4194889d08c2089408e81d714d625e43128f308b9f2bf42e7824112f1033606685cb04b23b8a4f3cc8f0851278e26384ad10c91ba626686e893c3168427a49d78676303a4c3c9871ddd275619880291139271627b8656937312a461647c38f8616621ffc61d1e523de41ff833b05420c924c7c3f719d1260627c898085ff188c17f8ea6931b130407d86e4931303ec164498787ea0a0c127807d137a0e6c21549858736151a4c0c4b50a3125fe2d5897884c7077c131486389f613f4431465d8b4219724bec63d13aa22721fcc331079a0f242da83f892f314ac2cc496789ee2e6c4b348c38662230c44e496b83be0b0a23dc63d113a0ca4014802d08f627ba4a9c0170052254a4b4c39d1c86106468a496782d205ac024811492c714441e5495d85fa0a1a4adc2fd05a525660f58384884f0cec213495789fe39824a9c11511d9164630e84fd0b212546476804d02d925361c98576927b16a449dc2830b9d230e00b8029118524de07d82c4926316ac329492b91362486225840c8fcf07343f341c3898e070a41ac331106924762cf8bc4922712b450c49038b3e0e1a47dc61509f63232478c33b064920d644e801711d9027e3f7809f056a0cc441a84f3113a005c01683b50709)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x278200dc33100f2029c05486870035198648584108a3f14bc247c62504061db21dac0cf01210ec629883a9078d0a4e19a81b1110502c61c384110a620ed2008c59f0022176a00ec59f076221ca008c59f003a2f141028bc700220ea429786250ed900763fe8275003a14cc0f281ff056e076200ec29b0b3e1ff414c82930ada280c00880b107620ea413a860d003a040c249849103a224cc24781610a3e0f2427b866117b600ba330c6610d3220543dd87e91166207234cc69908fe133c3854699899e1c32330c8a10f321ddc33081db0cb519863ab87bb0fd220741fb8986891f19240b58f0d000d00762cf87fd05320a4c2b680b10536280c00883b10752198434c84a70dbe008c00e82b91116123c36e8166891f0a6c2cf8299052609f405a83551cde14840ca848f040a0844178861311420d845048a050a5a1b82247c27d0822149c450848f06c21b864fb89ed12aa268c23882a30bd11b7e0e886de8d330ff42fc86030c0e149420881a9040a08441aa82f08cc3167c30686490c761c8c370456d870e0f1c102821113ad02c63fe827505260a6c00883a9076202c40a186df0cc2124c0de825c81630ec41d480ab01621d342b680b107520ec405584db0d311b7e2e188a28d2f0bbc10284110d1f18142fb82f28cc30ec4476456d8a6607940ff81d88023167c2ed859f00220f1c2fb8605070e1ff414c8293040a084436f40118b3e00442ed45518c2a123a269c56d0c110ffe19a81b102dd008627b851e8023004426987fd07fe129c33086410aa10046008802107691546149829b0532167c306852503520d542a884110c0a17dc34b80130d1d15460d48e8f040a08440c143ff8b3e1f4c1ff83c912560f321ffc2990ffa09f445083ff1ee615423bdc4d90a491986747859f0c1a19242fe88630ef61b82269c59f0bb6198414d8a0309a519862cf8bc50a5e080c4ee81ed0cc1134e4ea81ed042608441da838909a6079c4f149e783220d524f1ce311c4a0f7c64c49d585260a642cf860d082217f430285f70d2e01442e989d50b85277631285768c03180417849d78c0a17dc36f49d596fe059a431c051022907be0f7886293570cdc0b5499b855a266a342c22b049108ee6e68d11048a37da117c68501fd07ce11d81f3045d26961d5843093430ea423a8326932f090433249879a3237541228e06930b167c208497d9bda2ca46e0495d9be638341218d0e899301ec264495b9136302c2094953914605aa499c89b0819099e1338236925f2df42ea43ff87fe26ba118cdcb1a1e091c70641f39df207cc1218230925307347c049278456158a264c38b005d130e26484c31355245e3e888f288170e5c20546a785ea1a9c178490183ba29ec27e8aa29187180c1e446938142230a2a8c9d913ee15444f2448f8c3a123a1ffc3ff0d26120a431c33710c523ee13c85c2911f0cf41ae43599b7e38ec1ac8e18911711e42dcc3cd12420f221ffc3ff0b7121c619e89a890c73994159886290cb18943a6860890c704041694853938613f44db42bd89920af241fc9e5067a26ba41ac2f5105f03bc30447eb814602841aa47e19c1a372c1208df28fa3253c11589968f170f641f88c948ee3040401742b385620acc017474d856e0ae401746e99d86001a2dac7eb0b6901963a680648dbf0bc436f82f48dc3001c78681688dbf06341aa46bd93a216c44e646999cae00bc08183fc8d2726bc1ce89a88c47181c1784317867a0c5a2daca4509fe29422cac86310e213fc43244ab80a20ed408a82ad0aa903ae0c782ee81d303a40758608892f2dfc0b5423585720bc20ddc1bb02cd07d619e8750835f13cc168401f80c6129c03f8331056a17740fa85a10a4a14740d781a9113a007c73741f583ea08d44458ec6846b018c25381f50fc2307c54b41f5911e018c2538235056a0cc40fa87e1092d07d6031883f03ea2a6425c888689430cec27444978c461ba44964235856a08d21a5c4bb10bd08d61988329113a0d2c11a86de83eb30bc03141cb83ea13140e54403885a1af42018e7286db130c1b6445588aa12b4263882e88ab245c25d882c8893130c25b8a4a86db133c429434b80fe0cc42da81a90a4507d652784b910c1075e57a8a6e839712ac43740c1924a24b4257883880c7197445082b50396183c03f806313c2075c4ea833106da1b840fa81a9024e04641a584550a56240406089850685030603f85c50a2a0cc40a6830f02be13cc44e8da319fe360401689a5081e1a646ea84970182106473541f58a4a01fa031c2b50fa2072c198806303ae0d2c0e582b500c6075c3e886e106da0cc42ca890103ea22d41a141f586621b843e88063056a072c0eb8595120218c20ebc07f066211cc44e802d0f15018e031807f06da1492031c1cb0fa20db403182b513aa01fc0d48127035e362c15a8331029a0c3c192889d065236ac1a881bf023a269414f8de30d26383412a81f480c701fc0d481af056a112419885dd03ae0ff41a185f90c0611d41d684a100c606f41a8829f0a3a3b242bb877083af01fc0d481af056a183c198863d02be13cc192889d0652075c16f89ef092210ac225851c889301fc19881d3064a22741948e9d0892141c00f89a08b2b26644c1859512c11f463f0836d8396183c47d89e1056a20d40e5836d11f5123e30d8a9288ab25ec4c184ff12f6) (ReplayFast.packedGroup 6 0x4c409d812f1b1500060ca800109261492002c33502d50006004805f026e02f400080cf00fa0ffc01c847d0a2a0d5c002803301c201bc36c866f01063e54644802900ba05cc0d1869d0d421a6c788867301ca0d9404284df082a04a406d8419192d036e16e82e100de10646558ca3086e05f406d849911421cd206dc25104c208dc63c405d98d2319402e843705ba0b846338c6302ee0984782408386ae1454041817318a5020e01c80bd03461a747888673010a105420c8c5b08962dec26f8b7918a501b665784e11955017e05e8001019e002401c847d0a2a0d5c0028033032a069c34f849b01fe058c06d85211f2a314a019c51506ae02f40048039019e04d40d081a68013065405e8001019e0d5c28a85210cde037c019805f03461a743398085032a1484337803300be02f41ab851503461a74339808308ae002202fc17300bd002620a803300ae0654290866f017a01bc1ab851503461a7434d8f11093209440a8806d1f2a017c644802901b6051411b8147044e002426f812882a30d5c0cf40df817a00040ca85210cde037a094c44b16f5047e12182530511045e0d081a481e30c2431c40e189a218da067c0bd0002065429284930a4219bc0aa80ce81bf19a462740cf82a2017a04bc081107101b609783db1a51017e69d83db189500060ca860f105a028406b8001024e0c0415c802906fa0dec320833305d60b9c41a821b0a961d8a000c3010001001606e8004801310646b04001832a20b429280cf09261454000835719ba20c44cf811e800b05d40948155007208bc0d2400180de011c41680cf01ae065429085250cde1234249837d065a0ccc320864706f60ffc02f860f01e2036c0048117012e000413781cd000a159406f8d7c800b0014037806c812f2f8c413400181ae0002036c17501ba038469a8d411a5e10ec12380cc800300240528693079207fc32f8415000201b40708d311a6a35046998d3f04861722000c009000201bc2b2815501be35e46bd80971aed045e06b809d008e017c34983c9071613243a685370c6903c6023882d01ae06542908525091a124c1be86410c8e0dec04e805f0c1e218c1c582df0e9a03c408b86358bb618d216fc82d019e035c0ca8525091a124c23e80470a4219bc431806f06fa0cb4323837b07fe027402f85d710e610f413781bf05be361c6be8d891b22360c0b984370f4515966948d251a3e34ac6908437134e05cc2b242df80de05d416f8d631ad235c46ad89a7086e15962b2853c90e70e2c037847d0e9a03c426481ff10e601640ba82df1ac6357c6b48d71048610dc066487380de21cc6948d251a3e348c695805d086e05cc12180cc90e7055401c8d871b0a025c6c14863832a1484413c3c90d25047e0ba811e85bf04a416f815508be209a08fc9b1023d20c60948ccc851f094c147482d808e06f2415c04302290e161cc83c9079a0e141c589209003191c2ed4723922a228448481190e4624523b1c05303e11c8e25d882a8dc31b8417f89148dc31b842c389108dc30bf415686b90b1a243a35cc1eb0a5e1a66168864708210e6630183cd07920e64490445588aa20c425f882c8983249449c84c11071115626684c71235030622a80c08cef18444cd466181aa06da319ce570655188619985348adb0ccc0f585348a9f0bec755453585f61a2a271c0530991125e2b2855d1c4d12561b881b4885f0e0401f849486cb037c0b9814685030d94324406d85021ae403640bb8176138a1eec6050bee0bd218ec3330c410bb62d1831c85c701645ad42df807219da12fc91f06c106ee0288e8f022106a629a8e7a82db0a8c07b82c4825709b44e540af8a5e2c2a056cd6b193204ac6c540619c1a372c687854f1bc500c6306859f00620cdc0f5866080630044030803d075600c2030c59f0c66174c5e38c23085100c62cf801100622c1c2ed829b09b2147429281a91cdd00c600883af0b3e230434c86df00620eac1d88387078e180c30285f7064e040c032802f00c202b4057835505bd019603b807b085d00c601e80110d321b7c1d7859f118200c41c383c70c0618142fb853100ca04940178c350ec614440c78ea905bd049603d83c880cb167c00880310d321b7c032842881df0f745f240658b3e0f1c5c4895b016e15b2018c0110dbe0ebc2cf88c1074e06ec01886030a5e019461a83c9120a101428880b30316170c4a94065853a019426e842d02e20972032c9051712097c24b40318d3200c4008859f11820ebc36f83a7037611e41e48405186a123c2cf84110a223aa405981250b861b82018c59f0822076c34c806500220e9c24786990b3e23047c08011075e1b7c1d381bb09ba1834285829d006203bc07380ed02da049440086410c120b8c17582ed1b5638c46f98e2f1c4a386c7158de3062613842af89ba806300441d3829d0d32167c4608f8108220ebc36f81bb004618343a680310bf217fc16f87230422081441a472398421a1c05a85c30ba90b7e76982f28063167c20884dd0c1a00c43f589bf04d6182416f89e28063167c20884dd0b3e23047c0850b0d2e256c3918dab1be6362c7178e251c3638ac27080308e47137410a825c80cb12f4032865b09851b862ec869784221a5a0ddc02f10c601dc04e80a7037505b6482816d04bf097c20943af8b3e0ebc43946df8b3e3afa34cc0110c1a)) (q (ReplayFast.packedGroup 6 0x189c008455b80da1e842c487a68937006c053809d093606d419b880f021603cc036855b0de61e7c799879c8ab7006c24d80a7013a06d419b880f01e6042c2ad8195111d156e2ab806d0efe1bbc79987848a6b01b43c485890f2512be2bf85891021126e199862105f612bc2b6849a895f029c011836b040a060a24dc09d06ea0cec469820304ba1ffc50087fa84bb1634036401b814e0274011801315de006c0da811104ba0a06199854e84bb006c053809d036a01ec1e486070bf217c40118127002618ec012825d0502167c0f8836f06d63dfa1b7c0ab0152176406785c28503029c04e801b036a0c0404e801b014e01ec1e58023024e0f242fc860715de1bec0a48013022201b417982f50676080c1408d6b0976131c3de42818e1629fc388425d8c920a041b782f2803702ac05480a700f6009c0118013164a0f2409385f90c0e126c0d8851b00360d5417c82f30406083c0a1825c893f2bbc03b8023002604444d58114893b01dc4d5449b8156029c03d896288fb08ac4bc4457848a090c6a8406d80da02ac0138e7a888714b42d4844184561662036c3f100d9106e1ef856087872c0c69743bb99e2365c0a98d428707168c57f406d823201b2182c78504561f8a042c2b50bb901b60368085103a1d5c1e187ab060a0e0c2218815103a0214055807910460ad447d83290c8e16c422083bb05062082182c3c30f5602143ab8443102a207405580a900ee01e418285bd104216a41418def1a12324412282091b910c1603680850eae2074221859f08821e64115841b060a081c311441b80ee01e4107841a888302ac03c882311f617521e1c757103a01e464483010f3208ac641806d010a1d5c40e8c890f3208ac2218815015602a403b8079078608241de85bd104216a46f78d07048e371a1e1c06d010a1d5c40e8c8907071e6411583bd0886205440e80ab015201e42de88210b520e0c7024085888602ac0548079010a3abc6448299103a20543cc85bd10421d5c11585a91916381410683838abe377a042c44300da01e408c881d102a11f42cf8757010a10441e1860506521e641158383041a085c22b4383815602a403c8c850ab6170c64540858232110c3ab8815103a02ac03d8079040a084c220822b0f32208c47d80850b620e0c2af8cb2878701b408c844308fa1d5c40e859f102a18342088603024a1fa458387bb07ee0f0c11587990aae13d424d43c380f601e4643820d0785126e03c833910460cec500447d8152027414f44579bb2157c6f8444390ba01b2220cc850abe31e2182c07700f20c142208c3f0482310a220c243048a31d21ddcde10abe385a0bfc5fb088101b608c880900da20842be88150c4a05fa036c0ab015201e440e806d0776208c3cc833d08860bf43ab822b08ae080c40a85c30b6237ea22bc0a70046060a221c07910461e64009802503e201e43ab805d0456370a1ddc357101202a4053807b00ee004c03c802506aa1a1c2ab82b50e721774323875700ba07c4257807b00ee020467e83f307ee115c3e4406d903a02ac054801300f200943d58c8905321e643ab822b00da01740f880cf102a170c2d88dc680db1eac64487990eae08ac0368809066614d41048bad0f760eec40a89190ae9106e104897c882b2d8417a43fb8b4224642e943bb878611f41dd43c380f601e4700855f1bb90eee20a8809004e004c03c87c907760e8c6fe855f1bb501b6036849b023220521c1cc790b2631fa036c62500da05fe10180ab01522e5a036c3830aca05fc036811900f61fa440e87db093e32d41fb8b070f750e0e03d83c90bf2180c63b417f80da009c009817f0706159457783d30772315a1c1c5cf0156029c03d851305ce230c4ee417f82fe029c011812682ff1564036807b00ee009c0098c53187a317c62d84e1088605fc1c1841b07f61b2c36686c70d2a0f0c5bc849d07a6312462e8c5709260ee220dc07b18b601dc61e80270026105420d83b718ad188e03c8c828b9f02ac05480a7013a18942e745c980f217222e7c2030aee18145b082f88b930cb418a455780f20cbc47b44598ea6206c1158792860b31046398247190101b61828459192a01b42ab81250acb02ac05385128aaf17e430186070aee0b6c6348079190a328419184d080db31a403d806c89a30c4c3cc44af885a1eea182c305093704642c0880888fb0fdc22bcaef0fd101b61e5806d0fd10c1640a8305192910de2d188a487ff17dc2fd8698854f0eac5fc82ec81eb0a9c07a82c485bf0b7c58043b581aa26fa130c3db07ca09821cbc60b0c1e1362175c6430bb509861308c2485bf0f6c61242a58bca0b0a130cc1d00a608ba128c0470aad08be306860f0aad089e42381df10f9073646280fb113d04ae09585d2834f131c43341a58c4a0be20d1c30711fd06861cb84ed0825067e17882f5031a20d4093417d809202520b1c52f0b460f1c1d3848e82a30eac195412b88a604aa0a3c5850b9d051615282c48277191c0b541378c1e03fe31d8648808301041da408380a20caa02fc0ff00be020a098c5a3070d04a617e868a81ff055404140e5952622042578a6a81bf09840fd40db8bf2188a067c301017b080c10d4085810a379c2ad8dea810b157c2ae8e48810733d40a78ce680bf054c6cd405d90121d5c0ef877680731d7c3a181df0f8100ce13c85be8013) (ReplayFast.packedGroup 6 0xb7c1ec83f115ed02be06b882c80db0f6c1e78ca880730a6411140118216004200dc2030441004619b880e800301dc008801b0002056c01c87610ede127c0b3871b159e08ac39d4039800200e4008806d015e127c2c787e4815f04540ad830f000200e4008806d00ee059c140825d0b0604ec0f580af0c8e168c16b8607024a1ca43a2879f0f5a0204182415b800200440ad85570f0a127c24e82810e3a16f43bc415b800200e400d8011015602a403b87610eb21dbc577849f173e1bec38d8561159e164c2df8c388003056c000803900da155c2c78792800300040adc03900360c52000c01100020c3c08a803900da09742c1813b015e191c0abc1eb025104ee03b81670e5e203457d874a800300e400d801100ee00041af877313561cca000c0f3061e045401c806d0046004c0a6813f021e0444042813b0b063adc0ad80010dee02043754001810a137c0ab8199000215b40e340018e961d1c39f852f0002256209dc75308b20dbc3dc40858b46021208ac03900da02ac05480a7013a045424d85570a6a04ec0b084af0b121c442ad8733027e157c07981570f4e0c1c1568625040610520abc19702ad157e01c813b02c2126c2ab853500da12bc2c4855b0e6604fc00882fd15b5156e24d8011093912be03687cf0e0904ee01c849b0aae14d4008806d00ee2bbc24f816702760a042ad84af0b121cac2af8704895f01dc24f81670e22157c399449b8072006c03687730b121d9a12ec07702ce1ccc22c8ace827701b43e385890f81045603681151006160c3fd4115895e01b201cc039002201dc4d5801100ee00e40b3849f0276006c01180130ec22b7c08a873b06621d643b7822b04ba1d9c042875d07ee396c35685a711961daa01cc0390936006c376806d15de2ef43af455f832e0d5c24f8acf061e173a24dc0110072127c24d85650abe16f42bf86eb04561c322bfc01100ee065c2bf82fd00bd15fe008849f0afd173e24f80a9014e01dc07c8d2d06260d5454745bd8022155c24f8aef0efe1bbc07c81970aff0bf46a3455f8abe00e22b2c0110072127c567855f95de1c9403687b30e4d126e140871f159e155c3bc855f04561e920e3c7a50f3e1e6c15487788073004458381c70072126c2ab855f063a1e943cf879b0f422b943bc455f863a1cfa24dc011160e071c01c855700f615fc2af86e10e9e1d14375849b0e79157e2af85bd0ac9157e03c87ad0efa1bdc2af813f032e36622dec07701020c142de870d0f22065c09f8cde860b01dc03c8701060a065c67945bd810201ec03b8ae507ee1bbc0cb8cf88aff1ca438e872b0e421cc457287188acb01ec3ef87890e0a1ffc24dc13f032e0fdc6cf42a984560dba01ccb070036004401180130071071e583801b0022008c00981c70073043c01c41c78b3e2c1c00881c705521c8439883f700f201ec38c87310aae1c74115809d002606f41f88c868553155c008807b05521b843a786eb0e7a0fdc09f8b811b3e065c360873e8553155c008807b00ee126c2af808105521bbc3c883f719f22c9c0cb86c10ef10aa60088077027e08ac1548cdf0e1a065c36087a48abf1df411587b48937155c03c836f0efa1bdc09f8b751b32065c360879a86df01ec03b80790102341467283f7027e1e420e3c55700ee01e438087290f5a1d14040830519e62c5c0cb86c10f3d00e63b0871b0eba1dbc1fb81c68037006c15f801100da008c009803915de0dbc0a6810f038e157c24d85a1010a1634382455f86de03dc036801b0072004c01182bf029a043c00881c7117e2bbc008806d160e126c266855f0fba1fc41fb87ae8abf129c292449b8e021bdc1fb870c838f01ec03b81c70ac2367c0aa8cec86df0044036807706de126c0b38adf01e60cc42af8f170ddd157e036801106de126c56f833100ee059c07984a7099a149478b878689371b9c25d872686df006c008806d00ee126c1b781671caa1c0c0ed891d0e5d126e00880770936059c1b7c0f306dd126e036872b0cea1c6201cc2bf0026008c08a8565002201dc0b386fb00da157c24d8d4500720b222b2c55f00da004400d82bf0026008c08a807702ce1bec2bf85650dce131c392457f96361f122b2c561159e02ac05480770b2630e416481db123a170a2afc06d0022157a2b0c07b00ee071c69e455f857e004c011811500ee059c37d88be89371c1426387c0803701b42c7801a810b0eac032401b80da1c44042801106de01dc079816700350dbe45f806c802300441af806d0e2239643eb435f8b1e01b218ac06d0b1e1dca0b0c06d0fca16243ef408589761f5a00dc71101ee1cca008c49b00360654053809d160e00441b781b502c209f42af808506620c541b0835f0f350c561b0875a810b126c1b78161160e029c04e81b50022157c13e801b032a004c03c88ed01e6021418a856106be15fc39d435f80f601e41b0879f0f421cfc3bc87a503be2b9a042c0a7013a0dbc0da849b02c2004c0088b0711da03cc13e8085067606541af835d0eb50d7e2b2835f0e7d157e009802503e10586053809d06de06d4008849b032a157c0798161010a15fc39d8f170e7915fe2b2875b111e1d622b2c2c505460b240ef87888ac31d7478b877c8abf2c1c053809d06de06d4009880111d90dbe14c80110026009424d81f106dd004636f80a7013a06d4583849b00da))) (q (q (ReplayFast.packedGroup 6 0x1622a80910009125616e82f483f307e42ec435186a20d4c05c41f98c9e0bac0fc42dd855a0b7409380e705a5113e086870a835315d42b9844f0351020e04183fc82471474095852482071c0437d81030246101c38d4123840618940914103857e1c0438c86271142129c08181cb0c1e0dbc1fe832b05c6014424783b70bfa168424a4103894e080c00081cb06de0ff419581030e211bb607b81970dd9125633e85250316125237dc2030c4a0c0414c80cf0036011437d83b5063a07c2091c2ad05fa048a38dc58d12e91c6615e88a08df700a415b82f10df60bd2091c12305e20bd43f5818d1eee234a380c58d0e011c46247838913b91c3672c8a4c8e03163c380470b820a00ba382c1b306020a5c1bd4703897612b442c413f88e213fc09f470190f6396454546fb869e049a160c34706020b02091c28703d20cbc30882b50c7a0004312820305ea0db42ef812312991bde1418f728de71a7434c41a38666068a17cc5cf07f9070615a818f03820be2376c25f02b91bae0ef80f705911b9e1cd80f3116d1b8671383cf1c45105e3708419082e342a370ce1f083a343236ec8c915b9035e10f80d7043502be10f80af0435035e06b81bc86df180c1b7457b8c06181c2bd46d9821617520c9c297032518de0698092807b00f431b45cf807a173a081c03d020504ae01e812a823700f408d4437807a10da091c03d024510d601e843489c700f427146d7807a2192366c03d0ff1064e01e81928c6700f431944c9807a13220f7c03d03dd0ace01e82b28d9700f43a642bb807a0aea363c03d0db919ee01e867a8d4300f4737469f807a399205cc03d017100be01e802e8d3b00f472b43938c220ab41c944af83be12ba2a1c3a30a851a6e30383c88bbf00f42ef4699874a0caa345c03d020e1dc2076c0ed024d051e29681468d0f1684354467f866a3d9a12ec10b04ba181c1fe467782160d0a33ac10b066e19ce193860705a50b362668e3c80db0b340368cb08787168c5f043bb87760f0a334c58b13a50eee1dd8155029e3382333c081028513b62d18bc4881713b4225840a8cc7029c2ab83548c6f395c193418b8a4a062c28e463589b62322311c26f1dee0bc21a5c4ad0695115e20b8596826b115c0a14069928a252c2be893e806b00d4061813500d1186e2ed842d01a6021a2eac2fd10250a4e18382928b9f181c23a847713d60972043c42d010e10a22dec0a5016a06d22c9c3c903a6112c32f457b872615ea2c4c1510c060bb22bfc023021d0b5e18f8e30839b0b5c42a80fd107903e62bf81cd01f203dc4b7457f90c220a407e8846827304e44434577854624da2b8cabd08fe2b021ccc64707320de22b5c14f111d130619e8318894711c427f84a286cb186c260411f833a223a036c3d900d902fe05f811e803f14ec00f40638a76018a0afc14f06c9023e0af808e800f17d42fe80c70aee114431d8e890066001a255ce8f09550fa615c8834819b10ec066436d802a0fa20e5c36d039514de15b85368ad30a14216443f821e044c0288768821317e421f41038212040c09145058b4e232a0d6c335052e06b41be413d831604f213bc52f170e15c413b856489cf141465b413f827e139a282c50512ed159622985be8ac32b6407981688abf0c040e2455d8a5e0bb22adc2031811153e19e8c0e8a7b0eac5e3453581f22d7a282ce591085134e6fc8d1304863842266c4cd15a616c456a44cd8b5616b456844c18a5a16c42b4436d896e0db2095c12b0bb512ce198889c895f0a942a2449f8b62121a24ec3a1073e284a24dc29706f9125606c849487270e4c73d4437805200b4470843707711166068809288ab05ac0248168886b0ab433b8856811f0344024808e882b0e4c14e431f863e10542c685871589105618f8acd0a760c7c3f6436f88ea123a1afc3ad064d0c861998621009e153a18ac19706b90c1620886470d150bee70e8df7062636b2179c333055a188417d884b06e90b8e0158019021d0b5e16b88bb01ee259216bc0f901f6226209cc8e901ee2662099c64706e904b653a84fd153902b6056812d1a4e04e462a412d826604b462642c78bf2181c17941c5866a229a0adc25b03890026004815a82a70a8c0ef8927045616ec0a982c685a318f4766835484bb0cdc36b422f8c0a17dc17841bf896612fc4ed414399b20b4416b832105c60d7c1828cd902860f646694143862a330c0ba825500b633642e6836f045e097478f86670a0a333c66681bf042a336c0a18cc4860b049c65f42e3860a0b8c66943218642331a182c67f014a00540de841483f315ac26941c1823a0c8a0a1c315198611440e0855902860e2418241c184aa03240e081f91de210d466b843916de08be03a822e886b19bc182435f86be30ec171843519a50d7e1718cd3016a0f941af4435816a028473d80190379105661d83f119b10dbe06480c519860c5461d435f8cc63342190c20f19990c5613d830599a20f8c66c40ed81da20ba171c3d919b10b5e66582171999068622581a0838b01cc5f741bf8aba06fc0388cc0837f095429e8bbb037e07146628cc9013210f4190889c85a30fc461d425d886a08be1428cd483fb0b44755804f0221071e26384cd14b5059e02f8b0882c31f344ff415b9b6e31b40998d7e82771154260412583fa2b1a06ec0dd05c50136026822e822b) (ReplayFast.packedGroup 6 0x175a015c0ef07c20fbc654402780560ee2008c281060e004401c8333020e3dc424d81bc80233abc04880f1007204dc0a0830700220e9c1c181ee80230ccc01c813702820c1c0088ea301d209ac3108053013a0ee4013802b071a0be416b40118022042c1584141826e00e42b682b3076504de01c8677039603be0fe83e30cc502760778039013a02440a08309026d027607880ef00720ccc01881890216097404e83fc831300e401880ef03960ecc13585a10d8103be077803901220c2433a814185261352048c03909b2024426d40ef860e03bc14c82f305ee1762077c039060e03c433a81cb01dd00e61838038813b17fc23a80530d0e0eda01cc03906660274311829701aa0df209bc3331d4e18e42fd849305a50276310814100720274199861105020c841568105031207442488493026e08b41db81a305320e3c0f9860905d20882116c7b7075208b4000869e826f168409b84ee83a3050414c82f30bb20bdc0364141847a00e41408105028215341d4869f0d8200041164141807208f41408491020a027402982cb0616078c27183c905e60c7c11686c10b4a0e94292851d03a20502165c493050108fe443858b10f908f601c83330ce606240f5806d050a10ac2d286c1045a0f8c11e41f990de13fc43a41899dd63c8a04ec621007208fc75784db063a068c14c84951cfe06240db809d08ee17641fe85c3059607e211fc41b09963abc07481eb063e0b6465d88f1047d106e00d82050835132e75784da85b31a24074c2bd099500e6199858301d200e418e83071ee20b6201cc0e90b060c1c01c41fd9c8a0fc465340e98b060ccc0748215076a220a074c3070d1e03c40e5826b0b060ccc30881a3053207ac0f48221050207f400d82e91d3e03a2347ceaf09b1075e22481d68d17122c53745838b06189c0e584d901760c1c71846899c8a198e1f28cba822300ac00c8110892b028c05981b688370ccc156862505e20d3c1568625092901b620d806c8c9f193c1f883e31925193e64e83e51c4518be54684ff154d188e4df81bd021a0b622e7c78b0b9d0ac61d282b08997188c26584b110dd188e43c84b91509177e2d186a88b9f32741ed8e268b2b3d1c4a145838b06129c07881ca8b070c1c75784d9085e0bce19982ad0c4a0bcc1a78203092915ee22e8a40885f133421744bb8f0212ec37744b7899e12dc37f4413854e0eac2d189a10862012c04680a508263a5a2b5c4cf096e219a277c4030a3912b623982dd07160f22251c4c10ad63c5a22ac6cd130910de1d588f485630ac416944359ce60c6a217c0c71c650d4e2cf850c810b0bb40428595054d0ac630382b083830d4c0e0435f8c3a128a167c025059d0d5623a868885f3184421a41fd855a07f2167c017086d09861f8826081cb1c2c072407580ea10ba0a3c61f028d07be0f785828123042c0088307059e024217ac4cf096e21aa16ecadd08aa1032168c1cb09b238c2091c5a1160e048a167c5cf0d1212b20fcce7f036e03540fc822084f302a433140b7855a189417e820305e20bd40c680bb016e0ccc16e40b7855a189417e820305e20bd40c680b7065e0b7205bc2ad0c4a0bf410182f105ea063416886111eee1fac1aa80b704f20be416e857b059e18bc31384a707fa072a17cc2fd09d61a9410c42b380220be2158c2b1089e0d7c15944d783ce135c7184477860e0ccc303847708ea177a263c5ab09dd024619b8307036219fc2568297003202440b5434b86962934263886c8b0f168c362404f809e0d0a27dc31b079504b609684fb0fb1071e0e3864e85f3042c17c44ad8b0607a40f184ac8b070cdc35182d9020e0aca256c3370d160acc16944838d26148220dc41b07b20f8c652446b8226050a1ffc39d14690e4e11780ec81d303a408842db8a5e2e1c1c4876c8387088c16d821c82070a6c1de40bb8b1e161c05d81c302063964548430588ee07920e1c1030176161c43f41038386040c297836f0c2a123c1d486db1d29070e2c781c30176040c182896d05fa0ab40f586b907fe188a182c0bb095a040c263839305fa0ab42b681eb050e13ac3518157060a0ffc32386030a1a0e6c028811101ce1a3c17a820113ce0f3423584828727189c08180bb038612b426383930b0e264a1c9c6250a5e080c4658b87000e251c247828509b2114400c838907260f444af809112d112b605d8703095a217c2c1885a895b1c0c08181c3095a160c420870b10d20bf40f584eb08d22f42381c58f0176040c465862504062e1c22880070726070c422466f84562d9c2cd41c38b1e070c05d870d0959070e0e184ad8176217c05d88a1095a21b2311c0c712da29b43f982fd055a07ac14389230c4626b41158df883cb07b40f2802e84ef239413b85208b2b14c4299844e84ef19bc13b43b18f1e114c44b40bb8176189c08180310e32167c2ed85d30dbe0a6c1d8851f816a114c5f943b18b3e1e3c2cf83b10a3d02ee3138615039618b2004c0090b2a02ea25fc4bf122502ee68d8cb91b2a02ec6d8400b80162fea0dfc1bf13d212b44ef470192420c6a362c3ab0d8a054230dc6810b421c0430d41038b1a040c2c38407150d069e38181a7148d1c2e3858a490976216a385c4c7095a21a21cac6810b420e5430d47018b4e2d8a37dc27d1001193e43b84bf10b102261968347011111560e9844b15b9)) (q (ReplayFast.packedGroup 6 0x82414d81bc814302c401e833702ae1b6409481db12520ecc0e5823d09b237fc17b82f2807b00f4036c32f13e1014649083cc807b046405880510396136401e83b3047a01b40798111053a38fc2458a4f078229aa036c05105fa02c401e823d076613640e584eb03b624a412e82f31bfd00f6028803d0c760bf415681eb02ae0b5432381bb0311014601e863b00220bf41568611066601440828add01421b7431a84930642184c07280f1041201b2078c473045e02cc0c183cd06762712072c03d15ba0bf408682dd0812184431d82ad0642028405880110252035c10082e90b86049436e849302fa0c7c2668293047e347420e8136814300f40f5815705ba0ea41cc4051807a11cc2c9403d8232028402881eb016200f4079812e80a302c40508011025201441c780f1037e24041d2855108fe039432b40f1802202c401e80f301420144078412f838e0e3c09783ed05a501460948647014200f40a0805106a5050609486410c8e02c4050803d01e605041cd818986f217dc17c4141899a06240eb82b102810626266818902821a2a050c0b1014207ac0ed81c704d5028601e810d020a02c4154817d01e6004409480a108aa068c0df89010a1606e40d7819d05ea33ec16880810aa204dc32b41c7871e15441cf8a3b147e287c0c5c581118d04de43889d8824b191c0e381f511450396504833d13a1028617e803d021a02c400880a1071e03cc0be82fb099a031c18f80d70316375c68e811d0926382c72382450a7e252448a8af11269028600881290c8e043408280b1055203cc15686cd06f2124c072818b03fe0764480850b037203a40d780a11dee0d6201ec11905fa13ac0f581db1d5600440588137007a06fc480826b024a15c42a8865308fe1af450487bf152d00f617e84eb01620aa40f581e903c6076c01e839b04d70bdc1c741f58a3e170a09bc2fd09d607ac0ed8011016204dc1a5826a826f004405882fd09d607ac15481e903c6076c01e839b063e0b2a078c26b04f204dc07881f50b5a15f449d88fc874b2a4c5358a3b13722af2083c10714810d2e17b812508022b5452083f314e10bce1798aca828329ac296814086430b745b68adc85f7068c04f819d05ea0b440ae8081148228ec4d48443147d0aa640e87390f321d5c3dd82a90fd10be60ab86470c2212ac2864137826e221a17bc547137a14a456842f5833a233446d898111a90b46496893512722224534427984f2282a09bc8e9032e04da047c08f0a49027e50589ff013e281215ec94916aa24fa0d7c1af120d09e64ff8a0513b2150c4f241af916227641908b5e816f10c4024808d085202945c440b1816e02c405d862705fa07ac04282d0816302dc0ab8647035e1432028c051016106be05b81eb05fa13ac15686a3037602dc0f582fd09d60ab435180110752124c16e80bb04f2062e0c5851c81cb0ea422740b7816e0bf407282ad065e06ba14dc7eb05e109d608d867c825b0434379844e81cb039409685a10022174c1ca878f0af2113437441c7853624ba0d3c0d3125d04b6450812d094e12dc2b580bb034e078c0f4869d038d069e450812d094e15ac05d81a70bf2071e195839b16aa0bd20d3c1290c8204b417e84eb020a228415686a7094e07fc17e82ad09d612dc13a412d817604b40ed86150c52112457e81a6837f191c17b412d8252191c15682fd0d4602ec0728011057a0bdc30a8629038e06fc2618bb3025a16d42948b13097d0bde1d885d2857b1854094864701ca189c15e81e70c590af62e9878f0a0e11341e5429f8176135a13cc2bd168900262858008845f08bc0c182ef031e074a117c9e70799039645080bb05fa004407280790aae12ec13c82fa81cb08bc0f481e303b6228407280bb0d3a1b8c1cd85490ad508be450801105fa0ab4143822f096e0bf445084a701ca13ac08681050696004417c82bd01ae0bdc1008223053e1a4c28e434b88e61da41e484c903fe035a13ac105021a1844017855505f1039605b80e4845f07fc10d80a1814209d47bb822f03b103964508627034e0d2c0728617115d0b6646e82d880cb190432383a50a7200bc304849100c9062e349818a874b0e945b686be874316b449d419d833a065c46d41f383e60c840ce88da871f2b2c51b8ac711662a9a1c1c4530a390cce48686790f050c8642781f31161027e504809f120d00ae26c802a863b22142d588868617221c4da884e83df07bc414430987fa17e43fa4307808e073c0de418b831606d429242f9821a18ca17bc4931ee2149216cc2d904450bce4e3822b127d0b663258430813b127404e42d3973a2d5456842cd814602942e042cb8a9209aa010c0210cad0ace2d58a70856319c42444293863e13340638e46847f0c7c166423d847a08fc532425d937a0972135c9c7159a27fc0fa8ac684bb29bc51f8c2d152d08fe1ce83a1146d08f61cf83a1142908b61aa83c90812197a0fec8330ea220da0f9c199032e27ea0f7c8790336213a0e8c23f0b1e163443d40a18166028414f41a3910a21d4426887d10a22b9441c41898ce2121209bc94b026e221a0a0ca5915e2285209bca4114e214d447440f181ca03c2097c48b149e231452c813f135d042e757842e820f0e8c53840f1955a2b6453540ef993a36e40978d8e813b0ffc5314091927e162c4a5402b80560fb407740398cf6) (q (ReplayFast.packedGroup 6 0x8ca01ac30105ce145401a83570532081418f8db9193a363c0778dcd018600dc0ba8116806b0d1c180826f05ce07fc19d817f006a24bc01c4035863e088c0778517165e07f2017c02900120c040d9836b11a600a41b58009036606c47578301005e05c41da8f71037a011c00c829d006a0d0c0e582d7046238845038a0d03ed00d61a3836b03620c0426c851b11ea1b8405d831f04de00d4179817d026e039409a402f801200a41a7834d036602e41808eaf06d607fc017803b07061762017c02905d20b941808397082a173a014c009005e14940048301035600a431282030ab608d40934029801206ac01787051d5e0c040148f71037a005409382ef058e080410683fd017204cc0e5838311560b5a014c009035600bc1808eaf00920c043828133009e0bbc10c8127005200540f8404f860207fc10080b90706174c01dc2d70396088c0f88763009d00be0048eaf005e00ec31281250a4100ee180837b05321364382831f007626fc10680db015d00ee180803a809710cc14a85c11c4e111471b402f9d5e136430780090e0a0c040d5851b009600bc31282030726156a025cf71037a09ec00a8186805f0c04757802f00930a6418f803b993a0f6c71388f10c9d00be0048301038a1c14757835706ea0cb4400802e806b37d44be8ba0805f0c7c70e8e0f11a6088c71a8c9d04ae0314137804b030a10e402b8df7165e01cc77240099d5e0c0426d80e90012053419a8035069e0d1c01d82d70ab21894101812f009201840b8805d05160ae40b7802f105501861808db7016a378c64c80610186099c0c98df30866056a05ac1731b55018619a837c80930c046f18347069a0d5c1b58e0d04aa07ec33686bb009205c41da80608093378c70682551932086406282891d16145c4ae403b869e0d3419a814d06020d5c14c8883035a383405c8049193205c41da8d0f1b9600ec05a82531be501262198e0d0b8a0d5c0248df3016b0d1c77b4049818a015c03980e304a60a3c6f186b705ce12646c5817b1b5500d618080b511fe0b5a004ceaf01d2136c180800902e2343c01a834d069e0d1c3308db7009215643128203025e378c1808357046e37cc5f4866d0d7602fc70682131b9638c412280bb0305012626d80e90cc20b5c14c80d0806b0c0407484db016a0b5c14c803480133abc07484db0602002416b8299009203460bf8ebe8093136c0748e7f052a278a01ace1b06f6125473f813d1c5e19442e18e3280130c0431282c1025e02d4004843d1be5002605a834f0602080c6f18c9906ae04843368f130d7619ac0688db7006a35ac0738553021e10fc024800881a325040db80d11c1a02fc68740b58602080c6f18625025e0b042ac83571c3602d406f82670d5636ac3468df282c3058460740eb8cf603ac3504039807214820c3c187058e0c9a0a8c8e908be22e2002c335038a04640024093812620e2002c005099a2d1c2ef409b823215441ab8151099a194c32a84f7030a026c2c28a93139a2b4427f866f1559026e04d845f1475026e04d845f147d054622f8914817b046400383ab007a13342a885a30ca613dc5b585ed0861024e428811301f2024c333882881370d9423380bd0136048205ec44308ce08a41a240338c4a00cc5e3404b80960722019c20305b5001e29788cb040627742288007052216fa003c2030a5e189430688cb000e0fa44ee8451017a07941c483c7006604ca080c1010b120c140a8419f899210b20cec8e701fa29ba0c5c92501fa225202ec55302dd009603b801300f2009402e875703e20eec6a78d2f026a0c4c1b58d5281cb046400880f90a7603940ce80f711c62334473855103150676440858108de22120ccc89501ee20e209bc011023223cc044853b01ca04da0c6c935112a23f409f892c83130b8c1aa40e58532080c00d80e517aa234a072c2990c1e1894086801b06de01140724183927220e40cc889482ff191c1be41418366120a002c1ad0009020e3018607033d00be1b78625025e080c18480830656039c353802f071205fa073c2b901ce0502041c0150106181c353417d8b0225120abce4f0af62b0a09bc4e7132a1f4409b414184060a2a09bc5b112f102be057821f01ae010c19340b5840618941bd855b046a061a059c0b3016a170a097c029056e07fc353412d9d7606f2094c1df0491049618082030ab608d47ca410d8532033a080c4750d3103c648e827681cb00442e340b1829a073204fcb3308b205f404988f5090500160d8833500090216312820305b62392036c2e305b9019643a83f710a100f621b8412802300f4008832f055e0bf4312820305163aac07386a68023004401e8625055a0bf410182f1051606343538553002a13ac7bb80e5003500f617f806d007a019419b80b10022055c09481db013e16842ea8101066e04a415682fd0af202142fa86a680cb01941ca803c810b081433e406580ca02c417e81cb09b210ba032c06503b600f404280b10022027a032c06501e104162a8865280cb04a4323803d010a043408280b1099a031c15682fd0c220c7c06b8db303fe09bc03282d91c160ba4249823f09a204b2042c1eb010903c600882fd016213ac0ed81eb013f133404f80f10aa21f52088ceeb0bb503c64e689c70802274a050c307043900f617e80a1055e0a1c01e81e30965028608c80a081cb) (ReplayFast.packedGroup 6 0x3a60ef839081cf039c05d88171365039e08c89c281cb11cc1e484210959038e5808c2507aa307206fc83911e603ec49240d9854625ac55340bf84be2062055c01100a600bc164408d80d610d2029c0bf0176205c41d404f8dbe02342cf805301b201dc30680ff0c7602ac15a88d9011a013c2cf85210a0e1e3a06cc4730fa501960328884811b02340278520816721d42628a588157004419c408d8b3e174c1de810308a609b42e1891d040a084404680a701d5023604680ab0a25023634986a080f316c42734053823200c4029891d0b3e01e40d383af011901e6029804f0a42167c48e842d08961e3a029c04f0a422c1c2cf860d00f21904059842d141a0e2c0d0844b0a96014c36b878e8167167c0884079809e14842cf860d01fe0444201404f8b3e176c0598211042600343db87e70532004402780d900ee0ce403c859f0bb60a642de4077823200c2027c59f01be176c28d80b3160e2c94108800100f601dc71a8e2d1b5a013c27087ac81bf02cc2cf851d0256176c0008211042632741f78e308167046405940dd8a620de2059c891077a1b7c06c891d016600c40da40a9815202ac2e140d38972233204bc851012e20a2043c8fd067a241a03cc351104501ae04380790c761684069840501ba192406f831b00f617ec191819100d5037e2d080790c76034c18d80dd0c92101403d81c100d5037632285f30651034e3088b8e80f31684043840500f2034c06e850904e9037604385a101a61bf4202878f03aa04742888191031e0692069c63b079a0c6c2f88b8e810f168421685a101ba13d404385a101ba18ec32480d3100103762f883c881b716ac4bf8eef044a0fd434d832881af11a424440d18c3a13f423484a9184e3ac4329865702ee032c21d826501ba1292067c0f908d503160b8816a81870cec2af40bf8232211a05ec02d003207c205cc11914be02ec3158619148902d603b804a815f0f24285409b84e608e204ccb4d16961922003c301000d01ae08d880080730cf401c4061936e293c5b8897a80bb0184502894501360a0c569827d0cfa2514008899500c22814035805d11c628ec040809902b901ae02e806a81370184502805d11c60d8404cc1971101017602e8099139a0dfc0308a0501362b4c4da8944813702644e683310c7a018450287b7128a2b1c0ef835d032a18c45cf409980ba196c0308a05067a199404c8241128902660308f73140901ae04c88e280c30174030806b1e2e2732030c88101360cd407980af157a01845568a93096a13e428c819502d1018607982810c760182057c0f30136027e19a81b102d1026e4718011132a026403589cd00223c5c4ca409981ee2202041c5510ca901b63b2859880d7004431e8061902a001202ec0111329016e00884e680b312341dc405189be142a027ce2d08323442025c0110009010e2cf89cf081e0ef42cf804f0822167c4e7807b0086012a027c59f139e180c028404b879a11e40f2404388160e14021818f0b3e1a5a021c44b00f6046a01cc5ab0606196427084c0806f1834105402983be26f2013c8390456213200ac015004d001637a80090dbe0c04004860d006e00a401c8eaf0096001400380af137e02941668295099a010a025c4d903963a8c08980f91ad500e675784db01d21b7c7578301000e10ba002c301001200dc757804b0442087c14c829703da001c002808d017a054401c82e3053a013a01cc60d00520c9c2a6837102cd00de0048037041208341018eaf060205c408e803909b2072c71887e1017623cc49688390b66249201cc30119123abc37a804b0cfe1b7c06384cd09a602f404d894a806f00dc0048eaf060200e426c81cb02263a8c018829f0602080c08540398dea080c0048eaf0602012c01c8031000900e61808009009632241378eaf006e080c01c8299040a192c05e806d018e13346fc8dcf1a2609140c64039801200dc0ff8301044607b434e80390b3e200435440398602012c64482e304de3abc10180bd013e16e4063803880973abc26d81010dbe055a01bc0091d5e0c0402584d9039635ac02c8301006d016675781cb09b2080c18080f9006210ba027c0c7099a327c71b83df1c51012e18080090406268414e85ce80931bd407c40439c6e0f647144039899a134c0c64037817638c201ac6f5099900be1138838805317e40414009860200a41a7802f040600dc0048297037a005400c812707ba123a004c03700520c040178009006a080c1a78eaf00720a2c084877b060219fc46982b900d60504365810f045900e61808625025e049c00a81f1019d00de0148301005e1894004803504060d3c01b819300720f74290803b88a60a3201cc301005e080c014834f006e0d8c093801506da035a01bc301003500d601782030052002418081b306d6234a017c029068e0d3c0048eaf060200bc01b8171006a0a6414b8213063e06f46dc8d11002e0054021843d024e35bc11d86b31b1d00d601b803506020d1c1be880102e20c7c4698de50436383c05282cd01320a5471b8df7165e125c2e5859509e100de01a8347069e0c04110829903260c7c2198de5043e32746dc805b1392030c6fb80730242096c3368f4d02e636b201ac301068e0d341ab82e704de00d40b8820d041205fc01b81cf007100de18f8d111b7237dc0258e0f1b1e3734129805902ea))))) (q (q (q (ReplayFast.packedGroup 6 0x15a41d9811107c60fc457941118c1a183c321807d00ce043c00a85690766085c1f18bf4802b1834307864307c60fc460b801515ed043e033807d0c1a182c3078643184a15a41d98c1d07c213646184067877e043c03383df05bd043e1ec8b01042e300a00ac3b3002a0b3c023819e8217196c07341038dea0072080c9d30b56274207fc0c7099a3012077cb0105be16dc1f28c1c81d30a8c162865b01e6076c221805d178a23942d1895081870a8c06189fc81bb196c4e840db938e077c4a740d182060b22066c6f500b9032e1fa859a81571bd408c89e4814b0ea406e40a38196025204bc5a31349019604b801112de076c032409783b600444b787fd027901be03780d0812b01bc326409380de0332046c06f0789003e037800e80e7161c02784da80d73c5c02ac0f70039014e55188d713ed010e4c180bb023200444c180430c3225c2021c011023218ac4c1402f805e09141238bcc805f2e8c1218ba6804f23a42d588e6803b010c0178885003a213c02a874900a621f429e805d0a5a16c4013859880a70044029802f003a213c02a874902220a8c2d088850a5601ac73185d1107101ae442801100a600bc00e884f00aa1d24088882902a620e202ac887007a118c43c402f802200bc07c803d10c201ac43c402f807a004400e884f066a00bc1fa886110f2015443a8073032a079c2b040738022014c01e888500fe044401388790ac600bc1fa801d109e0cd402a887509c2079c28c405587920f2c0f3847912cd00be01e88850022014c41c8055005e009c1228072805f2214008803d10c2024c046802f0b3a178c296805d11ca079c368408d8022014c046813481270044029803d03b601cc0ed80da80ab20e4442805503b6024c013824c8127076c046c01100a600f4039c07f00cb03e41644055807a221402a807f004e019418e859a80cb00440298885107200f403f80270b7600c443e40559072004407c8113019e01540328093012a18dc0528019081a35641208d6480cb004407c807308460194098802e80ab0044067883900aa01cc2128423049a2214008870f005d01ce008811301f200f426e81e71ae90156008811301f2024c04a80a3014a005c00c8239081a358201ec03d0087023431d8042807b0044029803d1072015443e801f0201015600e884f00e600f419a860d006e168c07f85fd10ea0bb41bc88610736025c02a403d81d2043c31e801d109e0cb401b803d015503a601e80111e2e014a01ec01100a603cc07c803d10fa03a40888b0d107103a644280f3002203e401e887d0a5600744278749005e07442a24097894e3a8a039c1db0022014c09a801d1912213a032c0110592014a021c01d109e004438b8004803b03a44438885008600441ab883901de2144032810b025620a404b8c7b073604cc027807310f205040dc86b11032025400e80f8826720e4008887d005e107a095c10b008603bc4288885107203a444388750022014c03f804f10fa00bc295898f00c60b242a386e710c1042e02180ef00ca221407488870022014c08880270256196c356887d03b6247402e40ef910a20e407488870022014c2d0814710fa183407784f502220a8c19e89fc81df004402980e9110e051c43e85a1105203bc430810b078603cc0994147910a03a4443852b0256007c30d412b907200440298101961a0442074c8850022014c080887d025620e4017828301d21a14414801f021d04ae080887d0b8a22140218065063a3bba080c885008620e414181010222009c342812b00ca119c2cd850500b9040641c82830b8a0044029835708be2144095830b0592092419d822508ca093c1618155020104ae2d1888503b62f1402e85a90b0a24ea080c8290542040206dc11100220532035c70910dd010e00880530086221c035887d01b620a4074883881b701ac43e8043110e04ac08788850662036a035c12b021e010c035831d111a21ba035c12b021e010c443883905060d6c19d806b012e092c086c225104501ae095810f0086221c008805310520ad403580ef10c101ae31d847311b221bc02e81471109010e095810f00220d5c0358159009e1ff44148097028204340ae833b01f211cc02183c882b320e4095810f00d621f4008805303be214444283f310c211cc50840e5894e0392095c839067a004402982a313fa2212086c84f02820d72054c24b0832166a046c86f110a214443a81f904d101ce44d808c80df1bd40374071832e014a037c11901521ea4039873700e201bc0ac81970e2901ce08c8755025602a43d4806f00e61b5440f804f100e16ec086412b823204ac3cb856f067602a43d487f71d4a1c52095c11902550546180867e82571bc408640a99d5e00443ba8c8901510436008877481531bc43cb4045800a004e009857e803702a400d86df021a0114312812a803702a414c801a81530a642ed85d90c7e02a4002414f917227640cd8a2e829b196c029414183e607ba09ec65b135d04de0cc88f2826b196c088413380a63c5c088412f80220422095c1f1060204ba090c87d01ee237a08ec2a50a8d046e07d86ce822f0c640a78f1682230464087c84d080e2122085c1890756023421440e581ca1da2046c08d0e0101661c68058821323ac4cc4103848e2062080c331062103be07e87070d9e076c1cd813081d725cc20381191315) (ReplayFast.packedGroup 6 0x1bd441f41818dea1f420bfc6f50d7905f637a81dc82f71bd43bb41778dea1cd20bac6f50e7105ce37a882082df1bd454c41698dea26da0b3c6f512f5058637a89a282bf1bd44fd415d8dea28520adc6f512c1056637a8a1e82ab1bd451f41538dea27620a6c6f51481051e37a8a2e82871bd445c41418dea236a09ec6f511d104d637a889482671bd44aa41318dea253a095c6f512dd048637a8a08822b1bd453741118dea2a5a087c6f5124903fe37a894a81f31bd449c40ef8dea241a076c6f51291038e37a8ac281bf1bd44e840dd8dea26a206cc6f511f9035637a89d281a31bd44d740cf8dea1e62061c6f50f2902f637a88b081771bd445440b78dea24b2059c6f511e502c637a889e81471bd4466409d8dea2312035c6f514de1c1c473405d8dea0044273894900ba00240ef8c8901b9017637a809d009e2b5440e806b06761d4402e406b813a157c035409d8dea2a5c560881d013a2b54477805d800e017204ec6f5152e2b042cf859080d71bd44738c8913a2004403584e681371bd400f87ef0011026637a894b0b562522017c02f02110256239802a80a718f415a8052811b14040514089855600aa00ec1d300550026044801d001202ca00ec01d01290226004809d13fd007600e809b151a00244ff8acb011a00ac317801d0112237c058807e811311c47308a370c3a00244ff8b2d0ca629942d580988013025400488df127e1bb443e4009801200ac54684710c5e02dc198863d1596398451b808908f62b3205bc00900560d5c05b409b91be03dc04d408d801232244ff40098012237c046819710f9023604a800911be02340ae825f127d02360908009951a187400489c706fe195c27b83cb07ea338c1128011159613ec3d840098c3a00244ff833d0cae140c280800913fe0cf430e8011132220141ae835b0caa032412c808d0d2a0c64008899109be057c78b4009802218ec4048008816f058454640b393fe02c6008893f13222b2c32e80c3138d02864cb865a813b2024002409b9e2e271a04cc74915990256008899081271bd453840918dea2b52045c1190dea27b200ac01501d9022600a8682810300543484067802a14da02bc01509e9015600a8b5c80a70054304404d92f603dc466400580220c04002863b0a16240460040479ee6090418b4043888e0252017c5ab09cd00ae08c86f5126a00ac4e08011130600bc06c403d83be0472015c02b005e2a9c031801d097229ea017c02b126a00f4559802f13822ac40088983054627f419e89f7066a03a2017c03d156624d4015802f0cba26d44fb402f8056197419d803d15662ac42d5802b066224d40178a2513ee0a0c15a8311044a02a201ec031005500be015803d156600bc0188aa6807b1fa4015802f154e168c045803d074e010c15d88c10965010e55889351382010c5e281db008d00f655885ab005600bc5538935007a149c3028533096611044e0403d805e0f44553402f807a00bc4e040478022196c4c140438886017201ec02b003e1fbc553402b8056011c37a8119007900ae08c804d00562a9c029805501ee2fac49a402b80a6015407b874100560464026805313ee065c02a80f70086015c512815d010224d202bc3ab0b460a9c05b82ec80ab004408c804d1305010e08c80110086014c00880b102321bd405986e514b1014e08c88d5009b1854267862c808f046401580470dea27da023c0470dea2a8a023c0110dea23540158053130624d402a80d080573abc37a802b156602240158ab3138200bc36f8aa6805f24d40088b0d130500ae49a85c50fd200444c1802b154e2ac4003805d0886270415a832d08c100ae0ef84010cb6017416089c0802b024c017802b0bde17ac00a8047041e15ca00ac02f002a190c2eb804d0c1a182c236831f07ae3092026c02f005618342f785eb0c160e5c0338c31063e15cc1078bfc808f013401780150c86175c306860b0c1e0c7c4868c3717da307421485cb013900be01786f5012600ac00a860d0c8a182c30786430c2208540b880c501f2015c0678b37167a091c10780bb01320284048402f8dea024c015860b0c1e184406a82151ee206f40b88017008e02ec06f809b005d02ee32180150c8a18343058099166e2cf45a181430a82091c49f4093805618343078c0307c60f645fa825117ed01a637a8a4e805700ac033c01505d5010637a8a0a8057010400a821d0c1a183c015806715e612041c48af707b22c02033c02b07c62c02015c261008200aa026c60f0c1a0ecc321804c80af183c3088112809b01342b44041802a080c2f9864500ce010402b826f03860c9202bc0570c1a182c18f4057802a2fb45da824117b9010605e8067002a010410181c305c201a400a805717da30445b48181012603bc61b40698c1a182c05d8068817b019c00a822280cf080c1038c030c1602ec07f40418082081c5764041960202ec305860d002a2ba42e68acd0c220d24570402f802a00bc58c8b0f04822c52015c21d002b18342f785eb0c1e184400a80bd04261204102876d053a038c01583eb15ed00ae1e983df15e5005600a806700820454305860f009a00aa020c6430082043c142804d0851043e10b8bf7042e0f6460140678c1a183c321806716420ecc2b4842d16460e2c1ed83b9008e2b5a033c3e31655005603e860d0c1e190c033810f002a)) (q (ReplayFast.packedGroup 6 0x178403682250942208a065c22500d9031e27b819c818b03fc23180f880f30084059818100f225e2011c011004503065868008814f110c066409f816617840d68020811f02ec07e80d080c7046c081405f811605bc02ac9b5016d00661418018804b03ac0b384bd184d008e50d8108802f01fc04d801680330fe4728401780120cc403184a7004a008c00b8607055e00ac0c6892100322e344764017866217741928329113a09c400b88ed011e05ac363817f0a390096004802502b2018c25c8102809b33dc1b040258012008400a833107ee00940ef86c30df20b0a012c01f004901160088132804b00440b3401f86d2008200ac025004202dc23880150012007c4ab87228077303c05b40358d920332012c09b00fe00540048063094e0304011c095003a0634195817f03c1005602b809b0e46167c22f80fe801b25e400485990a5a03342cd83f5001a0634198860706520c9413885dd0bf201fc279817f0d8e03c2006c0cb0339002e026800b007600bc01a8023067600541808c8906f606540064023991200d40268023004900d602680110166008c6448110805f013401d802f0206004401a80230166044402a816c806b013401d8011002a0c0400d805f006a031c6b88c070089017e6448011002a0b2478b80d9019e001c06d403b80160542017c04d002202c40178c89017500be00a8f16804b005478b82c50202178432a4013805e194a006cf1701b203745af80ba801700440268299001600dc026800d0532017c14880151e2e004c2b288ca802700245f582c101b100362908011009a0c041b5805f013e080c31286010095002e00581ab014e0c041a7804b0c820dda005c05f001a0dac1b3801315f2064c290844b0406002c025401380be189410182c1001a0dac0268011002a058c00981930a42012c2fe803a8027033c0ba80130049003614b8011009a005404f80c50a420dcc025800d0d4a2cfa062c12500bd02d608880b2813f00540bd85c91e2e033a02fc04d00be027a056c10f016615dc06c405f819a0a6400880150b0a042478b805e813f013414c80c7006a0c0471b405f99120352026c30d009a06c419a8af9018a0034025404d81c2116c1868011002a044c6b783e31ace23c41ec8d68802b0054026801102320122026c0f3013d00de05a8108802b0054011c3010035005600a852101c2040c00880f3013e04e4011845f0099008e0798023064e180c2ff805f006e0bb42d7809680bf0384079809f0022008c19381370272180c0a78009095e067a011c1b3002a20b40d580e1020603cc180809f0022008c0da801c809b03dc0ad402381c2040c0068b91024e008c025401581e60c0404f801101c2040c02684b900be06cc0d5814906860ff45ff882d0bf2180c00a80ac80bf03cc0708103013e0044026861d09ee017c0b840f781ee050a0b8c139020602d407b80270ca502d622f815a80bf03cc0708301013e02d4292805f064e0e6c008813911a2067c004858b176204da02fc48d00be06842158417028502d61808171001a02d20dbc5ab029906d627f804c835f16ac01041ad801214ac2a389fd01b5069e04a83fc834b03342c0800883471894078419f8166044402ac0550e92168c084800909ce00bc405416d82da04aa088c02f0221022604a808880e302c403881a3033e04220d1c1a306ba0cec19e8131056a0c9437d8360834701c4058419f88ca02ca015c3cd005506761e5802a831b0f24015417f8a0e00aa032c11900c901ce08c80728037004400d41258c4a04920bcc0b1020605b6596816680a714bc3128052829f162c2728008822306640108111029d05564bc8249090e00240ed84ed01990446098802102aa04cc0cc817b000e04420aac7d5067a17844fe414f805e121c066414787ce0332082c04f006606740bf81048243131c010411d8dda040a08ac135033603ba088c979001103b608781030b6602da072c15b03be1c8a06fcb55004102860a7814702b212c461340918f7e059a035c16d0205017627b84ff0039016e0cb81028043016c0aa802108be024202dc0ed00ba048401080910506016c7b980de80b7016c04d882480b703b402e812100420244081819708c900c6257800880430084412805d024203b40818197062a028419d836101be09f44008bde804303b402d806b00560084018800901da018c25380e509ce067c08840e583be0b24131811c80d70084018800901da028406f806301ca015a010c0ed022a01740108121104a0044273818d00d631bc6c686e503b60e6c00484a71206239404880cd08ca2e540ca84f70f1a148c287405b8142037a010c0ed0142037c03f856f0676008402d40a180ba048419e835b0022028427340c982c60022021c61d06b60d7432b85b30caa032413f8179008502fe0cd80be8043017409080ed06ba26d40ca8091009e00240ef865b00d60b0c06f80630bc2129c010419f884e303a004c6f50011001637a800482031bd4080404d8dea0132032c6f500c9036e37a80da81d31bd4074419d8dea214a09bc6f5026d009e37a8026829f1bd40a740d38dea034a043c6f5010d018637a806083331bd448b40258dea00920c8c6f50691063e37a819883171bd40c5418d8dea06720c4c6f50579055e37a8156820f1bd408341878dea0aca0c2c6f50cd104e637a81388307) (ReplayFast.packedGroup 6 0x12c41af8095116a1f2a006c33d001a2c3401d400d867a001c04a87cb073600a405b800d1731000e001803f067a030405b861d1ee609f4010867d09d203fa001c007002e008c06c80450b42010c4568429141a04b41fa80030d5202040b2852103420c9a022c017007e002406a8185020224ea021c007002e002415f80d901b6048c1d68059142100fe00b800102c20a8c004896b01dd00e630e805d0cad00d608b835c805f004419d8009004e04f4058833d050602ec0868128804f040c012c19708ca1bb40844023879e00241ec80de80370004077805b02690066003801b02de303c00c401b8002001c4da808b181e025450d804480330254011400b80020044099833d0261001626d81a68003002c0038001012a00140578088800b01ec0024001860205f40288c010096000471a4013812a2842007c0950055003607c84fd016d001e00680110016003c0b3861d000e171407584fd0025003e076800f0032001c010802f0036131c0a0401b805e009400d81db03be0024013800d065a035c1cd88e5006900be00c8027001e028c07e8126804f003c00380b9024201a200dc025001e001c006801b017201a447782c101990096012800f01ce034400c808f0291009600c82bf00923c5a00dc98902050066006800b0042006c00385c50032003419a80e90189006e003807f08c6039a00cc0170032040c4c4865b01a10066006800b002e00240ef80d9021e03e42bb8150800f001c180800c801f002c0064007801a006c003800f013604f404980fb02dd00560c8865a801f024c06a800f01c60044084857700de05ba007c007005e0032003c0110126001c004810700c60422003c02102e6003400380ff093e0894115872d01a90036012800d001e04f409780ff023a0102007c015008e009400680150086003c006801100e1003e01080190b5603f41648027067a0cfc061871318de03d40a2806d0bca00fc2cb838100ea003c34a86b5133a1784369814b0ca5009e32a85e10e25006601080bb004e0cf401c80190605010e00a8025001a00440268177026a009c05180b1017e010c2d9861d08ca0d0419f808d0ca501360088015004206bc006807101fa033a00ac015004205740128187009a01a430e80ab021e0a0c32a81550676043200ac0250042003400a8187009a00440958049019d013606880110156003404e84a302550056010800d0b56005402680bb002204c4389808f0bce0182026c04700420134274861d00a9013602380210b560044006804d00e1018624482c50bca115a026c33b001a01340c580cb1045013619d8283021a02a2023c00d017a03ec0454015801a005405e8b71008900560068021061e0cf4274861d01460044030400d8022003400a80ad020500660238658801b013400c8065011618740064065803201940a9804d02c200842d5822b1cb6166c3e1804787ea031a00cc04d008e005c03f833100320082023c04d008e0194141835b067a060c06e839d00c5015e2c283a0808f009402380650b4a0084323804d00ae01fc00cc2b5003211940ed8461032a068c0664057804a0044088404780ae013437b804680cb0084032804d0106024404c852b01910266032804d0b561102048c0a70041020e010809b004a021c04c808300ca043c00880b30546058c05b800908d2187429585e880cb026c0b08025009a0364080806502c600240c2893a80cb026c080816112761614066404d804a04bc0128093009a049406a404d81e2040a006c0210b56026c198815301160da432a86af0019011e0088130804b0044072809f008e03ac012810b012204c2012c0eb0162066c012404781ca027c02680650546196c0708047021d038632d82a301c23a44023813a81c3011c05b404d813e0194026810b01a2039c08d8114809b039404f806501c202e404e80690336187427e804d0ca5038608d8c6f01ee050204fc09f021e027c008812b009e0024032803c813f0394032801101c2044c098833d009e027c08f81028227013c00b817881f72cb408140e5802204cc05580e180c601960088065026602ac089808a80cb0e6c00880e502160384095810f01a203042cf8065070d0386072810b00220e6c07d8131067a04e41d180e0827300440858131067a04e4070c009178e038209cc011021602cc098833d06b609f40b8411f867a223c08f8657032a2fc407540fb81ca053c085816b01f605b2085c331027103ee07d804f021503ee004810301f62faa0b8c5d90cfa00842d3847d01b905b600a865b01b105ae072839b03b6240c00480170746077c39180870d02169c77d80b6829f26340a7815180de02da0a7c51500fe0e6c0a781db03be240c004414f931a196c08ac06f02d103960a780e5073605440b58115117a02da0b5c01102a201c405fc98d017e03da072c14f009e00241d18011020601240b5804f00121b9416484a7024603920b5c15b016219f40cb8bb882a30044075814101f23634383800903b6240a0a7c011021e027408e812a82931c240b441398c7a1edc00b40d781fa035a05fc0fd017d049e0f386e4824b15dc0814007800e0332089c5b30205007627b801c80570634490802a81ef01bc051405b80b60d72078c0fb00420cc400b82c502360b24150839b03b6118447280cc81c3008450080cc806b00d401040cf858a))) (q (q (ReplayFast.packedGroup 4 0x51a005c2830006001c127807d012d0026001800902d2187427f8653020a0402004c00100060cf42a7816700be00d403b80a28007004c00b800b001200040438003001a0cf400a80dc802f004c0088009000e005c0b38c0f0042066403c8979019a169c31282030aea06a41428088802f000c004801702b20e7c004803d016d005e01c80068027004400b800d002601c200ac39f0079004e0048013000e00c40d2836f1435004e00b800300121c8c00d839f0676062415a80070c7a004c0d28bdf06de019c32386fd0645004e009801700220064059818f002900660068009005e006200ac003001203fc391858b073e23e2009c0110026000c01b4013801a000c00980150e461bdc0a640158012117c00a40138006002406c80dd030a0e7c5d8400d80120004077800d002e05840088b0d02650036008800101de04cc00481df000e000405e800302a6311c1128a1b0002001c0458607012a303c6a58001011602f409f81608007004400180070046040c00680b3016e04dc25c82c517860d7c00e400d8002040c0018009001a02f43758132801b0024010852b0206000c0038023001a028c05880d303be0d7c009400d8c360092001c021002e000c004801103320fec05a4003800600fc0108009002e0afc0118007001a05a406c80db01ce) (ReplayFast.packedGroup 3 0x640038003012a06341fa80850029006600c802d119e001c0018019134203cc03b81db059202d200cc0070012025401580178006001c0048095004206341fa83e7002b32b406640098006002400a801b00ee01c400c8003009e000400b80a08033000c03b811d0145005e001804f02fa224c00b80188037002400d81af1126117c0ac401b82de007c0a64019819a22cc0104017800600841348033036d005605b801f0e450026001800707ce00540048007016e000c06683c10b0e129c1af40158006002e039800680130024005809b0027009c09e400b8006001c006800b03b61574066893d0041003600380030b0a)) (q (ReplayFast.packedGroup 2 0x140008041000e022c30e893106d20072002c003002a0014027800908be004c07f4009802a005c0018005009e001c0048095006e1c8c0a6814300d6037402980570199001600b800502b6117407540058012001c002801700120064001859f000e03cc16481db014a003c0034019802e055a00ac0210012) (q (ReplayFast.packedGroup 1 0x14045800902a6002c020800d00420f9c066861f078216a429685668017000c00080050012002c0a94009800200140018009009e11740af40098042) (ReplayFast.packedGroup 0 0x23200440018001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29826 : (runProg 6 (evenMask 217) (s29826,get4 s29826 0) p29826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h46 h54 h58 h61 h63 h64 h76 h77 h84 h86 h91 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s29826 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4683,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5643 u117 117),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1897,(R Z6560 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z7667,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z267,(R Z4896 u76 76),Z267,Z267⟩,⟨Z1196,(R (R Z5798 u107 107) u117 117),Z1196,Z1196⟩,⟨Z2151,Z6818,Z2151,Z2151⟩,Z3388⟩,⟨⟨Z472,(R Z5239 u86 86),Z472,Z472⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z6022 u116 116),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u63 Z2418 63),Z6956,(R u63 Z2418 63),(R u63 Z2418 63)⟩,(R Z4020 u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5393 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z6272 u77 77),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u36 Z2669 36),Z7211,(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R Z4388 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4724,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5728 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1956,Z6632,Z1956,Z1956⟩,⟨(R u121 Z3046 121),(R Z7744 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4966,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z5820,Z1235,Z1235⟩,⟨Z2208,Z6849,Z2208,Z2208⟩,Z3473⟩,⟨⟨Z515,(R (R Z5273 u86 86) u117 117),Z515,Z515⟩,⟨Z1484,Z6070,Z1484,Z1484⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7040,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z4080⟩,⟨⟨Z780,Z5518,Z780,Z780⟩,⟨(R u36 Z1726 36),Z6352,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 Z2812 126),(R Z7308 u77 77),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4794 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5750,Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6719,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3199 126),(R Z7801 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5016,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1296,(R Z5848 u117 117),Z1296,Z1296⟩,⟨Z2255,(R Z6885 u77 77),Z2255,Z2255⟩,Z3610⟩,⟨⟨Z615,(R (R Z5303 u86 86) u117 117),Z615,Z615⟩,⟨(R u63 Z1563 63),Z6136,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2576,(R Z7067 u77 77),Z2576,Z2576⟩,(R Z4215 u86 86)⟩,⟨⟨(R u1 Z814 1),Z5564,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1773 36),Z6416,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2876 u127 127),(R Z7502 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4568⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5775 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2044 40),(R Z6762 u116 116),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z3322⟩,⟨⟨(R u1 Z398 1),(R Z5047 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1375 91),Z5974,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2310,(R Z6918 u77 77),Z2310,Z2310⟩,Z3868⟩,⟨⟨Z690,Z5371,Z690,Z690⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6204,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2630,Z7112,Z2630,Z2630⟩,Z4284⟩,⟨⟨(R Z885 u20 20),Z5611,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z6492,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u57 Z2941 57),Z7587,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4688,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),(R Z5648 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1908,Z6572,Z1908,Z1908⟩,⟨(R u121 Z2964 121),Z7675,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z288,(R Z4921 u86 86),Z288,Z288⟩,⟨(R Z1203 u20 20),(R (R Z5803 u107 107) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6827 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3422⟩,⟨⟨Z484,(R (R Z5259 u86 86) u107 107),Z484,Z484⟩,⟨Z1433,Z6036,Z1433,Z1433⟩,⟨Z2431,Z6991,Z2431,Z2431⟩,(R Z4031 u76 76)⟩,⟨⟨(R u71 Z739 71),(R Z5399 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1689 65),Z6296,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R Z7250 u28 28),Z2677,Z2677⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4749 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z5733,Z1027,Z1027⟩,⟨(R (R Z1971 u104 104) u110 110),Z6652,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7753 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z325 71),Z4977,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1253 57),(R Z5828 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2243,(R Z6861 u116 116),Z2243,Z2243⟩,Z3501⟩,⟨⟨Z547,(R (R Z5278 u86 86) u107 107),Z547,Z547⟩,⟨(R Z1498 u77 77),Z6092,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u57 Z2509 57),Z7046,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4092⟩,⟨⟨Z788,Z5540,Z788,Z788⟩,⟨Z1746,Z6360,Z1746,Z1746⟩,⟨Z2826,(R Z7337 u77 77),Z2826,Z2826⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4817 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5756 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),Z6731,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7822,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5023 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5857 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2259 36),Z6889,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3663⟩,⟨⟨Z623,(R (R Z5308 u86 86) u117 117),Z623,Z623⟩,⟨Z1581,Z6160,Z1581,Z1581⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7073,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4233 u86 86)⟩,⟨⟨(R u1 Z830 1),(R Z5577 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6444 u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2885,Z7521,Z2885,Z2885⟩,Z4584⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4871 u76 76) u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1161 71),Z5780,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z6772 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3328⟩,⟨⟨(R u65 Z421 65),Z5054,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1385 91),Z5986,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6923 u77 77),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,(R (R Z3982 u76 76) u86 86)⟩,⟨⟨(R (R Z701 u77 77) u110 110),Z5376,(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨Z1638,(R Z6226 u116 116),Z1638,Z1638⟩,⟨(R Z2635 u179 179),(R Z7130 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4295⟩,⟨⟨(R u84 Z904 84),(R Z5618 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1833 36),Z6512,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7616 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4700,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1007 84),(R Z5713 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1922 u117 117),(R Z6594 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7696 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4932 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u84 Z1213 84),(R Z5808 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2171,Z6838,Z2171,Z2171⟩,Z3443⟩,⟨⟨(R Z488 u76 76),(R Z5263 u86 86),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1459,Z6048,Z1459,Z1459⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6999 u28 28) u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R Z4040 u76 76)⟩,⟨⟨(R u71 Z751 71),Z5406,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),(R Z6312 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2731,(R Z7256 u28 28),Z2731,Z2731⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4777 u76 76) u86 86),Z35,Z35⟩,⟨Z1047,Z5738,Z1047,Z1047⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6694 u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3107,(R (R Z7764 u28 28) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z329 71),Z4989,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),(R Z5833 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2247 36),(R Z6867 u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3519⟩,⟨⟨Z553,(R (R Z5288 u86 86) u117 117),Z553,Z553⟩,⟨(R u126 Z1536 126),Z6104,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),(R Z7055 u77 77),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4108 u117 117)⟩,⟨⟨Z800,(R Z5551 u107 107),Z800,Z800⟩,⟨Z1758,Z6380,Z1758,Z1758⟩,⟨(R u63 Z2836 63),(R Z7392 u77 77),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4857 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z5761,Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z6746 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z362 71),Z5031,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1336,(R Z5864 u117 117),Z1336,Z1336⟩,⟨Z2280,Z6893,Z2280,Z2280⟩,Z3689⟩,⟨⟨Z654,Z5342,Z654,Z654⟩,⟨(R u91 Z1590 91),(R Z6172 u77 77),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2608 u116 116),Z7084,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4243 u86 86)⟩,⟨⟨(R u65 Z847 65),(R Z5582 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1820 36),(R Z6456 u28 28),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2908,Z7539,Z2908,Z2908⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4876 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5786,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z6791 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3372⟩,⟨⟨(R Z436 u77 77),(R (R Z5204 u86 86) u117 117),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u91 Z1389 91),Z5996,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2345 u77 77) u110 110),Z6932,(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,(R Z3998 u76 76)⟩,⟨⟨Z705,(R Z5382 u107 107),Z705,Z705⟩,⟨Z1646,(R Z6240 u77 77),Z1646,Z1646⟩,⟨(R Z2660 u116 116),(R Z7136 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4303⟩,⟨⟨(R Z915 u86 86),Z5626,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6532,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u121 Z2952 121),(R Z7645 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4660 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4711 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R Z5718 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z1928 40),Z6604,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z3021 57),Z7727,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4944,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1226 84),(R Z5814 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2187 u110 110),(R Z6844 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3449⟩,⟨⟨(R Z492 u76 76),(R Z5269 u86 86),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6058,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7023,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4056 u86 86)⟩,⟨⟨Z771,Z5415,Z771,Z771⟩,⟨(R u65 Z1704 65),Z6328,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7295 u77 77),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4416⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4782 u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1072 u86 86) u117 117),Z5744,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6712 u116 116),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7780 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z5010,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5843 u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u36 Z2251 36),Z6878,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3546⟩,⟨⟨Z561,(R Z5296 u86 86),Z561,Z561⟩,⟨(R Z1547 u86 86),Z6116,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2556 u117 117),(R Z7059 u77 77),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4116⟩,⟨⟨(R Z807 u76 76),Z5559,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1762 u100 100),Z6400,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7451 u28 28) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4544⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5766,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6757,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z368 71),(R Z5038 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1340,Z5956,Z1340,Z1340⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6899 u116 116),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3821⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5366,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1614,Z6188,Z1614,Z1614⟩,⟨Z2613,Z7089,Z2613,Z2613⟩,Z4260⟩,⟨⟨Z859,Z5606,Z859,Z859⟩,⟨(R u40 (R u36 Z1824 36) 40),Z6472,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7568 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4887 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5793 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6806,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨Z453,(R Z5227 u86 86),Z453,Z453⟩,⟨(R u91 Z1393 91),Z6004,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2402,Z6940,Z2402,Z2402⟩,(R Z4010 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5387 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1656 u128 128),(R (R Z6256 u28 28) u77 77),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2664 u116 116),(R Z7176 u77 77),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4372⟩,⟨⟨(R (R Z941 u20 20) u27 27),Z5632,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1888,(R Z6544 u28 28),Z1888,Z1888⟩,⟨(R u121 Z2956 121),(R Z7651 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4684,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5644,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1898,(R (R Z6562 u28 28) u116 116),Z1898,Z1898⟩,⟨(R u121 Z2961 121),(R Z7671 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R (R Z4898 u76 76) u117 117),Z268,Z268⟩,⟨Z1197,(R Z5799 u107 107),Z1197,Z1197⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6819 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3390⟩,⟨⟨Z473,(R Z5240 u86 86),Z473,Z473⟩,⟨(R u91 Z1427 91),(R Z6024 u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u63 Z2420 63),(R Z6972 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,(R Z4022 u76 76)⟩,⟨⟨(R u7 Z723 7),Z5395,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z6284 u77 77),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R Z7217 u28 28),Z2671,Z2671⟩,Z4389⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4740 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5729,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1957,Z6644,Z1957,Z1957⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7746 u28 28) u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4968,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),Z5821,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u171 171),Z6850,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3491⟩,⟨⟨(R Z519 u27 27),(R Z5274 u86 86),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1495,Z6074,Z1495,Z1495⟩,⟨(R (R Z2505 u104 104) u128 128),Z7041,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z4082⟩,⟨⟨Z782,Z5519,Z782,Z782⟩,⟨Z1729,Z6354,Z1729,Z1729⟩,⟨(R u126 Z2815 126),(R Z7316 u77 77),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4795 u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z5753 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6720,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3204 126),Z7804,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5017 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5850,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2256 36),Z6886,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3611⟩,⟨⟨Z618,(R Z5304 u86 86),Z618,Z618⟩,⟨(R u63 Z1569 63),Z6138,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7068,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4216 u86 86)⟩,⟨⟨(R u1 Z817 1),Z5570,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z6424,Z1791,Z1791⟩,⟨(R (R Z2877 u117 117) u127 127),Z7503,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4571⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4868 u76 76) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z5776,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z6766 u77 77),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,Z3323⟩,⟨⟨(R u1 Z404 1),Z5049,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1377 91),Z5976,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2313,(R Z6919 u77 77),Z2313,Z2313⟩,(R Z3895 u76 76)⟩,⟨⟨Z692,(R Z5373 u107 107),Z692,Z692⟩,⟨Z1634,Z6208,Z1634,Z1634⟩,⟨Z2631,(R Z7118 u28 28),Z2631,Z2631⟩,Z4286⟩,⟨⟨(R u84 Z892 84),(R Z5613 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6496 u28 28),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u57 Z2945 57),(R Z7593 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4636 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4695 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),Z5650,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1919,Z6576,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7687 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z291,(R Z4926 u86 86),Z291,Z291⟩,⟨(R Z1205 u20 20),(R Z5804 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6828,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3425⟩,⟨⟨Z485,(R Z5260 u86 86),Z485,Z485⟩,⟨(R u84 Z1435 84),(R Z6040 u77 77),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6993 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,(R Z4032 u76 76)⟩,⟨⟨(R u71 Z740 71),Z5401,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z6300,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u36 Z2678 36),(R Z7253 u28 28),(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4403⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4773 u76 76) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5734 u117 117),Z1032,Z1032⟩,⟨(R (R Z1972 u104 104) u110 110),Z6664,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7755 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z326 71),Z4983,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1254 57),Z5829,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u36 Z2244 36),Z6863,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3503⟩,⟨⟨Z548,(R (R (R Z5281 u86 86) u107 107) u117 117),Z548,Z548⟩,⟨(R Z1499 u77 77),(R Z6094 u116 116),(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u57 Z2512 57),Z7052,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4100⟩,⟨⟨Z794,Z5544,Z794,Z794⟩,⟨Z1755,(R Z6364 u28 28),Z1755,Z1755⟩,⟨(R u63 Z2827 63),(R (R Z7358 u28 28) u77 77),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4822 u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5757 u107 107) u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),(R Z6732 u77 77),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 Z3228 63),(R Z7828 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5025 u107 107) u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1322,(R Z5858 u117 117),Z1322,Z1322⟩,⟨(R u36 Z2260 36),Z6890,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3665⟩,⟨⟨Z625,(R Z5310 u86 86),Z625,Z625⟩,⟨Z1582,(R Z6162 u116 116),Z1582,Z1582⟩,⟨Z2596,Z7076,Z2596,Z2596⟩,(R Z4236 u86 86)⟩,⟨⟨(R u65 Z840 65),Z5578,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6448,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u40 Z2888 40),(R Z7527 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1163 71),Z5781,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z6776 u77 77),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351⟩,⟨⟨(R u65 Z422 65),(R Z5197 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1386 91),Z5988,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6925 u77 77),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R (R Z3984 u76 76) u86 86)⟩,⟨⟨(R (R Z702 u77 77) u110 110),(R Z5378 u117 117),(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,⟨Z1640,(R Z6228 u116 116),Z1640,Z1640⟩,⟨Z2652,(R Z7133 u28 28),Z2652,Z2652⟩,Z4296⟩,⟨⟨(R u84 Z905 84),(R (R Z5621 u107 107) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1834 36),Z6524,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u121 Z2949 121),Z7622,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4703,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1008 84),Z5714,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1923 u117 117),(R Z6596 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3018,Z7698,Z3018,Z3018⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4933 u86 86) u117 117),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u84 Z1215 84),(R Z5809 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2177,(R Z6840 u28 28),Z2177,Z2177⟩,Z3445⟩,⟨⟨(R Z489 u76 76),(R (R Z5264 u86 86) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1461,Z6052,Z1461,Z1461⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7000 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R Z4042 u76 76)⟩,⟨⟨(R Z754 u77 77),Z5409,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u65 Z1700 65),Z6316,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z7276 u116 116),Z2735,Z2735⟩,Z4412⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4779 u76 76) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R Z5739 u117 117),Z1049,Z1049⟩,⟨Z1977,(R Z6704 u116 116),Z1977,Z1977⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7765 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z5006,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1271 121),Z5835,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6868,Z2248,Z2248⟩,Z3521⟩,⟨⟨Z555,(R Z5289 u86 86),Z555,Z555⟩,⟨(R u126 Z1539 126),(R Z6108 u77 77),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2542 121),(R Z7056 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4112⟩,⟨⟨Z804,(R Z5552 u107 107),Z804,Z804⟩,⟨(R Z1759 u100 100),Z6392,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u63 Z2839 63),(R (R Z7397 u77 77) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4859 u76 76) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5763,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z6748 u77 77),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z363 71),(R Z5032 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1337,Z5866,Z1337,Z1337⟩,⟨(R (R Z2289 u100 100) u107 107),Z6894,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3696⟩,⟨⟨Z657,(R Z5348 u117 117),Z657,Z657⟩,⟨(R u91 Z1591 91),Z6176,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2610 u116 116),Z7086,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4244 u86 86)⟩,⟨⟨(R u65 Z849 65),Z5584,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1821 36),Z6460,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7550 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4879 u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5789 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2115 121),Z6794,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨Z440,(R Z5206 u86 86),Z440,Z440⟩,⟨(R u91 Z1390 91),Z5998,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2346 u77 77) u110 110),Z6934,(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,(R Z4000 u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5383 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,(R Z6244 u77 77),Z1649,Z1649⟩,⟨(R Z2661 u116 116),(R Z7156 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4304⟩,⟨⟨Z917,(R Z5628 u117 117),Z917,Z917⟩,⟨(R u36 Z1838 36),(R Z6536 u28 28),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u121 Z2953 121),(R Z7648 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4712 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5721 u107 107) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,Z6620,Z1931,Z1931⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7737 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4945,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1227 84),Z5817,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2188 u110 110),(R Z6845 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3469⟩,⟨⟨Z493,(R Z5270 u86 86),Z493,Z493⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6060,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2487,Z7031,Z2487,Z2487⟩,Z4060⟩,⟨⟨Z774,(R Z5512 u107 107),Z774,Z774⟩,⟨Z1712,Z6340,Z1712,Z1712⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7297 u28 28) u77 77),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4428⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4790 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1073 u86 86) u117 117),Z5745,(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6713,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7791,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z5013,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),Z5844,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,(R Z6879 u116 116),Z2252,Z2252⟩,Z3547⟩,⟨⟨Z564,(R Z5298 u86 86),Z564,Z564⟩,⟨Z1553,Z6124,Z1553,Z1553⟩,⟨Z2560,(R Z7061 u77 77),Z2560,Z2560⟩,(R Z4192 u86 86)⟩,⟨⟨(R Z809 u76 76),Z5561,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,Z6404,Z1763,Z1763⟩,⟨(R (R Z2873 u117 117) u127 127),Z7462,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4863 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z5768,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6758,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,Z3318⟩,⟨⟨Z387,Z5040,Z387,Z387⟩,⟨(R u91 Z1372 91),Z5960,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6900,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3823⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5368,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6192,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2619,(R Z7097 u28 28),Z2619,Z2619⟩,Z4264⟩,⟨⟨Z864,(R Z5608 u107 107),Z864,Z864⟩,⟨(R u40 (R u36 Z1825 36) 40),Z6484,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7570,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4891 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,(R Z5794 u107 107),Z1177,Z1177⟩,⟨(R Z2131 u107 107),Z6811,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3384⟩,⟨⟨Z456,(R (R Z5231 u86 86) u117 117),Z456,Z456⟩,⟨(R u91 Z1421 91),Z6008,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u63 Z2404 63),Z6943,(R u63 Z2404 63),(R u63 Z2404 63)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5388 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1657 u128 128),(R Z6260 u77 77),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2665,(R Z7177 u77 77),Z2665,Z2665⟩,Z4377⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z5636,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1893,(R Z6548 u28 28),Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z7659,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4685,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z997 84),Z5645,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,(R Z6566 u28 28),Z1899,Z1899⟩,⟨(R u121 Z2962 121),Z7672,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z269,(R (R Z4899 u76 76) u117 117),Z269,Z269⟩,⟨Z1198,(R Z5800 u107 107),Z1198,Z1198⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6822,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3413⟩,⟨⟨Z476,(R (R Z5243 u86 86) u117 117),Z476,Z476⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6028,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2423,Z6976,Z2423,Z2423⟩,(R Z4028 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5397,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1677 1),(R (R Z6288 u77 77) u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u36 Z2672 36),(R Z7228 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4747 u76 76) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5730,Z1023,Z1023⟩,⟨Z1960,(R Z6646 u116 116),Z1960,Z1960⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7750 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4971,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),(R Z5824 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2212 u171 171),Z6856,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3498⟩,⟨⟨(R u91 Z531 91),(R Z5275 u86 86),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1496 u77 77),Z6076,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7042,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z4084⟩,⟨⟨Z783,Z5534,Z783,Z783⟩,⟨Z1743,Z6356,Z1743,Z1743⟩,⟨(R (R Z2821 u86 86) u117 117),(R Z7335 u77 77),(R (R Z2821 u86 86) u117 117),(R (R Z2821 u86 86) u117 117)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4796 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R Z5754 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6724,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3206 126),(R Z7813 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z340 7),Z5019,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5854,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u36 Z2257 36),Z6887,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3613⟩,⟨⟨Z620,(R Z5305 u86 86),Z620,Z620⟩,⟨(R Z1574 u27 27),Z6144,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7070,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4224 u86 86)⟩,⟨⟨(R u1 Z823 1),(R Z5573 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6428,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2878,Z7506,Z2878,Z2878⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4869 u76 76) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),Z5777,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2054 40),(R (R Z6769 u28 28) u77 77),(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z3325⟩,⟨⟨(R u1 Z405 1),(R Z5051 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1378 91),Z5980,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6920 u77 77),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z3939 u107 107)⟩,⟨⟨Z695,Z5374,Z695,Z695⟩,⟨Z1635,Z6212,Z1635,Z1635⟩,⟨Z2632,Z7122,Z2632,Z2632⟩,Z4291⟩,⟨⟨(R u84 Z894 84),Z5615,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z6500,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u57 Z2946 57),(R (R Z7595 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4696 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),Z5711,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1920 u117 117),Z6580,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4927 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1206,(R Z5805 u107 107),Z1206,Z1206⟩,⟨Z2164,Z6832,Z2164,Z2164⟩,Z3427⟩,⟨⟨Z486,(R Z5261 u86 86),Z486,Z486⟩,⟨(R u84 Z1438 84),Z6044,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6995 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u71 Z748 71),Z5403,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z6304,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u36 Z2680 36),(R Z7254 u28 28),(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4405 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4774 u76 76) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z5735,Z1044,Z1044⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6668 u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7757 u28 28) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z327 71),Z4985,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5830,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2245,Z6865,Z2245,Z2245⟩,Z3505⟩,⟨⟨Z550,(R (R Z5283 u86 86) u107 107),Z550,Z550⟩,⟨(R u126 Z1530 126),(R Z6096 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2518 57),(R Z7053 u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4103⟩,⟨⟨Z798,Z5548,Z798,Z798⟩,⟨Z1756,Z6368,Z1756,Z1756⟩,⟨(R u63 Z2830 63),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4524⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4824 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5758 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),(R Z6738 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z3229 63),(R Z7830 u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5027 u107 107),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1328,Z5860,Z1328,Z1328⟩,⟨Z2261,(R Z6891 u28 28),Z2261,Z2261⟩,Z3666⟩,⟨⟨Z652,(R Z5336 u117 117),Z652,Z652⟩,⟨(R u91 Z1584 91),(R Z6164 u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2605,Z7081,Z2605,Z2605⟩,(R (R Z4239 u86 86) u117 117)⟩,⟨⟨(R u65 Z843 65),Z5579,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z6450,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u40 Z2897 40),(R (R Z7529 u28 28) u116 116),(R u40 Z2897 40),(R u40 Z2897 40)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4873 u76 76) u107 107),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1165 71),(R Z5783 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),(R Z6783 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R Z5198 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1387 91),(R Z5990 u28 28),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2332,(R Z6926 u77 77),Z2332,Z2332⟩,(R Z3988 u76 76)⟩,⟨⟨(R (R Z703 u77 77) u110 110),Z5379,(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨Z1643,Z6232,Z1643,Z1643⟩,⟨Z2657,(R Z7134 u28 28),Z2657,Z2657⟩,(R Z4299 u117 117)⟩,⟨⟨(R u84 Z906 84),(R Z5623 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z6526 u116 116),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u121 Z2950 121),(R Z7633 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4704,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),Z5715,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,Z6600,Z1924,Z1924⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7716 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4935 u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1217,(R (R Z5811 u107 107) u117 117),Z1217,Z1217⟩,⟨(R Z2183 u110 110),(R Z6841 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3446⟩,⟨⟨(R Z490 u76 76),(R Z5266 u86 86),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1464,Z6054,Z1464,Z1464⟩,⟨Z2454,Z7012,Z2454,Z2454⟩,(R Z4043 u76 76)⟩,⟨⟨Z758,Z5410,Z758,Z758⟩,⟨(R u65 Z1701 65),Z6320,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,Z7287,Z2738,Z2738⟩,Z4413⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4780 u76 76) u86 86) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1060,Z5740,Z1060,Z1060⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6708,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7766 u28 28) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z5007,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5839 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2249,Z6871,Z2249,Z2249⟩,Z3524⟩,⟨⟨Z557,(R Z5290 u86 86),Z557,Z557⟩,⟨(R u126 Z1542 126),Z6112,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),(R Z7057 u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4113⟩,⟨⟨(R Z805 u76 76),(R (R Z5555 u107 107) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1760 u100 100),(R Z6394 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2840 63),Z7428,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4540 u117 117)⟩⟩,⟨⟨⟨Z88,(R Z4860 u76 76),Z88,Z88⟩,⟨(R u7 Z1135 7),(R Z5764 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2024 u104 104),(R Z6754 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z365 71),Z5034,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1338,(R Z5869 u117 117),Z1338,Z1338⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6895,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3754⟩,⟨⟨Z663,Z5350,Z663,Z663⟩,⟨(R Z1603 u127 127),Z6180,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2611,Z7087,Z2611,Z2611⟩,(R Z4247 u86 86)⟩,⟨⟨(R u65 Z854 65),Z5601,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1822 36),Z6464,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7553,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4881 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5791 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2117 121),Z6795,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨Z446,(R Z5222 u86 86),Z446,Z446⟩,⟨(R u91 Z1391 91),Z6000,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2347 u77 77),(R Z6936 u28 28),(R Z2347 u77 77),(R Z2347 u77 77)⟩,(R Z4006 u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5384 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1654 u128 128),(R Z6248 u77 77),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2662 u116 116),Z7159,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4307⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5629,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1871,(R Z6538 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z7649 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4716 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5722 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u40 Z1937 40),(R Z6622 u116 116),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7739 u28 28) u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4948 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1228,Z5818,Z1228,Z1228⟩,⟨Z2194,(R (R Z6846 u28 28) u116 116),Z2194,Z2194⟩,Z3470⟩,⟨⟨Z500,(R Z5271 u86 86),Z500,Z500⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6064 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7036 u116 116),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z4068⟩,⟨⟨Z777,Z5513,Z777,Z777⟩,⟨(R u36 Z1723 36),(R Z6344 u116 116),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7298 u77 77),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4791 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5747 u117 117),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨(R u7 Z1990 7),Z6714,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7796 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z5014,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z5845,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2253 36),(R Z6881 u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3550⟩,⟨⟨Z606,(R (R Z5299 u86 86) u117 117),Z606,Z606⟩,⟨(R u63 Z1557 63),Z6126,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2564,(R Z7062 u77 77),Z2564,Z2564⟩,(R Z4200 u86 86)⟩,⟨⟨(R Z810 u76 76),(R Z5562 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1764 u100 100),Z6408,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2874 u117 117),(R Z7472 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4864 u76 76) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5770 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 (R u36 Z2041 36) 40),Z6760,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,Z3319⟩,⟨⟨(R u1 Z389 1),(R Z5043 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1373 91),(R Z5968 u77 77),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6907 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3854⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5369 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6196 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2620,Z7106,Z2620,Z2620⟩,Z4272⟩,⟨⟨Z873,Z5609,Z873,Z873⟩,⟨(R u36 Z1827 36),(R Z6486 u116 116),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u57 Z2939 57),Z7572,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4624⟩⟩,⟨⟨⟨Z247,(R Z4892 u76 76),Z247,Z247⟩,⟨Z1182,(R Z5796 u107 107),Z1182,Z1182⟩,⟨Z2136,(R Z6816 u116 116),Z2136,Z2136⟩,Z3385⟩,⟨⟨Z459,(R Z5233 u86 86),Z459,Z459⟩,⟨(R u91 (R u84 Z1422 84) 91),Z6016,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R u63 Z2407 63),Z6953,(R u63 Z2407 63),(R u63 Z2407 63)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z719 7),Z5390,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1658 u128 128),(R Z6264 u77 77),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2667,(R (R Z7178 u28 28) u77 77),Z2667,Z2667⟩,Z4380⟩,⟨⟨(R Z943 u27 27),(R Z5639 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1894,(R Z6554 u28 28),Z1894,Z1894⟩,⟨(R u121 Z2958 121),Z7660,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4679 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4687,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z998 84),(R Z5647 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R Z6568 u28 28),Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z7674,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,(R Z4901 u76 76),Z270,Z270⟩,⟨Z1202,(R Z5802 u107 107),Z1202,Z1202⟩,⟨(R (R Z2160 u58 58) u170 170),Z6823,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3415⟩,⟨⟨Z483,(R Z5245 u86 86),Z483,Z483⟩,⟨(R u84 Z1431 84),Z6032,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2429,Z6981,Z2429,Z2429⟩,(R Z4030 u76 76)⟩,⟨⟨(R u71 Z736 71),Z5398,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1678 1),(R Z6292 u77 77),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u36 Z2674 36),(R Z7238 u28 28),(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4748 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z5732,Z1025,Z1025⟩,⟨Z1969,(R Z6648 u116 116),Z1969,Z1969⟩,⟨Z3071,(R (R Z7752 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),(R Z4975 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),Z5826,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,Z6859,Z2242,Z2242⟩,Z3500⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5277 u86 86) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1497 u77 77),Z6080,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2507,(R Z7043 u28 28),Z2507,Z2507⟩,(R Z4088 u107 107)⟩,⟨⟨Z784,Z5535,Z784,Z784⟩,⟨Z1744,Z6358,Z1744,Z1744⟩,⟨Z2825,(R Z7336 u77 77),Z2825,Z2825⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4797 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z5755 u107 107),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z6729 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3208 126),(R Z7817 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5022 u107 107),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5855,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2258,Z6888,Z2258,Z2258⟩,Z3645⟩,⟨⟨Z621,(R (R Z5307 u86 86) u117 117),Z621,Z621⟩,⟨(R u91 Z1580 91),Z6148,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7072 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4228 u86 86)⟩,⟨⟨(R u1 Z828 1),Z5575,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1814 u100 100),Z6440,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u40 Z2884 40),Z7511,(R u40 Z2884 40),(R u40 Z2884 40)⟩,Z4580⟩⟩,⟨⟨⟨Z141,(R (R Z4870 u76 76) u107 107),Z141,Z141⟩,⟨(R u71 Z1158 71),(R Z5779 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z6770 u77 77),Z2083,Z2083⟩,Z3326⟩,⟨⟨(R u65 Z415 65),(R Z5052 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1384 91),Z5984,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6922 u28 28) u77 77),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z3976 u76 76)⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z5375,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨Z1637,Z6224,Z1637,Z1637⟩,⟨(R Z2634 u179 179),(R Z7129 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4292⟩,⟨⟨Z899,(R Z5617 u107 107),Z899,Z899⟩,⟨(R u36 Z1832 36),Z6508,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u57 Z2947 57),Z7612,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4699,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),Z5712,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1921 u117 117),Z6592,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z295,(R Z4931 u86 86),Z295,Z295⟩,⟨(R Z1207 u20 20),(R (R Z5807 u107 107) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2166,(R Z6837 u116 116),Z2166,Z2166⟩,Z3428⟩,⟨⟨(R Z487 u76 76),(R Z5262 u86 86),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1447,Z6046,Z1447,Z1447⟩,⟨(R Z2451 u127 127),(R Z6997 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z5404 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z6308,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u36 Z2683 36),(R (R Z7255 u28 28) u116 116),(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4775 u76 76) u86 86) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z5736,Z1046,Z1046⟩,⟨(R Z1975 u110 110),Z6672,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7763 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4987 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1268 121),(R Z5832 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2246,Z6866,Z2246,Z2246⟩,Z3517⟩,⟨⟨Z551,(R Z5287 u86 86),Z551,Z551⟩,⟨(R u126 Z1533 126),Z6100,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2535 121),(R Z7054 u77 77),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4104⟩,⟨⟨Z799,Z5549,Z799,Z799⟩,⟨Z1757,Z6376,Z1757,Z1757⟩,⟨(R u63 Z2833 63),(R (R Z7381 u77 77) u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4528⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4836 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5759 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),Z6741,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 Z3230 63)⟩,⟨⟨(R u71 Z361 71),Z5030,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1331,(R Z5863 u117 117),Z1331,Z1331⟩,⟨(R u36 Z2262 36),Z6892,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3670⟩,⟨⟨Z653,Z5338,Z653,Z653⟩,⟨(R u91 Z1585 91),Z6168,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2607 u116 116),Z7083,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4240 u86 86) u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5581 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z6452,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7530 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4874 u76 76) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5784 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),Z6786,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3357⟩,⟨⟨(R u65 Z428 65),(R Z5202 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1388 91),(R Z5992 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2344 u77 77) u110 110),(R Z6931 u77 77),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,(R Z3996 u76 76)⟩,⟨⟨(R Z704 u110 110),Z5380,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1644,(R Z6236 u77 77),Z1644,Z1644⟩,⟨Z2658,(R (R Z7135 u28 28) u116 116),Z2658,Z2658⟩,(R Z4300 u117 117)⟩,⟨⟨Z910,Z5625,Z910,Z910⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z6528 u116 116),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u121 Z2951 121),Z7642,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4709 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),(R Z5717 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u40 Z1925 40),Z6602,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z3020 57),Z7717,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4942,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1225 84),(R (R Z5812 u107 107) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2185 u110 110),(R Z6842 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3447⟩,⟨⟨Z491,(R (R Z5268 u86 86) u107 107),Z491,Z491⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6056,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u40 Z2463 40),(R Z7020 u116 116),(R u40 Z2463 40),(R u40 Z2463 40)⟩,(R Z4044 u76 76)⟩,⟨⟨Z770,(R Z5413 u117 117),Z770,Z770⟩,⟨(R u65 Z1703 65),Z6324,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7293 u77 77),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4415⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4781 u76 76) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u86 86),Z5741,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6710 u116 116),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z3120 u128 128),(R (R Z7768 u28 28) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5008 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5841,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u36 Z2250 36),(R Z6872 u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3545⟩,⟨⟨Z559,(R (R Z5294 u86 86) u117 117),Z559,Z559⟩,⟨(R u126 Z1545 126),Z6114,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2548 121),(R (R Z7058 u28 28) u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4115⟩,⟨⟨(R Z806 u76 76),(R Z5557 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1761 u100 100),(R Z6396 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2848,(R Z7449 u28 28),Z2848,Z2848⟩,Z4543⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4861 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z5765,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6756,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z366 71),Z5036,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1339,Z5954,Z1339,Z1339⟩,⟨(R (R Z2291 u76 76) u107 107),Z6898,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3756⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5363,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z6184,Z1606,Z1606⟩,⟨(R Z2612 u116 116),Z7088,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4248 u86 86)⟩,⟨⟨(R u65 Z856 65),(R Z5604 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z6468,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7566 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4612 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4883 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5792 u107 107) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2119 121),(R Z6804 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3378⟩,⟨⟨Z452,(R Z5224 u86 86),Z452,Z452⟩,⟨(R u91 Z1392 91),Z6002,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,Z6937,Z2401,Z2401⟩,(R Z4008 u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5386 u107 107) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1655 u128 128),(R Z6252 u77 77),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2663 u116 116),(R Z7175 u77 77),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4308⟩,⟨⟨(R Z940 u20 20),Z5630,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,(R Z6542 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2955 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4723,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5723 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6628,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3032 57),(R Z7742 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4950,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1232 u86 86),(R Z5819 u117 117),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2207,(R Z6847 u28 28),Z2207,Z2207⟩,Z3471⟩,⟨⟨(R Z514 u27 27),(R Z5272 u86 86),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1475,Z6068,Z1475,Z1475⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7037 u77 77),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4072⟩,⟨⟨Z779,(R Z5517 u117 117),Z779,Z779⟩,⟨(R u36 Z1724 36),Z6348,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u126 Z2809 126),(R Z7301 u77 77),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4440⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4792 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1075 u117 117),(R Z5748 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1992 7),Z6717,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3197 126),Z7799,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z337 7),Z5015,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,(R Z5847 u117 117),Z1288,Z1288⟩,⟨Z2254,Z6884,Z2254,Z2254⟩,Z3609⟩,⟨⟨Z609,(R Z5301 u86 86),Z609,Z609⟩,⟨(R u63 Z1562 63),(R Z6132 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2570,(R (R Z7066 u77 77) u116 116),Z2570,Z2570⟩,(R Z4204 u86 86)⟩,⟨⟨Z811,Z5563,Z811,Z811⟩,⟨Z1765,(R Z6412 u28 28),Z1765,Z1765⟩,⟨(R (R Z2875 u117 117) u127 127),Z7483,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4567⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4865 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),Z5772,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6761,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,Z3320⟩,⟨⟨(R u1 Z392 1),Z5045,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1374 91),Z5972,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2295,(R Z6917 u77 77),Z2295,Z2295⟩,Z3866⟩,⟨⟨Z689,Z5370,Z689,Z689⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6200,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2623,(R Z7108 u28 28),Z2623,Z2623⟩,Z4276⟩,⟨⟨Z882,Z5610,Z882,Z882⟩,⟨(R u36 Z1828 36),(R Z6488 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u57 Z2940 57),Z7577,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4628⟩⟩,⟨⟨⟨Z265,(R Z4895 u76 76),Z265,Z265⟩,⟨Z1191,(R Z5797 u107 107),Z1191,Z1191⟩,⟨Z2140,Z6817,Z2140,Z2140⟩,Z3386⟩,⟨⟨Z462,(R Z5237 u86 86),Z462,Z462⟩,⟨(R u91 Z1424 91),Z6020,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u63 Z2413 63),Z6955,(R u63 Z2413 63),(R u63 Z2413 63)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨(R u7 Z720 7),Z5391,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z6268 u77 77),Z1659,Z1659⟩,⟨Z2668,(R Z7192 u28 28),Z2668,Z2668⟩,Z4384⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z5641,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1895,(R Z6556 u28 28),Z1895,Z1895⟩,⟨(R u121 Z2959 121),Z7663,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4680 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29826 ok29826)
