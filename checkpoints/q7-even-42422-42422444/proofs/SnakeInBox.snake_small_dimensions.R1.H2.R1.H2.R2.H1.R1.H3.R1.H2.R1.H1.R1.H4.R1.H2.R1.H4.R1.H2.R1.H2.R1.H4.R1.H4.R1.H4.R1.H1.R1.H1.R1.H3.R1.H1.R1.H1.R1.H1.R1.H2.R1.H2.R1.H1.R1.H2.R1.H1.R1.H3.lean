import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s24130 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119853881704520) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 1130534361507938372) (lf 26941055131661) (lf 26941055131661)) (node (lf 4353854988144777773078) (lf 1071975470918910040) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3244331)) (node (node (lf 918828892453707908) (lf 1117018059967381604) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12819308711) (lf 7453205256490795139080) (lf 12819308711) (lf 12819308711)) (lf 15369789635) (lf 125351037042712)) (node (node (lf 50031738724379) (lf 1103489670777962516) (lf 50031738724379) (lf 50031738724379)) (node (lf 4765294659) (lf 909804097522712588) (lf 4765294659) (lf 4765294659)) (lf 110620845065368920025317422) (lf 94562832302124)) (node (node (lf 15235063971) (lf 137999715991588) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 7010483408616565243930) (lf 58829979623499) (lf 58829979623499)) (lf 137455329968316) (lf 112155286896698))) (node (node (node (lf 106663500726404) (lf 9150566957436944203852) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288719403) (lf 134705073422430) (lf 3288719403) (lf 3288719403)) (node (lf 48933972287513) (lf 999907975907491910) (lf 48933972287513) (lf 48933972287513)) (lf 3293511)) (node (node (lf 3422773267) (lf 1130493675550572552) (lf 3422773267) (lf 3422773267)) (node (lf 1515701) (lf 1071957875511640072) (lf 1515701) (lf 1515701)) (lf 9003074083391570215076) (lf 1008926169741606936)) (node (node (lf 15944663597068) (lf 1130511268676403222) (lf 15944663597068) (lf 15944663597068)) (node (lf 46734412161093) (lf 7969687075554907602964) (lf 46734412161093) (lf 46734412161093)) (lf 974947) (lf 8265123224305089069100)) (node (node (lf 11611185285) (lf 138001058709546) (lf 11611185285) (lf 11611185285)) (node (lf 5167988748) (lf 972878685319921696) (lf 5167988748) (lf 5167988748)) (lf 3285391) (lf 1008926169741606970))) (node (node (node (lf 13221601413) (lf 9150593983432754987092) (lf 13221601413) (lf 13221601413)) (node (lf 11216124826914795126800) (lf 6493920521460625080328) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 50033349713947) (lf 7114014731)) (node (node (lf 99516339626131) (lf 1130522262853320712) (lf 99516339626131) (lf 99516339626131)) (node (lf 32438948806682) (lf 5903624713299868942348) (lf 32438948806682) (lf 32438948806682)) (lf 66527500755045) (lf 810733698726395932)) (node (node (lf 1269911) (lf 1130512368456482842) (lf 1269911) (lf 1269911)) (node (lf 1026937276495052932) (lf 972878684514615316) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056403) (lf 864790091615698996)) (node (node (lf 11879637157) (lf 1130514568956166192) (lf 11879637157) (lf 11879637157)) (node (lf 16107962572) (lf 101166210678822) (lf 16107962572) (lf 16107962572)) (lf 3211535) (lf 1116998268757803072))) (node (node (node (lf 106507) (lf 1080990361923141718) (lf 106507) (lf 106507)) (node (lf 1466531) (lf 8191029983444245594120) (lf 1466531) (lf 1466531)) (lf 15101321435) (lf 94565113888792)) (node (node (lf 1252047977019793414) (lf 1130507969470382092) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 4362584112) (lf 7305604284502109274124) (lf 4362584112) (lf 4362584112)) (lf 58830449360938) (lf 1116978477548503068)) (node (node (lf 10625756967207516209168) (lf 1130525562998865952) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15436669122) (lf 828750302432985110) (lf 15436669122) (lf 15436669122)) (lf 16712130791) (lf 1080962874132316212)) (node (node (lf 1400875) (lf 138004682702958) (lf 1400875) (lf 1400875)) (node (lf 46734747664404) (lf 8191327243009885143088) (lf 46734747664404) (lf 46734747664404)) (lf 3293467) (lf 9150620994035402981440)))) (node (node (node (node (lf 286731) (lf 125351439925320) (lf 286731) (lf 286731)) (node (lf 26391299260428) (lf 134703462809670) (lf 26391299260428) (lf 26391299260428)) (node (lf 66526426882133) (lf 7969903271426765963326) (lf 66526426882133) (lf 66526426882133)) (lf 3211569)) (node (node (lf 647215) (lf 9150666050922397696102) (lf 647215) (lf 647215)) (node (lf 16577405079) (lf 6494001586253917896712) (lf 16577405079) (lf 16577405079)) (lf 1035953273856082082) (lf 1117004865827602456)) (node (node (lf 10404369013426366930954) (lf 134700107366420) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 6644392003) (lf 828744804740546580) (lf 6644392003) (lf 6644392003)) (lf 1966319) (lf 864785691287486508)) (node (node (lf 8338730055520019054755) (lf 138001058676774) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 7969786158045244817434) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449862207) (lf 123151745351738))) (node (node (node (lf 2483101701) (lf 8855473095452583051340) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 138004682096744) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 999910174930747466) (lf 66526963769369) (lf 66526963769369)) (lf 3293515)) (node (node (lf 14161191059) (lf 1130496974085505032) (lf 14161191059) (lf 14161191059)) (node (lf 2039993) (lf 7969876220142187741192) (lf 2039993) (lf 2039993)) (lf 61029942616103) (lf 1080989262411497496)) (node (node (lf 86322065875085) (lf 134700241584150) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 7231844334202947633172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 811059) (lf 9150593961442522431532)) (node (node (lf 15369281669) (lf 1103490771766001706) (lf 15369281669) (lf 15369281669)) (node (lf 13758980237) (lf 7453376406470775062560) (lf 13758980237) (lf 13758980237)) (lf 3178761) (lf 1117015860944044090))) (node (node (node (lf 73735) (lf 9150621005030519259220) (lf 73735) (lf 73735)) (node (lf 16174686381) (lf 7453151213295266594824) (lf 16174686381) (lf 16174686381)) (lf 1126021967331868874) (lf 1080969471201902599)) (node (node (lf 117108525670533) (lf 1103512759717183496) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058221) (lf 6493920523659648335884) (lf 12685058221) (lf 12685058221)) (lf 66527500755017) (lf 9150395794262824747036)) (node (node (lf 1826967) (lf 137999044902938) (lf 1826967) (lf 1826967)) (node (lf 47834058006599) (lf 855765300040679444) (lf 47834058006599) (lf 47834058006599)) (lf 1728691) (lf 98961818452020)) (node (node (lf 11879637129) (lf 1130534360165761072) (lf 11879637129) (lf 11879637129)) (node (lf 1728595) (lf 972868785957175334) (lf 1728595) (lf 1728595)) (lf 3326223) (lf 981890277923536960))) (node (node (node (lf 1155085) (lf 9150593986731289870426) (lf 1155085) (lf 1155085)) (node (lf 3557179412) (lf 6272586614173472079880) (lf 3557179412) (lf 3557179412)) (lf 53332622901280) (lf 1035926877187244056)) (node (node (lf 13745439023113) (lf 1130525561656688652) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691421873) (lf 7305631306099873546252) (lf 106115691421873) (lf 106115691421873)) (lf 15906676941) (lf 1116978477548617756)) (node (node (lf 15100813469) (lf 1130494776941264932) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745223) (lf 7305703369191469744150) (lf 57730333745223) (lf 57730333745223)) (lf 8121139304) (lf 9150611980239078457396)) (node (node (lf 58827831877675) (lf 1130522266477199422) (lf 58827831877675) (lf 58827831877675)) (node (lf 117112149942421) (lf 972885284000301124) (lf 117112149942421) (lf 117112149942421)) (lf 3244321) (lf 1035940071326974024)))) (node (node (node (node (lf 548899) (lf 1080990361923141704) (lf 548899) (lf 548899)) (node (lf 95119232770189) (lf 1130525565817438282) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348761) (lf 7453376426261984362564) (lf 53332287348761) (lf 53332287348761)) (lf 3277119)) (node (node (lf 3288473613) (lf 1103463281693196296) (lf 3288473613) (lf 3288473613)) (node (lf 16577257623) (lf 8191120055436793167880) (lf 16577257623) (lf 16577257623)) (lf 57181383442468) (lf 1117009263874179096)) (node (node (lf 120407060603027) (lf 1130491477466808342) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235326147) (lf 7969669061156398088212) (lf 15235326147) (lf 15235326147)) (lf 62129856913457) (lf 1116987273641525292)) (node (node (lf 55528894275589) (lf 1130512369261789222) (lf 55528894275589) (lf 55528894275589)) (node (lf 119860459299010) (lf 101165405372442) (lf 119860459299010) (lf 119860459299010)) (lf 7382745150) (lf 112157300195386))) (node (node (node (lf 2483200005) (lf 981901273039814740) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 7231754255613330292744) (lf 7449468967) (lf 7449468967)) (node (lf 15034163412) (lf 1071978764487688286) (lf 15034163412) (lf 15034163412)) (lf 3285391)) (node (node (lf 29138736029715) (lf 1130507969201946632) (lf 29138736029715) (lf 29138736029715)) (node (lf 16711688377) (lf 8191246156226359771144) (lf 16711688377) (lf 16711688377)) (lf 131407143297191) (lf 131948912394264)) (node (node (lf 846764701413228692) (lf 1130493676758532122) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 125908377182403) (lf 8191075026037589147668) (lf 125908377182403) (lf 125908377182403)) (lf 2056437) (lf 1035922479409578028)) (node (node (lf 1368103) (lf 134701583761450) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 972865487422292000) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3293449) (lf 1080990361923141690))) (node (node (node (lf 1122313) (lf 119853881704534) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 5682272789415183171592) (lf 1466419) (lf 1466419)) (lf 1826911) (lf 85765799510040)) (node (node (lf 954848892909928580) (lf 1130488178260787212) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 7305577262904345001996) (lf 1564735) (lf 1564735)) (lf 66528037642313) (lf 1116978477548388380)) (node (node (lf 18143888220177) (lf 1130496975696117792) (lf 18143888220177) (lf 18143888220177)) (node (lf 98530627489893313900199942) (lf 8191246162823429537812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2007253) (lf 9150503893848021368884)) (node (node (lf 12416491657) (lf 138001998348358) (lf 12416491657) (lf 12416491657)) (node (lf 14698586323) (lf 101166479114282) (lf 14698586323) (lf 14698586323)) (lf 3162391) (lf 981890278997311552))) (node (node (node (lf 81000833945388945089052676) (lf 1117012562409242714) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973625493) (lf 7305604282303086018568) (lf 101716973625493) (lf 101716973625493)) (lf 123710025179297) (lf 5771837464)) (node (node (lf 48929945346057) (lf 1130488178797658132) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115557171361) (lf 7969759128750899150860) (lf 106115557171361) (lf 106115557171361)) (lf 1957999) (lf 9150611967044938924060)) (node (node (lf 1335331) (lf 1130507971080994852) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 972878684648833046) (lf 48933166948361) (lf 48933166948361)) (lf 1121531563521802424) (lf 9150666023434607001652)) (node (node (lf 90068884532267569981440010) (lf 1130534361105285182) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1098995421161226388) (lf 972886383511928902) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195173) (lf 116555346772040)))) (node (node (node (node (lf 1597573) (lf 1117024657037197384) (lf 1597573) (lf 1597573)) (node (lf 8707655931444491223180) (lf 1130525566756962392) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287332425) (lf 972885278631592004) (lf 53332287332425) (lf 53332287332425)) (lf 3162439)) (node (node (lf 1204243) (lf 1130488177992351752) (lf 1204243) (lf 1204243)) (node (lf 1107986675349635222) (lf 909828288926007304) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 130307497435301) (lf 126450683002904)) (node (node (lf 18143888236557) (lf 1130500273559961622) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 828747003763834900) (lf 14161633475) (lf 14161633475)) (lf 7584153648) (lf 8855392013067104190508)) (node (node (lf 15369281699) (lf 137999850209318) (lf 15369281699) (lf 15369281699)) (node (lf 14631395522) (lf 972862188887408666) (lf 14631395522) (lf 14631395522)) (lf 3219847) (lf 1117009263874179130))) (node (node (node (lf 11074084997) (lf 1080980466318360660) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 5534689829625983565832) (lf 62126769446957) (lf 62126769446957)) (lf 136354476007636) (lf 3219847)) (node (node (lf 46732801155093) (lf 1130512367248523272) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439015923739) (lf 972852293282758664) (lf 32439015923739) (lf 32439015923739)) (lf 1108012517094375590) (lf 8043555121041219354652)) (node (node (lf 1319067) (lf 138001058578458) (lf 1319067) (lf 1319067)) (node (lf 125908377182341) (lf 7305676346494193844244) (lf 125908377182341) (lf 125908377182341)) (lf 2023651) (lf 1116987273641803820)) (node (node (lf 1324114368627269638) (lf 138001058758704) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 6375989319) (lf 101166076461092) (lf 6375989319) (lf 6375989319)) (lf 3244301) (lf 1117024657037197370))) (node (node (node (lf 9740205138888510980100) (lf 1035953265466703958) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959840787) (lf 7010438362724686807048) (lf 3959840787) (lf 3959840787)) (lf 6376087639) (lf 1116978477548142616)) (node (node (lf 954862087519248516) (lf 1130496974353940492) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1432179870104240174) (lf 666609717644263436) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 58830516477995) (lf 9150449837458353291292)) (node (node (lf 53330676293661) (lf 1103489671583268896) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630402) (lf 972858890352525332) (lf 1630402) (lf 1630402)) (lf 8121147479) (lf 9150539922645040398388)) (node (node (lf 96768164659336) (lf 138003608961118) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698569875) (lf 8191327239711350259754) (lf 14698569875) (lf 14698569875)) (lf 3162395) (lf 1026926275271098432))) (node (node (node (lf 94568470126724) (lf 9150666047623862812768) (lf 94568470126724) (lf 94568470126724)) (node (lf 9002839869819446395028) (lf 693629116385280008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6913040483) (lf 1116998268757737496)) (node (node (lf 48930482233353) (lf 1103478675661520916) (lf 48930482233353) (lf 48930482233353)) (node (lf 869299194305052832) (lf 101164465848332) (lf 869299194305052832) (lf 869299194305052832)) (lf 7584211023) (lf 9150666010240467468316)) (node (node (lf 3422904355) (lf 1130512369127571492) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 8191264178321450680342) (lf 1663051) (lf 1663051)) (lf 2056381) (lf 981890277923356730)) (node (node (lf 11544125602) (lf 1103500669115629636) (lf 11544125602) (lf 11544125602)) (node (lf 48934106488855) (lf 111063023288394) (lf 48934106488855) (lf 48934106488855)) (lf 3227943) (lf 126450683002952))))) (node (node (node (node (node (lf 155653) (lf 1117012562409111624) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 1130514570432561222) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 122058139566174) (lf 1777753) (lf 1777753)) (lf 3260715)) (node (node (lf 139275) (lf 9150666049822886068324) (lf 139275) (lf 139275)) (node (lf 12819308695) (lf 7969714090555602108424) (lf 12819308695) (lf 12819308695)) (lf 15369789603) (lf 126450682888216)) (node (node (lf 50031738707987) (lf 1130512368053829652) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033730115) (lf 8191327223218675843084) (lf 5033730115) (lf 5033730115)) (lf 16108085478) (lf 981879282807029804)) (node (node (lf 11476983971) (lf 1130534359360454692) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 7305631313796454940698) (lf 58829979639883) (lf 58829979639883)) (lf 7986864223) (lf 116553870278714))) (node (node (node (lf 1089541) (lf 9150593979034708475980) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 138003608305758) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865689) (lf 8781650087062056714310) (lf 66526426865689) (lf 66526426865689)) (lf 3342663)) (node (node (lf 10134659219) (lf 1103473177297993736) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 7969849198544423469064) (lf 16711622837) (lf 16711622837)) (lf 1099008066820014244) (lf 1117012562409111576)) (node (node (lf 17594132365324) (lf 1130512368188047382) (lf 17594132365324) (lf 17594132365324)) (node (lf 55530505183301) (lf 693635713455046676) (lf 55530505183301) (lf 55530505183301)) (lf 974931) (lf 8412697176895033917484)) (node (node (lf 15369347237) (lf 1130507971483648042) (lf 15369347237) (lf 15369347237)) (node (lf 42336164282380) (lf 101165808025632) (lf 42336164282380) (lf 42336164282380)) (lf 3293443) (lf 1035947767908483130))) (node (node (node (lf 11074183301) (lf 8486529211176512684116) (lf 11074183301) (lf 11074183301)) (node (lf 91882494649641645491191824) (lf 828743704423596040) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 51683154083914) (lf 136347495383047)) (node (node (lf 117108525670547) (lf 1130525561388253192) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559221) (lf 6051198665889813790732) (lf 12953559221) (lf 12953559221)) (lf 57731273498697) (lf 810733699665920028)) (node (node (lf 1564827) (lf 1130514567479771162) (lf 1564827) (lf 1564827)) (node (lf 8412670172895966150788) (lf 101165002719252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056371) (lf 9150449850652492824628)) (node (node (lf 12416508069) (lf 1130525564072607792) (lf 12416508069) (lf 12416508069)) (node (lf 1835212) (lf 1071957877524906022) (lf 1835212) (lf 1835212)) (lf 3244303) (lf 9150503900445091135552))) (node (node (node (lf 221195) (lf 1117019159478976598) (lf 221195) (lf 221195)) (node (lf 1466515) (lf 675614717875765256) (lf 1466515) (lf 1466515)) (lf 15034212570) (lf 1116987273641295896)) (node (node (lf 1252047976952643590) (lf 1103490769752735756) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4362584096) (lf 7969687071156861091852) (lf 4362584096) (lf 4362584096)) (lf 16175177957) (lf 9150503880653881835548)) (node (node (lf 10625756967207516176400) (lf 134700912672800) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 48933166964805) (lf 7231844335302459260950) (lf 48933166964805) (lf 48933166964805)) (lf 2040055) (lf 1116991671688151092)) (node (node (lf 25841543503907) (lf 1130511271360757822) (lf 25841543503907) (lf 25841543503907)) (node (lf 48384216432660) (lf 882809992917844030) (lf 48384216432660) (lf 48384216432660)) (lf 3326235) (lf 1080969471202246720)))) (node (node (node (node (lf 548875) (lf 1080989262411497544) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 138001997692998) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106603545) (lf 8191327250706466537534) (lf 48934106603545) (lf 48934106603545)) (lf 3244337)) (node (node (lf 9961593105863934033926) (lf 1117024657037197418) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12819259559) (lf 6494019600652427411464) (lf 12819259559) (lf 12819259559)) (lf 1876069) (lf 116554004594712)) (node (node (lf 10404369013426299748362) (lf 137998642249748) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 13356277955) (lf 7010438369321756573716) (lf 13356277955) (lf 13356277955)) (lf 16108085478) (lf 8043645201829859950636)) (node (node (lf 1351717) (lf 1130507971215212582) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 792718203792261146) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7919747166) (lf 7114129466))) (node (node (node (lf 4630585349) (lf 9150621000632472748108) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 5460866824533992112136) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 999917871512141912) (lf 66526426767385) (lf 66526426767385)) (lf 3277151)) (node (node (lf 14161207443) (lf 1130500272620437512) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 882780300735184904) (lf 12953526453) (lf 12953526453)) (lf 57731273252903) (lf 1117018059967332376)) (node (node (lf 103914386186381) (lf 137998776467478) (lf 103914386186381) (lf 103914386186381)) (node (lf 97926681079912863791333380) (lf 7305631310497920057364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 679987) (lf 8486529189186280128556)) (node (node (lf 125905692565637) (lf 1130512369530224682) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 891800694129475616) (lf 112713566560397) (lf 112713566560397)) (lf 3211529) (lf 125351439925306))) (node (node (node (lf 188423) (lf 1080980466318524500) (lf 188423) (lf 188423)) (node (lf 132504104607917) (lf 7969660047360073564168) (lf 132504104607917) (lf 132504104607917)) (lf 1126021967331868826) (lf 1117018059967332359)) (node (node (lf 117110136348821) (lf 1130534357481406472) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 828743704692031500) (lf 12685058205) (lf 12685058205)) (lf 66528037642341) (lf 864776894657544220)) (node (node (lf 1827007) (lf 1130534358689366042) (lf 1827007) (lf 1827007)) (node (lf 56630687899719) (lf 7305793440084505690132) (lf 56630687899719) (lf 56630687899719)) (lf 9224480056518695862450) (lf 1008905279020531764)) (node (node (lf 12416508041) (lf 138001461477438) (lf 12416508041) (lf 12416508041)) (node (lf 5839167571) (lf 7969786166841337839658) (lf 5839167571) (lf 5839167571)) (lf 3178773) (lf 1008911876090413120))) (node (node (node (lf 42333143965709) (lf 9150612001129799385178) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140413874196) (lf 6493947543058389352456) (lf 29140413874196) (lf 29140413874196)) (lf 6510329888) (lf 98963160465432)) (node (node (lf 48929945346069) (lf 134699570495500) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389105) (lf 7969714092754625363980) (lf 106115691389105) (lf 106115691389105)) (lf 15906676909) (lf 9150566931048665137180)) (node (node (lf 15101075617) (lf 1130496975964553252) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964745) (lf 7969786155846221561878) (lf 48933166964745) (lf 48933166964745)) (lf 8121139288) (lf 8855473082258443518004)) (node (node (lf 90067113590792198824411146) (lf 1130525565012131902) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307415701) (lf 999906881764573252) (lf 119311307415701) (lf 119311307415701)) (lf 3277089) (lf 1117004865827602504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019159478976584) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 134703731245130) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882121) (lf 7969885260326791331908) (lf 66526426882121) (lf 66526426882121)) (lf 3350935)) (node (node (lf 2214731785) (lf 1130484879457419272) (lf 2214731785) (lf 2214731785)) (node (lf 855785096216887446) (lf 7305703361494888349704) (lf 855785096216887446) (lf 855785096216887446)) (lf 55531914428452) (lf 119852807929880)) (node (node (lf 119857237680274) (lf 1130493676490096662) (lf 119857237680274) (lf 119857237680274)) (node (lf 13624729795) (lf 8191029990041315360788) (lf 13624729795) (lf 13624729795)) (lf 7584202856) (lf 918828887755554860)) (node (node (lf 10773348923200854310916) (lf 1130514568285077542) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13691871426) (lf 7969849208440028119066) (lf 13691871426) (lf 13691871426)) (lf 3162371) (lf 1117004865827602490))) (node (node (node (lf 4630814725) (lf 1008922871206690900) (lf 4630814725) (lf 4630814725)) (node (lf 7449600047) (lf 7305541231908302716936) (lf 7449600047) (lf 7449600047)) (lf 136354476007636) (lf 3309935)) (node (node (lf 29139004465171) (lf 1103489669972656136) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576115755) (lf 891787499989942280) (lf 34638576115755) (lf 34638576115755)) (lf 1108016365720846534) (lf 136347495776280)) (node (node (lf 846764701413228684) (lf 1130494776270176282) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125908377247941) (lf 720657311219318804) (lf 125908377247941) (lf 125908377247941)) (lf 2007267) (lf 8855473077860397006892)) (node (node (lf 1324083581831888902) (lf 138000118644778) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 5302214727) (lf 999887085186564128) (lf 5302214727) (lf 5302214727)) (lf 3326217) (lf 1117019159478976570))) (node (node (node (lf 13745036271621) (lf 1080983764853276758) (lf 13745036271621) (lf 13745036271621)) (node (lf 3959857203) (lf 5903633718300100444168) (lf 3959857203) (lf 3959857203)) (lf 53332690034775) (lf 85766739034136)) (node (node (lf 954862087519248530) (lf 1130491476795719692) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362592315) (lf 7453151215494289850380) (lf 4362592315) (lf 4362592315)) (lf 13282196226605860028488) (lf 864776896133988380)) (node (node (lf 35736342732825) (lf 1130500274231050272) (lf 35736342732825) (lf 35736342732825)) (node (lf 98531217785703672605851654) (lf 891794097059708948) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007221) (lf 954862082821095476)) (node (node (lf 12416589961) (lf 134703731900490) (lf 12416589961) (lf 12416589961)) (node (lf 14295916739) (lf 1071957877793341482) (lf 14295916739) (lf 14295916739)) (lf 3227927) (lf 8855419045659984740416))) (node (node (node (lf 81000834017446539126980612) (lf 9150666044325327929434) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915996881045) (lf 7453178234893030866952) (lf 103915996881045) (lf 103915996881045)) (lf 15101321377) (lf 7114014744)) (node (node (lf 18143619751945) (lf 1130491477332590612) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557105825) (lf 765688909446594572) (lf 106115557105825) (lf 106115557105825)) (lf 62129856929895) (lf 8855473069064303984668)) (node (node (lf 2617548835) (lf 1103489671851704356) (lf 2617548835) (lf 2617548835)) (node (lf 57729259970569) (lf 101165136936982) (lf 57729259970569) (lf 57729259970569)) (lf 136905573990584) (lf 105557948629050)) (node (node (lf 11544125602) (lf 1103490773510832196) (lf 11544125602) (lf 11544125602)) (node (lf 1098997070629994644) (lf 108864000032838) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3227941) (lf 1117009263874179144)))) (node (node (node (node (lf 1335443) (lf 8486457149184428113996) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 134704670769240) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769429) (lf 7969903275824812474438) (lf 66526963769429) (lf 66526963769429)) (lf 3211591)) (node (node (lf 1543675923) (lf 1103469878763061256) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287171734) (lf 972878683709308936) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1099008066820260036) (lf 7114244120)) (node (node (lf 15944730714125) (lf 138001058545686) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 7010456383720266088468) (lf 15235375299) (lf 15235375299)) (lf 16175194289) (lf 9150539918246993887276)) (node (node (lf 125905692565667) (lf 1103512761730449446) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 792721502327144480) (lf 1679437) (lf 1679437)) (lf 3227907) (lf 119852807929914))) (node (node (node (lf 13221568645) (lf 1117009263874195540) (lf 13221568645) (lf 13221568645)) (node (lf 62125695672337) (lf 5682263782215928414216) (lf 62125695672337) (lf 62125695672337)) (lf 1794139) (lf 1116987273641295879)) (node (node (lf 46732801187861) (lf 1103492968507588616) (lf 46732801187861) (lf 46732801187861)) (node (lf 34088820293674) (lf 999873891047030792) (lf 34088820293674) (lf 34088820293674)) (lf 1108016365720617126) (lf 8486276978811053899804)) (node (node (lf 1319063) (lf 1130507970409906202) (lf 1319063) (lf 1319063)) (node (lf 1026937276964839618) (lf 7969786154746709934100) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2023635) (lf 9150666019036560490540)) (node (node (lf 1368227) (lf 1130507971886301232) (lf 1368227) (lf 1368227)) (node (lf 7449731143) (lf 1071957877390688292) (lf 7449731143) (lf 7449731143)) (lf 3260685) (lf 105558888218688))) (node (node (node (lf 9740205143286557491204) (lf 1080989262411497558) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482931) (lf 7305586267904576503816) (lf 1482931) (lf 1482931)) (lf 6376087631) (lf 918828887084204056)) (node (node (lf 1237015) (lf 1130500272888872972) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 8781316788803793485836) (lf 1581247) (lf 1581247)) (lf 60480320979018) (lf 954848888547246108)) (node (node (lf 53330676293657) (lf 1130511269347491872) (lf 53330676293657) (lf 53330676293657)) (node (lf 15436669122) (lf 999880488116797460) (lf 15436669122) (lf 15436669122)) (lf 974951) (lf 1008905279020646452)) (node (node (lf 101166211170440) (lf 16443179112) (lf 101166211170440) (lf 101166211170440)) (node (lf 1744981) (lf 1071957878195994672) (lf 1744981) (lf 1744981)) (lf 3195163) (lf 9150611986836148224064))) (node (node (node (lf 112160656171140) (lf 8855473108646722584676) (lf 112160656171140) (lf 112160656171140)) (node (lf 9002857884217955877012) (lf 828750301493461000) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7181475939) (lf 116553870278680)) (node (node (lf 1269787) (lf 134702523645972) (lf 1269787) (lf 1269787)) (node (lf 869299194036617376) (lf 1071957875780075532) (lf 869299194036617376) (lf 869299194036617376)) (lf 7449960551) (lf 810742495758942252)) (node (node (lf 6644129827) (lf 1130514568150859812) (lf 6644129827) (lf 6644129827)) (node (lf 50033081294923) (lf 8191327228716233981974) (lf 50033081294923) (lf 50033081294923)) (lf 2007277) (lf 105560230330426)) (node (node (lf 1400994) (lf 1130525565414785092) (lf 1400994) (lf 1400994)) (node (lf 52232641372183) (lf 1071967774337515594) (lf 52232641372183) (lf 52232641372183)) (lf 3260711) (lf 7114244168))))) (node (node (node (node (node (lf 286725) (lf 1117015860944044104) (lf 286725) (lf 286725)) (node (lf 26941055082509) (lf 1103500669249847366) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348821) (lf 130854232637544) (lf 53332287348821) (lf 53332287348821)) (lf 3309867)) (node (node (lf 385041) (lf 1080990361923174502) (lf 385041) (lf 385041)) (node (lf 16577454265) (lf 720650714149552136) (lf 16577454265) (lf 16577454265)) (lf 15504007363) (lf 131948912115736)) (node (node (lf 10404224881745549475850) (lf 1130514567077117972) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033746499) (lf 5903633724897170210836) (lf 5033746499) (lf 5033746499)) (lf 16108085478) (lf 94565114003500)) (node (node (lf 12013887651) (lf 1130496976098770982) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 7969714100451206758426) (lf 58829979607107) (lf 58829979607107)) (lf 7986864191) (lf 5771952186))) (node (node (node (lf 872488965) (lf 8486529206778466173004) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 1130534363252768862) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 1071965570348154950) (lf 66526963769417) (lf 66526963769417)) (lf 3195211)) (node (node (lf 10403094675) (lf 1130494775062216712) (lf 10403094675) (lf 10403094675)) (node (lf 1581241) (lf 7305793433487435923464) (lf 1581241) (lf 1581241)) (lf 1892455) (lf 1117015860944044056)) (node (node (lf 88521223397517) (lf 1130514567211335702) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 828750302298767380) (lf 55531042054213) (lf 55531042054213)) (lf 974899) (lf 981879283881033772)) (node (node (lf 12148056197) (lf 1103489672254357546) (lf 12148056197) (lf 12148056197)) (node (lf 5167939596) (lf 7305793446681575456800) (lf 5167939596) (lf 5167939596)) (lf 3318163) (lf 119853881704506))) (node (node (node (lf 13221666949) (lf 9150611997831264501844) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333678096) (lf 7010429355525432049672) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 51683154083866) (lf 136347495383051)) (node (node (lf 117110136283283) (lf 134699302060040) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559213) (lf 6124985642184786214924) (lf 12953559213) (lf 12953559213)) (lf 66528037642343) (lf 8043591149838238384156)) (node (node (lf 1826971) (lf 1130525562596212762) (lf 1826971) (lf 1826971)) (node (lf 1026937276964839556) (lf 7305766418486741418004) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1859795) (lf 918833285130944564)) (node (node (lf 11208532105) (lf 134701986414640) (lf 11208532105) (lf 11208532105)) (node (lf 1966284) (lf 7969849215037097885734) (lf 1966284) (lf 1966284)) (lf 3260687) (lf 8486457142587358347328))) (node (node (node (lf 352267) (lf 136347495776342) (lf 352267) (lf 352267)) (node (lf 1482805) (lf 5903651732698609958920) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 98960878764056)) (node (node (lf 1237139) (lf 1130512367516958732) (lf 1237139) (lf 1237139)) (node (lf 4362469408) (lf 828750301761896460) (lf 4362469408) (lf 4362469408)) (lf 16175177933) (lf 9150539909450900865052)) (node (node (lf 87046201075363972785569808) (lf 137999447556128) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57729259987013) (lf 7969714098252183502870) (lf 57729259987013) (lf 57729259987013)) (lf 2023655) (lf 9150566944242804670516)) (node (node (lf 32438747504683) (lf 1130512370872401982) (lf 32438747504683) (lf 32438747504683)) (node (lf 119311307530437) (lf 972881985465417790) (lf 119311307530437) (lf 119311307530437)) (lf 3178785) (lf 1116998268758081600)))) (node (node (node (node (lf 286739) (lf 1117018059967332424) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 1103512763877933126) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348809) (lf 972881980096708670) (lf 53332287348809) (lf 53332287348809)) (lf 3309873)) (node (node (lf 1140957193) (lf 1103458883646619656) (lf 1140957193) (lf 1140957193)) (node (lf 12819161239) (lf 7231889363602151653384) (lf 12819161239) (lf 12819161239)) (lf 57731139018789) (lf 1035944469373550616)) (node (node (lf 10537361555) (lf 1130534358286712852) (lf 10537361555) (lf 10537361555)) (node (lf 13624713411) (lf 7305586274501646270484) (lf 13624713411) (lf 13624713411)) (lf 1958118) (lf 864785693569187884)) (node (node (lf 55528894275619) (lf 1103489671985922086) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 891813891624452122) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7919747134) (lf 136347495497786))) (node (node (node (lf 1409392645) (lf 1117004865827848268) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 5682227753418909384712) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 8781650096957661364312) (lf 136904298930389) (lf 136904298930389)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 134702523547656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 7453376393276635529224) (lf 136902151184565) (lf 136902151184565)) (lf 61029808136231) (lf 1080990361923141656)) (node (node (lf 88521223348365) (lf 1130534358420930582) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 7453205263087864905748) (lf 117111747289283) (lf 117111747289283)) (lf 64877763379250) (lf 1026915280154820652)) (node (node (lf 125906229436549) (lf 1130514568553513002) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906480325) (lf 8191264183819008819232) (lf 15906480325) (lf 15906480325)) (lf 3227913) (lf 1117018059967332410))) (node (node (node (lf 319495) (lf 1117009263874359380) (lf 319495) (lf 319495)) (node (lf 16174817457) (lf 8191020976244990836744) (lf 16174817457) (lf 16174817457)) (lf 1126021967331803290) (lf 1080990361923141643)) (node (node (lf 117110136283269) (lf 1130484879725854732) (lf 117110136283269) (lf 117110136283269)) (node (lf 12684992669) (lf 7010429357724455305228) (lf 12684992669) (lf 12684992669)) (lf 62129454227529) (lf 85766739279900)) (node (node (lf 999903581619568790) (lf 1130493677161185312) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 56630687883331) (lf 7453376399873705295892) (lf 56630687883331) (lf 56630687883331)) (lf 2040053) (lf 1080962874132201524)) (node (node (lf 12416589989) (lf 134703329247300) (lf 12416589989) (lf 12416589989)) (node (lf 6107603027) (lf 792726999885283370) (lf 6107603027) (lf 6107603027)) (lf 3195157) (lf 1035933474257289280))) (node (node (node (lf 42334217805837) (lf 8855473103149164445786) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557064724) (lf 828747002958528520) (lf 3557064724) (lf 3557064724)) (lf 6510280736) (lf 1080962874132037656)) (node (node (lf 18143619768329) (lf 1130534357749841932) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389089) (lf 720652913172807692) (lf 106115691389089) (lf 106115691389089)) (lf 15906480301) (lf 9150593952646429409308)) (node (node (lf 123708011454621) (lf 1130500274499485732) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259986953) (lf 855785094336987158) (lf 57729259986953) (lf 57729259986953)) (lf 136905708437720) (lf 9150620987438333214772)) (node (node (lf 90068884478223274941366282) (lf 134702925938750) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109380) (lf 107764488405060) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293473) (lf 116554004594760)))) (node (node (node (node (lf 1204357) (lf 131948912394312) (lf 1204357) (lf 1204357)) (node (lf 6936768500368374268044) (lf 138002266128458) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48934106505241) (lf 891820485338775620) (lf 48934106505241) (lf 48934106505241)) (lf 3178821)) (node (node (lf 3288473609) (lf 1103464381204840456) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974287270054) (lf 7453277314084833198088) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 57181383196708) (lf 123151745466392)) (node (node (lf 1286173) (lf 1130494776001740822) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 675621314945531924) (lf 14161600707) (lf 14161600707)) (lf 62129789796400) (lf 9150503889449974857772)) (node (node (lf 11611185315) (lf 1130525563401519142) (lf 11611185315) (lf 11611185315)) (node (lf 14631403723) (lf 7969885237237047148570) (lf 14631403723) (lf 14631403723)) (lf 3187075) (lf 1008922871206674490))) (node (node (node (lf 9463472261) (lf 1035944469373567060) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 7453115184498247565320) (lf 1450033) (lf 1450033)) (lf 16644776148) (lf 3252619)) (node (node (lf 29139004497941) (lf 1130511267736879112) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576115739) (lf 8191264170624869285896) (lf 34638576115739) (lf 34638576115739)) (lf 1108016365720846502) (lf 1117024657037197336)) (node (node (lf 846763051944411276) (lf 1130496975293464602) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747289221) (lf 7969741118750436147220) (lf 117111747289221) (lf 117111747289221)) (lf 2007251) (lf 9150620983040286703660)) (node (node (lf 10847144907794593103878) (lf 1130534359763107882) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 7969759141945038684196) (lf 6375989323) (lf 6375989323)) (lf 3178765) (lf 131948912394298))) (node (node (node (lf 9739988966106397196292) (lf 1117012562409111638) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3557187619) (lf 6493929528659879837704) (lf 3557187619) (lf 3557187619)) (lf 6510338139) (lf 85767678558232)) (node (node (lf 954862087049461892) (lf 1130493675819008012) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592303) (lf 7969660049559096819724) (lf 4362592303) (lf 4362592303)) (lf 61030076801099) (lf 8043645193033766928412)) (node (node (lf 53328528777241) (lf 138001058627616) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768226848774) (lf 7969903248337021779988) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023543) (lf 8265096207105371308084)) (node (node (lf 828759099600830600) (lf 138002266783818) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295916691) (lf 855777394668585002) (lf 14295916691) (lf 14295916691)) (lf 3277079) (lf 9150566950839874437184))) (node (node (node (lf 112711552835717) (lf 9150621011627589025888) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 7969687068957837836296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15101272225) (lf 136347495383064)) (node (node (lf 48930482233365) (lf 1103472078591655956) (lf 48930482233365) (lf 48930482233365)) (node (lf 869299194305118384) (lf 7969786150348663422988) (lf 869299194305118384) (lf 869299194305118384)) (lf 7584211051) (lf 9150620974244193681436)) (node (node (lf 2885984291) (lf 1130511269615927332) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 7305793441184017317910) (lf 57730333745161) (lf 57730333745161)) (lf 2056411) (lf 918839882200645690)) (node (node (lf 11544125602) (lf 1130512371275055172) (lf 11544125602) (lf 11544125602)) (node (lf 65427317923927) (lf 1071965575314260038) (lf 65427317923927) (lf 65427317923927)) (lf 3162407) (lf 123151745466440)))) (node (node (node (node (lf 1597587) (lf 9150539935839179931724) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 1103512765085892696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287332377) (lf 8191327255104513048646) (lf 53332287332377) (lf 53332287332377)) (lf 3227975)) (node (node (lf 1812111379) (lf 1130491476527284232) (lf 1812111379) (lf 1812111379)) (node (lf 1107989973884518550) (lf 999900281473581064) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1099008066820260004) (lf 131948912230424)) (node (node (lf 18143888187405) (lf 1130507970141470742) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 7305604288900155785236) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177905) (lf 981879282807259180)) (node (node (lf 125906229436579) (lf 1130534359494672422) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 855785095008075808) (lf 42336231399437) (lf 42336231399437)) (lf 3252619) (lf 123151745466426))) (node (node (node (lf 10000375941) (lf 8265123246295321624660) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446929) (lf 5903624711100845686792) (lf 62126769446929) (lf 62126769446929)) (lf 52232909905995) (lf 1116991671687872523)) (node (node (lf 83417800140907063963435012) (lf 1130514566271811592) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34088820293658) (lf 5534689831825006821388) (lf 34088820293658) (lf 34088820293658)) (lf 9076870067985174806694) (lf 8855211860285916020764)) (node (node (lf 1564833) (lf 1103489671180615706) (lf 1564833) (lf 1564833)) (node (lf 954875284410613892) (lf 792714905257377812) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023603) (lf 98963160514612)) (node (node (lf 1892519) (lf 1130511270421233712) (lf 1892519) (lf 1892519)) (node (lf 7449862223) (lf 7969885242734605287460) (lf 7449862223) (lf 7449862223)) (lf 3293453) (lf 1008911876090298432))) (node (node (node (lf 9740205143287027277830) (lf 1117018059967332438) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148170915) (lf 7453160220494521352200) (lf 12148170915) (lf 12148170915)) (lf 6376054863) (lf 954857684640038936)) (node (node (lf 1252013892092182534) (lf 134702523580428) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1581121) (lf 828747003226963980) (lf 1581121) (lf 1581121)) (lf 60480320978986) (lf 85767678918684)) (node (node (lf 10625612834976674545680) (lf 1130512368859136032) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 15436669122) (lf 7305604289999667413014) (lf 15436669122) (lf 15436669122)) (lf 974935) (lf 1026919677798563892)) (node (node (lf 101166882275464) (lf 16845832296) (lf 101166882275464) (lf 101166882275464)) (node (lf 48384216547396) (lf 7969849220534656024624) (lf 48384216547396) (lf 48384216547396)) (lf 3244315) (lf 1035933474525855808))) (node (node (node (lf 112161729912964) (lf 9150621013826612281444) (lf 112161729912964) (lf 112161729912964)) (node (lf 9002857885867424645268) (lf 7231844327605877866504) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7181492323) (lf 5771952152)) (node (node (lf 32437539397651) (lf 138001058529300) (lf 32437539397651) (lf 32437539397651)) (node (lf 869298094524989600) (lf 855760901994168332) (lf 869298094524989600) (lf 869298094524989600)) (lf 7449960527) (lf 9150395803058917769260)) (node (node (lf 11476967587) (lf 1130525563267301412) (lf 11476967587) (lf 11476967587)) (node (lf 58829174317131) (lf 972859989864153110) (lf 58829174317131) (lf 58829174317131)) (lf 2007229) (lf 1080969471201902650)) (node (node (lf 1417261) (lf 134703328591940) (lf 1417261) (lf 1417261)) (node (lf 65427317907479) (lf 999917876880851032) (lf 65427317907479) (lf 65427317907479)) (lf 3309863) (lf 131948912230472))))) (node (node (node (node (node (lf 548869) (lf 1035953265466703944) (lf 548869) (lf 548869)) (node (lf 24741830492172) (lf 1130525565549002822) (lf 24741830492172) (lf 24741830492172)) (node (lf 48934106603593) (lf 7969885257028256448574) (lf 48934106603593) (lf 48934106603593)) (lf 3178801)) (node (node (lf 647185) (lf 1117019159479009382) (lf 647185) (lf 647185)) (node (lf 12416508055) (lf 7231862342004387381256) (lf 12416508055) (lf 12416508055)) (lf 15504007331) (lf 136347495497752)) (node (node (lf 10404368996933625331722) (lf 1130525562193559572) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5570650179) (lf 6493929535256949604372) (lf 5570650179) (lf 5570650179)) (lf 16108085478) (lf 1116987273641410604)) (node (node (lf 15235113123) (lf 1130500274633703462) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 720660609754202138) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986733119) (lf 119852807815226))) (node (node (node (lf 1409359877) (lf 9150611993433217990732) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 134706147213416) (lf 7449485359) (lf 7449485359)) (node (lf 53332287234073) (lf 8191327257303536304202) (lf 53332287234073) (lf 53332287234073)) (lf 3260747)) (node (node (lf 12013707411) (lf 1103475376321282056) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 7453367386077380771848) (lf 16711688377) (lf 16711688377)) (lf 61029942616135) (lf 125351439925272)) (node (node (lf 103914654638235) (lf 1130525562327777302) (lf 103914654638235) (lf 103914654638235)) (node (lf 55531042086981) (lf 7010483405318030360596) (lf 55531042086981) (lf 55531042086981)) (lf 811091) (lf 9150566939844758159404)) (node (node (lf 15369412773) (lf 1130511270018580522) (lf 15369412773) (lf 15369412773)) (node (lf 13758980293) (lf 882793494874718240) (lf 13758980293) (lf 13758980293)) (lf 3350935) (lf 1117012562409111610))) (node (node (node (lf 13221798021) (lf 8855473099850629562452) (lf 13221798021) (lf 13221798021)) (node (lf 12953460909) (lf 7305577260705321746440) (lf 12953460909) (lf 12953460909)) (lf 50033282596890) (lf 105560230330379)) (node (node (lf 99516339626117) (lf 137997836943368) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559197) (lf 6272559594774731063308) (lf 12953559197) (lf 12953559197)) (lf 62129454243913) (lf 8486313007608072929308)) (node (node (lf 1564823) (lf 134700510019610) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 8191210134026410508308) (lf 1630279) (lf 1630279)) (lf 1859763) (lf 954862082686779444)) (node (node (lf 12416589991) (lf 138000521297968) (lf 12416589991) (lf 12416589991)) (node (lf 1966304) (lf 8191327237512327004198) (lf 1966304) (lf 1966304)) (lf 3293455) (lf 9150539929242110165056))) (node (node (node (lf 614411) (lf 1117024657037197398) (lf 614411) (lf 614411)) (node (lf 3557179428) (lf 6051225685288554807304) (lf 3557179428) (lf 3557179428)) (lf 6510329944) (lf 98961818288152)) (node (node (lf 18143619768341) (lf 1130514566540247052) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691421881) (lf 7010483400919983849484) (lf 106115691421881) (lf 106115691421881)) (lf 16175177901) (lf 981870486714236956)) (node (node (lf 12953329821) (lf 1130534359092019232) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 720658410730946582) (lf 40136939708425) (lf 40136939708425)) (lf 2039929) (lf 9150593965840568942644)) (node (node (lf 58827026571307) (lf 1130514569895690302) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307530389) (lf 104465953521726) (lf 119311307530389) (lf 119311307530389)) (lf 3211553) (lf 9150666030031676768320)))) (node (node (node (node (lf 548883) (lf 126450951569480) (lf 548883) (lf 548883)) (node (lf 103915460059301) (lf 1130534361642156102) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526963769431) (lf 1071961172301643838) (lf 66526963769431) (lf 66526963769431)) (lf 3244351)) (node (node (lf 2214731789) (lf 1130480481410842632) (lf 2214731789) (lf 2214731789)) (node (lf 16577454247) (lf 7453250292487068925960) (lf 16577454247) (lf 16577454247)) (lf 57181383442500) (lf 1080980466318344216)) (node (node (lf 14698127515) (lf 1130488178931875862) (lf 14698127515) (lf 14698127515)) (node (lf 14161584323) (lf 7453160227091591118868) (lf 14161584323) (lf 14161584323)) (lf 1974385) (lf 9150449846254446313516)) (node (node (lf 55528894341157) (lf 1103490771497566246) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 972878684917268506) (lf 120410282221763) (lf 120410282221763)) (lf 7919616062) (lf 981896874993221690))) (node (node (node (lf 2483134469) (lf 9150666036628746534988) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 5903588682303826657288) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007636) (lf 1071975465952804952) (lf 136354476007636) (lf 136354476007636)) (lf 3342697)) (node (node (lf 1220629) (lf 138001058430984) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 7969885227341442498568) (lf 16711622837) (lf 16711622837)) (lf 4353927054535982596166) (lf 1117019159478976536)) (node (node (lf 720662262378037388) (lf 1130491477735243802) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311491) (lf 7969714097152671875092) (lf 125907840311491) (lf 125907840311491)) (lf 2023669) (lf 9150611975841031946284)) (node (node (lf 8412526040113556504708) (lf 1130525563669954602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931085) (lf 8191327234213792120864) (lf 13758931085) (lf 13758931085)) (lf 3260681) (lf 126450951569466))) (node (node (node (lf 581639) (lf 9150666041026793046100) (lf 581639) (lf 581639)) (node (lf 131954281685164) (lf 666607518621007880) (lf 131954281685164) (lf 131954281685164)) (lf 1126020317460381850) (lf 810733698323546136)) (node (node (lf 810733704834072708) (lf 1130485979237498892) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 864795044384964764) (lf 7231790286609372577804) (lf 864795044384964764) (lf 864795044384964764)) (lf 66527500738633) (lf 981870486714007580)) (node (node (lf 1318945) (lf 1130494776672829472) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 7969885233938512265236) (lf 56630687948871) (lf 56630687948871)) (lf 2007269) (lf 1116991671688036404)) (node (node (lf 11879620745) (lf 134703463465030) (lf 11879620745) (lf 11879620745)) (node (lf 6107619411) (lf 972878685991010346) (lf 6107619411) (lf 6107619411)) (lf 3227925) (lf 1116998268757917760))) (node (node (node (lf 80999653353768227677749252) (lf 9150621008329054142554) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103916265447589) (lf 7010456377123196321800) (lf 103916265447589) (lf 103916265447589)) (lf 15101321433) (lf 1116991671687872536)) (node (node (lf 48930482233367) (lf 1130485979774369812) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115557171377) (lf 7969732107153134878732) (lf 106115557171377) (lf 106115557171377)) (lf 1080994217999302828) (lf 8486529180390187106332)) (node (node (lf 123158188531868) (lf 138001058660388) (lf 123158188531868) (lf 123158188531868)) (node (lf 57730333745221) (lf 882806692101259286) (lf 57730333745221) (lf 57730333745221)) (lf 136905708437688) (lf 1116991671688314932)) (node (node (lf 90068884532267570048622602) (lf 138001460822078) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1098997070630109332) (lf 1071964475802632260) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3178789) (lf 1008922871206674504)))) (node (node (node (node (lf 1335429) (lf 136347495776328) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488486564) (lf 1130534361910591562) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426882073) (lf 8191327254005001420868) (lf 66526426882073) (lf 66526426882073)) (lf 3342661)) (node (node (lf 3288604689) (lf 1130485978969063432) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974287270038) (lf 855785093397463048) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 125909316706469) (lf 125351037157400)) (node (node (lf 18143888236565) (lf 1130496975025029142) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 5903651739295679725588) (lf 15235342531) (lf 15235342531)) (lf 7584202800) (lf 8265096202707324796972)) (node (node (lf 12148056227) (lf 134701315325990) (lf 12148056227) (lf 12148056227)) (node (lf 119860459299010) (lf 8191327230915257237530) (lf 119860459299010) (lf 119860459299010)) (lf 3195139) (lf 1080980466318344250))) (node (node (node (lf 10000343173) (lf 116555346788436) (lf 10000343173) (lf 10000343173)) (node (lf 35737416605713) (lf 630578721601978376) (lf 35737416605713) (lf 35737416605713)) (lf 16644833497) (lf 3187075)) (node (node (lf 46731190542357) (lf 1103490769484300296) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 8191327221019652587528) (lf 34638576050203) (lf 34638576050203)) (lf 1071983720075411622) (lf 774704903586414620)) (node (node (lf 846764701413179532) (lf 1130500273828397082) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125907840311429) (lf 828755799856988180) (lf 125907840311429) (lf 125907840311429)) (lf 2056439) (lf 1080958476085968940)) (node (node (lf 1324114368157466630) (lf 134702523875376) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7449731147) (lf 7969786163542802956324) (lf 7449731147) (lf 7449731147)) (lf 3195149) (lf 136347495776314))) (node (node (node (lf 79791760533807327459983364) (lf 1117015860944044118) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3557187603) (lf 828744803935240200) (lf 3557187603) (lf 3557187603)) (lf 6510338135) (lf 981870486713761816)) (node (node (lf 7822230220957683957892) (lf 1130494775330652172) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341807) (lf 8191020978444014092300) (lf 4228341807) (lf 4228341807)) (lf 61030076604459) (lf 864776897476165660)) (node (node (lf 35736342732817) (lf 1130507970812559392) (lf 35736342732817) (lf 35736342732817)) (node (lf 98531217821735768159698950) (lf 909808495569223700) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 991351) (lf 8855392017465150701620)) (node (node (lf 101166882275492) (lf 134704671424600) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698569923) (lf 7969876238833885413418) (lf 14698569923) (lf 14698569923)) (lf 3293463) (lf 9150593972437638709312))) (node (node (node (lf 112711552966797) (lf 1117015860944126048) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 8191047997842755108872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123709958062240) (lf 105558888153112)) (node (node (lf 48929945329673) (lf 1130493676355878932) (lf 48929945329673) (lf 48929945329673)) (node (lf 869299194305118368) (lf 792710507210866700) (lf 869299194305118368) (lf 869299194305118368)) (lf 7584211047) (lf 1116978477548781596)) (node (node (lf 2886000675) (lf 1103490771363348516) (lf 2886000675) (lf 2886000675)) (node (lf 468422744657674308) (lf 7969903249436533407766) (lf 468422744657674308) (lf 468422744657674308)) (lf 2056429) (lf 105558888153146)) (node (node (lf 1409195) (lf 1103492972534120516) (lf 1409195) (lf 1409195)) (node (lf 52232775720983) (lf 972888582535184458) (lf 52232775720983) (lf 52232775720983)) (lf 3211559) (lf 125351037157448)))) (node (node (node (node (lf 1597603) (lf 1117004865827684428) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488437388) (lf 1130534362850115672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426865737) (lf 972886378143219782) (lf 66526426865737) (lf 66526426865737)) (lf 3260743)) (node (node (lf 1812127763) (lf 1103472077786349576) (lf 1812127763) (lf 1812127763)) (node (lf 12953526453) (lf 101164197412872) (lf 12953526453) (lf 12953526453)) (lf 1099004218327990436) (lf 136347495612440)) (node (node (lf 17594132414484) (lf 1103489670912180246) (lf 17594132414484) (lf 17594132414484)) (node (lf 1613893) (lf 7453178241490100633620) (lf 1613893) (lf 1613893)) (lf 132507124990128) (lf 1116987273641639980)) (node (node (lf 12148121765) (lf 1130500274902138922) (lf 12148121765) (lf 12148121765)) (node (lf 5167988804) (lf 882806692772347936) (lf 5167988804) (lf 5167988804)) (lf 3260675) (lf 136347495612474))) (node (node (node (lf 11074117765) (lf 9150566961834990714964) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132681342992) (lf 6272559592575707807752) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 52232909840411) (lf 7114014727)) (node (node (lf 83418980732527781374738436) (lf 1103500665089097736) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34088820228122) (lf 5682263784414951669772) (lf 34088820228122) (lf 34088820228122)) (lf 62129454243941) (lf 9150359765465805717532)) (node (node (lf 1826977) (lf 1130511268944838682) (lf 1826977) (lf 1826977)) (node (lf 1026932878448541828) (lf 891813891221798932) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2056419) (lf 1116991671687921716)) (node (node (lf 15503515811) (lf 1130512369932877872) (lf 15503515811) (lf 15503515811)) (node (lf 16175079629) (lf 972878685722574886) (lf 16175079629) (lf 16175079629)) (lf 3162383) (lf 1035933474257174592))) (node (node (node (lf 1122436) (lf 126450951569494) (lf 1122436) (lf 1122436)) (node (lf 12148170899) (lf 7969669054559328321544) (lf 12148170899) (lf 12148170899)) (lf 12913153249393756520526) (lf 1008900880973791256)) (node (node (lf 10256777027746147745798) (lf 138001058463756) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35738356162593) (lf 7010456379322219577356) (lf 35738356162593) (lf 35738356162593)) (lf 60480320782378) (lf 981870486714122268)) (node (node (lf 10625756950164750401552) (lf 1130514567882424352) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1884359) (lf 7969687076654419230742) (lf 1884359) (lf 1884359)) (lf 7986798679) (lf 98963160743988)) (node (node (lf 101166882259080) (lf 134706147819630) (lf 101166882259080) (lf 101166882259080)) (node (lf 48384216547348) (lf 855780693203468336) (lf 48384216547348) (lf 48384216547348)) (lf 3277083) (lf 8855473088855513284672))) (node (node (node (lf 112161730035853) (lf 1080989262411546724) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416606359) (lf 7305631303900850290696) (lf 12416606359) (lf 12416606359)) (lf 15504023779) (lf 123151745351704)) (node (node (lf 50029725442067) (lf 1130507970007253012) (lf 50029725442067) (lf 50029725442067)) (node (lf 1597507) (lf 7969885229540465754124) (lf 1597507) (lf 1597507)) (lf 7449960495) (lf 864785690750566444)) (node (node (lf 12013838499) (lf 134701181108260) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 828750302701420570) (lf 50032947060803) (lf 50032947060803)) (lf 1941693) (lf 1116998268757737530)) (node (node (lf 26941055131685) (lf 1103512763743715396) (lf 26941055131685) (lf 26941055131685)) (node (lf 4353854988144777773126) (lf 118759604682840) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3195179) (lf 136347495612488))))))
set_option maxRecDepth 524288 in
private def p24130 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169444246ef8232022c03885bf0c6e16d2363c03500f11aee35d86c7031e1bba3d7c4f50f5d1bce2ba886d0f6204043794ce780be15e4672c035006e04d2399c73109ea1cca671c3b70776280a2d3c6230116169c2e44ce18b86022a66fc08b0b7e170c2ca859d0b521874660ccc100b1337631a861c99b305c40fd4cd782ee06d2041c147010532462ba8c908b4b07a43d84083923233640418cd70b4233543928987046214fc29b814b028604f44e1893712a6027c04988ab137a074425a89c7095216924dec5430a6e0a622d2c035009a15e42bb896d02e606d42fb85fd0b3216942cb862119ba007c17f81fb0026085c019807d075e26f266ec57507320d6c4e089bf19b70c141fd835699b3168466a8725130e08c40268143126e018c04585c30b3a17e44e384a9036a05c40bb81fb133d335e3928987195a07dc4cf817711b6168466a8231009a06cc2fc859d0b86018409e808b011e254a66ac575076e0eec4e08c5f137d334e26b8305087e0e32667c73309f61cda392c5a1199e1c94140828d029626e4116806511be080404889d912360ef4025808b0b7e165430382410a222772668cc5f140d333e3928cad03ee32ba666c5d301b9332e4a08c5f128532d602a800301b9090e121808a8c1301bc11f85b70c721822392c72503861c940c185a10296051c0a1813d038a246c65a89b8999333140454cb5997a32d2661ccc30115331e31a85d28fbf1f8c27d87de998b174c31a85c2996b22bc0258227012a255449c8cb501da027c661c5c503020372121c5c7048618362d2860c9983001c1a94cbf89ae249265ec06300ca24d265dc12d190132e631b85d08e4b15e42bb8183042e16840a58147028604f46578065045a1c944b68913126225344be8097077a23dc64f80ed12de072c45048f7822a045c03c803d11ed1c962d08183195e08b4032813d028e052c39289531232270c1de8cb7197222aa64fc04b193d32e60e589b8996f012c014809301da1ae602a808b0d7216a2392c5a1030632bc0ba813d0286051c0a585790aee085c0ff82810e4932d648d89d900960ef404547258aea246c025872519222752657c281134131d631885de8e4b08b40328575076e135c39281ed0bfe16642e0808b012e24bc21f896092eb25d4450836712f1060e0c181fa8b4331d42d04c9d82ea01941d783a91402285c0198303002516864ce8caf139232d42d08c9d041a26d41148065009a052c5128c7f0116170c2ce85f9190d32d665789c9027a259c04988cb028e150c29b81d3053132be6578983133a05cc0a1894b00c632d46598097027a259a65acc7f02962892659c223009a323e647808a995f32742d08211042626d44e480650442052c0a3813d144a24b44b38c7f0096025c04585c30b3a17e463a8c871339324e64985f4993b23b42d08cad027a259c04780610af215dc65789b5043a052c0a38143144a24b44a58119193a03b46594c9d809631fc64e808b045207044ce4cb3839e232a658c6390bb532be47685a1195a04f44b3808f00c207f42ba820b03f6260c00f802f0286252c08c806f0b6a16542ec814b028e0e64512892d142e027c21f8106995b15e42bb821b043e32ae0be81fa995318dc30c4ca78c7217022d0c5a113c1189e2ef86310c4d32962f2815e993b027c0258c9c991f323c2e34ca38d7217922d0c1f7136a04f44b385a113920a0c140892d133a012c0bb8229039a074c0d98983119617d4014809301da32862ca85a900a916860fb89b50b4207fc4c1820111da00fc4b381d11196328408a80789943012404b822100ca052c0a38143144a24b44a58c7f01da327e04f808b193b16fc2e085c30b2a16642ce85e50bb6174c0af810708a6037a64dc5d5193318c42fd4c9781ba015464ac5d1192718dc2d446b78bce18e42e645a18d6e15d40a58147028604f4512892d1296027c2d08a1718be283c1fd871c99230ea41ca4c8f836632362d285fc991711ec26d46b78af215d40a58143027a28944a5896708b210fc4868a17072a1adc1d48132991317f404585a50b8d321e0bb81b2990b08fc641c08b0c0e1ae631b85be8b43252c4b3890d18fe018c2bc8575087e1ae408381330262177c01e807d0b420e6c313838706060ebc500490d822a045c08c890d11da320601e807898ff15d41dc83b518fb283c62f8a1698f7116438f4c798ab6163263bc5570ad131d614089e098e714fc29b84b498e3143428f4c6f8202047a2b7c55318dd0a9e2b1854d054e15ba637c25b04ed15c62b1857098db15342b74c6b82fe0082634c15905c515c62a682b10ae115b62a6856c8913006c00e848898cf14fc2998c4298cb153c1f64c63880e31861e583dc841f005400e833c83e705f410781f298bf0c4c1cc4c5d8146033a62dc24118b317d431b860698af0b142c04c558c3e060631885d482ff05fc0c0854a98a709c40674c51827e31322b9c54d0ae5313e23983c6989b22f421f88c29897154c0d384a2835b0c340d64c4986160d6a0d6c3a7072106760d6819d0041311e1668580988b150429a8c43858e1602620c381088530fe0c181f2987b0e0426f4c3b8a8214d42768580888f0e042234c398ab230de20b856a986b0f4c1ea80208a3308e428c47cb88a60f3c22147bb8f76103c20987bc8f771eec21287ca98671f3c3eb840d0f81) (q (ReplayFast.packedGroup 6 0x94c326814105a617342a185370e820a9414b47418af214c42a18741054209d2326c1fd03ee24d212cc1fd03ca0964169864d127202f40e181cd113224cc4a489370092025464382010bfa2344316803f0b6201f41d7893f06e600ac02c464d926224e4298853f0aee127415282a10e82063c3ec425982820b442a1853705a609642e6c5ab0b97070c14e45ab8282150c29b829684b305042a18537052e050429885430a7e14dc2bb829d054a0aa40de87e5093a1f742ab87d9098215a2018c2bd057e096412981e50061049665d82fc806316ac0188143113224e405ec1d303a224dc0ff8930806307f449d88b1028224742e688e10d8e04a409288ff12ae039c0a0891d025223fc02580dd0ba2175431b86310b9617ec05e8c870062262c0e289708b9b080c1008971039e26ea2d5c64d127616ac09c89568b57050448e809301da266402481fd00aa16a42d586370c7217d42e68c87131602f44708203040225c40e089ba817b15d409488ff017a0454089801500f104a62ba8128933315d4012802711c223fc094c0a50252044a326c04900ca050c0a3814b027a243c4a2892f012603b406e85d10baa18dc31885a90b8a022c1dc83b50c9a250a4c8c93509ae250a4c0cc4d113125ae63d8726905320a44428cfe91e3051c14c48cd8a7e14dc25c850c914b08841118984910b08d4041886d837a1432414c1f7046a20a4041813d0506050c0a5850d0a1232f428781bd0aea14fc29b8915130a253c4ca84b90096088404b8c5f19060ed44c944bd87720ed425e485f90be21b4466811711a121b608e811911e1217e479892f0236234a414c85f0e6604f40fb88290122025c67588d290bf1ccc09e81f7047620a611181b1009a14fc29b814b0a1a14242878143097232f41a38829190616b41da89ae9053088c026850d0a1212942878c5b19ad1cce11a80828de7094c133459d8b3a33ec46c464d8aea317c1d48923004a03b402a45ad8aea26b462f89aa8b4b0094038459d840a08044b545998bd2165631a85ac897b264c62f8990846f012c0458cc501c5020e39285a10aea14fc29b8083028e08dc2ca8993122a33d462f84bd13221bcc4c280650776012c11385770a3e266428884a70b4a320a2cac1470e4a150c29b82990b3208dc0a385a101061c942bb853f0a6e16540e8851f096a167449288bd142a144425486ad01da04f44af459d83a215d462f8cf30b3a1ccc6488cac8b3b15d462f8cf30de61674113864d0a221ebc0f489b28c9b19342d284fd1152245c436813d12a116562cc823701061c942d085790aee14fc29b851f096a16544bd89810de61444254821712d6169439945958a7e14c42bb849d03b215e441485950de6085c42f851109e626cc0ff873290bf333c0ff8205135623644d984ad006a21ec03e848d0756269a379c57510bd16560b9804d044e33e450a86f3036a14442fa85950c0e04f4120809712bd20a62ba8c5f142a1bcc2888ccf19d632b2379c1fd03fe07dc4d6459d812a0244648888e8b33051c2d080830e4a166468289148b331c9404182370a6e16842ba853f114a317c25e85990aee147c2ce45998e4a14dc29f85750b42020c11b86f3028e20a402588a518be12f4032822702ee321c2fb85990bfe07b42bb851f0fbe340c11c8a0b095a2212452c5770a7e14dc4c9851f096a340c50a48298b42229441489ad132607ec09e817112be052c0a180971422250c1de8063196520a62d085750a7e14dc62f84bd0aea317c0a58399003e07ec4148984914b15d4492891710bf07ec00f83988de7051c39286f2905326ac4d784ad07f6217a379c2a513790ea62ba8c5f072a0ea4472459d8aea264c4cc8c5f0a22264425388848477025c04a889c846f020c39285a1114a34042ce84d70de6025c11b82ed105108de37988a50b3a05dc2d084d7009a019c04182270aee321c2fb85990bfe07b411b823b0a3e1f8a379c5a10b3a22941db80670de6020a3efc7dd09ee1f7a683c5ff0b3217dc64348298aee14fc29b851f096a340c4b246f382ee32ca2cecd071a02229402685a1076e019c04182270de607dc414813d12a2022c2e1859d0bf221b445481d1136625ac2548173036921b6026808b0b8616742fc85bf0b2a16a40768055000a26cc25481b4905307dc04a8091115233ac46c46f39a02229402685a1076e019c04182270af215dc0fe86f3042e07444d988a90a22025464146f3995a22942d083b700ce020c39285770aea14fc29b81fb027a05c40a18cb3012e24bc28f84b512ca1444254886d0de622141c080771051341e45285a1076e019c0a380830e4a341c48b81fb027a05c448880971965341e26b8d058aee14fc29b851f096a24ac681c51109522212680c72519ff051c4de4cfd87ee214267dc1ff11a9262601b805e914b1c944c485a10e4a020c16888a5129e0bb42bb853f0a6e147c25a89990a220b8c3ef48a58b421c94041814719f6261426b891500960edc03382270aee025c28f89990a22320c0ff896903a2229407686b099f7245402583b700ce089c0fb81fd027a253c04b8c830a22266267cc993095a280a67bc6390b6d320e641824099eb024464888d699e712b42548a0a99e300fc03c4cef8116170c2ce85f9037133b6032804d02ee335c0f685f70c7217fa675c03500bd33a60b682fc8b4b) (ReplayFast.packedGroup 6 0x333c49a41e78af2053c0708133022a03b406d80491266018c04f87dd0ba618d42ee810703ce32444c941e78a8614dc21f815d932a052c14e40e18a8614dc0a08143053a04e40a185790aea15dc0c1815d03ce03841da83bd077231fc2d6850d0a1212c4505895d13ca280c28d8395075232441d382f9043626fc4fa82df04020dcc38441e780ca018403388d9036332444d640e1830606c409c8143009203844d18951012603b42db808b0b86079c31a8003199916de0c18233044a26d4323899e83cf06c409c818312a203b40498ca081c306c409c8143028201242ba81e701c21cb4076895512ae16dc479822b004a029404581130b7e045431b85b500de080468040e183ce06c40a1804901c2000c4cc80dd04563322070c1e7036201242ba80e10226026464b41e782720144049823b011a079c4a940e1827201440708cf90286038467f8d0f80921ae267fc22b044226ea070c143009203840f38ca1011608ac116864713e132860248ca08b6f234c09488f283cf03ec01881390126234c6488cff12bd038608a80fb0062012404680e103ce1ae2070c08d02ba06c40a1804900de16e42db86350c72174c2e080e101160fec442c22b045a279468589f082bb060c0d88139028a050c02489eb12c226bc04980650456221404585bf0b8618dc31a85e50ba6057416f89d9038e270a442c183028a26bc03281b10272258407685751a1a284462f8399140e007418683bb022627ec512811500560d9c648850911d2146c4428201138534361d983b7140e2894685c4b10a1934265128d0789ae2842682c04900560dcc02b44bd8aea12f2681c233136934060e3895299ff135c323896699f70b7c1224975809201442ba897b18be0e644bc82ff061a0fec4ba835093c3260c0e189e099830d9c1a941b1828205144938cf1028624740d889150306245c11581391222024c02480650116170c31a861d0b7e18dc2d48cc10b1224b2660c0490a1a12c4252892312560db46604cf9812608ec4a94cd9990e06cc66c8950996b01242d8862d0bfa06cc0068005192d16c602485b10bae32d267ac3bd18fd06c60a081430a8614dc0d8829c99db257c62f895c8c2318c4308415d809215d407680dd02ba02646764ca38116328c0b14ca1994216fa679cccf119d33c62ba83b50772249462f892299db04540894ca78026022c65385968c0b18b43024cab92da32ac4cf4cd799ae252a105c17d0415335e15b89b48c470e644e045c98b920d543098622999f08340fb4cbb8132044a63dc99f056e26ea105c20b03f11cb6074872c98b70a0417c49bd856e0412442c049011a22124a4c093011a254c4a6870d11a5221603780570b2a16e23eec09f01b91f6615b81ea8f570f3c22984448e7b01940f5473785a60b82398c0490126057406e8cc70bd1180e31886028e5b03cc48845bd8c0a18b42de470d842633c2358c605002618b42d146478a361422158c3cd08460f7a05ec93b02822472041c25304d100c62ba8031017a020c15881410c8e26ec48e804b0272255c04b814513d61ac44d181fb0306007c4c583990446279c03383b51906143c28486a78d4e27c2358c09700ca088435889f10a12143428784a5190633b41dc898b09622792358c3bd0d611c161cc89e68d630884032809719061a9e28889ee8cc307ec4d14647828215e42a185370aee0a7414b818303860a9410b85048c83094c16045058e0a0b4c38642b1810602f40188505056224ca282c93b0af2060c320870505a6141438646418af215dc10b81c312710ac605e80830af206c41588505854a0bd2158c08308b60ac409d892e88b7150c29b829c856324cc02680bd126e020c49d8225006215d42a1853705be025c32387d1190a0a7422d81491289020e05e80310106050c49b888512660134111850d027a1294284892f0372143c04b8c5a817b00c405e8143006202f409e892f0a62150c29f85370aee051c48782b1053207340e982a91132252424e80ed0d4e1984359824909961ac2158c14b128a051c487813d125e07040e4886d030624c444c85a1126a32f41de822d196d02f605e8c7b12760b4c63d8641048e09242a185370a0a06f414a82b11291141628287df1295190663d893b017a14c42a1853f0a6e15dc169870d049a0a9439b8295038206f44a4849d0e6212fc39642b18a7e14c40e68577093a0ac40e385370e1a1f6412487e3097e1eac3ee42b1848e0ac412687370e5a132c39c40bd8a8614dc38282490f6a02f4320873c8f57142425a473d8a6214fc2bb8939039a0aa44a4849d0f6e132c3d540bd828626f2018c73d02861cf405e8031137b24e409e892f03a60a0c4de86728e7b02f401885310a7e15dc63d8939039a24c424e87ab031e0a8439e4cb383820a5263dc5430a6e19060a082970282150c29b863f838e0a7205ec0310a62150c29f85370aee02f431f81410b56190414e82a103861cf44b6849d031e1eaa320c5ab0c820a943bd46418282150c29b857704721ed414e81bd18e118fe49c8937006202f449d82250062190431f81fd03ee24d40ff8931038624cc0bb8d0703e102f60fe81f7028624d449c813d050602f4339892f137b243c07688988e83157422b858e8c9b272c0e181c712e207fc4dd45cd8752279a12cc9e7076e27c2018c5430a6e00c416882590582))) (q (ReplayFast.packedGroup 6 0x142439283610af2053c17c80e1009215dc64782df0b9a24ec03481190266086c35e4c8f997a090c3be87e309fa335c4f845cd85be27c464783b707761732647c0e100a6060c65e8049190517be2bb85ef0a3d28a607687dc933b338c50783b3142d26564f581491239253e2df808a8c3332444f345ef90da014a25ec2df056e1bfa1b0ccff044a268a05ec08b190616fc31b860719f6268c0ff897080a703840248cf906c2051c09d85ef0a12143c30c80531266253c4c58995097a018c049808b0b7e18dc30380bd19f6261a05ec6470bdd014e2f78361027633e40248053017a2584049864713860b7c64c817102ee07ec4d740bd8c3217bc28684a506c204ec07080490aea02f4497809302ba26740fd801f02e20e642fe80671285267665e893502ee17f20aec575076a0ee466540bd8c3217bc28684a50a120d8409d80490aea018c05e815d0ba217f41da83b919d9174604a851b12a505760b8817702b902f603180530c3217bc28684a50a1201242ba853f0a6e024c25c834718be02f40b8817703f616b41da8cee817b143c2fe81b5076a17d431b851b0c0e33ec4e040538c3217bc28684a506c204ec0a38cf900a6012405e89570ba227ac03180930bfa26162ba83b50772279c62f89e48c3317bc2848361028e261411782230452268c30c89ba930b17bc2848361028e262c1158225130a261c30cc24903ed17be1b081470bde18641188233131518664ce822f13e117be30c83610276051c67c80e10092323c4ce894b12ce27c45128c7f00c6022c2df86370b5217bc67989b503f607dc0b8817d03fa260c01485fd00b2064c2618a2899e703844a58063009231fc04585c10c7217fc2ed8575056e05dc0f581fd121a04140848003087e285c1ca839b0dde33c664888ec991f18641b0814719f203842ba8c8f132a27ac4a28cf1135e0adc67983b7077633466688a1099e733c44d7817701c2251403180490aea022c2e085c30c7218d42ff861d03e2135c5088c5f0732281c17f830d095a330666089fa99e303844a28063009215d40fd801f02e20e6450883b70bfa1294256835b140d323e30c8361028e33cc6788c8f028e16242e84c8f877a01240318c8e9a2710fc4e04cf386c2051c0708589127533c62c4898a99b3160c68945c78aea171c4ab4c8989ae1e9230cc3610276051c67c80e10aea024c04a808d125e255c4b0896712a6234c6678c9112a2171e4af82b709ae10fc3d2436199f2014c0708049121e2454493806319b233c42e3891703f6007c30c892d04620d842fe8095011a33cc48c4361894a12b41b089228c33014c070890f19f2249c2e38917122a07dc6788cd900c601242868509094a34542fe8223049224622fecc890369171e0298cf9124e33c448a8cd901c2243c031804904521864496850d0a1212940da85fd0c5a171c0458d15812a146c48c461980a624541148cf9124e33c4070890f00c601242ba8619124a10fc26b87a50b06162415c891d027a2444049808b0b8218e4312838d1a270c1c184852c8c333364070890f00c601242ba8c5f072a0e64491839b003a006417f830d095a2484015836706a6186430d861d0c6e18e431a86150b2e170c194801301160f6c04e8093011a23bc48888cf025a034267cc1490296116a66cc17102ee07ec48b4cb58aea0edc1dd8cec98b3143428484a50a1e31640dc4c998446143428484a50a1e06d462ccc59048905760fd895080a705740708cf91292014c49d813d125d252609f814b12ad014e06d815d19f234042a18537053a32d40ae813d00a6088c114823112a625444b381f704921422029c049013e32644af843f076a018c0288cd90bfa18b42e385a30bae178404587dd01c6041c11d805307f604544ae894902e634461ac82ff002532662ba8c5f0732257400f83fb03f6038c4a885d5045232646434d0193d604f44b04cf981b6150c29b82d1053933360fe81ea9993251409f892e996b057406d85430a6e253c09e829c8eef11643bb4c538086314a46bc04911ad32ae1178cb499430adc16c48f38b2a182a330c09f00c616dc08245d182e205dc33045a5829e036c070814d0aea16944f1837113d211bc23145a581c224ec04f8063029e036c0a680ed0126012447980df0ba218dc2da85e51942057c23283c307360ebc2d288e09943045c08c88ff11c200f44b4c3af00f523ce2ba846308de27a41fc89e50e5b0c2c1ac405d809201722dbc5750bb618e42f381e782be1194231415d81da024c06d80e10092079c2db893300c61f742e885d50c6e18c42d485c502ba022c396896911af00a402a472d8126012402a8023004a235c3868079130e0844452415d8a8614dc25e815c8b6f03b404980e1133216dc49b88f31262082c396893491e703b404980e1009205cc65a85b1046218b44a585fd194116de4cc85b701da024c02487dd0ba218dc2d488f311b6009402a499981da024c1118cb491e7012407687dd0baa18c42fd85d10c6e16a404988f3196a0154118800500522664650c1b7192f12942864999936a082c4c148f381da024c396c22919691c2628689c883cf079c2bc814f01c204cc2dbc04901da16dc3ee85d10c6e16a42ea86310bf603b40498049196a01541118229046200140148cab036e333c252850d136916de076809301c232d41118229126e) (q (ReplayFast.packedGroup 6 0x5e40854385856e03840298183197a012404585c10c7217fc2ba862302920e145084623856e03840298183197a012404585c10c7217fc1688575029a188c1c289248c470adc0708053030632f4024808b0b8218e431285ff0bb6027c082811512d2188c469895f0fbf135c0f7806d0711188e0bd805301da188a330c2b702f6014c512813f0292259c49680ed0c46198408a89688e4b0adc2ba8725027616244968a1707f610fc3cd47d380a6060c07087b5806226444a5472585a21c9408a89690f6a04642e389668f6b239c476843f0e63135c1c64725856e0424384c43f0e0b162450b46cd81c2014c0c18cbd0b92012427c86a70116170c31a85d30b0726d42c186cc8d7b03840298183126a012435e46ef80a6060c366c95101c224d40248589135e1af60a48a29122d1a9e1158d028653172427c80e100a6060c65e80490aea0e541cc83a719220e6c19489b5134e08cc30a808a86530bfc00c801d0b9213e40708053030632f4024822b01160ca430a8589140118562df86370b52012430a432981c2014c0c18cbd0b920124115808b0b7e18dc2d48329027e27ec30ac02b06ce0162194c0e100a6060c65e85c9009208ac04585bf0c6e18542da857902661a9c4ad88d300560d9c194807107b6034442f46a7845617240708053030632f402486a7029225144fd86bd11d11a9e11582d10b9203840298183197a01240a686a71242233c48786bd80561bba353c0e100a6060c65e85c9009208ac04585bf0c6e16a40bd80ed0c4624fc015836700ad188e15b86610232071c46f45c989f20d1c029818301c20eec1dc899d129626d42d08a25192227c409f814911da0adc4b3892d0232169e076866089f3191c0bd435592923402183c281123505ee02980e1009205ec49b8307137604f40a3814b0e4a254c48c89c30a1a342c076809f094a271c4df836d07720fec06f8c5506a90c1e029818302f6267c07089370af20adc1838cd51392342c4e389bf06da0ee41d989c3138204fc64889530266236c08c86cc860f014c0c1817b133e08ac0708937056e32f402485750116170431c85ff060e26fc62f89c11a1627241c2c4d70f4a05e60f88585088205e21abc22b056e003c008810b070a07c2183c0e100a6060c65e817b133e08ac024808b0b8618d430e8575138e0db4183835305fe0c143114307894a129c384417b81c2014c0c18cbd009215d427c817b0a1a142425284b10a1e0c1c11285c9027604fc2d3808b0b8618d430e86a70612288c4958cdb07f628541ab82ff07310c261b683088d4f03840298183197a0894024808b0b8218e42ed8941140e26ac49182b7013e042c641843f04020ea450145a78aee014c0c180e10af215d42d38941140e26ac50583b5056e280c1d48c91035a080410d89f506e61c022d3c57700a6060c070857907720ecc66489af1446284415b836d192223a410d85a68b930c1c112817b0aee014c28684b1094a13e40708183197a15e4497895112ca257415b836d06120ecc4af8c910436234c2d3c2010e010c260248cde860f05ec029850d0962129427c80e1030632f40248949060e25444ab896512ba2584110814706da0ee4488808b07f61722183c4f9129205ec029850d096212940708183197a012409d813d123a0d844f789e513d60db41fd83b90b4e0d520bdc4f901c2014c0c18cbd00921c941b0830702f6014c0c1872506c213e40708cbd009215e4353864d01160c242e1892f12a20be431a82b70ef6187426b86bc8c9b0edc3264309827e13e4029872503060d840bd86a701c232f4024808b0b7e18dc3038589135e27640e1830912f91a9e0708053030632f40248967136a04fc5128c7f011616fc31b860713c20c260ff823e82f7014c0c1872506c213e40708cbd009215d4184817b1296259c66b813b027e24b4512809f18fe022c2e085c30c7218d42ed861d021610fc50b8c5f0732283c17f830d07f60d441b38a0082f70124070805309f21c940c18361061232f40bd86a709ae193404585c30c6a187435ec64d009215d42c484fb0d7a04fc4af8c5f0732257417f830d06a60d9c4ad46bd809215d45088c5f0732281c17f830d198119362ba8cb5077a19320bdccbd006205ec353c9510b0704fc2c489ae82f715d415b85850b1205ec2c185ff0c7217040458cb50c9b0eec09f8cd08bdf317c50845838aee07bc11c851f0f6905ee2ba87a5076e110404585c10c7217fc0f8817982f605e42964309830632f4183c94912ae24ec4f889a313d604ec4c2891d0116027c2e086390bb618942e684d7087e0e34183810b0612160c15c852c8b9b26142ba89e718be27941fd823683db014c0c189a301c232f40248575005205d400981ed05fe135c38244f980a617bc28487250b9a13e416f86a689f317bc02985090e4a15e40a782f90b9a19340c1836101c232f402485750aee1af427c894b136a335c25e87790ef6086c64283831922285a27cc0e100a6060c65e804909f11af60708053030632f402489f109f313e4642464d8a121a9c11c850900a6060c070864d0ef6335c0de87de8c9b1424029818309ea26d40ff89e08b9b15e40a780530bde142439282f9030603842ba85cd0c9a1f4c3be87e303d226d449a89a30b12040c08089af0292245c07687308c9b060c16f864d1345173602981830bde) (ReplayFast.packedGroup 6 0xe162d683b713690d5619481490296014c0c183550baa1a9c1c245d58652052c0a483550202045407e817b01c2014c0c18cbd009215d404585c10b8618e431a85db0bfe18942e984ff0b06317c2ea89671292257c1ab84d7071207bc1cd806d03fa01fc46945d5820204540a4817b01c2014c0c18cbd0092045c08c8a2911de233c38686228b0704544ae81170232240c472870d1902160c4bc44ff81c2014c0c18cbd0092022c2e186350ba6268c37789b486ab045407e817b01c2014c0c18cbd1a16257449189ab13ca046411588e50e1a32dc4bc432981fa05ec0708053030632f402481030b920ca40a683550b4208b404585c30c6a174c27f89271452258227fc4ff00a6060c07e810301c20ca40a683550b4208b40bd85c9197a15d421f85ef18be257c2ea89248bdf03f40708053030632f44ae89230bab03b464f44ff81c2014c0c18cbd02f603f42e4804902060ca40a683550b4208b404585c10c7217fc2ba81150202175427f8a068bab040408a80e100a6060c65e817b01fa17240248103065205341aa85a1045a022c2e186350c3a170431c85ff0aea10fc2ea8c5f12be249408b8119120a239c3868c8103fa1c222eac43f12ba280c2e6c11907510d5602980e1029a0a0407e8d0b13a10ca6029817b01fa17240c1810301c232f40248575028e07b415b822b01160d542e086390bb617fc27c8105001a07c41948a07144a317c683432981fa0ca22e4c5750c8e33d45038d0d0bdd0d5608a8053030603f4081814703da08ac15b80e1197a01242ba808b0b8218e42ff84f906aa281c51284ff92c2317c08b81191422241c47484d7190207f40f7435583da0ca621f8589060f15d463e41ed8aea27944f58c5f087e279a081c5ad087e26ba07ec0e100a6060c65e804909f2172407e894b126a1984116808a81fb0ca427c8053030615d408180fd03da1e94183814b134627c42e6835189ae279a183c575020603f40f687a50fbe13e41a380e10a7e14dc0a685a109f612cc3d141ed820603f43ef832903da0c1c0a589490b4e2472183c1030fbe172427c80e100a6060c65e8049029a1684183808b045a0d4404f8916860f040c30a41ed82061f7c2e484f901fe07b40a583510e49040e3ef832909f2014c0c18575029e04f41aa89a313e2173448e83fb13ce135c21f885081fb03f43ef83290b9213e40708053030632f40248103060e022c2ea8575029a13fc2d043078fbe0ca40708053030632f42e086390bb6041c04f83071239040e07e87df0652172427c80e100a6060c65e804902061f8c04583510bab052c1c2c9a3045a27c21a8c053030603840248575029a16841168951122e26bc1fd843f070a26b42ea83990c620bfc186861f06a20d9c4d347e3865215d42df86370bca1854228814b1292079e4ca80ed03cd18562e186350ba61f7c02980e100920534140895514521f7c2ba8927087e24941cc8615061a24823efc3290b9213e40708053030632f402480db028e26544d189f1045a022c2e086390c4a173466989e68b9b03840298183197a1724024832909f227c44d1822d011615d41cc8615061a278a07ec32909f203840298183197a15d408080fd0fbe053c09d813d06aa24744d189f107f608b442884d70b991f7e0f6814b09f207b42d0814700a6060c2ba872509ff08b448b89af07f613fc428472583da051c02982810b9203840c18cbd0092022c2e186350ba6255448d838507f627620f6c1150652172427c817b01c2014c0c18cbd0092268c4f88957045a045c08c808b11fe23842e0870d190218e44b881fd0b2e17fc0f6470981c2014c0c18cbd03d607bc0ba898312fa135c4ba46cd811616fc31b85a900b1198627c80e10aea1f4c1cc8615061a24fa311c917119e244c640858382ea33321c2c04901da037a194c0e100a6060c65e85c9009213e4353808b0b8618d42e9858309f20ca43e980e100a6060c65e85c900921a9c04585c10c7217fc15b862303d607f41c2462389f203840298183197a172402486a7011616fc31b85a902f60014330836d00b10e161c284f906521f4c15b805302f6188c1b68661838e2772311c0e100a6060c65e85c9009213e4353808b0b8218e42ed85bf0c6e16a40bd81c100b2000c0128029020a253447b88d4870b13e419487d3056e03840298183197a172402486a70116170c31a861d0b8218e431285ff0bb604ec09f83850c4627ec4938a2514220c0c04f84d7020a07bc1c4811503fa0e6c036807f11d1188e02485891402285c496836706060fec1a84385827e04ec27c83290fa60adc0708053030632f42e480490d4e022c2e086390bb6165c1c28023008a011c02086230b12285c4968983060a027c0ba80128c47249c48388e9013e046c0824385827e13e419487d3056e03840298183197a172402486a70116170431c86250bfe176c1c2817103e2342439283050e090e1609f84f906521f4c15b838501c2014c0c18cbd0b920124353808b0b8218e42ed80210132042c38484f906521f4c15b80e100a6060c65e85c900921a9c04585c10c72176c1c280210132041408a89690c4a17fc3308a1111d20c143ef438589f20ca43e980e100a6060c65e85c900921a9c04585c10c7218942ff85db068e14fc2a0801905fe0c7436682b70e4a19841c2813b027e249c508809f09ae)))) (q (q (ReplayFast.packedGroup 6 0xa7215ac647060e0ad21c2c04d19dd0ad61c2800705690e1629b8543053a14dc466854302920e141be438b879e31021bec0071196162446142b5871622c207ec2b50882161407e42b38b0e0acc1be438b83a6272a1c2c1d305290df621e852c86c333fc1b0899e86af050422d43558a8614dc0e3829686a332a42d443299962186a184c2df0ef10c1e639835e857307dc4d1422d939216244e141ef8c7218920f6c049011616fc31b85a900b200142fe41e78116331406f41b18aea0e620bdc50f09ee1ebc3d8417985be1dea081c1710bf903fe112822f130d03f626a852c81c316844f84089812a0ee4255830880a7239c10d800f840212f2003c0e1000e0254046800f126e234464886470fa5003e003808d012a014c2ba800f027a04fc04483a901fa040c07f817913d6284451282b7191105e607f80fd000e023404483a9001e04f42ba81790f4a05ec2c4835082f703f42ba817900a6001c04a80890206003c09d892d0f360fdc22b8a1f08ea1e820bcc0ff00a6001c04a8089020603f404683a9001e04f409d8575056e24744f889e709ae05e467e89e882f3003c09e8053000e0254044810301fe0adc4f8808d0752279c26b88e101fa15d423a880107860ebc4f1837313dd03fe0298007012a0224081800f027e04f40c180fe82071424685851b137d03f6003808d01120ea4007813f027a02540f680fd03ce170c044800f027e014c0038095011a03f40f38183020604f40f682b7027606c421f84d702f22864078867282f3001c09f808d11d211d43c583c3075e27ec1b98a2281fb03f42844089801e04fc09e813b000e023402981830aea05e404480ff03de0adc3d2879b0572135c116817a857328941fd892c83df15d44f5891d13e223841fd8c9106a22142044c179001e04fc09e8007011a02540f7822d02f610fc04489c2845b33c42c48c9111d105ee2e18a168113014c0c18007011a003c09f817b027a07bc15b813b0362027c0bc808501c232f4182843f144a135c04481c112f907be4f588e1087e18620d8c3291922233a0bdc9af11b210fc0d84179801e04fc09d813d000e025402981830aea142468a81790a3631ec0bd89c283d70adc0bdc3fb0f3505e600380950a12003c09f808d01fb146c46d89c31922344a007c0070126014c007828112a9003e0038093011a234c648895f00a6060c4a8800f12ce135c2ba895701fa0adc18187a512b60dfc1d7879081fb001c049808d11a632444af805303062544007896709ae02544a9808501c232f44ab85c7056e25840a48911013e02240e0894c8113012401481750d6207c2007c00701261744284400780a603842ba80fd000e250462f8d0b0fa5001e07e817b01c2014c0c18cbd00920224003813b027a04fc1aa85c90116170431c85db0bfe18940bc8d0b0aea05e462f80ff001e0d5c04f810b056e0ae44f589e719b21cc2007c92d001e27c20bcc92313562794007c09f056e042a003c08901fa03840298183197a01242ba800f029605241aa84f9000e07bc62f817903d6176c31c85c1011616dc12c82b70f4a169c27e896683d7041c084809f056e24720bcc05301fa07aa003c4f9001e05240a5808901fa03840298183197a01242ba822d000e05e462f85b704b2027c15b87a5021613f42ee8967060e18d408c837d0b3623b43c78c9d13c105e64ae85cd1339001e08a822d09f2014c07e800f02960d540a4808902f603840c18cbd009215d404585bf0b8218dc31c85a90bb617fc3128179070a317c1ab809f02160adc4ab89e70b4a03b4398800700ad0d5e48e892506ae1cc21c2c9e5056e160a116c4f900a603f400781eb82960d540c1838509fd003e0298183001e13e407e83550b4208b4657400f89f2014c0bd80fd0b9202240708183197a0124045800f050216841c581eb0aea317c0708053030632f4024808b0b8218e431280890b5a1cc44ea438b81fa27420f5c05303062682007c5c10c7218942ff85db197a15d40f58109020e003c07f82b713ca27c462f873113cd07ae2ba811501fe05e40f589e512ae317c08b811913ce23fc47084d7007a0e2c1cd807a83d715d415b85830f4a317c2c48d0682f3259c4f8890d056e07f4085800d03d503fe4d189af0b1226d2044c0fd02f603840298183197a01242ba8089027a04fc0f683550206172404585c10c7217fc27c80ff18be079c0bc85c38b1228420bcc2b709ae05e2194c927087e24920f3ca25087e0c1a07fc1c713a1022607e80530aea0ca40a5814901120d540f385c303de317c6858259056e16dc2d380fe8b6f24b41db892483df05240a580fd01c2014c0c18cbd12ba248c0f780ed0b6d170e0c189ab1a160e121aac8850306268c4d58d0b0d4d079e04483290292052c07e80e100a6060c65e80490aea022c2e086390bb617fc0f78c5f1a160d540f38105001a027c0f88cbf1259079e194808906aa16fc31b85e5029611442ba82b703ce255a1aac5c30c6a174c02981830d7a25420f7c9231356279404f89bc81130d5427c808901ff19344b3408980a6060c07e8385011203fc080811502f6038465e8049022e04640f783b7075224144738a030e1a32044bd81fd005205d40f586010c6a166c68845ad85fe0d620f7c119011203fc0808307121a23b41c1837b03fa084c3c881ef1306327430086350b35) (q (ReplayFast.packedGroup 6 0x167e02685fc8113088c04440ff845603fa2cec0650fb1166e1128cfa8b2f0ed466d45938f7630ca2c3c00718990166024805880ab012402a405b8092016a02bc04900ad04160318104836701340d9407380c201ca083c063020d042e031810a86a7013c1a9406f80c201ba1c4c067071104260318108836f01340db41b9809a06e2071c04b01c5037e02580de870f019c1c3407180c201c21c6c067071912f631a84bc8b0b18d42f945838c6a173a2b0c637129d128631b84a08a87184c31745058c26185a27fc62d0c6513f6318862a89f318c42f544a38c72128a26cc6390be1004e2d1801289ab167c00944bd8b36004a251c597002512862c9801285b30adc11582d881bb027c02580dc893b153c24e42798aa609e213dc55304f50fbe2a883ee889715d4225444d8aea1132227c575089d11262ba84488937153c24d449f8a9e128a21ec54f093d0fde2a784a087e715441f943ed8aa20fb21f8c55107e109de2a9827684fb154c13e42758aa609d2045c37901150df62b0856c86270c4c1ac4361800e230a1abc00711810d5600388bc8573001c45c42b5800e22aa159c0071151096600388968483001c449423f800e223a116c0071131082e00388c683e313a42c0417b80c6027408b810482f313b410b415d844a025c16f823e81ff019415b80ff020904a602687dc820711d40b740ff83e2180c2ef40fd845e01346508c870bf218d4307408b801e050c04540e188ae1c72045c00f0a8614dc47881d30116003c175814b046a0b44003857513020b843e8408b8116003c0a5813d00ce03841058ccf03ee07f40e98007113222744c088a1111e027c0178119011e01bc08385b50c6e1762070c1d3000e22a426b86471195022e0078283000e074c44b400f801e022c2d540bd80c20244102802f00dd022e007808b017a001c45e81cb06ad02f60a085430a6e02f40e5829c817b050400385790a8614dc45888ab0272089417c80bd03060a7205ec0670282001c455823b112e227402582df017a224c04d80e7028a230c1da8cc2817b001c45488ab0af215d42bb8129111e086c10085050e16051437f84d90566230a045c0070116071c0e488ae81170d5c0074053800e22ba018c04b009a2452007c0070062003c44c81cb1271003e018800700a6003c01881830af215dc070808b017a072c0e2821713aa04fc15b85751372276421f870303fe25ba05ec08b056e038400780310306001c05e80fd038622ba07ec007115615e42ba85771142085c11640bd800e3142045c0310306001c45481cb1341003e0078031000e014e45881cb1395003e2bc80e105f200c40c180070aee003c45e89c112be26b402982df056e1dec1fb808b142e13d428f877c811700d40c185790aee142407e81c5042d003e2bc80e105f200c40c18577001e040c04581c50a3e085c1e280ff0aee0ec40de8c48811715e401880e103060d8417c800f020602f44ce808b0aee071410b80ff99ce1b1a045c2b7030632f429f85370396071425980ff011615e42bb821b1392259c2ce84bc817b15e417c818306c232f42bb899f136a25441db809705be071428f89b30a22192405e408b82f6022a081c86d0061022e045810312a602444694103812e023c46d40ff809e274207ec57500fa0efc231408b811616fc31b85b501fa254c4b688db023200bc101806e81fb1674641400f8306001c2ba88a91156227400782b702f20b7c685877b0ef222e41c08775118e0ebc3b9836511690386070803102920d52070c031000e03840e488b081c300c432381c906f900c6018813f01c2250c03382b51276251407e8589129503f649d8939126624dc4a2815d000e226407f81d11262040c04880fc820705cc0268c970bf903f667588d080630384499804d1286019c15a893b01fe24dc018892f05be025c07e87b512960edc04585bf0c6e181c6428cfb03fa13cc08181f881fb025c49d82df1266013462c40e1856a03f44f380e1027e27ac21f89cb000e22c4298853f0aee07440da89e309420c1c4b889bb0af215d42bb89a3042e07fc391848d13dd06d601d805e81c303f415a8957036a096407089bb012e262c111804d00c627bc2548cee836b272c4dd8957012e262c111804d000e22c40e8897102e61424287850d094a06d42fa86370c0e09040fe81ff05710c262878508860f07ec00b805e81fb0c1c07e422d83fe1c0a07ec3090a8614dc07e8705087a284207ec5430a6e10f415a8309045a0ad418480fd19d60df207ec57905f204cc07e89670b12258207ec57505be13542c480fd11d113562ba8a2511da10fc08c86d488b701340da40fd82321b5436580fd0dad05e600388cb1152227426b82b702f10c1e2a18537060d0c2618481fb0a1a007c29f853708830d6425c4309856a150c29b830913260c1c4d68177009a27044af82df012e3262184c5430a6e0c1c2a18537061210f60a4829c801f15e42bb821b000e22a400788aa87ef15d43bc87771421014e4d689c10af215dc029400f800e2274007888e8753171404543098af20ad417c830919d615e42bb821b02660ea415b83f7087a10fc4b0800f11d110f62ba87790e060b7c10088d287ef15d44a988db1386046421f86ce875315d44cf88d912a226bc08c82df087e1b52184c0070aea22a4455889d13020adc18443078276) (ReplayFast.packedGroup 6 0xe4a4b6c47d09f6136a41bc03f00f51fc63f8883692d306f425c49678176231e46383e08fe3104c3f8496587960f7a4b0c3cb064e0f724afc45708d125760d18216924f0b14493495b818600824abc459088525562ae84590b1d254e26584cd102d17f619a85fc92a30a94149494f815e020a4a6c0af07bd252e2ab84230ad525260a782e2928b14ac13349418492087a49fc4f50a2524ee0de84b6926f007400c80d490a70f2c429431b863624da3fdc409083e1fea49cc817080e219249bc30d093524d60ac81229267091c48a484789ea13ec423483188aa115c418493182b211a2497c34b095d24b616987ac92570b4c3a04927848e087a492c1ab07ed248e2948268924313dc63c491d817609a248dc3a7093d246605d826c922f068c24f49158346087a489c419083610143ff48c78a5609a2382c41b083a19ba110c3b70441041611281048ba3024c2e8404d809a1c12094c22f0251226604e88c680e700bc03944a3809a128a42fc89910bd1bfe26086fe8b37025c2cd4597809e165a324c4bf0c9124462ba8113003a0e640a1800e921f0e541c983d1061a0fc2486c06300ca19023bbc0b90eed241e2ae858a920b151c25c490381da32aa47fc04301ad23de5fc8c0509ae2f4246cc3270da91c8e46c8723170923be22c838a91db133426384d110f923a625f84cd0996204a377c80d0dde201a473c3d1089523962a585ab11c3121c01045d181da174414d488f859a223a313c40b0822105c4204387870e189c08345b9887e29722c2c5b90b0a064a46fc3cd07b9236e2fb845a91b3047408b8ae291ab14ec2a4829c91a70fec06f48d184720b92467c37313e5057e049815e919716dc2f444a380ca05dc25148c7805a046c05f48c38a8a0fc2460c333068a0fc20afc0ed02be0152039c20500e522f627187b0917328e445ac36d162922c60ac846c915f0da41b78aa4915704f400748a994960da452748a186da0dac5ac485f90be304c1ba8c1490bf0dc442f489d913228141b889f291330d9c1b6836b1831225e1028c8291272acc1b18aaa911f139c2c04885955e2aa41b28ab890db080c545408b81160d5242fc373183d12ee23f849c896f12ec29c84b690a32dbc0768b9e902320445c1811b15d1204608e811715c1202e295852507fd20062ab858a8fc71f8c51e8a2b023228ea3f1c7e3145e046c53247e3823a045c5164495831e1252326c14f08d118a62ae858e8bc313ac2c045bd953603bc52b45bb81ce295a2cec59d01da03cc584459d964a03a45b042a9855230842548c22855312ac2568c3081b30aa406c4501859a193227fc47f09710e261f680d484430e2428084ff0c51041615b82010b3a0414001800d044116762f08c750c0a16ec2ce800500dd042e21f810a844308842de47df8636152a3eec20d187d1f6607d837908991f4e03681228fa311ec24747bb87a211cc09c844a8f6b149c26d47b188fe126a3d7c479091d18ce24e849b008e18ca3d2c4f51915086e16684ed00ee086a3d0c19f042906ce0d980588f3702dc3bb4791860a329a3c7c4e30b011e2e0c786f28efb2c9458c811915951dee23d84908ef30e0426d47778796102c1ef477588f607a41c084e08e6300941a8c3b306a11c963988725164e046c57347318e622e0230ac5530c291dce12982bc8c730b1431c473d879a0f7a398cb1b023a2b7a392c11702322b32391c11b15d51c76020807c8e1713ec63c418783d20aea0c2c185030e152a250c04d02e612820f3c09f03cd1c2603383b50ac11c161178ce08e07112c0d646ff899e132c40846ef898a1324260880a8daf13246178bc9095a307a36ac47b09251b3e11c82e08d972b540788abc8b7b08042de46c7808603522dec06f0b7a1cf235ec09b013e2afa0f3c04b03cd1ac60ba82030e791a9e12d82cb04ed19ce03683a48cc314842c5464d80ee04da324c4790921191e1e5840507bd18e612382fc81b3158c63640d381b20054069463789ea16322b6c5630ad90d162a2849a855f0abc2b94207831e081a19dc33b00320d121d5c3ab068918d629f85808c670c3419e46318ada14e424e462f88aa11a2316c3d107dd18ae1e883f08c4b0b4c15f462386660fc230ec24d0a3d186e12682fa8c33155c2fa46178a8a127424d8047061e0cf230ac2c30b01184e12d82788c230ccc1fb460f82da0bda304c45708cd180e24180208c03155c2b545ff849a0bf2291c3df0a4615aa2fec0c907e117e62418481004117d6201856a84f7032c13d45f3817604822f8c24705e917be23d84e08bd701343108cdd191a3384004845a8bbf010403d4351860a0db41a9835100b100d601a807a862f13b41d843158aa2160213fc35904fe0a2418b83150a95177616582748367324c22d41298252326c0d945db85e6160216cc61105b1176601485a68bab096c13a45d385de16022e8ccb91949173e28d824e8b9b009402a451d8a3a16022ccc4e50b01057e2cc815e8b93094c15d45c7804a169a2e2c30b0679170e00f833e8b8315342c040e387f6038a2dfc01b035d05fe0bf81ae8433165402c40398072017a10ac2190afe08522dbc59500a916d61d7807c8b5b0c2c1a045ab86220c3c2a545a780aa325406e45a1812200bc10285a08b4b0f3419083dc8b47028c629429b81da0372149c2930a7a0a6a2d0c0610c11))) (q (q (ReplayFast.packedGroup 6 0x434010416982d21f223f6c0f301ce29523e4c4e318e11c7627185c586721d2a0b4c1f702d2120c0cc81bb04c206220b4c4e30b8a049c19c833112b605a2345c18b0de519f6455879482d3138c2e283c30e3a049c19c8331004205a45ac441f8526070424e840b8a8e14e414b412789c6049c45e867d18e1101e203840b083e1a2c21587ec8cfb138c09385c5893614e42a3849f03820734478412789c6049c28f85c50a19107e211841f0cf918ce2ab883c8b4b0b1c0b68136824f0f0c10781270e3a100c5b281691791049e38e8633041e138c30b8b650b4a1f24093899d089d169612685a48f93043c09745a5846a18043e487370b4918ce10784e30a9e160429f8b650c662e025e4c477028a04ba2e2c4e3097611fc0de8bb7035217125dbc56509712ed609b8133014a1b1a5b2c04501a918960c388648b7707a4312459d8b3a29ec2dd8a428d6f1adc05f423f856a0acc11f4b09872a003a57ac33107a60fc2578c1ff0b912bbe271849c92372f8c5f5858917dd1ef63de8bcb15ea080c5db47bd8f7a07fc1028af08f7b2bbc1008bb4857b0b4c15e42a985521ef2414c4e312351fee08887fa8f931f243cc42b383ee20a410082b282fb05f40fc4ae783d2190242ac85515ce21923cac133026e2c240528143008a003c3c4c30d004110962128789083e1e52212c41b0849297e52f8b2f149603b45884a5f9506297c0798b649507039c0748a82978b1dbc37e4b09803e050c0d8c1b1001d0e4618c8390932b26d442a845710d116963e187d50f8216943e3483d8aba2c223e4c7c9107a0f724c8c3bf00f9079e1fd81e690630b4c17147c9932a26423dfc7990de61d623c2c5651546152a3c1c7a908ae1e7a154c7c90f7e0aa45e3422189ae088233fc83105a61e12207c40f0cfd10962128782973f1f1c169879881570a64055854a8edf1cfc0f4876e81830304010425f84ba097c0104aa384c22a8a2dac0410b692e166178c0d0b1230aa551c263004120c63e487bc811330245518bdd178a0224603470b821e113a044c0670111156e2c585910ab61ecc16987e08d2b20c434a46278e16189a478c8f105292e0e088844e9703003c09e814302612dbe3db84fb0f652d66086812e964f30d401080c307dd20f63cc879306421e323c3c54905291e163c384590f091a8616982ba8d2b20cc22c883c8d271a4c35084590d292c96022833d01aa096c2d540a7814e02a42a54b1b85a624823fdc3d90895102e2048413082e19ea203cb1b080e108420587fe8fe31fec3f84b1b90761a4420a87f2927324e442644078d0e101c34f4ab38aba2aca584c55b10c52bae0ee803903ad2ba6261888895cf0e0440f4853879a214a571c2ab0bfd2b8652b8274955f0c9c5574adf8e76063c3b84a2f89ea28ba559c45914052abe19287ea932b0f344ca4aab897e13cc5174aa988fa1372552c0af07dd238624288e09517197c158871694cb0cb41f847ab94521eaa52ec18f144709b413380af0a52288c1f84a57832e06940104a2f8ef614540ff8a1494230f3c5084a2d88a2163a514c0fb026116fe02185be880b10144b046618cc2137250fc38112e1158e2298a1e8547158c1518c6c944b02e41364a23863e124a50fc41108d128662ae8a0281c31154070469388aa115c34947c988aa1f224a2c9450889285623d84dc8c9b11443268a14942f063c1334a15826204cc01e80d4939713c44e54a1188b21112489c913008204d2507c2390a29282e18f83dc940f02e41344a0389ea162a500c23909ea145a4cec99d0725148e211852293f7138c25d497d89c6127a489c07d02691d5600b801f06791d4e01d81d88e9706a424f470b9226107421088048e0b2134385884888331c143a7876708321d62382c74b0e0a1d4a3a5c74b083e1d52489c6a50d0e106434847ef8fde244c20786278d22189c41d47ef8fde25f44fd47ef9066210420987ee93f72014203885693eb1dbc3a883810ec91fd623e84f309b91d8628484b28cdb1d8461c866c881f10a420784250cf919fe33f841708561fd233fc67f08261a521ccc39907610c7618e80208f1f153c3c749f1881a11a24f7c457081a119a483c457120d27ae2b281bd08fe12d23e4c4570f9127a61c0896c93cf0e041cf49e38ab2104c2b549e188b2241a4eec4590b151ec627483330f61148627a84db0a4216324d9c23913652756202860893a310144af49cb8472145a21ec47f0879272619983c0930708141364957861a0e5a43fc55b09ee260a40ac3cf12ad202640a84cb09a2202240ac87f099e20524e3c5590ad1270e274849a938311542c749bf861a0e4a4dec43707d926ee0c789a093731594243854a936b116422a88569367056417249a184d6268424949af87a20fb4316830d008a0cfa4d6c483033212724d5c483033612724d3c31f0da9268e2b281bd0539268618f80af07e1267e1e8804700860fc24cec4e3063526561e7883a93270f344c8c3cb10a9261627189849317011c1a048df8642106446f45238172148a4c3c52f0a6612ca4c2c31b0731260e22b858a925f11f427d892e8c07127c24e83370c05260612682f48ea7103c3a9497d8812107c3fa49698aca25a24bdc0b90ca525e60c7891892eb03643b743a180da0de41d0493b89e224ea4b8c3270bde0e8c10188d88fbf0c643ef496f8636) (ReplayFast.packedGroup 6 0x16da11bc08f00c213f451c8a4d14820ee4112823689fb013c047806106da2d6c58a8b3d077203b41128ca288bf29145a2836d169108de02785610752179427e816301da29341fd845f046e10ec65d474582320474380ca3b09f32c741b68b2282bb015c08e8119036a11bc0ae872d028a2c7451d836b164105760a281b5022a046402b846f0aa208b4177814f05f20b0c27c87010da60cc402287a302ba1d14012878082bb03bc07c815c8f471cb45ca47818662046404781b505ba11943a285b78b6e17a40b1474586b229c2380c045067e007406744f9808a053c2a88057036a045408c822d05de0be416182dd065a13e406746d38da60dac1b48a788da729d41b68b9889f311bc232809901460d6436984f901da03bc53a44f9811e0184369804b02c617a427c8595198e037c38083f906922e4c5c4822507511c062e68a708da729445af836b16b90bbe177865e845b2444116465f8b020eb428e45ed855a15ca02bc0570afe053c32f83eb08ee17b435bc14b05f117b602b83ad0afe15dc2a8851d8a3a0f120aecc5d14a1015e0a7865f07d611dc0228119036a0b742328145045a185402b8119022a033c05186fb0da5015e04782dd08ca057435b805682bb023c0da8119029e197c1f58477022a15440a2822d18ae160416e84650e020b440b185ed0c1a05743a282fb14d608041028a6914ce30fc2d189508e8b08b42a8874482bb08b40ae87458ba629b20aec15d14d51c0653782e714d9015e01280568df703e40778a508da7023c53a8b5f004a03b4369465f823a06d42a882410f460fbc201842d0cbe315c30a86fb06661804388874f14ba203237dc11d0df61e0404187448df701b438080830df5197e3d183ef0806180432f47a3829e023c0da811d02320b7423283e508ee051451d8b21004a03e4369c0570d6f16bc27c81628cbf197c21685708cbf0eb408e8119029e1adc3f5806d0e22205c4df865f08ee18b40a2880307022c7a32fc7ff07ca11bc275880d102e206432f845909ea200c64583790891197e32f88168d6f139c272871100da1faa32fca19103117ae00a85ea8b3f167c0a08b18890b12143f68a408b3f053c2ce44a3808e0084198865e845308a4251409b8136167a2f5c01d067d167e073811d005a1adc0b14011806e0352005c5eb06a6002c008859e8cef115c33b815b02b2195233bc67702aa1b4a3c4c4e30c39128e25188da8e9733ac0ea4713823205145c7465b8e2a180438980d90cb61c5232fc047035d1976216856c8cb7105c32d4429834e11fc13a857f0939106e214865f0836197238bc71b0e52107433144298852108c38b4721986a0fb2366c1e10b911a5616d82fa8c230b0c308467f849a19f64fd8c708c4f0a7c2b74611853e17522f1c2c504960be22e5c0470f111356181803309a9171e02486cc8a0b0274083448581e603b45834425811a171a20fc0e901ce2a1220cc2c512650e1e03b8316867b0b0c571433789d21842039c09100e50cae27589aa8563012c661429793060b92142c045041e0342110c48506b107e60d184ba83d7154421a89d682d30b242c0412b808a0cf2093c253021b02d413440e1879a02dc1ef40898a9e138c04482cb034e18d2044c4e3024e0224166807703462502044c127077e0222055c2d30b190226093833709c626b404483330bfe126c2a2895b07e10226093833709c626b4044849f0936151c29c8481015600843fd8149029605a2055c4e3024e022445e849b09020d744d681f9093e0cdc1cd850f09160e6401080ab130a10e467587ef020a118c04c811501c22fa454d8bf117fa2fdc5c7802b060210fc083832b0a0a178a082c85f110903860e184630fde10e407040ab824e138c24d8481073214fc2a7812b0b010226093833709c626b419780210112151423f849701560444414844e815707e429c85470a8a00841ae810d074e118c3f7809908720e6c08a80ab17e22ff45fb8b8f07720c1421f83868157039423187ef08720e6c28780ad01560a04070c50d01c21fbc3a540e197b22f1c1148220815702bc23187ef0872045414e81c7075e1ef4082899501c22a2c39040898112049c27189ad066e0cbc01083d902220e9c227408989c612740c58419024e0cbc36b84e3135a049c19b832f00420394093832f06ba138c4d687c9093a0cdc33e8021063e153c55180890a76150463881cd038202aa0b4c5cb052d022623184e3093a10e42a780ad015e022401c83570a960a3c1428bbf17fe2dc45fe8bf1153612ac1fd836d0ff10226271849d0872138c4d681f908c626140448b8f179e2dc45fe8bf117ca2fdc21f81ea811314340e881c309c6107c23184390736143c5c287cd029a022433f8695132a1a4c0a7816909920ac441887a28833106431386f308491f2627189ad024e0cdc19787c8883f073420f47cd84422f641158c0a84432f6460e8c2d18562f1c61384ab060a08823a5c60113290cde27183370e9519f6271854f058e319c2c0849b075e0e9c33e412789c6153c09382cd034618d631a849c8f8b11fc36bc565037a11022ffc4810662126a154c2c702da17fa082cb0317b22f845cb8c0b012204120b4c2a90dae1f1463187cc825f127c24e84810679049e27189ad024e1c740b488bd06620f0c4c8812f164d20f60468730825f0fac23a812f0f93)) (q (ReplayFast.packedGroup 6 0x9240ec8ceb060e085222fc4e70b810fee19988c3066d0fe61eb81b887b70cb41c78316872313ac19c8924871b120c0cd833686ff133428940b384ae02cc13443498a9a154421a4305887e1d92177c52904cd0b5e0b6847685730dc44fe42b3875e177a144c57b0a3d09662a685510fdd08de2a785510b590866337818f0d5507e637280b90d9107be2b2829c83cb0aac4c041e38aa2311a0dcc44f02f705142244171802e170a040c03d0101059623f84e909360cbc36b416383460586275849c82bf0ccc1f6415d84aa09a2083c2df044a168206fc551013715d42c0406f89d607e2017c09b005e01ba05fc4e9093d02f605280a90895028615085d4813704740374099845e06e2046c53b0f0d01660468058811f0a940de81d680e301c4568407395aa2c8408c8b2e80e32cac08c8b1c80df2b9408b8adc805f046c5bf402d805e08142c28072800706d401683eb0132000c15280158b7a03e40768b70800702640a7802d07d611dc00a808f036a01a416e846502ca17a42f385e50b2a331c67b80b1020e1cb405f815d028a01bc0018071001e0ad465682b280e3057430a814f011e06d400a802d01320b7423281650bd2179c67b80b1020e1cb405f83eb08ee17942ca814500de1944379864e80070fac057824d078a0e6c038800301361854328864f04a609aa04dc35704b20ae41fc80de80df00bc038839b046e00bc03781fd017a01840af80a1013629ac54a8a93187e027c18284a1151105760a7815d0059057e5b58a5506d62da20aec3eb08ee15fc2a885770cbe1ada05fc14f005a0fac23b8069017d041e00a814f005a01a41f584770ca602fe0a2805681630e9c4df40a1805e015204cc14f005a0fac04c409b805e02f4436806e8133052423b4057858e04ca016c1b5029e015c04c80f5005a11dc0a48a5e805b11bc1f280570132023c0da801507b6119416e809b0142053c03085510e5a00b4530825914b6167402783b902c2179c2f28cb10ac202c4528814314b2089417784848163298407d85050e0616e2016c72d07ca015c04781b5002a00b423282dd014201842a881410e0602c40b085e70bca32c467b850502f601c4037810702ba013c2b080bf153210fc54e415d956210fc556410786f62ad41dc8aac817f07f42c381e5017e2a4421f8a8e817f07d414481848163023c0da814100ae0264050802d00d2169400a806105ba119453b8a7114da29cc027830502c217a42f385e519ee1c2403781fd016212f40b881e303ea29a2058c14101620a0c14f8a6f05ae1b0204cc08f036a005403485a500ae00b41ed846505ba026c050814f02ca17a42f3858319ee02fc44c807101320e6c08383e508de05740a383c5054a186a0aeca51022626fc224410788ee1d140a48a508143119416e808f00ae00b400a80f31196059202bc08f036a005403485a500ae028401282dd08ca058410c85e88143053c050846f0292292c51c80ef0ca5028623b8a4d07ca1cb436e8a4707f628e40a08a3b11ce1c0c27c86de80af053c0da80690b4a0054232805702821d14201842d08de02840838a39149a0fec30086e8820f02841b68141020e1954084c0ed1629041e1b681410e5a13f458a40a182821cb45238b0d004a057a02bc72d029e023c0da80690b4a005403082dd08ca015c0b085e90bce179467b80a1148e0094038806f020e11dc4738b51080610b40d6815d1699041e0fe839b009211bc0a483ef0c5a2d3c586839101f2027c5a6865706fe0dec25e856102e2078c0fa8b3881430b74047801508ca06d402b81610bce33dc0f78cb100d216940b182d106920284237814908bd02864738a4d035a0ee45248305087e0e340838109000602840c3806e8693058c00a8465036a053c02b80690b4a0dac1a4847711ce10b40d685d1028e2c4c0ae8b0e86930054232802506d611bc0a4815f1621058e16e808f002a11940da805702c2179c658834902c5117e5258a3901de0fe432a41639172027c083843b035a058c23788a111510d2602782dd011e005423281b500ae05842f38cb10bca1cb403485a500c2052447381ad08be058c373810906920b5c2b0416382c60db452684f9887e29220b1cb5b087e2d5a0aec43f0c021baa02bc72d0e01005600a805702ba1cb408c811d08ca13e408e816289fb2d6c1fd8b5282c7050439682dd02c622d45864163804a023c27e401582ba06d400a8119023a050c51d415d80ae06d408c8015029e0fac23b814502ba0b9c3968a6d02321c4c1b58b8c82bb053c1f58477022a05142a88057011e06d408c822d002a057416e846505fa0a0c2cf81630bd2165439685cd0da629c22cfc6fb14ea03b45af415d85d2197a00ac057036a053c0ae801507d611dc0a283eb02321cb43698b8c802b057408e8119011e06d416e84650b3e005451d80250b6d00560a780150e8b051423b4015829e06d40a080570e5a046408e815d0b3e0bdc16282fb022a0b741f2846f03ee1d1400a811308920e9c11b4015811e01842328015003a026419f83a702c617a42f28cc7167e013c3c087a30ac208ac59b47a386920ecc1dc80df16f11e065a388d316151d160a7815d05f60ccc11bc24d078905760da8115023208b42a882ef029e057423b8465011e06d402b83eb0e5a1d140a08115023a0b7422f8237148e2c3401284fd81da) (ReplayFast.packedGroup 6 0x1bb4368892b0dd108ce12482cd0afe068c11989168c1f068c124897d04670cac15982328c1b03bc51c460b827611da301c00517fd06560ca81a1004107e630181f9016e02d43ac46038d22196405d866e8bef041c35a45e984a6281a2f3cb33083e2d9a2f0c1531061176608b88308baf056441845d585a61dca2e8c3cf08b20ffa1fcc38f07f116c6271867e847f32b411f4505822e1412096c12d007916be4f2857518be003a107c20f1649156e400855a8b5315e43ca40eb81d62a0a2d3c261137116560218c6a8123024444b42e985d216022c2c0c9018623822c1c30b067d158627381e289ef13dc28944bf897e25d226cc14b01c511160808444897f1d7c2ac856b082e19aa25ec3cd0e7a1114248c0af1451116e15280e2877b11fc19b43b7837a25421c2c2d312a90d6e2a785e086a70ccc45e431d89d60b14123895c86132f4c57d820117b50be617c888909f6222a17cc4f509ee221a14fc585152d08260368208846707ec10a422987d608ca06ac04507d6083c06a417782ee08a214dc1c10a3d0a5606c871e850f0bbc248427b81920fac18e426b96762c445258b2f13322cd20bdc17b022508ce02289370681006e00d801f0eaa11941a0423184e21b1a117c0670b0506de0db895084470b1427380de83db2bb41ce8ba6807b00f403d4005800a23b40f684cf099221ea0f6c8ed1106122c4768ae883cf0f4c36b41b3866a0fc20c9c2c30c22010c3134185893a15fc2ea418197ce2f4415b8b9082e70b240cf80a082d30b0c12d8611053e32cc17a412983161dea08dc01d0032033a083c6f9016a1dc2071c2c70c1d037625f8512810f00542e8408584a6063c57381e9040e046c135405d8aa605a202dc4f3098e144a026c2cb04f5012e18f8379070d008e4ca858a801b151c29c8294801704740834009858e0be2002c6ef0dfe23a440c4001800a2b2400081b3145500160048ac504462b640008a2b036a017c01c84bd002e00640118ac302e6001422d85f709b2064c0fe81ff03ea2b1a002c4a509560d6c568400195b20024562800b01262b0409d8139027a2af455f8acd0002037409485d70302001464685af00b6129404c40018016024c5608095159200040258adb08ea146c1e3400b801a0024562804d15a212ac1b6800b045e2b3404280e3192a0172026c009158a00341898ad300ce01340428acd045e0e14252835e810b04f40a38ac101da2af2026c31315a600340268d050bd101360338009158a16a42ca8cb9009a02145664063830a07ea006c087001a2b5c1dc8ad1076a0d4a006c009158a05240a5813f157a2b344818ac0801300240f38ac1001a04e409f813d14562afc56b8acd0002018c56d8acb038e070c56c8ac915860254112802903d9079e0f3823283db342c568836d0772171a0f3c00901da07b2071c1470286052c55e86bd11a62b5a004c5e70011016e02d837306da2b3c6248ad080132b0c004860a81bb04ec09c8abd01ba2afa004c0e3145600a404a80550b5232e40428acb050e2b6455e85a70612002455f4085827a051c0a18ac105362af2025cad50d9603e409d8ac080030edc56c804b158a000455e80ed158204fc09e8ad70b122b32000c23102762b0404981e70001012e0248051009602142ec8abd159a050409d8abf1582018c04985611596181c30143b787760edc568835386262b4a0f3c36d06e617a4568404b809604f456081e701da08ce0718a2a8097038c515804b00c62afc09c8ac101da16c2025ca2b159a012c0768ac1027e162456b404b94562b3411985b1158204e409f8abf15ae0ef40258029158607041a980951591012e09f8ad7077a08cc02586b9012a182e30d8ac88b630c2456c41e781c6052c56b83bd02862afc0318a2b012602140f343098c360c2214dc29b157d0c263058adb1456024c5668ac9044a0b7c2d8860d06120912305ca2b01262b3430d8ac90a22166c30585e70b2a235c561461b838e2b2a301c1c715920b7c288824486a7018c1a98d0e8bb304f40a3814302962b0455e8abf15ae024c076806303cf079c3018ad0810b28ac0428233044e2b34564813d028e050c5608abd157e03b40e085d91585180e0318d0f005617a63968ace86a700a42f44301859215ba0dbc1c905f5003600680e383962b2a006c00d0be22b42006c00d02762af2006cac515b212ac0da8acf06ca0c0409f8ad707720d4c3108c8d0c3e06040db800d01c517c602f801906b117a656581c3158512a6112856083db2b2c1438abc8367074c565400982722b02000c4a903da000400481b28bcf070c565427584ea15bc02180d0805f00bc3be45e5925a1f6a2e8cba114f603c45b040f781e203dc07c8b048837106c38b42b180ca0ac22e6ca27141212b44cb45c3808e0d0a1d5c0410a9e15441d541ed846207b22e0c143015916f62de84a9095628322dec99b094e263a2dcc041046d01661b680588b6f09340ef45b3837a07722d2c1a7014116860a9811e80e71c8c039441989d610622cfc42b0c01167616186268b2f07a450a42b184560ac22c3c4ed188d150e23e84f309a707a426e4059804a134c02c85430b6516165ce80ed16d9160e1d9879089fb138c0da849e80e3204403844f98a7a241225ecac3091a2b3a250c2490429121616285f08653165c194810a88cb13a43014307837a))))) (q (q (q (ReplayFast.packedGroup 6 0x9ea117c04f045d09d612d82748037005c00d41b7854a06da180c0970951024603384d480fb032c155809100f9067e1558301019a091c0cf818307e919a621584130d35186e2738314843b006403a8045073107560fd821c833f067c02f81d488470e4c3f44343808a0d0a1fac19f08461e8212fc407086a2ffa048c3f514ca0302030c0610121097612e875d0366097a30cc7ef08662ffa2cac2ab058615241ea83d315c1148e045856889ff13d448344c585560b5a03ec2cb055605b435e80e30182091c00c807d028604ca1a2c4e9068913065b680f1152d0ca604f8328818313040d281970181130616585dd04fa031c12f40c18596030412f8276817f0ccc05f4497886e057a23fc3210c35119608082c0885313b418a442399d6077a20bc0b50cf510260698000837f03ec573412b88fe17fc24d8441037e04aa1eec54f092e1fda053c0a701a10c2e23f84ff06161102140c1df050207620c2c4e908c904ae198812a8117061404584d1098a1e1461c87f8830b022c26884c5030a13041ee83310f8a1a0a1eec08b09a2131434184c1030a079c30c8c6481170f74045840909921d7a204c08b07ba1e1461c8860817f13a432f80bf018616521eec78501161ab42648684830b102429184c1030a131426883dd0e8e0a8412d8429187220d21eec94b08110616291808b098206143ab82a104b610a438c4185811610242608423082e0a8412d81a70c2617742d281850afe1514625831f008a034405280a30816052c225885307b9105e260808b0a461a743b584c90e991026045878508121a3c262868c88131e1426085230812131433484170d320a840d3861307962532291c523098a1e143cb47bd83d22b9c3ec84de8f2f105c30047858116130434ec56508fe06f427f86d70616270c1e245238a46022c3de84088a47148c204c08b0d1e022c30084090d391c6628187571096211c15081730e3207dc3cb81e917a51c7615282470d791a4e2758c568beb06a40cc802089071204241875c8aaf0b9c2c0412b88fe0ce43c2408b898215ac27187cd0b8a022c2b38089077e01ec12482331229022e26087cd0ace02242b584e3077e04ac3f685ff0d261c744d68c350f8a155c04585f507dd022e1df83931312143428f82cf0382022c18a47ed89c61a4c24e853f059e0c522cac5ff0a9e126c2a2853f0a7216522b5c5670aae101c2b5469385b61fb2212c0870d262c0c55b8b7b084a2e5a095c9ad0542096c0d38c4b093a09e4240875d02551fde1f2854a8087028c0678043093e127419c85f889972a6c5a080f317410d16199834502bd119624f832f08c9130626084cb0ace1fdc26487088fef201c4f188588983133c26084cb0aae1fe461b8682882f1fdc41a84170d191fde21184090d311fb6152824d02d60bea3f4c3d103711e162a88c350f091f262bf851e8ebb03343e44753828a113a2c2c5450b0a0fba110c4b7044212d23a4c1b503b116562ca83f08ccb011c3a944cb8ace132c38187490c02104c3324703837a15943ae44cb84ca132c3e685670c02100c381840703ce0fbc1f6811b008a0efc19f4703880606f420381e707de0fb42c287028ebb096c15088f08e931d24267875c8f9b103c3004113814a044a381c6d706162eda265c7030996133c3fe87030996133c61c86848f7b30e441c47038e061ef23e4c0c5004111161e7845908891c0e26887028f7b1aa461c885a8f47030c327479581460a623c8c2390e6d079616181e48e9701dc09944d9848e1d2c49342d789b20b5a3c3c2c506291e06379878c8efb0a5c091477b90321a143afcc390ff91d5661a83ee8da71b4c09a46658e9e199420b87488d03203434084170fed1d160a089a28e7b1e34391c0830e9d1b7616686dc8e2f017c0ed4713836a076a0f3c54503cd1c2640687038d0230e43fb470181960ff237fc97b016f02ec05b86648df7054c17246ef81f6078432046e7831e0a1a36fc2470d4d1b7627680770439182e3f98aaf10190f2630583c88da704e409b46cb865a0fb2060c0c701811b0627283148d7b0b1c674404d819601342a483ee81cf03b407388908d7313ac0f146b7859a085a353c2cd00ee13b410f467f81960b2c1f8854904ed19ae17c8c0e8cbf13a446046578f7213343c64655901222044a9888a8ca715443f78a1a8ca31bac22c86e882332e6c57b81191715193e61a83f08c4f0c9c1d243d787b20f5c01045e18d6a1ee42f087e68c4310dc4d7461f87d6034a30dc7e910360c94412460b881e2014208868687fb0a8435342a985560aa21fac54907a60f5452b804c8793103c34f87ff084e215a164c2cd07921b9437482c90d921ddc32c43c9859a187c1e483f507e20f4437186eb0dd223bc37b43f5859a0b24364894f0da10f2616686f70c4e0b2436486d104a61ba41e483d3061a06e41fa43c9859a1bdc31382c90d921b4412986e907920fd637583cf0aba14b21e4c3c9059a1bdc16683e50c3e1b4437482c50aba188437a806f067e1bc44cf81b9060e0de43d286f887930b3437b86270c3e186c16486d10dd21b2412983c9129e0fba1e4c6f70dc60f241e886eb12ae0e04296838b08a20fd41fe860b16ed189e23d847d0de201bc37a46218db20b4c27d858c8c3f186c1df82cd0da20b1436c86e90df20b4c2ae86370ded186e16682c50db2) (q (ReplayFast.packedGroup 6 0x1bd441586730e690056050857f002a16dc040804509a9020605085790afe04bc00a85b7015e020418f812587ee14e4107408185f2020437f83e104b9020617c82ab04ba1af200ac12f002a069c0c582450b29005609785b7018a03341e28685002a0914040899508c610dc13e8c168103013409782a102e616dc06280cd078a1a141228015055a020402f825f03760d5c2dd846f08ea049212fc5b7019a0a8438b42458a9618cc0b88323105620b440f84c3125d05c631984ef0acd049661f891b0c660b44146858f10a204944b540158b6e04bc0b980c5019a0f1434282ad015e01341228015132a118c0b7825e802b0a840508579025e05cc2db80c5019a0f14342817104b609142d58555063e0ab4057804d13121c5c148828f053e00542f285e7086217b43d986f518de21ba2f6c4c309f6159a2f3c7e505a61eda065c1bb019516de06c82a10c26069c09785b7031616542eec3210c1516de1508613025e069c0d281970316193c18f85958826152a12fc27d04be16545d745678ffe277440144d18afe17e41fb44898912220212ec84908fa097223cc4230fbe1fa2107c5a50afe154c1078c4a8827124c36a8479110d01c6038836d0fc506763f387db033a1f8212fc70f0db21f0c26887d2825f104c097808b0ace0a840d3848304bd04be20985a50afe16dc6254045808a04ba2dbc413034e0a84309825b0bba0a1420981a70542184c02280c50bf22bbc1e244138e06104a2b5c553019a03142db44138c0215ac20184130116179c0cb81a5186a17b22f3c6010ad6100c209808b0bce14ec2f6c3ed063e1ebc3e88669101d179e05085790ad60a84300825b11e2100c0dd82a104b616ac309429b8afe143414d45cf811618622e0c3ef077e10da212c4630849112e22582930292050447345bb8b9e077a225c1430296112a209c56708261a022d5c0c5019a154c01085ab06ad093e4c4824e8b6f15e4010857f065a1f7c03c83b08b2b056c0a986ec82ab0554268815b0dd9152e440882710fa27a443544ef902e13ec40944d18cf2055436c44c98cf21b643eb87cf02aa257a23fc8170fd60e04401419d8fca2aac3874189833a0622122c3eb04890cf635984f50d69064e19e8658821304240c98a4e88570c8421584c908fd1316359896d0d5d0d5e0668720848b0344122429f86ae11d414f424f849e077a260c6f70da21b642dd86be89131eb40f4872e88631ebc3e8888688571324267884287c3264c1f0441d800a19aa190c41d06422112213c70f00da1f0a20fc6d5109a20b44b0886486430c841928826883b0c8c192881c87d31e7c312871e86af13045f2415582aa054c3eb433f97aa2f7c1008afc867b1a940ac867885870b0c213431189ae1952161c4d1099e1aa2157c9af0fd10ab635986a30cea1aac34487750cc50aae4c983de855321dc22b886484ef0fe4010425d907e1de440e423f81f22e8a0cfc463033d079615383fa833f26545fe419d8d5e212420e887483131bd4357884901c221ba0b4ca9f174603b45b9414787d60a12092c6ad1461015611280548213179c0798108820b051c2e040a7820a217c457869680fb15d4584404d8b3a013405380c700bd0136153807d0099032e0fb8188809b029c26283c7033a029c026807d033e0ab40b4404d8bda067405382c301120794065804d024a0fba0f2c0a701120674203833b06ae139430a419d833a029c03e82ad0cfe067e154843080fb029c21a807d086d067605382ab0bda19fc20383570c2a139416b83c2814f0aac0534193883e298a092c54107a6011c360833e814f029c1618595024905a61618c6d0ae614f41f58276824b184415780a704ba067c16185530b3a064c12d80c5024a05a41f483bf033a0cfc0f2824d062208fc2a5828f03b905a60538169055e097423a833c881f207c22c8820855f103c053859d018a0abc0cec33103390abe053840f033e1224157842b000a082c30a83ad09dd12261f5859c881f029c207816987da14ec0b444278d6a1334355440f84ba0b0c23a82db05ed0f2634f84590d450496386812484bb029c161825d054e10dc13e83570d820f0a12ec0a7081e097213ec27d0791067e0cf80a6881f0a9c21b427d881e109a053c2c3014e1224155898904f912260538683055616da13acbb1157203b45be4245808a0d02053c039055609142f6840706ae1a0c161855303ca09340d381a503ba167413a85b3051e12240534245854e10d202ac095048a23cc02a46ff8fe224e235ec3e310991a0e3418567080e10d404582ab17fd034600e801901a10096013802500011ab65468203150d1a5e42f88928b2b00e402f80cd04f9109e2ca8427081a1a7a2cac6a5082a215a12ec3c1058616541f683ef065a031412e8ae0862b13a418a46838d06100c2f684068d070aac153843507f610ae2b2816985b605a21fdc2f90d050d6e2ba835a807f0fec19984e915ea0e6401f864f071a01e2209c42b08261a5a031c0630db917662ea85d901051a6e18f83a48d33022c63b468f87f60ccc1c681ab0c9d0f761ee83ee8d1b02740bb46858bf22bba315c3330c55148e2ac85228193032406185f88d07140c600467b93120d9c54f45d1816e1bfc36144d589c6312a254c06d03d22bca241c33709060fea12ec54904b90fd62ae85d087cf0f4c532427b87ce) (ReplayFast.packedGroup 6 0x1a643ff40ef8f820b4c3c640718356066c01040558a72151c31f840a804b00944008658804b01c439287e30232009402a40eb95460a72008c137026602940084023808e008a071c0ef01e22a12053c35d014d0196032836506e629fa05ec4f50a42164421f85d4815714fc0b1409f8a9e07c204cc18f0da9024e33181e90ce9009e013835080f3297c07b807901d603d4529407981ee183451e4065974a0db453e40378236033c5518794805f1a64152800d0126019403c82a7013200bc01c8036813310d420382d701a607e45a04079854e10dc13e8261054e0a9434e83fa805f0a940068093054e026413d81dd03b609340d4869d045201e405e8273005e046c1ae80ab0a060be41cb8aa11786301457d8bf517f612ac41e402f8a9e01941f8849905d2176c1498141005d024e0068093038a07240de8ceb083230fc1528419054e1a642d8850305f20c2437e82770e75024e049800d054e0a9404f8435080e034c16b80890b9e0a940de81e4813f1a6400682a5013208a4152800d04f630fc1538093037a027c12681c1190202f4055850305f22f4c5dd8afb0406091204fc00d01320a940d24099854e10dc1a283c28127003415382a5013210d42038b41013e0a94049409f854e101c21a81bd054a07e404483fa81331a64152809904520a94006827b187e06f457a835d03760a9c071809f05160a3c0ef81a9186a0f7432740e3849a070432f807f0a060be45508c0517762fd457d8bd306da080c388409f854a003404c81bb05f6077c0d48c3508ea0fba04cc2a7054a10dc13e862d033e024e0458bfe811b1a6417c40878432198a032c53b041d003616d8099054e0a94242800d00ca0bec1268477028a05241db8293036e021c0028c3f17462a7c5c8818917ce2dcc5e88093013e0ac2032c16b0131003604c82a501c60a9c21a819705f6093403281bd001a0f1411686d680cb0a9417d824d05ee10d424280051746062403280390392023401b4065854a2f9c16e80650526076c5e0814103e62e4407e8bd083130d7c2858bf307763012032cc3f17a208ac0328a9f03822ee401480930b8e343c1af80f303122d0a0cbc47501330a9c13e8437054a0264301824d05b62f9417d813f17fa16242868c0081330b6c15281bd177e15940cb84a505ba2f941db819d0132050412381f50bf62e3c16c8bce852317944aa428d8a8a0e4461a428583c21fd213dc4eb03460c740c184d884f31d9437e8751097e1dbc61e42738dc21bd413986f884ef0364319827705f2162c228851304f2218c3d9888708b21ef44374279898e1e342a1881684ef1c4439a8273898e13da05ec0d90d3a0ccc116803f05f218cc274858b08a232041cc80bd0bea0612130c25d04bf14343c4425d8aca22f40de830a80971f4402584da84b711b433b8466849f1afc05a8662820304043b242458e4e1afc38384450e3d08b608d83e684530b6c071420f8a9223c20d3c3130e5a0ec201bc71303b61c5c01b83f0834b05ac34a419d85f604ec1db419784c206ec478417180ee0b3428081710265062611480d082ff071c25a4173875a0ebc2d48c4282e302945b2412f810612443b94125820208b2047c24d011d04861e986ca8227030c13d40438086034a082c01502fd03862a68652819b0b341ad40cb8c1e0b3a064c54501920fc2063c565037a0c2c21e40c58a9e18d2060c47702960bea055c11b084502863c983810f4d020635183810d1101163e187e507021f5201fc62b007d010638f806d103d00563818014804701040ea40158546011400a8023059604bc026817305420ff42d280a1015e031c0c5819701560efc3f780c1018a0f5c1c7870a808b1c04011c023015e032c090804d02e604bc09287ef01c2020426482d307be259429583e88047032c00a812104b60a84097856f0c26065c0d283bf0fde0efc14d802304ee0f5c07281050525008e3198045031213ec01140cb824200542a980cb019a09cc08985750b31044e0908015077e0a84097827d086e067a066c0cb054215bc090829b002a096c478853b0b81032e0b98121002a096c150804d0c260284066857902e214e44c480cb0e2e0a4408983f90eb9044e08983bf00f205bc13e843708490486090812f0542101c21a83fa824304840c58015033a04bc0b9804d015504860d38120837318cc2c541a7854205cc026824e833b069c2414121809a05cc150812f0c26062c0d380ab85f206740908633015505c612d80150d8223c40dd856a824b0efc00a41218f661eb432487b881c31e643cf86470f5103465f9867b17d9011637b8871109a0384359401581b2005409781730596169438080a1031605f402240c5855602065cf8704808b0cec20385dd086a2f5c2098488802b03640978045080e10d400a833b0bba020405780d106ba304c1f1883b10920d2c3f94081808a0a840b9812f002a177419d8435080e184c0c5817d083e12245eb4015808a00542ba82a104b6069c2d282790afe0a140924045802a15d402682a102e6096c0978553008a1fa4040862108f20484148828f055e1fa41bc80af0f760312090c3d108950316237814d01f6130409084270b421312040c0cd018a00540d385a508460cc42684045802a0f4448781b8802b03640b98015034e04bc0224015825e05cc00a8045848a152c21881710986))) (q (ReplayFast.packedGroup 6 0x3de3c6825304ca15dc2758711102e00bc077818681ab020c05a868681a3031407a8699102e030627a80c11009031606c80c503161bcc34c878c818b138c06c80890c1e09942d882cf0189030648380f0816f036438440a78eb6148c06c87668147040c05340a18142022c4e3879c814303643d4407f85a61f9a020c0410dd101ce462806794120d9c4fe4065821a1baa02cc253142e21aa02ac2971269012605a877c808b1a8c04087ca8087098404589c70ccd009626b84be801f205c1a588648007138c1df8003001e009400183bf00aa138c12682a512de0bec0a58448804b000c271826f0a9e030404d400f87a2185a003c81708fe25b2001c0d901121a6400a83bf014202040688003016a27d2001c3bf0d32028423f804909c6019c2e2807b00aa003c2ff835908ee005405b8003000e28f430f8064800f0124050806700aa003c27185ff06b20efc2e2807b000611dc34c80d10102054c0228007028e0732003c3bf0d32028423f800f00ce215427185c500f617fc1ac80b70a9e22f424d81310a7e0d2c62b8a33004a2ac2001c3bf0d3211fc007805508ee020400a80b709c6000c02180d506e60db403280ed16e9000e02a800f077e1a64068808109c6153c245850f0002000c02281531662183c0124003800601645954003800e03f4001837306da2d2a033c3bf0d3202840688081002a02dc007805501a607e403380a3086a2cbc265807902a60504141804500e6178c03f40a3828a03dc07c8141166210fc58b40678d3200540fc80d3077e0284068808100ce02dc0078055147a29340a98151076a011406981f9148609041df84e30a9e143c13b85570ba601fc0fb8a45148209ec51f822b040218ec12140a189c60efc4b78699002a02840fc84070145028605b84e3077e25bc00780a1156a0154540835500921a642a785ff0b8a11dc1ac807b155a28d407e8365154e051c524811d0ca103f634386e10fd6054c03687c118ae1c42050c04909c60efc4b78699002a003c02a80a1175a04242ff835917520db407e88028213034c0fc8b2c81430efc00780150d320124271896f0142015407980f90e7a0dcc1b680a30bfe11dc1ac8c11028e2d32051c0d3086a2d52050c6870d661a24351837313cd012627183bf12de0124044800f18521a64307807f004a2c02024c089016e003c0248abb00aa2a141df86990102082c271854f01a2054c02280a1149e00f462b8025146d028654280af022e04240a08a7880930efc34c8081002a02dc0078055009202bc0798109176602240a080d1170e02d41824049811201540248b330d32005400783bf007a11dc30f88bd03da2e9c1af87eb06ce2eaa024c3bf0d32020405180b7041602240688153008a138c2a7878f05ce174c16280d10092019c287807f03ee028438a882d10421e4c0f4833f070608645e640a18092019c05088710e720dec036833f04322bda050c0a1070212a439340d18dee1bac1c086e2814702dc27183bf12de1a6400a800f00aa2a7c5d18bf9010205a411f80f317fe2d0c06a80d10146127c24d80c90d8d020604086b281a3046c01e8af908ee03541ac8bed01a20e743f541cd800600020a2c6a3107e108440140cb802a1d3a060c015019502de01c84fc804b19444b5806d081d003e23784e3001e02242b9863106fa0734638400f877e0e54271814b001e009400a854f0c1e0974286851f059e1472012c46f09c626b400a83bf08a2015428782dd0ae209342d8861d0112062c41b81a9034613c4060814502960524286805f038622f4396830b09f214ec01280ad015e20041368278804b128c47f840700f209ac01280b6846713ec25f405589c60efc4b7805509c6153c455858080ab08cc271805500720a3c179851f0b661432147c055034609bc00a82ce84df0364044423381b2015413782f104660224167428b89020fda02ac28b09c6127409e813b00a90a2e271867c84fb1c1c169870e809713d4025427b83f21022008cceb002109de2a7869284e70b4422d426181b219ba122c6e906961b8209ac2cd00ee04d436e41af803e00640d7422981b2210404585690ab220ca10cc59b0602181a067c75308c502a606980cf01520fb20cdc0a30335083e48589090b01012e23d804a826b1bbc09a41f387ae2e0c01040bd85a602f20c2c2cd03e61d2c28080a5034606120f9c077059a07cc00a820f003a0064197838708ea0c641c486d2841f0b34275854f0b0204f40d841f3878e0b3404480ab08bd07c62c4846a826304c43d941db870214820cbc6f303160b842e4823503c2065a0cfc94f12921402098c19f0de604c43f082d30b9207c40ff81db0e6907c609887370fc1076e09887e105a6076c0f2c2cd03bf20c40a7812e83bb1cdc11a868b0d4d076e37a81310bb21f82098c19f0262020c3d941bb854a18e2098c6af03760b1c057813110ea076c43788630822114c234814f0f55076e057859d03b504c6057859d026221bc0edc575005d04c60dd82c702da04c407d8a1110c506ee37a80150eda06ec3d9801501061db20ddc0b50d5d06de2818bd2835718cc2c641a5924613720cfc0150ed902de0cf86c3016e1d1a0cfc5d1082e1b6a0cec015097d066e1f58b64832f139c35b418987ca0d020b1c015005d04662b4855901e103f622c80f081eb03643bd40f181b2) (q (ReplayFast.packedGroup 6 0x39c44d402585a6115422189c10256149401282ba81830b4c0a040b781b21a6406580c5016e03040aa87108183035437082cd01aa1b8406087c10f1a03bc0ef40f5866e0ccc0d481990f4617d206ac0810f1903063c6804d0e9e030437080d5016a1c8a078c25304d22b9c37980af01f6062c2a18131097610f427489128183205c07880f5028a03020a3c06f063a0a140984145809a1d3c3c6816d102e04640dd87108233094c139818681e300543a781190e22051407882c9028d03c63c68803088a03c208cc0150f1a04643a7878b016d051606581450e22031405b8155831e1e02062c48b04ca03120a2c0cb028a0b340a3c8170f1a139c379818b04920c1c10b813109de078455441458dc21e34129891d0fe6176411187c082871bcc3db40718f5a063c39f40578286015a011c481065613ac03880210046127a09ec0d901f104ee34c80d90f8d04ce198828a815702ac13b4125831600543df41198916031207ec0fd1a1d037e07e8ca681bb03f42e340cd81fa0ea2009c0fd0025028e07e8c82812703f412140878aca1d82042c345000610da040c083016a005a02dc0150de61d92022c34904fd010e11882710b7d00fe00a800c806b1be427a86f6802f027c00a8081006a10dc31680af002d00d604f86a5006a011434f403581021acc09e8679007e00d43558353026211f427d81190126137201ac0150086020409e8679007e051c12984e50d6611ec01a8c4513762684331818b04961a9a01ac6b3002a010c040813d0cf200fc0a382530cb2021433182c50de6088c125818b0d4600d40bc403f8d6a0cf428980a3067a1ad404086b3027a19e4199803f030a032419b809302fa1ec415281b6807f1acc0408015008600fc05780d504da016c0c583bd0261020600a808103f2027c34881670d49020604086b3013e024c0a38015008604f433c82c7010e0de434886a50c8203ec06686a3087e03740a787ef0979037600a8043013e1acc040814701261a94320808706f204f433c82c701f60334351843f0fde11a2066c44f089a1fbc1ec864c8103021c06e8185019a020206ec0dd002a01dc0438379062e05c40a7809f0d4a1fbc23640dd8d561a2404f869102661a92043c0dd03c2021c35981250d6a04ec30780de8277021c06e81e10d221acc06f809f0d4a03340c286a30d12237c343412581ba078404386b30bde1fd40aa86aa81bb04f433c8087058a1a4406e818b024a1aac1238179042a1a240348626824b04f433c831d010d037604380dd027a0c7433c40dd827a19e404386ab048e1acc348801500862364344826d043607e2043c6b301261acc00a809f0d22064c06e808709c2149c23e8131087a1fbc50540df8bde1aaa04fc09f027615d40c0409f832604f433c80150086037c36f8663013e05bc355409f827a19e40c980df02da0b1c2a7809f09d214fc0b983f681bf051406f80150106010a06fc659027a19e400a8043015e07e401f86ab028e1e2c33182c509da30ec21480df03661a8c02f81248327062c06e4181827a058c33c416f8f16051a06ec147002a03720b3c6470d3d04d60578134827b04f40a2415580de04c209fc0890c1d04f609e866305a600540218253030e1aca09ec015008604f4169801503ca010a09ec5d90cb104ee34f86b30d121a8c1e4838a8267101434f412d8852034c03b8bb481fb1a6406c80fc820304cc09f88e681fb005431e890d0c8901ee0ad862e807300e4029802e807300e4126807b03ad03e634c8130818b03143a740eb8dc61f0c0ac882281c7040439f406580ca1a8a054c699015103763798042815305540c940a38586035201ec27501c600f2004c167001101ee0e4807a811f04f417a407b811e01ec09e81cb05e9023e0e286110af200ba03dc1c500f61f24047850c80f7316c17e407591f623f42c0405d849e1bf201eca6301f22d9a01ac1e108c9005e0218083028d003e42e829110d5001e162857f0af2078c0b78475000e003c1f783d307aa0652007c00f000e053c057818b0ada1a642bc857f00ba0b24136876518de1cfa007c57f0af2078c16287bb02dd001e2bf857903c60b140b78139000e11844734007801e001c2bf857903c60b140b7805d08ea02a41f98017043a0f140fd84a0801f001c2bf857903c60b1409c816f08ea11cc0d6813b027a003c2bf857903c60b140da805d006a09241e2822d06660cd4075853d0ada07bc34c80fd01ee04c417c80dd0bc9003e3968183042a09240e383c50ae60ccc28481bd000a2fe45c88bf303022dcc60188f70d32003c1944035842a060c0ec4007800e0b142bf857903c605bc02e842d05660fcc054821d0259001e2bf857903c60b1409e813b00ea1a6401e85df00f600d41f8801911aa06f409880a3000d01d6162857f0af2078c0b7805d08ea01d415980a883db005408441cd88d6119c0a78403026e0fcc034869a831307c417140e996c629f40748b2882d30c8c0a8c2ef092502e605c88c6822f1dcc08b8082828f03640a2c6750a4619c2054c0a907e5050617086f3046a062c3668216825711542c840d581b203543434119858a02ac18a410d861e0622084c66d0ee103f6281841c81ef178437c40d18aca04aa062c0b701b2034406280d581160462062c0c50f1a035437080f50de6062c07b84bb02622c6c49082730f81) (ReplayFast.packedGroup 6 0x133405b400b8032002c0258870805b00543b240278a8604c200cc02700321a6406c809e80570c9405b4027804e02da014c871099a24fa013c0d90b3e009c01480b501061e9a014c01501b2167c3b2402781b2167c375401d805a048a00cc0d90032007434c87d4803b007434c8868803b1a643d38015003a175c362401d8d321764375401b93e202da00cc2a70d3200543b287a704a60192008c0150f161d92005c0150eca1b9c39340018002002c2a7854d0aa2006c00c8011007616b44c381cb0d32009c098401180360004005854f0a6614bc2a68011003a0012008c01b001602dc00880010a6614bc4fe836314120d7c00ec1cb0969006e05b80110036273c1b489da803702dc008801b139a0dbc4ed4019800200a2008c349001617c450d8001143a28144c384a70279000602186990056002c00c857d0a9a15442a981d119d600440fc801d03961d2400040438d3200ac005857d0a9a15442a981d11312017c675803b000207e409c8ce4800315ec00c857d043e153c2a6820f11ea23e44808001091a0814397402b8a9a1544015843304b2275a015c00b005606d44e6402b8a9a00ac2a789db000a02dc00c8365139e12c4575402b8a9e15342a883bf016e276c19d89cd01160c82014c0190511002e005854f0a9a154401480b7069200ac44e833b077e1fbc502836d01c100ae1a480b700521cb40b68154805315342a881710a9a1544203401b8aa2153c19d857b003500762a8855301a5006e2dc81a68017002c2a7854d003a0012005c01b00160064140400b8016007600d8019037a0762005c01b003200741e388c5138a25fc4f68a21012a089401480b70016286c015816d18922822005c47506be231400d897f00522824005804280570dac1dc80dc803b231400d89ed003a00ac1af80438032271411280951412014406e83bb0a0e289a015c02b116600cc44f401d9892006c4bf89ed1412313c005c8c5005200644e282250a9e15f42a8857b12c600741d98a1307560c341d388eb0686002c107401d918a00644e2809501ba03f41b580e68037006c00e81c30a5e14cc02382370972153434c81310a06009e2de85cc803b02dc039801b016e0074462816d02aa070c4cb8019138a14c42a68551008a24a421c84751332258a00ec01d003602dc298837306de22fc02280b70036153c2be85310a9a15442a982c3087211d40628043025a0f1200ec01b016e153c298854d0aa222cc4fe816d13f2011448f82c3087203b423a89588037006c45689cd008e276c11b89cf003a1294253850713bd00764e68047046e273c00c89b7012a153c2be85510af6154c00e85c3061a274c013893700e9007600c89b7012a27341d381370e62274a00dc8ad13b60dcc05b40198a9a154400c80ef016e019c00d872d02e622ca00dc01d00ce006c2a785330a5e153425c851b0009007600c801c80cf0064095401b8032006c00ec1c9038e22b200dc01d06be007400d80b70a9e153403380050b7a092409884cf0e55019e08e80670032022c4624067803a00642a6813106be032a00ec5330a5e12d44c3857b0032153c2a685510392070446488c5113e022c00e81a706761774459401d8116006418988bb0a9e15342dc87dd1166229c24684d711010066299852f00ce0d7c00c817f016e02741b880f2803302dc04e837300ce15ec1898145034e16e41ac801d0a6a05bc1c3820d02f6084c01585510032154c06b82ff06be12942be84b1132e083c4a3868d13610276033857b062605140d385b906b2007429a816f070e08340bd82130056154400c855301ae0bfc1af84a502ce2694480893d096202740bb898c82df019c2bd8145034e01a40b7416780ce15ec0a281a70b720c4c4fb80690a9e15344ff81670fba27f40b789a504920c420b3c06706be14cc29784b4828b153c2a8833b02cd04de4e683af11b903ce2a681ea80cf02dc2a6855100ce28241b5813680cf154405b854d06ea0db421a8a0480a301440a28066803702dc2a785330a5e15442a981fd003606bc0e7898b038211041ae8072803707f400d80ef01e61cb40b788b3016e15342a888c502e70dbc0b8c435117d05be079872d02cd05b61ba82b882cf02dc2a68551080e10d40aac9f906e6286a015c02b005225ca079c0ef016e03cc2da807380e605160a288cf116d05161b2836d116503ce47588e306da2232077c1c903a617c429785330972153c2a6815513b5006e07781fd01e6059c05b854f0a6614bc2a68551028a006c4f9837306de22dc50281c9085e12e400283bf0855059e0798a09028b0d6400f81f4826f10d450d40f3816e03cc1b68367003627f2079c0f30257231408ec1d313b503ce05b836906ca0d1c034854f0a6614bc2be854d0aa2154c00d88b312e627e40e4842f131211d425c898d120204dc4ac84ab023a1aea00dc551003607d2077c069016e153c299852f0a9a15442bd80ef0676069c079812b06da05140e484b902ab001404581310a3616f20a2c8a70406227a077c069016e15ec0778145034e03cc1b2812a828b153c2a685510bba022c095c97f040626c2079c977040626a2077c97304062692074c699002d039e2be857b0aa623144b18a1b01e603b4107819b125103563dc84f50f6d031606a83730189035607488b301e62402065c8a3116e12b446440c5912a)))) (q (q (ReplayFast.packedGroup 6 0x1be06c8124807303640424025802a00e2000c025021201340a1813d05a601bc27884e70156002c00082e1046a1f22055c025021201340c4814280df0094084804d028604f4169858d0aba060202bc0bf009500962878025001e00a41bf80b6804b00942ba813d00ae000c13b806f0211015e02b807b8272029c4ea818080af015c02fc0a7030203a4208860880af00942ba813d09d6000c3c3810902860b4c490804781a203e2012c13d0156002c012813f021203ac053805702ee13ac38e805f01c2244400b80e300f6250c023839680af02ac0bb814305a6076c00b4025801604f409c83cd00ae01340018143004a029a02bc0ab02ee002c02b813c80df050c58d806e80af042400b802903b6015c15b8c3c815702ac0a18185033703840748153106204f20c4c2d312aa0602093c1c1002e062400b81c10d3a049a0c4c029155203e20adc7b101f10516001825d038e066c0dc40eb802e13fc0c040bf816e02fc266800e80ab05dc0b6816902e203ac02a4137809203a2002c08d0a06001461240c1818203ba095c14f02b204b2093ca15001d044605a80e8820306cc30d409582ee063c32d407b86f20e043f4800a80ef08a409d8c690101018e3e88016809b0134152803880130254031800880cf04440054063816e01dc16681270142064c20689070336159403d800b0aea0f441ed810100ce018c2fe89bd0222172c0f9407b80f603a2093c08b014e04764958180801300240a1808b02fd02562738009012a0b3408e8127014e24ac09e412780120b342738095023a030405089070312056c074411d82e2050c0be817f08ae020c05781cc812b0b340c080950182064a065c12701d1027e0a980e8802f005400b809f026e051425f85d90239027e04f812b023a005c09b82d305c2005406584be833b0594007409f833a005c09b811d05a6065c04f41c982b20152037c06f01f1003e34c800e81ab1a6406a40518d320142092c699024901c634c8070828f1a640a341c78d321e0a02ec69900b900d634c803481d71a6407540e38d32038a03fc69900fd010634c8040838b1a6413e41c38d3209120e0c699178906ee34c8ade81ef1a6407b41b78d32195a0d9c699059106be34c85f6835b1a6414a41078d32041a0d4c699173d069e34c876e83371a645b741998d3226d20cac69910cd064e34c879e83071a6442b41818d321d8a0bfc6990efd05f634c87d682f31a643f341778d321d420b9c699103d05c634c87c282df1a64417416d8d32208a0b4c6990dc5059e34c86ec82ab1a6437c414f8d321afa0a2c6990ded050e34c8742827b1a6439f41398d321d6209bc6990fc904d634c871a82631a6439d412f8d321ca2096c6990e1d04ae34c873882471a6443c411d8d321eda08cc6990f25043634c8706820b1a643dc40fd8d321e62079c6990c8503c634c86d881df1a6436840ed8d321c7a073c6990df9038634c86c881bb1a6437440818d321b9200bc69901ba020438e887710ca0aa42338411002d020634c86f70f6e013404040dd8d32005425f873901ba003c0c7814281bb1a64070800311160374168892101cd0376070845b01b9038634c886510ee0384445887f01cf1a7409840e18112037634c86f70f6e0054040c081097d035e26180b681a701b4062c0b706460e9204fc6990f6e222c36782e30e72053c166812e812f1a6439d84f50e7100a6014810881271fec005408f87a2002a02bc4f507021ed4223400980121582029c449001500c6473800a805f089c0514009801215dc1638247042e060c35381bb03ae15d41768b0880130b1c00481cf03a2023c17e400980a600bc1238008805f15d40fe82dd05da015c17581c3050601dc10882b500622294399823b02960d84284850f072a024c1da8354801f00bc04b800f01a5025e04b809e805f003c01787da812f031400b404982a60122007c097001e002a062c6f1016a0312066c9ef016d025e42e87ad0aba00fc3ed82d30b1e117401f87db05a6157400a87690c960b8c170858d012e089c0668c750ee600543b4843b0a0a020a069c7db0e3a1f6c00a872f0ed2220408c87ac81972bc437940c581061eb2007c2dd0876003a04fc0150ed1027634c884e80eb19940ec810d00e901a6005857500d1026e06c80958d321f3a045c6f30106062c09a40018002026a031c00100c501d6000810480e7000444740698002161a033c0010b4d019600088e480bf000462b405b8002160202cca5d014d00be00a82a5005e15d4231899513b101463e785630fad011e08d8af480871cdc0ff86a0805313d425f4019898e02da008c2d3032d002e06c8699008e02dc005801110d600a4439400b80162084008886b0646062c00c8043059a139c124821f00d20e92023c00b1042004443580150eca01160b480b680871c9c3d380150eca004402c402d831e0542013c323016d00464388019002202244394011802201bc09887a7028e2c6c3ea401190e21c9c3d3801110e600b43ea8027139627aa016c019058e00543b287270f4e004443980f110e1004604480188017006400588730022022443540118002002c43984e5003200b4163858100221c9c03b824b195900b63d387d505a600640088727033e00b2008c0110f4d002e00c800b10d6061427488710e4e1e9c01384bb0316016a005c00b0077) (q (ReplayFast.packedGroup 6 0xae04681b8804b023c106400d825e115c076400b80160054054807b0056002c0128265001900960058025010a005a029c637002d00ae01580250a1e1a7401280f9003213da015c02b01d2289437980fc8057002c054800f031e04d409b812e804b0094152800a804b002c012802a806706ec379402b813a00ac09189d5032900ae054800a804700540dd401181f2023463c400b8022002c015401383660302005c06f00a60044011806f0016008c00a819a8017005c00584f5017609b403b82d305aa03cc48e8967016605740d285290066136c1818091002631d430286b10a4a17cc085858a810308f40ab82e480ef1634292891c8017005c077803505a6175405e85210b2203ec1bc800a80df03f400a813b004602042ec813880a7008c07880b10135008e00a801700de01dc029802302ee046432d8079859a010e16981de8047010c011800f00ee0c9c07480b9000201e2021c06f00ee04e407e813503520792011c04300de01dc029802302ee046432d80bd0baa03ec27581ff03f60c6c075402389ea008c16985210b1a076c2c883790a4a114406782bc804704340d1802280df04ec0bf80150416050a011c4eb09ea0b340b0849f0976008c18f855b13ce01ba03bc07700a605c4021817f002e13d40f48c3d09ba137c330852906f2114406782c08113280400b4077802e28040214053802a014c03b808b000101de00b8053008601dc044809308f60672049c053008613d4269408983aa005a03bc0170022071404b81ab00a604d400a80e704a60594076800f0796157423d852c80a705fc008804300a6043411c80d50a2d014e0c2800f0022010c025c017036e012a021c011005707b4008809d04160412008c0150126014c00880a7023a04f2008c09300a601dc008802b04a61bcc044804302690226379825301123184021841a8113010c076407780a603f409580a0802300ac0d68053012603f40d4801100ed014e049801500a604e4044813501fa0044107408980a6005409c8003001e00ac0164053812600ac00a8089027a0b4c02983bf02ed014e0008003036a114402940b18f3603a2049c015028604ec044c02b035901be22880928057005401581430276081404d402b863e0054058802b01fa04e4008813501fa07c4271806f093d00ae058802b0112003a0d7c3bf025d04de4ea80ec825727540c940b1835e04dc058831f0422072409589d101d9072600a8211033607240fb40b1816204da108c015014e059c09789791232003c0c5897c826f06bc00a8135010204dc09c41af802a00040d780fd041f176404041af802a00041078211035e191c0c94211802a000404180150002139c108420f802a0004273820f0106084605d82d3028306cc0a0420f814202c600180b082b3056405041c981760722106c0a503f5082e2f480e8840b1ddc074415982b203ba100c0fb08a200c20ffc4eb0c2d07ee1c980ea83f3059c48380dc83ef275406e41f5802a000204fc09f05c505ee0c7812e8017114400540a5814a0e4c0bd41a7802e039c0d38233142907ce00780a70f1602820f8c78b001d07860aa81790bb204120eac54301f106d600080e7000606d4007813d002e069c50f8971057e0de4067405381ce163c2928053002d06d60e780a9028506be07780bb01f906b605c80e8833f026c0ca86cf01d9061e00a818082d723bc00b40e592aa03b203fc10500fe00540bc819f0211033e07d800a816300ac00740a982d60a9416d81630af20bda03cc13501ce17a4086405187e611dc0da814900f100860288021066a0f12010c05100420ccc1e24021801e00ec01080a90bd6160c47089688153014400a800f063e078c19680210152121c36b40a9875e0eb40288015001e042418f80170daa062c0ea82cd035e078203ac38b002d0196559801680ab01541cf809480a7003c23d8493030e01c2028c02100ea079c0d68065065a2a8c1df80b1037a159406786d700a623840728299053a0a9416880a901d20b8c0284065837a1594396830b096e13e42f588cd00c906b60de872d096e146c3324075804206f4396826f004212dc28d88cd0ac206b40da856500e906b60108585176d044636a801680ab05440bb80e70ce60382010c05501b203e4010831f0032035c0918333011205b409f81670ce604ba02ac0d90042015406b8333139204fc06b831f035a044412f812c835b035c12f817082230224339825f01e1015600a82dd01b2008406b83331392022409f81ad02d205dc32d811100a906b606c80d700422724044813f063e033406e8673035907ae04783ee83c7005c0dd86d483c3020c08240218cba03e406b801900060ccc0b7802107ca11bc0ca8017016223bc0294021989203e406b801900060d140b780e9002a0424198833903c226b461a80210eaa02940ca8147024a005c0588c1b070203aa0f0c00301f2312424c84eb002e02c42da8131032a051c0928c1b177a2bfc1c08203011e2a9404681a481af03e406b800e83b3009c24741d782ee1b9c32d41d388ae043c498412780060efc00780d302ed00a6014812683a3023c02941cf85a604f205bc377016d07361b480b683970d9405b418986c602da0a3c415016d04961a580b6821f103405b400b889a002a075c44f0015038e087800a81a30e3c00540ab8aea002a042c2a7028d) (ReplayFast.packedGroup 6 0x1e4003400d800e014c0038005001e176408c81b70085001e01580e9001e00140b8809b0026009c0a38007016d0026039816b0155001e007802b000e05fc00a81430de6062c01d80d7060e05e2003c00f005604b40bf80150f16050a002c009000e003400d80050115006e1698192800b0034003800505a6074c050400d800a00340cc80130056026c2c983cf0aba0ffa003c009002a006c0068005005e0b8c0038159070a037200dc005001200ac05380e10286074c0c0400d800a00340158009000a008c05081c702fe064c0ac801a804700ac002802305a60152011c02b00120014011855d01360374634818280470114048400785c601b40ac40058046001c002402383ea008a003c3bf0012001c017805300ca17640c940058046002c00a8001000a0efc004800f03a2005c1bc8c8b01aa032c01a402f8056026c078844502fd00160a48004800f00ac07b400580160014003802b077e002400780e901ee014401d89890079001e00384510046004c005840301d200542148001036602d404182691016064a003c0090016004c0a581b10b5e0f9c05e8265023500161df800b002611c40908359000e14dc29f850909660012003c0230016001c2144023802a0024015800b002603a4011814f01ce04b4076805d028e09a42d0880b07ea0802011c02301d20024007818f077e1b9c136803b020d008e01580e9001203840a180e7024e0122004c009005e012c00a8022809700240fa402f8012003600a805e801300ac025802f04ca002c0078017001a002402b807e801b003c1328013001600340c9810d00e2028408783f5011e269c4de400d85a600343c580e4801b0b4c005808f137a0c7c04c80ed001a18a2025c05b0096002c0f88017077e04c405f893e80b7012c08683bf005e003c08281b701aa283a025c05b001e0efc025405b83ba00be009802b0136016c0748147005d016e015817f04a6003c50b812c805f0fd403440138056004c01780558136013e0be85930c11004e02d804f00aa00ac009800f005e026c0b8806300ea02aa031c02b0016045408081790076010e0138062805f01ac0098055059a010c017405b809e01ac0098055059a00bc01584ed03ba03a404d855d024a051c2c780f905a201a41e7840101b601bc2a0805a80df002c00983470bfa01bc47083bf010d01be009800b0186098c3a280ac809f0154009800b08a201ac015802f022a003c0378459015607440808379009e05e43d28016809f0b4c027406f859a00ac021809a80d7064c035812501f101ae02a800f00d6062c0378119002e009c18381b70fa101be009800f00d6062c02a83070097012c082406b801e01ac0174055801e00bc02a818f00d70a1c0e5815080c315742c7845108b200c202ac02b005e002c0e2810d01da013e2ae858f08a21164018804581f61dca017c02f002a0004073402f802a0604007813d068e049407c80171276165a011c3bf0051004e00a80450056000400980f1019605fa009c045000201542738013008a0004065804500020154011800f0232002c0c981fd005e2784037818b024a0c1c07c402f8a1e064c01782d50776013c03580c4809f143c02780a3017100be2ae804f05c20b8c2c68157077600ba02ac04500c200540008053019604140c9855d00aa03542c64055801e0204059800b05a20b5402a81bd01d2054c05a826904da057408f8251032208bc07d81ef102a0524018406d822e0b8a029c0dd02aa03bc2ae82d300a5018601580f102fe032c0fa40458046003c015800b00da01140308093013603c40bc8171002a050c373818f00de082428889e08127005403d808b85a603ba03dc0e90093054c46880490211018601581c500d9015602780f911d20d3c1a68092808b01b4011802b001e01ec09682d5002a00ac0a7865b025a143c0738045004e02e432d804f074a01541d9806080f701b4011800f001601ec06e8169002a03840c7806f04ce00b440a845911de095c12a839d128a03fc103407b8046003c0458097002a01ea04bc023001e00540e581d68117034c007406d8046016602c802b001e002c045809b01e205c42ae895500da163c228802703a20de41d1408b801e002c04f80dd12aa00540478a5d01c10166015812d013e053a011c00f0016022c04e8059012e005c0548195004607b44aa806e815300ec517409781da157404b858c80b30274015808b00b204b40a78c69035d016604e800f0152002c00a83bf12aa1d040478058815300ac04d80dd18d20efc0c1409d813a02c40c480a8816302c404e808b001e02ec37380ed019a06ba05ec02b002a073c0a140bb802a00ac070814311620efc05340b98df603a2058c09d0116003c05881310dce07b2058c09d127e005a054c063001d0276045800f007607340e5809d002a078a04ec3bf002a00ac0e2825b03e5022e007802b0116035c01d81cb002a000407b830703160542049c287031a064404080b301bd02460058a2d0061023606580f081170d1c04580f9001e06f425b8509002e04a4183408b824a070c0c981870056176404d4085886e07aa026c00b00ee00fc27a81f90b1611440cc800d07420742020c0cd00820e9201fc195019a048a015c02b009a1a7401f407b82ee02540a8407782e603340b6406f811e288a015c04d015200ac0cc80ab02c5))) (q (q (ReplayFast.packedGroup 5 0x5c400681790012005c3d880f90abe0494279847d095d0036002802b000e003c0068170801f00ac003809b000a003c001804e801f005c003802b025a05e4005809b0aba050c50188ef08a200c40df817e800f003c00280070006006c0a7808902a9003e00780e701960432007c005000e000c03d400780be001c00580850026006c003800f000a138c00580af04da062c09980250015003e009800f002e006c2ae804c801f006c00780ec8037001c0718017000e006c0058005011e03ac1bc80c712da03e200dc00b000a006c57a80af04de062c13680288037002c003808f0026006c03381fa803717d400240138016001c00283330026032407a800500160ccc064808f0c46057c00f80d10f620d7c0894013800e02ac002800b00560b3c18a400f830603744d98194801b00e400540098016001400c815a800f001400381930aba11642c5814501a9001e015800505a60e140c0819f00da09bc06e40058036001400380090e8205ca004c00d0059001e017800d0012001c05080150de6029a003c00d001e001c00a8027000a008408c400d801a035c007803b000a062c009816f002a0c1c04a4013801e003400d803b0012008c01981830246255400a801302f6029a019c023001e0034246801b000e005406683a5032603b40c082030b91001e00a801b001e003401d8009000e0004066803f032e064a011c00f001a062c06b803b001200bc0118307007d00be00d8009000e059c0c1855d002a163c05385d9038d00b60078027804e044200dc0070036002416980cd0141008e0078027000a0102010c005001e05dc04a86f2802702ac039400d80120014007804300ed0026002800b001a002416880bd002601f408080210196008a010c00d0026002c015800500120b4403e8073002a035c0f383070aca06f401081a107da0fc42378103023600dc05285a30299008e002800f002e11ec0ec81188027002405e800f00560714002800705a6004c08c4009802a003c0048001002e07040d38a1501f213c42b281bd04410026004800d00460014007802f02e6009c003800f005a065c076402f80160024003806101f61752004c00d0016008c00a8005001e064c08c813d00122554086808f14b9008e00a800d000e00bc011809f01dd00be0708001024e039a011c00d000e00142ec805909ce0502009c0270059003600a800d0026001c00780e7021200ec28c4013801a001c00280230026196c3c8816e8027003c019800f004e001c0748013007614640768147016d008e002800f021a04640db8027092900360028013001e000400680e90046064c08c81b7028e009c05b40238002) (ReplayFast.packedGroup 2 0x23401580110136005c0b888ef001d0046006800b000a001c00184eb002204140c980d500ca02ac2898019008d0046003800d0002001400184eb05a61a2c25d8010801b00341e08007027e0012006c007000a0034005400f8016001400380ab0d7100361c6828d092d001e00a80050056002c003809b001e)) (q (ReplayFast.packedGroup 1 0x1400680030916002c00b800f0736061434781e1015e002427a826d034a020c134851502ea05fc07785250c6e0b7c00e400f800e0004015801102fe) (ReplayFast.packedGroup 0 0x1b2005400380010056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24130 : (runProg 6 (evenMask 217) (s24130,get4 s24130 0) p24130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h79 h84 h91 h93 h100 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s24130 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5683 u100 100) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,Z6628,Z1079,Z1079⟩,⟨(R Z2212 u171 171),(R Z7765 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3521⟩,⟨⟨(R Z298 u69 69),(R Z5858 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1372 91),Z6787,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u121 Z2541 121),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨Z609,Z6138,Z609,Z609⟩,⟨(R u1 Z1663 1),(R Z7025 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2848,(R (R Z5223 u93 93) u100 100)⟩,⟨⟨(R u65 Z847 65),(R Z6396 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z7298,Z1879,Z1879⟩,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R Z5521 u93 93) u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5730,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1132 7),(R Z6702 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2257,(R Z7830 u116 116),Z2257,Z2257⟩,Z3649⟩,⟨⟨(R u1 Z404 1),Z5976,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z6847 u28 28),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,Z2611,(R Z4876 u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6204,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1723,Z7064,Z1723,Z1723⟩,(R u57 Z2939 57),Z5285⟩,⟨⟨(R u84 Z902 84),(R Z6456 u28 28),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z7449 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,Z3324,(R Z5559 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5772,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1205 u20 20),Z6737,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2313,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z472,Z6016,Z472,Z472⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6886,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2668,(R Z4938 u93 93)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z6268,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R Z1762 u100 100),(R Z7133 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2959 121),(R Z5348 u117 117)⟩,⟨⟨(R u84 Z997 84),Z6512,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z7595 u28 28) u116 116),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,Z3384,(R Z5596 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5808 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6761,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u79 Z2431 79),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z6068,(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6925,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z5000 u100 100)⟩,⟨⟨(R Z782 u15 15),Z6340,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z7192 u28 28),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u121 Z3046 121),(R Z5387 u107 107)⟩,⟨⟨Z1023,(R Z6568 u28 28),Z1023,Z1023⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7727,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3447,Z5645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5694 u100 100) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6646 u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2245,Z7783,Z2245,Z2245⟩,Z3546⟩,⟨⟨(R u7 Z316 7),Z5866,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1377 91),Z6807,(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R Z2556 u117 117),(R Z4857 u76 76)⟩,⟨⟨(R Z623 u15 15),(R Z6162 u116 116),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1678 1),(R Z7043 u28 28),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z5235 u100 100)⟩,⟨⟨Z859,(R Z6412 u28 28),Z859,Z859⟩,⟨Z1894,Z7349,Z1894,Z1894⟩,(R u63 Z3231 63),(R (R Z5525 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5744,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R Z6712 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,(R Z7840 u116 116),Z2261,Z2261⟩,Z3668⟩,⟨⟨(R u65 Z422 65),Z5984,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6859,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,Z2620,(R Z4891 u76 76)⟩,⟨⟨Z683,(R Z6226 u116 116),Z683,Z683⟩,⟨Z1734,Z7074,Z1734,Z1734⟩,(R u57 Z2946 57),Z5296⟩,⟨⟨(R u84 Z906 84),Z6466,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1954 104),Z7468,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3351,(R Z5570 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5781,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1221 84),Z6742,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2342 u110 110),Z4457⟩,⟨⟨Z484,Z6026,Z484,Z484⟩,⟨(R u126 Z1544 126),Z6890,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2674,Z4950⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z6288 u116 116),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1770,(R Z7143 u116 116),Z1770,Z1770⟩,(R u121 Z2963 121),(R (R Z5354 u100 100) u107 107)⟩,⟨⟨(R u84 Z1002 84),Z6532,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2083,(R Z7628 u116 116),Z2083,Z2083⟩,Z3390,(R Z5617 u107 107)⟩⟩,⟨⟨⟨Z247,Z5821,Z247,Z247⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6767,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4794 u76 76)⟩,⟨⟨Z548,Z6092,Z548,Z548⟩,⟨Z1634,Z6939,Z1634,Z1634⟩,(R u126 Z2815 126),(R Z5027 u107 107)⟩,⟨⟨(R u79 Z788 79),Z6352,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1826,Z7241,Z1826,Z1826⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5406⟩,⟨⟨Z1032,Z6588,Z1032,Z1032⟩,⟨Z2171,(R Z7744 u28 28),Z2171,Z2171⟩,Z3471,(R Z5658 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5699 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1108,Z6664,Z1108,Z1108⟩,⟨Z2249,Z7797,Z2249,Z2249⟩,Z3610⟩,⟨⟨(R u7 Z337 7),Z5958,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1387 91),Z6826,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4866 u76 76)⟩,⟨⟨Z632,Z6176,Z632,Z632⟩,⟨(R u65 Z1695 65),Z7049,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2885,(R Z5256 u100 100)⟩,⟨⟨Z884,Z6424,Z884,Z884⟩,⟨(R (R Z1919 u69 69) u103 103),(R (R Z7360 u28 28) u116 116),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z5538 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5753 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),Z6723,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z7852 u116 116),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3823⟩,⟨⟨Z443,Z5996,Z443,Z443⟩,⟨(R u84 Z1438 84),Z6866,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2658,(R (R Z4898 u76 76) u117 117)⟩,⟨⟨(R Z701 u110 110),Z6240,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1746,Z7079,Z1746,Z1746⟩,(R u121 Z2950 121),(R Z5303 u117 117)⟩,⟨⟨Z917,(R Z6486 u116 116),Z917,Z917⟩,⟨(R Z1975 u110 110),(R Z7484 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3357,(R Z5578 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z5792 u107 107) u117 117),Z141,Z141⟩,⟨Z1235,Z6748,Z1235,Z1235⟩,Z2401,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨(R Z488 u76 76),Z6040,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1553,Z6894,Z1553,Z1553⟩,Z2683,(R Z4977 u93 93)⟩,⟨⟨Z769,Z6304,Z769,Z769⟩,⟨Z1787,Z7155,Z1787,Z1787⟩,(R u126 (R u121 Z2997 121) 126),Z5371⟩,⟨⟨(R u84 Z1010 84),(R Z6544 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2115 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3422,(R Z5628 u117 117)⟩⟩,⟨⟨⟨Z269,(R Z5833 u117 117),Z269,Z269⟩,⟨Z1328,Z6772,Z1328,Z1328⟩,Z2487,(R (R (R Z4817 u76 76) u93 93) u107 107)⟩,⟨⟨Z555,Z6108,Z555,Z555⟩,⟨Z1644,Z6978,Z1644,Z1644⟩,Z2825,Z5045⟩,⟨⟨Z811,Z6368,Z811,Z811⟩,⟨Z1833,(R Z7253 u28 28),Z1833,Z1833⟩,(R Z3120 u128 128),Z5415⟩,⟨⟨Z1049,Z6600,Z1049,Z1049⟩,⟨(R Z2187 u110 110),(R Z7750 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3489,(R (R Z5668 u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5705 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1125,Z6692,Z1125,Z1125⟩,⟨Z2253,(R Z7813 u116 116),Z2253,Z2253⟩,Z3642⟩,⟨⟨Z387,Z5968,Z387,Z387⟩,⟨(R u91 Z1391 91),(R Z6842 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2605,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z654,Z6192,Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z7058 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z5274⟩,⟨⟨(R u84 Z894 84),(R Z6444 u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z7393 u116 116),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3320,(R Z5549 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5758 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,Z6731,Z1197,Z1197⟩,(R (R Z2294 u76 76) u100 100),Z3868⟩,⟨⟨Z456,Z6004,Z456,Z456⟩,⟨Z1464,(R Z6879 u116 116),Z1464,Z1464⟩,(R Z2663 u116 116),Z4929⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z6256 u28 28),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1758,Z7111,Z1758,Z1758⟩,(R u121 Z2955 121),(R Z5308 u117 117)⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z6496 u28 28),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1995 7),(R (R Z7529 u28 28) u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375,(R Z5584 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5802 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1254 57),Z6755,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u63 Z2413 63),(R Z4749 u76 76)⟩,⟨⟨(R Z492 u76 76),Z6056,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1574 u15 15) u27 27),(R Z6899 u116 116),(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩,Z2738,Z4989⟩,⟨⟨Z774,Z6318,Z774,Z774⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R Z7168 u116 116),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,(R u57 Z3021 57),Z5380⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z6560 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2128 121),Z7682,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441,(R Z5639 u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5850,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1338,(R Z6777 u116 116),Z1338,Z1338⟩,(R u57 Z2509 57),(R Z4836 u76 76)⟩,⟨⟨Z564,Z6126,Z564,Z564⟩,⟨(R Z1656 u128 128),(R (R Z6999 u28 28) u116 116),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u63 Z2833 63),Z5054⟩,⟨⟨(R u1 Z828 1),Z6376,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z7280,Z1871,Z1871⟩,(R u126 Z3199 126),(R Z5513 u93 93)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6614,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2198,(R (R Z7757 u28 28) u116 116),Z2198,Z2198⟩,Z3501,(R (R Z5675 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5685 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,Z6632,Z1082,Z1082⟩,⟨Z2242,(R (R Z7766 u28 28) u116 116),Z2242,Z2242⟩,Z3522⟩,⟨⟨(R u7 Z302 7),Z5860,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u91 Z1373 91),Z6789,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u121 Z2542 121),(R (R Z4844 u76 76) u100 100)⟩,⟨⟨Z618,Z6144,Z618,Z618⟩,⟨(R u1 Z1666 1),Z7031,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z5227 u93 93)⟩,⟨⟨(R u65 Z849 65),Z6400,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z7300,Z1885,Z1885⟩,(R u63 Z3228 63),(R (R Z5522 u93 93) u100 100)⟩⟩,⟨⟨⟨Z35,Z5736,Z35,Z35⟩,⟨(R u7 Z1135 7),(R Z6704 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2258,Z7831,Z2258,Z2258⟩,Z3651⟩,⟨⟨(R u65 Z415 65),Z5978,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1424 91),Z6852,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2612 u116 116),(R Z4881 u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6208,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1724,(R Z7066 u116 116),Z1724,Z1724⟩,(R u57 Z2940 57),Z5286⟩,⟨⟨(R u84 Z903 84),Z6460,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z7451 u28 28) u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z3325,(R Z5561 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5774,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1206,(R Z6738 u28 28),Z1206,Z1206⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4413 u93 93)⟩,⟨⟨Z473,Z6020,Z473,Z473⟩,⟨(R u126 Z1539 126),Z6887,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2669,(R Z4940 u100 100)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6272,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1763,(R (R Z7135 u28 28) u116 116),Z1763,Z1763⟩,(R u121 Z2960 121),Z5350⟩,⟨⟨(R u84 Z998 84),Z6524,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R Z7596 u28 28),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u100 100) u103 103) 104)⟩,Z3385,Z5606⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5809 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6762 u116 116),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z4782 u76 76)⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z6074,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6928,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2809 126),Z5010⟩,⟨⟨(R Z783 u15 15),(R Z6342 u116 116),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1820,Z7194,Z1820,Z1820⟩,(R u121 (R u91 Z3048 91) 121),(R Z5388 u107 107)⟩,⟨⟨Z1024,Z6572,Z1024,Z1024⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7733 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3449,(R Z5647 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5695 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,(R Z6648 u116 116),Z1103,Z1103⟩,⟨Z2246,Z7791,Z2246,Z2246⟩,Z3547⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5869 u117 117),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u91 Z1378 91),Z6818,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2560,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R Z625 u15 15),(R Z6164 u116 116),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1689 65),Z7044,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z5239⟩,⟨⟨Z864,Z6416,Z864,Z864⟩,⟨Z1895,(R Z7351 u116 116),Z1895,Z1895⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R Z5528 u93 93) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5745,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z6713,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,(R Z7849 u116 116),Z2262,Z2262⟩,Z3754⟩,⟨⟨(R u65 Z428 65),Z5988,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1431 84),(R Z6861 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2623,(R Z4892 u76 76)⟩,⟨⟨Z686,(R Z6228 u116 116),Z686,Z686⟩,⟨Z1735,Z7075,Z1735,Z1735⟩,(R u57 Z2947 57),Z5298⟩,⟨⟨Z909,Z6468,Z909,Z909⟩,⟨Z1957,(R Z7472 u116 116),Z1957,Z1957⟩,Z3352,(R (R Z5573 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5783 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1223,Z6744,Z1223,Z1223⟩,(R Z2344 u110 110),Z4685⟩,⟨⟨Z485,Z6028,Z485,Z485⟩,⟨(R u126 Z1545 126),(R Z6891 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2677,(R Z4966 u93 93)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z6292,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1773,Z7145,Z1773,Z1773⟩,(R u121 Z2964 121),(R Z5356 u100 100)⟩,⟨⟨(R u84 Z1004 84),(R Z6536 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u57 Z2086 57),Z7639,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3412,(R Z5618 u107 107)⟩⟩,⟨⟨⟨Z262,Z5826,Z262,Z262⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6768,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z4795 u76 76) u117 117)⟩,⟨⟨Z550,(R Z6094 u116 116),Z550,Z550⟩,⟨Z1637,Z6942,Z1637,Z1637⟩,(R u126 Z2816 126),Z5034⟩,⟨⟨(R u79 Z794 79),Z6356,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1827,Z7244,Z1827,Z1827⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5409⟩,⟨⟨Z1044,Z6592,Z1044,Z1044⟩,⟨Z2177,(R Z7745 u28 28),Z2177,Z2177⟩,Z3472,(R Z5661 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5700 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z6666 u116 116),Z1114,Z1114⟩,⟨Z2250,Z7799,Z2250,Z2250⟩,Z3613⟩,⟨⟨(R u7 Z339 7),Z5960,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1388 91),Z6832,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6180,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1698 65),Z7050,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z5259 u107 107)⟩,⟨⟨(R Z887 u20 20),Z6428,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z7366,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,Z3317,(R Z5540 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5754 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1149 7),Z6724,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2291 u76 76) u107 107),Z3824⟩,⟨⟨Z446,Z5998,Z446,Z446⟩,⟨Z1458,(R Z6867 u116 116),Z1458,Z1458⟩,(R Z2660 u116 116),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R Z702 u110 110),Z6244,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1755,(R Z7080 u116 116),Z1755,Z1755⟩,(R u121 Z2951 121),Z5304⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R Z6488 u116 116),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u7 Z1990 7),(R Z7486 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359,(R Z5579 u93 93)⟩⟩,⟨⟨⟨Z152,(R Z5793 u107 107),Z152,Z152⟩,⟨(R u57 Z1242 57),Z6749,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2402,(R (R Z4739 u76 76) u100 100)⟩,⟨⟨(R Z489 u76 76),Z6044,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u63 Z1557 63),Z6895,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R Z2692 u20 20),(R Z4982 u107 107)⟩,⟨⟨Z770,Z6308,Z770,Z770⟩,⟨Z1788,(R Z7156 u116 116),Z1788,Z1788⟩,(R u126 (R u121 Z2998 121) 126),(R Z5373 u107 107)⟩,⟨⟨(R u84 Z1013 84),(R Z6546 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2117 121),(R Z7651 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3425,Z5629⟩⟩,⟨⟨⟨Z270,Z5835,Z270,Z270⟩,⟨Z1331,Z6773,Z1331,Z1331⟩,(R u104 Z2489 104),(R (R (R Z4822 u76 76) u93 93) u117 117)⟩,⟨⟨Z557,Z6112,Z557,Z557⟩,⟨Z1646,(R Z6980 u116 116),Z1646,Z1646⟩,Z2826,Z5048⟩,⟨⟨(R u1 Z814 1),Z6370,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1834,(R (R Z7255 u28 28) u116 116),Z1834,Z1834⟩,(R (R Z3123 u116 116) u128 128),(R (R Z5509 u93 93) u100 100)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z6602,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R Z2188 u110 110),(R (R Z7752 u28 28) u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3491,(R Z5670 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1126,(R Z6694 u116 116),Z1126,Z1126⟩,⟨Z2254,Z7819,Z2254,Z2254⟩,Z3644⟩,⟨⟨(R u1 Z389 1),Z5970,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1392 91),(R Z6844 u28 28),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R Z2607 u116 116),(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨Z657,(R Z6196 u28 28),Z657,Z657⟩,⟨(R u65 Z1704 65),Z7059,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u104 Z2914 104),Z5275⟩,⟨⟨Z897,Z6446,Z897,Z897⟩,⟨Z1924,(R Z7442 u116 116),Z1924,Z1924⟩,Z3321,(R (R Z5551 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5759 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1198,Z6732,Z1198,Z1198⟩,Z2295,Z4245⟩,⟨⟨Z459,Z6006,Z459,Z459⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6881 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2664 u116 116),Z4932⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z6260,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R Z1759 u100 100),Z7124,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2956 121),Z5310⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z6500,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R u7 Z1996 7),(R Z7530 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376,(R (R Z5589 u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5804 u107 107),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6757,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u63 Z2415 63),(R Z4773 u76 76)⟩,⟨⟨Z493,Z6060,Z493,Z493⟩,⟨(R u91 (R u79 Z1585 79) 91),Z6900,(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4992 u100 100)⟩,⟨⟨Z777,Z6320,Z777,Z777⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z7170 u116 116),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R u63 (R u57 Z3029 57) 63),(R Z5383 u107 107)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z6562 u28 28) u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2136,(R Z7696 u28 28),Z2136,Z2136⟩,Z3443,Z5641⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5854,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1339,(R Z6783 u28 28),Z1339,Z1339⟩,(R u57 Z2512 57),(R (R Z4839 u76 76) u100 100)⟩,⟨⟨Z599,(R Z6130 u28 28),Z599,Z599⟩,⟨(R Z1657 u128 128),(R Z7000 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u63 Z2836 63),(R Z5196 u100 100)⟩,⟨⟨(R u1 Z830 1),Z6380,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1873,Z7287,Z1873,Z1873⟩,(R u126 Z3204 126),(R (R Z5517 u93 93) u117 117)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z6620,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2207,(R Z7758 u28 28),Z2207,Z2207⟩,Z3503,(R (R (R Z5676 u100 100) u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5691 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1088,Z6638,Z1088,Z1088⟩,⟨Z2243,(R (R Z7768 u28 28) u116 116),Z2243,Z2243⟩,Z3524⟩,⟨⟨(R u7 Z305 7),(R Z5863 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1374 91),(R Z6791 u116 116),(R u91 Z1374 91),(R u91 Z1374 91)⟩,(R u121 Z2547 121),(R (R Z4846 u76 76) u100 100)⟩,⟨⟨(R Z620 u15 15),Z6148,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1672 1),Z7038,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R u65 Z854 65),Z6404,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z7303,Z1888,Z1888⟩,(R u63 Z3229 63),(R (R (R Z5523 u93 93) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5738,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z6708,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,(R Z7832 u116 116),Z2259,Z2259⟩,Z3663⟩,⟨⟨(R u65 Z418 65),Z5980,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6856,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,Z2613,(R Z4887 u76 76)⟩,⟨⟨Z680,Z6212,Z680,Z680⟩,⟨Z1726,(R Z7072 u28 28),Z1726,Z1726⟩,(R u57 Z2941 57),(R Z5288 u117 117)⟩,⟨⟨(R u84 Z904 84),Z6462,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z7461,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3326,(R (R Z5562 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5777,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1207 u20 20),Z6739,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4415 u93 93)⟩,⟨⟨Z476,(R Z6022 u116 116),Z476,Z476⟩,⟨(R u126 Z1541 126),Z6888,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2671,Z4944⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z6284,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1764 u100 100),Z7138,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2961 121),(R Z5352 u100 100)⟩,⟨⟨(R u84 Z999 84),(R Z6526 u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),Z7601,(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2079 u72 72) u100 100) u103 103) 104)⟩,Z3386,Z5612⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5812 u107 107) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1288,Z6764,Z1288,Z1288⟩,Z2454,(R (R Z4787 u76 76) u100 100)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z6076,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6936 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2812 126),Z5019⟩,⟨⟨Z784,(R Z6344 u116 116),Z784,Z784⟩,⟨Z1821,Z7198,Z1821,Z1821⟩,(R u121 (R u91 Z3059 91) 121),Z5395⟩,⟨⟨Z1025,Z6576,Z1025,Z1025⟩,⟨Z2164,(R Z7737 u28 28),Z2164,Z2164⟩,Z3469,(R Z5648 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5696 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z6650,Z1105,Z1105⟩,⟨Z2247,(R Z7792 u116 116),Z2247,Z2247⟩,Z3550⟩,⟨⟨(R u7 Z335 7),Z5954,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1384 91),Z6821,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2576,(R Z4863 u76 76)⟩,⟨⟨(R u79 Z626 79),Z6168,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1692 65),Z7046,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z5243 u117 117)⟩,⟨⟨Z873,Z6418,Z873,Z873⟩,⟨Z1897,(R Z7355 u28 28),Z1897,Z1897⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z5530 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5748 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),Z6715,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,Z7850,Z2280,Z2280⟩,Z3756⟩,⟨⟨Z436,(R Z5990 u28 28),Z436,Z436⟩,⟨Z1433,Z6863,Z1433,Z1433⟩,Z2632,(R Z4895 u76 76)⟩,⟨⟨Z689,Z6232,Z689,Z689⟩,⟨Z1743,Z7076,Z1743,Z1743⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5299 u117 117)⟩,⟨⟨Z910,Z6472,Z910,Z910⟩,⟨(R u104 Z1962 104),Z7476,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3353,(R Z5575 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5784 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1226 84),Z6745,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R Z2345 u110 110),Z4699⟩,⟨⟨Z486,Z6032,Z486,Z486⟩,⟨(R u126 Z1546 126),Z6892,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2678,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R u79 Z754 79),Z6296,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1779,Z7152,Z1779,Z1779⟩,(R u126 (R u121 Z2992 121) 126),(R Z5360 u100 100)⟩,⟨⟨(R u84 Z1007 84),(R Z6538 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2089 57),(R Z7641 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3413,(R Z5620 u107 107)⟩⟩,⟨⟨⟨Z267,Z5829,Z267,Z267⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6769 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z4796 u76 76)⟩,⟨⟨Z551,Z6100,Z551,Z551⟩,⟨Z1638,(R Z6944 u116 116),Z1638,Z1638⟩,(R u126 Z2818 126),Z5040⟩,⟨⟨Z800,Z6360,Z800,Z800⟩,⟨Z1828,(R Z7248 u28 28),Z1828,Z1828⟩,(R (R Z3118 u116 116) u128 128),Z5410⟩,⟨⟨Z1046,(R Z6594 u116 116),Z1046,Z1046⟩,⟨(R Z2183 u110 110),(R (R Z7746 u28 28) u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3473,(R (R Z5663 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5702 u100 100) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1123,(R Z6668 u116 116),Z1123,Z1123⟩,⟨Z2251,(R Z7801 u116 116),Z2251,Z2251⟩,Z3632⟩,⟨⟨(R u7 Z340 7),Z5962,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1389 91),Z6833,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z652,Z6184,Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z7051 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5266⟩,⟨⟨(R u84 Z891 84),Z6440,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z7379,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,Z3318,(R Z5544 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5756 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,Z6725,Z1182,Z1182⟩,(R (R (R Z2292 u76 76) u100 100) u107 107),Z3854⟩,⟨⟨Z452,Z6000,Z452,Z452⟩,⟨Z1459,Z6871,Z1459,Z1459⟩,(R Z2661 u116 116),(R Z4901 u76 76)⟩,⟨⟨(R Z703 u110 110),Z6248,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1756,Z7103,Z1756,Z1756⟩,(R u121 Z2952 121),Z5305⟩,⟨⟨(R Z940 u20 20),Z6492,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),Z7508,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372,(R (R Z5581 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5794 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1244 57),Z6753,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u63 Z2404 63),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R Z490 u76 76),Z6048,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u63 Z1562 63),Z6897,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2731,Z4983⟩,⟨⟨Z771,(R Z6312 u28 28),Z771,Z771⟩,⟨Z1790,Z7159,Z1790,Z1790⟩,Z3018,Z5375⟩,⟨⟨(R u84 Z1017 84),(R Z6548 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2119 121),(R Z7658 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3427,Z5630⟩⟩,⟨⟨⟨Z292,Z5845,Z292,Z292⟩,⟨Z1336,Z6775,Z1336,Z1336⟩,(R u104 Z2498 104),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z559,Z6114,Z559,Z559⟩,⟨(R Z1654 u128 128),Z6988,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u63 Z2827 63),Z5049⟩,⟨⟨(R u1 Z817 1),Z6372,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,Z7265,Z1838,Z1838⟩,(R u126 (R u121 Z3156 121) 126),(R Z5510 u93 93)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6604,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2195,(R Z7753 u28 28),Z2195,Z2195⟩,Z3498,(R (R Z5673 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1127,Z6698,Z1127,Z1127⟩,⟨Z2255,Z7827,Z2255,Z2255⟩,Z3645⟩,⟨⟨(R u1 Z392 1),Z5972,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1393 91),(R Z6845 u28 28),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R Z2608 u116 116),(R (R Z4873 u76 76) u107 107)⟩,⟨⟨Z663,Z6200,Z663,Z663⟩,⟨Z1706,Z7061,Z1706,Z1706⟩,(R u104 Z2920 104),(R Z5277 u107 107)⟩,⟨⟨Z899,Z6448,Z899,Z899⟩,⟨Z1931,(R Z7444 u28 28),Z1931,Z1931⟩,Z3322,(R (R Z5552 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1202,Z6733,Z1202,Z1202⟩,Z2306,Z4307⟩,⟨⟨Z461,Z6008,Z461,Z461⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6884,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2665,Z4934⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z6262,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R Z1760 u100 100),(R Z7126 u116 116),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2957 121),(R (R Z5336 u93 93) u117 117)⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z6504,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u7 Z1997 7),Z7548,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3378,(R Z5591 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5805 u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u121 Z1270 121),Z6758,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u63 Z2418 63),(R Z4774 u76 76)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z6062 u28 28),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1606,(R Z6922 u28 28),Z1606,Z1606⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R Z779 u15 15),Z6324,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z7181,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,(R u63 (R u57 Z3030 57) 63),(R Z5384 u107 107)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z6564 u28 28) u116 116),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7701,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3445,(R Z5643 u117 117)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5855,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1340,Z6785,Z1340,Z1340⟩,(R u57 Z2518 57),(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨Z605,(R Z6132 u28 28),Z605,Z605⟩,⟨(R Z1658 u128 128),(R Z7007 u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u63 Z2839 63),Z5206⟩,⟨⟨(R u65 Z843 65),Z6392,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1874,(R Z7288 u116 116),Z1874,Z1874⟩,(R u126 Z3206 126),(R Z5518 u93 93)⟩,⟨⟨Z1076,(R Z6622 u116 116),Z1076,Z1076⟩,⟨Z2208,(R Z7763 u28 28),Z2208,Z2208⟩,Z3505,(R (R Z5677 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5693 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6644,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2244,Z7778,Z2244,Z2244⟩,Z3545⟩,⟨⟨(R u7 Z306 7),(R Z5864 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1375 91),Z6798,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u121 Z2548 121),(R (R Z4847 u76 76) u100 100)⟩,⟨⟨(R Z621 u15 15),Z6160,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1677 1),Z7042,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z5233 u93 93)⟩,⟨⟨(R u65 Z856 65),Z6408,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R Z7305 u116 116),Z1893,Z1893⟩,(R u63 Z3230 63),(R (R Z5524 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),(R Z6710 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2260,Z7837,Z2260,Z2260⟩,Z3666⟩,⟨⟨(R u65 Z421 65),Z5982,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1427 91),Z6857,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2619,(R (R Z4890 u76 76) u117 117)⟩,⟨⟨Z681,Z6224,Z681,Z681⟩,⟨Z1729,Z7073,Z1729,Z1729⟩,(R u57 Z2945 57),Z5290⟩,⟨⟨(R u84 Z905 84),Z6464,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1951 104),(R Z7466 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3328,(R Z5564 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5780,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1219 84),Z6741,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4455 u117 117)⟩,⟨⟨Z483,(R Z6024 u116 116),Z483,Z483⟩,⟨(R u126 Z1542 126),Z6889,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2672,Z4947⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z6286 u116 116),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1765,Z7142,Z1765,Z1765⟩,(R u121 Z2962 121),(R Z5353 u100 100)⟩,⟨⟨(R u84 Z1001 84),(R Z6528 u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),Z7627,(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104),(R u104 (R (R (R Z2081 u72 72) u100 100) u103 103) 104)⟩,Z3388,Z5615⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5814 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6765,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z4790 u76 76) u107 107)⟩,⟨⟨Z547,Z6080,Z547,Z547⟩,⟨Z1633,Z6937,Z1633,Z1633⟩,(R u126 Z2813 126),(R Z5021 u107 107)⟩,⟨⟨(R u79 Z787 79),Z6348,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1822,(R Z7200 u116 116),Z1822,Z1822⟩,Z3071,Z5401⟩,⟨⟨Z1027,Z6580,Z1027,Z1027⟩,⟨Z2166,(R (R Z7739 u28 28) u116 116),Z2166,Z2166⟩,Z3470,Z5650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5698 u100 100) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1107,Z6652,Z1107,Z1107⟩,⟨Z2248,(R Z7796 u116 116),Z2248,Z2248⟩,Z3609⟩,⟨⟨(R u7 Z336 7),Z5956,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1385 91),Z6823,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4865 u76 76)⟩,⟨⟨(R u79 Z629 79),Z6172,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1694 65),Z7047,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2878,Z5245⟩,⟨⟨Z882,Z6422,Z882,Z882⟩,⟨Z1902,(R Z7358 u28 28),Z1902,Z1902⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z5534 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5750,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z6716,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z7851 u116 116),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3800⟩,⟨⟨Z440,(R Z5992 u28 28),Z440,Z440⟩,⟨(R u84 Z1435 84),Z6865,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2634 u179 179),(R Z4896 u76 76)⟩,⟨⟨(R Z700 u110 110),Z6236,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1744,Z7078,Z1744,Z1744⟩,(R u121 Z2949 121),Z5301⟩,⟨⟨Z915,Z6484,Z915,Z915⟩,⟨(R u104 Z1963 104),Z7483,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3355,(R (R Z5577 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5786,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z6746 u116 116),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,(R Z2346 u110 110),(R Z4735 u76 76)⟩,⟨⟨(R Z487 u76 76),Z6036,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1547 u93 93),Z6893,(R Z1547 u93 93),(R Z1547 u93 93)⟩,Z2680,(R Z4971 u93 93)⟩,⟨⟨Z758,Z6300,Z758,Z758⟩,⟨Z1782,Z7154,Z1782,Z1782⟩,(R u126 (R u121 Z2996 121) 126),(R Z5361 u100 100)⟩,⟨⟨(R u84 Z1008 84),(R Z6542 u28 28),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2095 57),(R Z7648 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3415,(R Z5623 u107 107)⟩⟩,⟨⟨⟨Z268,Z5830,Z268,Z268⟩,⟨Z1325,Z6770,Z1325,Z1325⟩,(R u104 Z2485 104),(R Z4797 u76 76)⟩,⟨⟨Z553,Z6104,Z553,Z553⟩,⟨Z1643,Z6955,Z1643,Z1643⟩,(R Z2821 u117 117),Z5042⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R Z6364 u28 28),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1832,(R Z7249 u28 28),Z1832,Z1832⟩,(R (R Z3119 u116 116) u128 128),(R Z5413 u117 117)⟩,⟨⟨Z1047,(R Z6596 u116 116),Z1047,Z1047⟩,⟨(R Z2185 u110 110),(R Z7747 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3488,(R Z5665 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5703 u100 100) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1124,Z6672,Z1124,Z1124⟩,⟨Z2252,Z7812,Z2252,Z2252⟩,Z3641⟩,⟨⟨(R u7 Z342 7),Z5964,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1390 91),(R Z6839 u28 28),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2596,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z653,Z6188,Z653,Z653⟩,⟨(R u65 Z1701 65),Z7053,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z5270⟩,⟨⟨(R u84 Z892 84),(R Z6442 u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z7392,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3319,(R Z5548 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5757 u107 107) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1196,(R Z6729 u116 116),Z1196,Z1196⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3866⟩,⟨⟨Z453,Z6002,Z453,Z453⟩,⟨Z1461,Z6878,Z1461,Z1461⟩,(R Z2662 u116 116),(R Z4928 u107 107)⟩,⟨⟨(R Z704 u110 110),Z6252,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1757,(R Z7108 u28 28),Z1757,Z1757⟩,(R u121 Z2954 121),(R Z5307 u117 117)⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R Z6494 u28 28),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u7 Z1993 7),Z7518,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373,(R (R Z5582 u93 93) u117 117)⟩⟩,⟨⟨⟨Z163,(R Z5800 u107 107),Z163,Z163⟩,⟨(R u57 Z1245 57),(R Z6754 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u63 Z2407 63),(R Z4743 u76 76)⟩,⟨⟨Z491,Z6052,Z491,Z491⟩,⟨(R u63 Z1568 63),Z6898,(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2735,(R Z4987 u117 117)⟩,⟨⟨Z772,Z6316,Z772,Z772⟩,⟨Z1791,(R Z7161 u116 116),Z1791,Z1791⟩,(R u63 (R u57 Z3019 57) 63),Z5379⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z6554 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2126 121),Z7663,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3428,Z5636⟩⟩,⟨⟨⟨Z293,(R Z5848 u117 117),Z293,Z293⟩,⟨Z1337,Z6776,Z1337,Z1337⟩,(R (R Z2503 u110 110) u128 128),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨Z561,Z6116,Z561,Z561⟩,⟨(R Z1655 u128 128),(R Z6990 u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u63 Z2830 63),(R Z5052 u117 117)⟩,⟨⟨(R u1 Z823 1),Z6374,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1839 u40 40) u164 164),Z7279,(R (R Z1839 u40 40) u164 164),(R (R Z1839 u40 40) u164 164)⟩,(R u126 Z3197 126),(R (R Z5512 u93 93) u107 107)⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z6606,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2196,(R Z7755 u28 28),Z2196,Z2196⟩,Z3500,(R (R Z5674 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5723 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1128,Z6700,Z1128,Z1128⟩,⟨Z2256,(R Z7828 u116 116),Z2256,Z2256⟩,Z3647⟩,⟨⟨(R u1 Z398 1),Z5974,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1421 91),(R (R Z6846 u28 28) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2610 u116 116),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6202,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1712,Z7062,Z1712,Z1712⟩,(R (R Z2926 u116 116) u128 128),(R Z5283 u107 107)⟩,⟨⟨(R u84 Z901 84),Z6452,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z7445 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,Z3323,(R (R Z5557 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5766,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1203 u20 20),Z6736,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2310,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z462,Z6014,Z462,Z462⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6885,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2667,Z4935⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z6264,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R Z1761 u100 100),(R Z7130 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2958 121),(R Z5338 u93 93)⟩,⟨⟨(R u91 Z958 91),Z6508,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z2070 104),(R Z7593 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3382,(R Z5593 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R Z5807 u107 107) u117 117),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u121 Z1271 121),Z6760,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2423 u15 15),(R Z4777 u76 76)⟩,⟨⟨(R Z515 u15 15),(R Z6064 u28 28),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1614,Z6923,Z1614,Z1614⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4994 u100 100)⟩,⟨⟨(R Z780 u15 15),Z6328,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z7184,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,(R u57 Z3032 57),(R (R Z5386 u107 107) u117 117)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z6566 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7703 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3446,Z5644⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5857 u117 117),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u91 Z1370 91),Z6786,(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u121 Z2535 121),(R (R Z4842 u76 76) u100 100)⟩,⟨⟨Z606,Z6136,Z606,Z606⟩,⟨Z1659,Z7018,Z1659,Z1659⟩,(R u63 Z2840 63),(R Z5222 u93 93)⟩,⟨⟨(R u65 Z845 65),(R Z6394 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R Z7297 u28 28),Z1876,Z1876⟩,(R u126 Z3208 126),(R Z5519 u93 93)⟩,⟨⟨Z1077,Z6626,Z1077,Z1077⟩,⟨(R Z2210 u171 171),(R (R Z7764 u28 28) u116 116),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3519,(R (R Z5678 u100 100) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24130 ok24130)
