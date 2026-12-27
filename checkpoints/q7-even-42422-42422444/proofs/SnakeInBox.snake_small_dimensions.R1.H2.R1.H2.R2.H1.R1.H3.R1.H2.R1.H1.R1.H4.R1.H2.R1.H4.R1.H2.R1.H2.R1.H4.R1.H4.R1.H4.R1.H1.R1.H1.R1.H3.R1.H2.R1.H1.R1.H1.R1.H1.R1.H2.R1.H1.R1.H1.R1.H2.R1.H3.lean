import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s25727 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10201579548) (lf 286725) (lf 286725)) (node (lf 846771849111306380) (lf 864790092957876276) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531272257522401300) (lf 117661971955796) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178765) (lf 1103503968455868496) (lf 3178765) (lf 3178765))) (node (node (lf 774698310208405636) (lf 1008918476918358092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2039989) (lf 864791191127326774) (lf 2039989) (lf 2039989)) (node (lf 123160269373654) (lf 15435907174) (lf 123160269373654) (lf 123160269373654)) (node (lf 3490133) (lf 8191210127429340741640) (lf 3490133) (lf 3490133))) (node (node (lf 88520954929289) (lf 112155286781980) (lf 88520954929289) (lf 88520954929289)) (node (lf 117111747322053) (lf 14362001466) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 1103509461987557396) (lf 1908841) (lf 1908841)) (node (lf 126454038847590) (lf 6272631656766815633428) (lf 126454038847590) (lf 126454038847590))) (node (node (lf 15369281699) (lf 9150395803058917769260) (lf 15369281699) (lf 15369281699)) (node (lf 5436448843) (lf 9150620994035402981440) (lf 5436448843) (lf 5436448843)) (node (lf 2007221) (lf 1103496268921569316) (lf 2007221) (lf 2007221)) (node (lf 1116998269764829248) (lf 7010528450110397169700) (lf 1116998269764829248) (lf 1116998269764829248)))) (node (node (node (lf 1597587) (lf 981883685014552628) (lf 1597587) (lf 1597587)) (node (lf 167130062790700) (lf 8412670159695316156468) (lf 167130062790700) (lf 167130062790700)) (node (lf 122060220809366) (lf 14227947604) (lf 122060220809366) (lf 122060220809366)) (node (lf 3162411) (lf 6272523563778688778248) (lf 3162411) (lf 3162411))) (node (node (lf 11879456909) (lf 117657945751638) (lf 11879456909) (lf 11879456909)) (node (lf 1564735) (lf 963870384271835190) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 1103473177297993736) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178857) (lf 6051198665889813790732) (lf 3178857) (lf 3178857))) (node (node (lf 18143888236565) (lf 1116998268757737500) (lf 18143888236565) (lf 18143888236565)) (node (lf 6912925769) (lf 868410) (lf 6912925769) (lf 6912925769)) (node (lf 7449960547) (lf 1130534358420930582) (lf 7449960547) (lf 7449960547)) (node (lf 136348770959388) (lf 6272586621870053474326) (lf 136348770959388) (lf 136348770959388))) (node (node (lf 12282290339) (lf 9150503889449974857772) (lf 12282290339) (lf 12282290339)) (node (lf 990904631520952460) (lf 9150539933640156676168) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577650871) (lf 137999850078246) (lf 16577650871) (lf 16577650871)) (node (lf 981901276328181844) (lf 8781650069469870669862) (lf 981901276328181844) (lf 981901276328181844)))) (node (node (node (lf 13221568645) (lf 112160387203130) (lf 13221568645) (lf 13221568645)) (node (lf 12282388627) (lf 123157382692916) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 14362165334) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522871) (lf 7453160220494521352200) (lf 3522871) (lf 3522871))) (node (node (lf 10403111059) (lf 1245290) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028256) (lf 12214845494) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 1103509461182251016) (lf 15504007331) (lf 15504007331)) (node (lf 3449251) (lf 6272613637970259607564) (lf 3449251) (lf 3449251))) (node (node (lf 778303) (lf 963886874261880860) (lf 778303) (lf 778303)) (node (lf 7047028745) (lf 8265060184905422045248) (lf 7047028745) (lf 7047028745)) (node (lf 201218077835366) (lf 1130531060154433562) (lf 201218077835366) (lf 201218077835366)) (node (lf 98965107228724) (lf 1071939182068957206) (lf 98965107228724) (lf 98965107228724))) (node (node (lf 1351817) (lf 11543593004) (lf 1351817) (lf 1351817)) (node (lf 123709085573321) (lf 126457259802696) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105565) (lf 1130507971886301232) (lf 2105565) (lf 2105565)) (node (lf 1117012563684425818) (lf 936856480538820676) (lf 1117012563684425818) (lf 1117012563684425818)))) (node (node (node (lf 10268778629) (lf 12886147136) (lf 10268778629) (lf 10268778629)) (node (lf 12819292327) (lf 963870381587251254) (lf 12819292327) (lf 12819292327)) (node (lf 15101305045) (lf 125359358771296) (lf 15101305045) (lf 15101305045)) (node (lf 3211591) (lf 8560009900915381501960) (lf 3211591) (lf 3211591))) (node (node (lf 7822230218758660702340) (lf 12080021532) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 14161584323) (lf 109959619084346) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1103486371706159116) (lf 1892455) (lf 1892455)) (node (lf 94568201674796) (lf 936825694213242892) (lf 94568201674796) (lf 94568201674796))) (node (node (lf 2885984291) (lf 1035951066443415580) (lf 2885984291) (lf 2885984291)) (node (lf 127556839309448) (lf 963875880487796800) (lf 127556839309448) (lf 127556839309448)) (node (lf 2007251) (lf 134700912541728) (lf 2007251) (lf 2007251)) (node (lf 117656804573242) (lf 7674593220167616217120) (lf 117656804573242) (lf 117656804573242))) (node (node (lf 1417261) (lf 918833285130829876) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 1008918473831350348) (lf 14430150867) (lf 14430150867)) (node (lf 3219847) (lf 138001460691006) (lf 3219847) (lf 3219847)) (lf 16644137080)))) (node (node (node (node (lf 1106053) (lf 1026915283241828396) (lf 1106053) (lf 1106053)) (node (lf 16040468655) (lf 8265042163909842763828) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653364884) (lf 9150566961834990714964) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3391773) (lf 134705073340504) (lf 3391773) (lf 3391773))) (node (node (lf 1187979) (lf 112160387612748) (lf 1187979) (lf 1187979)) (node (lf 16711688345) (lf 109963377180726) (lf 16711688345) (lf 16711688345)) (node (lf 1843297) (lf 16643981418) (lf 1843297) (lf 1843297)) (node (lf 3391835) (lf 882780299661443080) (lf 3391835) (lf 3391835))) (node (node (lf 10805780629) (lf 475164) (lf 10805780629) (lf 10805780629)) (node (lf 117111478853765) (lf 14630469690) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500738633) (lf 1103469879702585366) (lf 66527500738633) (lf 66527500738633)) (node (lf 10201653374) (lf 6494019607249497178132) (lf 10201653374) (lf 10201653374))) (node (node (lf 15369347237) (lf 94565114003500) (lf 15369347237) (lf 15369347237)) (node (lf 5436448781) (lf 105561572851776) (lf 5436448781) (lf 5436448781)) (node (lf 8121147479) (lf 1130531060825522212) (lf 8121147479) (lf 8121147479)) (node (lf 1008916276754251848) (lf 855774095059959844) (lf 1008916276754251848) (lf 1008916276754251848)))) (node (node (node (lf 872488965) (lf 12080840756) (lf 872488965) (lf 872488965)) (node (lf 12953460909) (lf 954862085505450036) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348821) (lf 1117009264277127252) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211569) (lf 5534689829625983565832) (lf 3211569) (lf 3211569))) (node (node (lf 14026940553) (lf 1117012564556841050) (lf 14026940553) (lf 14026940553)) (node (lf 4362592311) (lf 8486511180285328752694) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 1103478674856214536) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391851) (lf 7010429357724455305228) (lf 3391851) (lf 3391851))) (node (node (lf 1279039888305635348) (lf 1008916274136809500) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 179227241136200) (lf 1032250) (lf 179227241136200) (lf 179227241136200)) (node (lf 7181262891) (lf 1130493676758532122) (lf 7181262891) (lf 7181262891)) (node (lf 1026915282369413164) (lf 738672808166719510) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 127005875298467) (lf 9150539918246993887276) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 963880278534307912) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161192) (lf 1103512761730449446) (lf 206716307161192) (lf 206716307161192)) (node (lf 1117009264881107028) (lf 936845485422542896) (lf 1117009264881107028) (lf 1117009264881107028)))) (node (node (node (lf 11074183301) (lf 10201415738) (lf 11074183301) (lf 11074183301)) (node (lf 169328347856932) (lf 125356405981236) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558297154224209946) (lf 1117010363788755030) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506491) (lf 5903651732698609958920) (lf 3506491) (lf 3506491))) (node (node (lf 14161240211) (lf 94565113888796) (lf 14161240211) (lf 14161240211)) (node (lf 12953575585) (lf 954868679756480570) (lf 12953575585) (lf 12953575585)) (node (lf 6778806309) (lf 1103463281961631756) (lf 6778806309) (lf 6778806309)) (node (lf 3187075) (lf 738667310608580620) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 1117009263874179100) (lf 6510092321) (lf 6510092321)) (node (lf 57729259970569) (lf 112163071557696) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407076245678) (lf 1103473178908606496) (lf 131407076245678) (lf 131407076245678)) (node (lf 918834388602028086) (lf 6272631660065350516762) (lf 918834388602028086) (lf 918834388602028086))) (node (node (lf 1908873) (lf 819754092120686644) (lf 1908873) (lf 1908873)) (node (lf 123709085524113) (lf 13422805064) (lf 123709085524113) (lf 123709085524113)) (node (lf 1810621) (lf 1103496269726875696) (lf 1810621) (lf 1810621)) (node (lf 1117015861950873696) (lf 1071964470836396100) (lf 1117015861950873696) (lf 1117015861950873696)))) (node (node (node (lf 7379382255801213173892) (lf 954873082366558280) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9076653868811560468630) (lf 1035927976698921014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 9150621011627589025888) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457353) (lf 7674584199774221926408) (lf 3457353) (lf 3457353))) (node (node (lf 5838921751) (lf 864791188308672540) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 1026932871938015290) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1130517865075179532) (lf 7449927719) (lf 7449927719)) (node (lf 100065759813686) (lf 6272568606372032331796) (lf 100065759813686) (lf 100065759813686))) (node (node (lf 11476967587) (lf 125351439925276) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 119859653066816) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1130534359092019232) (lf 2023635) (lf 2023635)) (node (lf 136348502523962) (lf 855771896036704288) (lf 136348502523962) (lf 136348502523962))) (node (node (lf 24741897609229) (lf 1026919677798334516) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 125358016593996) (lf 14698602707) (lf 14698602707)) (node (lf 3318163) (lf 1130534361105285182) (lf 3318163) (lf 3318163)) (lf 10201022492)))) (node (node (node (node (lf 1597573) (lf 94568201568300) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 7896125296833490157620) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 3195173) (lf 1103509466953613406) (lf 3195173) (lf 3195173))) (node (node (lf 1433739) (lf 1026937273474383956) (lf 1433739) (lf 1433739)) (node (lf 1414164371814629418) (lf 918834387998048310) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287299617) (lf 1103463281693196296) (lf 53332287299617) (lf 53332287299617)) (node (lf 3318163) (lf 8560226073697495678984) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 954868679756480540) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 1117015860944044090) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257893) (lf 1130496975025029142) (lf 15638257893) (lf 15638257893)) (node (lf 100064886702108) (lf 792714904183635988) (lf 100064886702108) (lf 100064886702108))) (node (node (lf 125906229502117) (lf 7527172396562072010796) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713566560397) (lf 7896125307828606435400) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 1130500274633703462) (lf 8523800631) (lf 8523800631)) (node (lf 109960223506504) (lf 855775194571587622) (lf 109960223506504) (lf 109960223506504)))) (node (node (node (lf 1409392645) (lf 864791194214334518) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 8265123228703135580212) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 8412724221582542372950) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375413) (lf 7674512142180183867400) (lf 3375413) (lf 3375413))) (node (node (lf 7674638256168252833928) (lf 123155503726688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105565935550638) (lf 1026920777712959542) (lf 105565935550638) (lf 105565935550638)) (node (lf 1153045214430625952) (lf 1103489669972656136) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3482023) (lf 666609716570521612) (lf 3482023) (lf 3482023))) (node (node (lf 270359) (lf 954875276826345500) (lf 270359) (lf 270359)) (node (lf 5973286981) (lf 7896107289032050409536) (lf 5973286981) (lf 5973286981)) (node (lf 876645) (lf 1130500273828397082) (lf 876645) (lf 876645)) (node (lf 94567060717612) (lf 8191210135125922136086) (lf 94567060717612) (lf 94567060717612))) (node (node (lf 15637733541) (lf 119858310889516) (lf 15637733541) (lf 15637733541)) (node (lf 1712209) (lf 8265123239698251857992) (lf 1712209) (lf 1712209)) (node (lf 16712130793) (lf 1130511270018580522) (lf 16712130793) (lf 16712130793)) (node (lf 1026938371845161046) (lf 8560199081786545356862) (lf 1026938371845161046) (lf 1026938371845161046)))) (node (node (node (lf 1122439) (lf 900825488791502912) (lf 1122439) (lf 1122439)) (node (lf 12685058197) (lf 12080463924) (lf 12685058197) (lf 12685058197)) (node (lf 122610245001371) (lf 125358956118106) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408193) (lf 693629115311538184) (lf 3408193) (lf 3408193))) (node (node (lf 117108257235091) (lf 98959939239964) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460897) (lf 1035933474257109050) (lf 12953460897) (lf 12953460897)) (node (lf 6778560549) (lf 1130491476795719692) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 7010528436916257636364) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454609) (lf 1026938369496236060) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485861384) (lf 8043735284817523802176) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 974931) (lf 1130500274231050272) (lf 974931) (lf 974931)) (node (lf 1026920779659116598) (lf 792718202718519322) (lf 1026920779659116598) (lf 1026920779659116598))) (node (node (lf 1342104577746755618) (lf 8043600170231632674868) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1008921229322190992) (lf 9150539935839179931724) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563509310) (lf 1130525564072607792) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 125353386295396) (lf 999913472794493008) (lf 125353386295396) (lf 125353386295396)))) (node (node (node (lf 1663115) (lf 1026930676404617288) (lf 1663115) (lf 1663115)) (node (lf 12953510041) (lf 100064014319670) (lf 12953510041) (lf 12953510041)) (node (lf 8523620447) (lf 136354475212896) (lf 8523620447) (lf 8523620447)) (node (lf 3293515) (lf 6494019600652427411464) (lf 3293515) (lf 3293515))) (node (node (lf 819738705199775878) (lf 1008906378532012060) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 97926090784102505085681668) (lf 1117004865827602490) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 1103469879568367636) (lf 131407143526567) (lf 131407143526567)) (node (lf 105563317952576) (lf 6051225691885624573972) (lf 105563317952576) (lf 105563317952576))) (node (node (lf 12013887651) (lf 15435874332) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 1008911876761583680) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056371) (lf 1130496975964553252) (lf 2056371) (lf 2056371)) (node (lf 954868683179196480) (lf 8560172043696106668064) (lf 954868683179196480) (lf 954868683179196480))) (node (node (lf 97318390292645) (lf 7527136372163099492404) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 126457528238156) (lf 14698569875) (lf 14698569875)) (node (lf 3514795) (lf 1103512763743715396) (lf 3514795) (lf 3514795)) (lf 117657945423900)))) (node (node (node (node (lf 1204363) (lf 900818891721736244) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 9150503893848021368884) (lf 1450033) (lf 1450033)) (node (lf 5973401623) (lf 9150611997831264501844) (lf 5973401623) (lf 5973401623)) (node (lf 3211559) (lf 5534653800828964536328) (lf 3211559) (lf 3211559))) (node (node (lf 1695919) (lf 1008923974476496982) (lf 1695919) (lf 1695919)) (node (lf 12953559221) (lf 9150539923744552026166) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738332016672) (lf 1103469878763061256) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3514795) (lf 8560289124092278980616) (lf 3514795) (lf 3514795))) (node (node (lf 10403070090) (lf 1026926274868150300) (lf 10403070090) (lf 10403070090)) (node (lf 8412634141899923931268) (lf 126450951569466) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016101) (lf 134700241453078) (lf 16712016101) (lf 16712016101)) (node (lf 119856096296988) (lf 936830092259754004) (lf 119856096296988) (lf 119856096296988))) (node (node (lf 161631833481250) (lf 9150485875051465343020) (lf 161631833481250) (lf 161631833481250)) (node (lf 121509793800333) (lf 7896161336625625464904) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130775) (lf 1130514568285077542) (lf 16712130775) (lf 16712130775)) (node (lf 1117004866834595916) (lf 936839987864404006) (lf 1117004866834595916) (lf 1117004866834595916)))) (node (node (node (lf 4630814725) (lf 12215058486) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 9150566944242804670516) (lf 12282405043) (lf 12282405043)) (node (lf 66526426865737) (lf 125358687682646) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522869) (lf 5903633718300100444168) (lf 3522869) (lf 3522869))) (node (node (lf 10134659219) (lf 15302066276) (lf 10134659219) (lf 10134659219)) (node (lf 12819284142) (lf 1035927978309894198) (lf 12819284142) (lf 12819284142)) (node (lf 15504023779) (lf 134699301928968) (lf 15504023779) (lf 15504023779)) (node (lf 3252619) (lf 675616915825278988) (lf 3252619) (lf 3252619))) (node (node (lf 516123) (lf 112157300195356) (lf 516123) (lf 516123)) (node (lf 7047094345) (lf 9150485886046581620800) (lf 7047094345) (lf 7047094345)) (node (lf 827437) (lf 1130517866014703642) (lf 827437) (lf 827437)) (node (lf 1035926879402246196) (lf 936831191771381782) (lf 1035926879402246196) (lf 1035926879402246196))) (node (node (lf 1368201) (lf 125355869110316) (lf 1368201) (lf 1368201)) (node (lf 184724396580936) (lf 1008916276150272072) (lf 184724396580936) (lf 184724396580936)) (node (lf 2105595) (lf 1103509463463952426) (lf 2105595) (lf 2105595)) (node (lf 117656804900950) (lf 1044939574134636606) (lf 117656804900950) (lf 117656804900950)))) (node (node (node (lf 17716813828) (lf 1008911879848591424) (lf 17716813828) (lf 17716813828)) (node (lf 34638307581975) (lf 864791188308705334) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 136354072559706) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 7453205256490795139080) (lf 3547567) (lf 3547567))) (node (node (lf 117110136283269) (lf 954862082686615580) (lf 117110136283269) (lf 117110136283269)) (node (lf 565315) (lf 105561572507706) (lf 565315) (lf 565315)) (node (lf 1099005867797004484) (lf 1103475376589717516) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3539327) (lf 8560081960708442816524) (lf 3539327) (lf 3539327))) (node (node (lf 123158188531856) (lf 14630469660) (lf 123158188531856) (lf 123158188531856)) (node (lf 128107132035209) (lf 116561118134336) (lf 128107132035209) (lf 128107132035209)) (node (lf 1666396739890462770) (lf 1103492970118201376) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 100064887291958) (lf 1044919782925336602) (lf 100064887291958) (lf 100064887291958))) (node (node (lf 783720904639398026) (lf 9150404814656219037748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 9150548943038434689100) (lf 5839167571) (lf 5839167571)) (node (lf 141303889002688) (lf 1103492972131467326) (lf 141303889002688) (lf 141303889002688)) (node (lf 1138794) (lf 1071978764487606360) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1207006483456303108) (lf 1117002668952191048) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 16711606425) (lf 7896071254737473241142) (lf 16711606425) (lf 16711606425)) (node (lf 123710025195727) (lf 15301689444) (lf 123710025195727) (lf 123710025195727)) (node (lf 3342673) (lf 792708307113869320) (lf 3342673) (lf 3342673))) (node (node (lf 963870385950048390) (lf 1116992771199516700) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125907571876035) (lf 14227767354) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071984270166999206) (lf 1103486372243030036) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 117657945825366) (lf 693635712381304852) (lf 117657945825366) (lf 117657945825366))) (node (node (lf 55528894341157) (lf 16643981340) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982156300426) (lf 125357211287616) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9224480056518695862450) (lf 1103489671851704356) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1026926277217255488) (lf 8560226086891635212320) (lf 1026926277217255488) (lf 1026926277217255488))) (node (node (lf 103915460010125) (lf 8412580087702768582708) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 136353133035596) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 1103509465611436106) (lf 3211529) (lf 3211529)) (lf 126454038577180))))) (node (node (node (node (node (lf 548869) (lf 954857689203769388) (lf 548869) (lf 548869)) (node (lf 846773498580074636) (lf 7822320306140008218676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 117112149942421) (lf 9150548947436481200212) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 1130525566220091472) (lf 3195149) (lf 3195149))) (node (node (lf 918813498284261508) (lf 1026932875427872844) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16711590041) (lf 105565330604086) (lf 16711590041) (lf 16711590041)) (node (lf 123160269373646) (lf 136354877866086) (lf 123160269373646) (lf 123160269373646)) (node (lf 3539285) (lf 8560145008904202862600) (lf 3539285) (lf 3539285))) (node (node (lf 10805780631) (lf 116553870163996) (lf 10805780631) (lf 10805780631)) (node (lf 125907840344261) (lf 1117010363385823290) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755045) (lf 1130531059751780372) (lf 66527500755045) (lf 66527500755045)) (node (lf 10201686122) (lf 738671708655091732) (lf 10201686122) (lf 10201686122))) (node (node (lf 125905692565667) (lf 819749697295401004) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388921869) (lf 1035933475868033088) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 1130517866685792292) (lf 2023543) (lf 2023543)) (node (lf 105562176995392) (lf 8560054952304818077732) (lf 105562176995392) (lf 105562176995392)))) (node (node (node (lf 1597603) (lf 1008905282778824756) (lf 1597603) (lf 1597603)) (node (lf 20401618993) (lf 8486457135990288580660) (lf 20401618993) (lf 20401618993)) (node (lf 1108007568553951382) (lf 1117009263874359380) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195179) (lf 6493884492663606050824) (lf 3195179) (lf 3195179))) (node (node (lf 14026940557) (lf 1008926173499752538) (lf 14026940557) (lf 14026940557)) (node (lf 35738356244535) (lf 119858981978166) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345490593) (lf 1130494775062216712) (lf 141302345490593) (lf 141302345490593)) (node (lf 3228009) (lf 6124985642184786214924) (lf 3228009) (lf 3228009))) (node (node (lf 18143888236557) (lf 105561572507676) (lf 18143888236557) (lf 18143888236557)) (node (lf 179226167279682) (lf 136347495776314) (lf 179226167279682) (lf 179226167279682)) (node (lf 7449960523) (lf 1103469879971020826) (lf 7449960523) (lf 7449960523)) (node (lf 9060728860) (lf 693636811892932630) (lf 9060728860) (lf 9060728860))) (node (node (lf 15503515811) (lf 918828890439909420) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989720716) (lf 954873080621727816) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1117028512710705334) (lf 1130525563401519142) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 1008922873824018516) (lf 7010555475006696325162) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 10000375941) (lf 116558433779770) (lf 10000375941) (lf 10000375941)) (node (lf 819754100241744018) (lf 9150593965840568942644) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232909840411) (lf 1117010363385987158) (lf 52232909840411) (lf 52232909840411)) (node (lf 3359035) (lf 7674521149379438624776) (lf 3359035) (lf 3359035))) (node (node (lf 12013723795) (lf 10201579626) (lf 12013723795) (lf 12013723795)) (node (lf 175926222913568) (lf 1116992771602710582) (lf 175926222913568) (lf 175926222913568)) (node (lf 1035953273856082082) (lf 1130531058946473992) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473785) (lf 7010483400919983849484) (lf 3473785) (lf 3473785))) (node (node (lf 1318945) (lf 981901273039798300) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 8412634137495366893632) (lf 57729796874309) (lf 57729796874309)) (node (lf 201219084509286) (lf 1130534358689366042) (lf 201219084509286) (lf 201219084509286)) (node (lf 864791193073483830) (lf 6272613645666841002010) (lf 864791193073483830) (lf 864791193073483830))) (node (node (lf 1908901) (lf 94566456573996) (lf 1908901) (lf 1908901)) (node (lf 123709085556937) (lf 13422641224) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 1103489672657010736) (lf 2105533) (lf 2105533)) (node (lf 119856096591962) (lf 8560226106682844512324) (lf 119856096591962) (lf 119856096591962)))) (node (node (node (lf 13490004101) (lf 1116998270905679936) (lf 13490004101) (lf 13490004101)) (node (lf 12819292311) (lf 981884780365168694) (lf 12819292311) (lf 12819292311)) (node (lf 15101305037) (lf 9150612004428334268512) (lf 15101305037) (lf 15101305037)) (node (lf 3227975) (lf 6272631650169745866760) (lf 3227975) (lf 3227975))) (node (node (lf 954862087049461892) (lf 1116991671687872540) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15235326147) (lf 954875276826345530) (lf 15235326147) (lf 15235326147)) (node (lf 7449944167) (lf 1130507969470382092) (lf 7449944167) (lf 7449944167)) (node (lf 98966248153140) (lf 1044912086343942156) (lf 98966248153140) (lf 98966248153140))) (node (node (lf 2886000675) (lf 15033171996) (lf 2886000675) (lf 2886000675)) (node (lf 127557309112456) (lf 117660629778496) (lf 127557309112456) (lf 127557309112456)) (node (lf 2007219) (lf 1103503965234642976) (lf 2007219) (lf 2007219)) (node (lf 125353654517818) (lf 747685504979615776) (lf 125353654517818) (lf 125353654517818))) (node (node (lf 26941055131685) (lf 954862082686664756) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 123158993305676) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 1130525565012131902) (lf 3227907) (lf 3227907)) (lf 136348502573176)))) (node (node (node (node (lf 1138821) (lf 94568201404460) (lf 1138821) (lf 1138821)) (node (lf 11745452199) (lf 8412616116499787612212) (lf 11745452199) (lf 11745452199)) (node (lf 1098995421161226388) (lf 981901275455766612) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3440925) (lf 134705744511064) (lf 3440925) (lf 3440925))) (node (node (lf 1187975) (lf 963886878691082324) (lf 1187975) (lf 1187975)) (node (lf 2039961) (lf 900819989488533558) (lf 2039961) (lf 2039961)) (node (lf 53332690018385) (lf 1032298) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440987) (lf 8560172030501967134728) (lf 3440987) (lf 3440987))) (node (node (lf 10268876937) (lf 8456192028) (lf 10268876937) (lf 10268876937)) (node (lf 125907571875973) (lf 1117012562409111610) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621353597059760200) (lf 1130491477466808342) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 10201686142) (lf 7010528441314304147476) (lf 10201686142) (lf 10201686142))) (node (node (lf 15369412773) (lf 11543199788) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082885) (lf 136352327729216) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147447) (lf 1103512761596231716) (lf 8121147447) (lf 8121147447)) (node (lf 13422878792) (lf 936838888352776228) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 1409359877) (lf 1116991673835913268) (lf 1409359877) (lf 1409359877)) (node (lf 11879686289) (lf 8412679166894570913844) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 8412697199984778100822) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244337) (lf 5682263782215928414216) (lf 3244337) (lf 3244337))) (node (node (lf 11879587985) (lf 119856969007194) (lf 11879587985) (lf 11879587985)) (node (lf 69823350956087) (lf 123157516910646) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714698912) (lf 1130500272620437512) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162479) (lf 7231790286609372577804) (lf 3162479) (lf 3162479))) (node (node (lf 1279038238836817932) (lf 1026930672914726940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 179227241136194) (lf 136347898544186) (lf 179227241136194) (lf 179227241136194)) (node (lf 61030076801067) (lf 1130494776270176282) (lf 61030076801067) (lf 61030076801067)) (node (lf 94567328989228) (lf 747680007421476886) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 8486322024707295297670) (lf 963864885371519020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 117661166649416) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161176) (lf 1103478677137915946) (lf 206716307161176) (lf 206716307161176)) (node (lf 116557293273172) (lf 882809986475393086) (lf 116557293273172) (lf 116557293273172)))) (node (node (node (lf 13221666949) (lf 1245242) (lf 13221666949) (lf 13221666949)) (node (lf 169328347856916) (lf 9150611980239078457396) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558295504352788506) (lf 8412724223781565628506) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522875) (lf 6493947543058389352456) (lf 3522875) (lf 3522875))) (node (node (lf 1220629) (lf 11543085084) (lf 1220629) (lf 1220629)) (node (lf 106115691323553) (lf 963875879145439290) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258181) (lf 1130484879725854732) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 8560027917512914272268) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293661) (lf 116556688949276) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 9150503900445091135552) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040706222) (lf 1130494776672829472) (lf 16040706222) (lf 16040706222)) (node (lf 963870384875814966) (lf 6272640667264605274138) (lf 963870384875814966) (lf 963870384875814966))) (node (node (lf 1044931881714614408) (lf 7084369478396991160372) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1008921229322191048) (lf 7896161338824648720460) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058959936684220) (lf 1130517867491098672) (lf 1153058959936684220) (lf 1153058959936684220)) (node (lf 15301927012) (lf 999910174259609674) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1155211) (lf 963880281621315656) (lf 1155211) (lf 1155211)) (node (lf 1499317) (lf 100062672142390) (lf 1499317) (lf 1499317)) (node (lf 69825498701915) (lf 15033253984) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162443) (lf 738665111585325064) (lf 3162443) (lf 3162443))) (node (node (lf 118207768879251) (lf 900819985864507420) (lf 118207768879251) (lf 118207768879251)) (node (lf 46734143692867) (lf 1035940071326974010) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798886) (lf 134699570364428) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 10201653306) (lf 7010438369321756573716) (lf 10201653306) (lf 10201653306))) (node (node (lf 12013838499) (lf 15301640220) (lf 12013838499) (lf 12013838499)) (node (lf 1486237360156401730) (lf 9150566950839874437184) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2023603) (lf 1103473179177041956) (lf 2023603) (lf 2023603)) (node (lf 136348770959418) (lf 8191210140623480274976) (lf 136348770959418) (lf 136348770959418))) (node (node (lf 3020251173) (lf 12080070708) (lf 3020251173) (lf 3020251173)) (node (lf 14430134467) (lf 9150611993433217990732) (lf 14430134467) (lf 14430134467)) (node (lf 3326211) (lf 134703328460868) (lf 3326211) (lf 3326211)) (lf 105563317338140)))) (node (node (node (node (lf 1204359) (lf 819754098428919860) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 8265060178308352278580) (lf 16040452263) (lf 16040452263)) (node (lf 6376071255) (lf 9150593983432754987092) (lf 6376071255) (lf 6376071255)) (node (lf 3227941) (lf 1103512765488545886) (lf 3227941) (lf 3227941))) (node (node (lf 1695883) (lf 14228324436) (lf 1695883) (lf 1695883)) (node (lf 1414164371814629402) (lf 8043735279319965663286) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1585320401457315920) (lf 1103464381204840456) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408225) (lf 999873890375893000) (lf 3408225) (lf 3408225))) (node (node (lf 6107144219) (lf 963875879145439260) (lf 6107144219) (lf 6107144219)) (node (lf 125908377182341) (lf 125351439925306) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 1103478675795738646) (lf 16712016103) (lf 16712016103)) (node (lf 105562444922908) (lf 855765298966937620) (lf 105562444922908) (lf 105562444922908))) (node (node (lf 125905692565637) (lf 8486403088396713525292) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301381) (lf 8265060189303468556360) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798679) (lf 1103486373450989606) (lf 7986798679) (lf 7986798679)) (node (lf 963882479503720524) (lf 8560145025396877279270) (lf 963882479503720524) (lf 963882479503720524)))) (node (node (node (lf 2483134469) (lf 981884784526180406) (lf 2483134469) (lf 2483134469)) (node (lf 3959857203) (lf 8412697181293080428596) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 1008923971389489238) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391797) (lf 666607517547266056) (lf 3391797) (lf 3391797))) (node (node (lf 1204243) (lf 15033630816) (lf 1204243) (lf 1204243)) (node (lf 12886466742) (lf 125356540198966) (lf 12886466742) (lf 12886466742)) (node (lf 1859683) (lf 1103492968507588616) (lf 1859683) (lf 1859683)) (node (lf 3359091) (lf 8191020978444014092300) (lf 3359091) (lf 3359091))) (node (node (lf 516129) (lf 963882476215304220) (lf 516129) (lf 516129)) (node (lf 7047028805) (lf 8043681241621995257920) (lf 7047028805) (lf 7047028805)) (node (lf 876621) (lf 1130507970409906202) (lf 876621) (lf 876621)) (node (lf 819754097288069172) (lf 8560145016600784257046) (lf 819754097288069172) (lf 819754097288069172))) (node (node (lf 1450151) (lf 1008900881645305900) (lf 1450151) (lf 1450151)) (node (lf 53331750395977) (lf 981894678385999944) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018089) (lf 1130514568553513002) (lf 17249018089) (lf 17249018089)) (node (lf 1035945571099918422) (lf 936853182003937342) (lf 1035945571099918422) (lf 1035945571099918422)))) (node (node (node (lf 1237127) (lf 918839887301017664) (lf 1237127) (lf 1237127)) (node (lf 12148056213) (lf 136351522422836) (lf 12148056213) (lf 12148056213)) (node (lf 9224371956933029675210) (lf 1026940570264436826) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440961) (lf 8559982879317617229832) (lf 3440961) (lf 3440961))) (node (node (lf 117110136283283) (lf 864790088797028380) (lf 117110136283283) (lf 117110136283283)) (node (lf 17248559265) (lf 105560230330426) (lf 17248559265) (lf 17248559265)) (node (lf 13134550210374361710628) (lf 1103472078054785036) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3408255) (lf 7453250294686092181516) (lf 3408255) (lf 3408255))) (node (node (lf 105563922038928) (lf 14362001436) (lf 105563922038928) (lf 105563922038928)) (node (lf 128107132035269) (lf 8265096213702441074752) (lf 128107132035269) (lf 128107132035269)) (node (lf 974899) (lf 1103486373048336416) (lf 974899) (lf 974899)) (node (lf 12214919222) (lf 7231979445490303877146) (lf 12214919222) (lf 12214919222))) (node (node (lf 1342130966025822242) (lf 8264961099116549947444) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 1008921229322158224) (lf 954875279644983372) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884026638398) (lf 1103509463866605616) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 125353654730852) (lf 1044949469739286608) (lf 125353654730852) (lf 125353654730852)))) (node (node (node (lf 1155085) (lf 1035937875659374664) (lf 1155085) (lf 1155085)) (node (lf 16711688375) (lf 7379562420672666271798) (lf 16711688375) (lf 16711688375)) (node (lf 69825364451415) (lf 15033417824) (lf 69825364451415) (lf 69825364451415)) (node (lf 3342667) (lf 765686709349597192) (lf 3342667) (lf 3342667))) (node (node (lf 963853893275631750) (lf 1026920777309929500) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 97926681079912863791333380) (lf 112158642372666) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941351) (lf 1103472078591655956) (lf 135805726941351) (lf 135805726941351)) (node (lf 109961364430920) (lf 6272586620770541846548) (lf 109961364430920) (lf 109961364430920))) (node (node (lf 15235113123) (lf 126452293746716) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 123158187999296) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 1103478676735262756) (lf 1859795) (lf 1859795)) (node (lf 954868683447631936) (lf 909815091565248544) (lf 954868683447631936) (lf 954868683447631936))) (node (node (lf 97318390292621) (lf 7822284277342989189172) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043744303020015894674) (lf 1035940072937799756) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3547567) (lf 1103496271471706186) (lf 3547567) (lf 3547567)) (lf 119856968712220)))) (node (node (node (node (lf 1335435) (lf 918833290231250996) (lf 1335435) (lf 1335435)) (node (lf 167130062790700) (lf 918833288486420532) (lf 167130062790700) (lf 167130062790700)) (node (lf 6376054807) (lf 1026937271729553492) (lf 6376054807) (lf 6376054807)) (node (lf 3227943) (lf 5682227753418909384712) (lf 3227943) (lf 3227943))) (node (node (lf 927837190414745734) (lf 1026938372986011734) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12953559213) (lf 954863185017077814) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401054597152) (lf 1130491476527284232) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3539297) (lf 5534689831825006821388) (lf 3539297) (lf 3539297))) (node (node (lf 119857170497674) (lf 1035933474257109020) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412670170696942895236) (lf 15435874362) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241481) (lf 1130525562327777302) (lf 15638241481) (lf 15638241481)) (node (lf 9329000476) (lf 999880487445659668) (lf 9329000476) (lf 9329000476))) (node (node (lf 161635054706722) (lf 8265060173910305767468) (lf 161635054706722) (lf 161635054706722)) (node (lf 990906280989769924) (lf 8265096218100487585864) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130743) (lf 1103496269055787046) (lf 16712130743) (lf 16712130743)) (node (lf 1117004867103031372) (lf 999890383050309670) (lf 1117004867103031372) (lf 1117004867103031372)))) (node (node (node (lf 9463472261) (lf 100065759707190) (lf 9463472261) (lf 9463472261)) (node (lf 12148170915) (lf 981883683269722164) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 1026938371241181270) (lf 66526963769417) (lf 66526963769417)) (node (lf 3359031) (lf 6051207670890045292552) (lf 3359031) (lf 3359031))) (node (node (lf 10403094675) (lf 125354527146084) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 12214681654) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 137997836812296) (lf 15369789635) (lf 15369789635)) (node (lf 3375481) (lf 6272586616372495335436) (lf 3375481) (lf 3375481))) (node (node (lf 778267) (lf 13690830876) (lf 778267) (lf 778267)) (node (lf 5436416009) (lf 900825487046672448) (lf 5436416009) (lf 5436416009)) (node (lf 630829) (lf 137999044771866) (lf 630829) (lf 630829)) (node (lf 12080701492) (lf 8191291199919214952470) (lf 12080701492) (lf 12080701492))) (node (node (lf 1908903) (lf 9150611975841031946284) (lf 1908903) (lf 1908903)) (node (lf 1513262256791060552) (lf 8486529204579442917448) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2056413) (lf 1130531061228175402) (lf 2056413) (lf 2056413)) (node (lf 1008926172627337306) (lf 1071961172301512766) (lf 1008926172627337306) (lf 1008926172627337306)))) (node (node (node (lf 145140366778372) (lf 1026926278358106176) (lf 145140366778372) (lf 145140366778372)) (node (lf 11437512784544503578662) (lf 900819985864540214) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 14630764634) (lf 15101305051) (lf 15101305051)) (node (lf 3195205) (lf 7674566185375712411656) (lf 3195205) (lf 3195205))) (node (node (lf 810731505810817156) (lf 981883680853491740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 5033730115) (lf 954873077803057210) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867797004452) (lf 1130496974353940492) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 10201653276) (lf 855760900920426508) (lf 10201653276) (lf 10201653276))) (node (node (lf 1008911880453030032) (lf 1117012562409111580) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 127557309112516) (lf 9150539929242110165056) (lf 127557309112516) (lf 127557309112516)) (node (lf 2023669) (lf 1130514567882424352) (lf 2023669) (lf 2023669)) (node (lf 105562444922938) (lf 8781695098869074690074) (lf 105562444922938) (lf 105562444922938))) (node (node (lf 95669055742090) (lf 819754096684089396) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 119860458373196) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 1130514569895690302) (lf 3162371) (lf 3162371)) (node (lf 136348770959466) (lf 8781695136252470034526) (lf 136348770959466) (lf 136348770959466)))) (node (node (node (lf 1207006484530044932) (lf 109961364357192) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1581237) (lf 8043645207327418089526) (lf 1581237) (lf 1581237)) (node (lf 123710025162959) (lf 125352782151780) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375445) (lf 7231979435594699227144) (lf 3375445) (lf 3375445))) (node (node (lf 88520954929301) (lf 100064014286876) (lf 88520954929301) (lf 88520954929301)) (node (lf 117111747289283) (lf 1117009263874179130) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108013067185963174) (lf 1103489670777962516) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 119856969080922) (lf 6272613642368306118676) (lf 119856969080922) (lf 119856969080922))) (node (node (lf 10773132750418740527108) (lf 1032220) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 981896882577490058) (lf 9150611986836148224064) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040053) (lf 1130511269615927332) (lf 2040053) (lf 2040053)) (node (lf 1035933476740448320) (lf 999887084515426336) (lf 1035933476740448320) (lf 1035933476740448320))) (node (node (lf 846773498580123812) (lf 864790091615698996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531272257522516036) (lf 13691240524) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227913) (lf 1130531063375659082) (lf 3227913) (lf 3227913)) (lf 10201415708))))) (node (node (node (node (node (lf 548899) (lf 963864888458526764) (lf 548899) (lf 548899)) (node (lf 11879702699) (lf 7896107282434980642868) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 963886876946251860) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 1103509466014089296) (lf 3244301) (lf 3244301))) (node (node (lf 7527046280383705464964) (lf 13691453516) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1581209) (lf 9150449851752004452406) (lf 1581209) (lf 1581209)) (node (lf 123160269340878) (lf 15436071014) (lf 123160269340878) (lf 123160269340878)) (node (lf 3342681) (lf 8781505937789120135176) (lf 3342681) (lf 3342681))) (node (node (lf 10268893321) (lf 125351036928028) (lf 10268893321) (lf 10268893321)) (node (lf 112713432342661) (lf 117656200593466) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273498697) (lf 1103512760522489876) (lf 57731273498697) (lf 57731273498697)) (node (lf 1245319) (lf 6272640663966070390804) (lf 1245319) (lf 1245319))) (node (node (lf 12148121765) (lf 100067101294636) (lf 12148121765) (lf 12148121765)) (node (lf 5167996997) (lf 12885770304) (lf 5167996997) (lf 5167996997)) (node (lf 8523817079) (lf 134701180977188) (lf 8523817079) (lf 8523817079)) (node (lf 105562445430848) (lf 7010555471708161441828) (lf 105562445430848) (lf 105562445430848)))) (node (node (node (lf 7158066364012550996100) (lf 1026919681288339508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 167130062790700) (lf 116560312827956) (lf 167130062790700) (lf 167130062790700)) (node (lf 135254360342678) (lf 136353669906516) (lf 135254360342678) (lf 135254360342678)) (node (lf 3244331) (lf 7231754255613330292744) (lf 3244331) (lf 3244331))) (node (node (lf 10805715081) (lf 119856968843354) (lf 10805715081) (lf 10805715081)) (node (lf 4362592315) (lf 9150566945342316298294) (lf 4362592315) (lf 4362592315)) (node (lf 123709890896033) (lf 1103475376321282056) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309929) (lf 6272559594774731063308) (lf 3309929) (lf 3309929))) (node (node (lf 15944730714125) (lf 954873077803057180) (lf 15944730714125) (lf 15944730714125)) (node (lf 179227241021506) (lf 8456585274) (lf 179227241021506) (lf 179227241021506)) (node (lf 7449960491) (lf 1130491477735243802) (lf 7449960491) (lf 7449960491)) (node (lf 819749699241558060) (lf 720658409657204758) (lf 819749699241558060) (lf 819749699241558060))) (node (node (lf 15503581351) (lf 954857686116761644) (lf 15503581351) (lf 15503581351)) (node (lf 14027448523) (lf 8043744296414825070664) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 1103509463195516966) (lf 2039929) (lf 2039929)) (node (lf 1035944471588290644) (lf 8560081977201117233194) (lf 1035944471588290644) (lf 1035944471588290644)))) (node (node (node (lf 11074117765) (lf 123155503644730) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 8486529193584326639668) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 136353804124246) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391803) (lf 675614716802023432) (lf 3391803) (lf 3391803))) (node (node (lf 14161207443) (lf 16644243576) (lf 14161207443) (lf 14161207443)) (node (lf 12953575613) (lf 900825483422728250) (lf 12953575613) (lf 12953575613)) (node (lf 1876069) (lf 1103512759717183496) (lf 1876069) (lf 1876069)) (node (lf 3506553) (lf 720652912099065868) (lf 3506553) (lf 3506553))) (node (node (lf 4362346525) (lf 1008922871206674460) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 8486421113790339317824) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040902862) (lf 1103472079396962336) (lf 16040902862) (lf 16040902862)) (node (lf 864791193341919286) (lf 7010483408616565243930) (lf 864791193341919286) (lf 864791193341919286))) (node (node (lf 1450121) (lf 136350985551916) (lf 1450121) (lf 1450121)) (node (lf 114912724066449) (lf 109959619362888) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007261) (lf 1103492971191943216) (lf 2007261) (lf 2007261)) (node (lf 1035951068658057312) (lf 999906875724726340) (lf 1035951068658057312) (lf 1035951068658057312)))) (node (node (node (lf 13490069641) (lf 105563317846080) (lf 13490069641) (lf 13490069641)) (node (lf 12282290327) (lf 1008906378532044854) (lf 12282290327) (lf 12282290327)) (node (lf 14832804045) (lf 1026943868799320160) (lf 14832804045) (lf 14832804045)) (node (lf 3293511) (lf 6493992579054663139336) (lf 3293511) (lf 3293511))) (node (node (lf 954862087250813060) (lf 98964502642716) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 14161633475) (lf 963882476215304250) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 1103489670241091596) (lf 61029942616103) (lf 61029942616103)) (node (lf 98966248185908) (lf 5682272796012252938260) (lf 98966248185908) (lf 98966248185908))) (node (node (lf 3422871587) (lf 123153758814236) (lf 3422871587) (lf 3422871587)) (node (lf 1044949476249731208) (lf 963875881829974080) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056439) (lf 1103509462792863776) (lf 2056439) (lf 2056439)) (node (lf 9329000506) (lf 765699903489130528) (lf 9329000506) (lf 9329000506))) (node (node (lf 26941055131661) (lf 981883680853540916) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 9150593979034708475980) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 1103509464806129726) (lf 3252619) (lf 3252619)) (lf 98966247473180)))) (node (node (node (node (lf 1204357) (lf 11543969836) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 109963242962996) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 8486511196778003169364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3490077) (lf 138004279394392) (lf 3490077) (lf 3490077))) (node (node (lf 1433745) (lf 981901277200597076) (lf 1433745) (lf 1433745)) (node (lf 1116998272919437464) (lf 8412634131997808754742) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 53332690018337) (lf 16644030584) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490139) (lf 8560199052099731406856) (lf 3490139) (lf 3490139))) (node (node (lf 10805780617) (lf 900825483422728220) (lf 10805780617) (lf 10805780617)) (node (lf 125908377247941) (lf 123152416636986) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621361843598311496) (lf 1130493676490096662) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 98965106622492) (lf 765693306419363860) (lf 98965106622492) (lf 98965106622492))) (node (node (lf 15369281669) (lf 864785693569187884) (lf 15369281669) (lf 15369281669)) (node (lf 121510062301387) (lf 12885934144) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523800679) (lf 1130496976098770982) (lf 8523800679) (lf 8523800679)) (node (lf 13422911560) (lf 999889283538681892) (lf 13422911560) (lf 13422911560)))) (node (node (node (lf 2483101701) (lf 98966248079412) (lf 2483101701) (lf 2483101701)) (node (lf 864788446912544912) (lf 117659824472116) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882133) (lf 119861129461846) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309873) (lf 5903624711100845686792) (lf 3309873) (lf 3309873))) (node (node (lf 14027071633) (lf 1026943870544150624) (lf 14027071633) (lf 14027071633)) (node (lf 69823216705591) (lf 9150593966940080570422) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564941984) (lf 1103486371437723656) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244399) (lf 7453151215494289850380) (lf 3244399) (lf 3244399))) (node (node (lf 1279039888305586188) (lf 13422362652) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1646665) (lf 7527172407557188288576) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 1130496975293464602) (lf 61030076604459) (lf 61030076604459)) (node (lf 11543863340) (lf 792716003695263766) (lf 11543863340) (lf 11543863340))) (node (node (lf 1368229) (lf 117659287601196) (lf 1368229) (lf 1368229)) (node (lf 16040714443) (lf 9150548940839411433544) (lf 16040714443) (lf 16040714443)) (node (lf 206716307046488) (lf 1130500274902138922) (lf 206716307046488) (lf 206716307046488)) (node (lf 981902375571374166) (lf 8191237178713918963774) (lf 981902375571374166) (lf 981902375571374166)))) (node (node (node (lf 13221798021) (lf 136349643374650) (lf 13221798021) (lf 13221798021)) (node (lf 1387137825643986964) (lf 1026919679543509044) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066955) (lf 123159932829786) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 7231817306008113594376) (lf 3350935) (lf 3350935))) (node (node (lf 46732801122323) (lf 1116987273641295900) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559217) (lf 981890277923356730) (lf 12953559217) (lf 12953559217)) (node (lf 7047258149) (lf 1103466580496564236) (lf 7047258149) (lf 7047258149)) (node (lf 3416479) (lf 747674509863337996) (lf 3416479) (lf 3416479))) (node (node (lf 123705863905425) (lf 981902372551442460) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729796874249) (lf 918839885556187200) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407076245678) (lf 1130496975696117792) (lf 131407076245678) (lf 131407076245678)) (node (lf 981884783653765174) (lf 6494019610548032061466) (lf 981884783653765174) (lf 981884783653765174))) (node (node (lf 1400875) (lf 7527091336166825705524) (lf 1400875) (lf 1400875)) (node (lf 8265082710607389065360) (lf 8265096220299510841420) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1720444884563640414) (lf 134701986283568) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 15301959780) (lf 1044946171204403274) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 1269899) (lf 981894680130830408) (lf 1269899) (lf 1269899)) (node (lf 12282405017) (lf 12214288438) (lf 12282405017) (lf 12282405017)) (node (lf 69825498701911) (lf 1117015860944126048) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195211) (lf 7674593206973476683784) (lf 3195211) (lf 3195211))) (node (node (lf 118209782161559) (lf 954863182198259740) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412161093) (lf 112157300195386) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643239) (lf 1103509461450686476) (lf 128108608643239) (lf 128108608643239)) (node (lf 10201686074) (lf 675621313871790100) (lf 10201686074) (lf 10201686074))) (node (node (lf 15235063971) (lf 1117018059967332380) (lf 15235063971) (lf 15235063971)) (node (lf 1486246156249423938) (lf 981890280339488832) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 2056419) (lf 1130494776941264932) (lf 2056419) (lf 2056419)) (node (lf 900825487650652224) (lf 8560145022098342395936) (lf 900825487650652224) (lf 900825487650652224))) (node (node (lf 26941055082509) (lf 98964502691892) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 1026932873683042380) (lf 14430134419) (lf 14430134419)) (node (lf 3416479) (lf 138001863344196) (lf 3416479) (lf 3416479)) (lf 109961363914780)))) (node (node (node (node (lf 1335431) (lf 98966247522356) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 8412634130898297126964) (lf 16040583343) (lf 16040583343)) (node (lf 65427317923927) (lf 1026937270387376212) (lf 65427317923927) (lf 65427317923927)) (node (lf 3309861) (lf 1103512766159634536) (lf 3309861) (lf 3309861))) (node (node (lf 1433735) (lf 1117009266021957716) (lf 1433735) (lf 1433735)) (node (lf 1414164371814563866) (lf 954863183674900534) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1585320401457315872) (lf 1130485978969063432) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440993) (lf 1044909887320686600) (lf 3440993) (lf 3440993))) (node (node (lf 50031738724379) (lf 981890277923356700) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172896167502018) (lf 15301640250) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257865) (lf 1130500273559961622) (lf 15638257865) (lf 15638257865)) (node (lf 116557561364508) (lf 882786896731209748) (lf 116557561364508) (lf 116557561364508))) (node (node (lf 8412526040113556504708) (lf 900814490588217388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 918844282260521032) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 1130507971215212582) (lf 7986798647) (lf 7986798647)) (node (lf 13691314252) (lf 8781505954281794551846) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 2483200005) (lf 1008906382290452534) (lf 2483200005) (lf 2483200005)) (node (lf 3557187619) (lf 8486484157588052852788) (lf 3557187619) (lf 3557187619)) (node (lf 53332287332425) (lf 123159664394326) (lf 53332287332425) (lf 53332287332425)) (node (lf 3424565) (lf 8191020976244990836744) (lf 3424565) (lf 3424565))) (node (node (lf 1543675923) (lf 1117015863091724384) (lf 1543675923) (lf 1543675923)) (node (lf 12886466734) (lf 1026920779055136822) (lf 12886466734) (lf 12886466734)) (node (lf 6913040483) (lf 1130514566271811592) (lf 6913040483) (lf 6913040483)) (node (lf 3391859) (lf 8559955859918876213260) (lf 3391859) (lf 3391859))) (node (node (lf 778273) (lf 1008918473160097820) (lf 778273) (lf 778273)) (node (lf 4899512329) (lf 8265042170506912530496) (lf 4899512329) (lf 4899512329)) (node (lf 876589) (lf 1130511268944838682) (lf 876589) (lf 876589)) (node (lf 864790093561856052) (lf 882787996242837526) (lf 864790093561856052) (lf 864790093561856052))) (node (node (lf 11879637129) (lf 123156845821996) (lf 11879637129) (lf 11879637129)) (node (lf 1513262256791060552) (lf 1008916274808094792) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1153058410315284712) (lf 1130517867088445482) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 14362402902) (lf 8191291221909447508030) (lf 14362402902) (lf 14362402902)))) (node (node (node (lf 1368199) (lf 954868684320047168) (lf 1368199) (lf 1368199)) (node (lf 9002857884217955877012) (lf 12080627764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675162) (lf 126458467762266) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3506497) (lf 6051252706886319079432) (lf 3506497) (lf 3506497))) (node (node (lf 117108257235077) (lf 900818886352863260) (lf 117108257235077) (lf 117108257235077)) (node (lf 9445602264933595480224) (lf 12885426234) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474425541) (lf 1130493675819008012) (lf 128108474425541) (lf 128108474425541)) (node (lf 3441023) (lf 8560054939110678544396) (lf 3441023) (lf 3441023))) (node (node (lf 123156108083344) (lf 117656200593436) (lf 123156108083344) (lf 123156108083344)) (node (lf 114912455598217) (lf 8412670166292385923136) (lf 114912455598217) (lf 114912455598217)) (node (lf 811059) (lf 1130507970812559392) (lf 811059) (lf 811059)) (node (lf 1116992772206690358) (lf 855768597501820954) (lf 1116992772206690358) (lf 1116992772206690358))) (node (node (lf 1342130966965354539) (lf 819754095341912116) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1008921229187940496) (lf 8265105227498765598796) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018081) (lf 1103512762401538096) (lf 17249018081) (lf 17249018081)) (node (lf 15436177510) (lf 1071971067906162768) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 42334217805837) (lf 109961364193352) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499289) (lf 7527136373262611120182) (lf 1499289) (lf 1499289)) (node (lf 8523604059) (lf 1117015861346893920) (lf 8523604059) (lf 8523604059)) (node (lf 3178833) (lf 7010555456314998652936) (lf 3178833) (lf 3178833))) (node (node (lf 7896026202252887867526) (lf 100062672109596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 112713432342723) (lf 963886874261880890) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365787996386) (lf 1103473178103300116) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 116558434197588) (lf 6493947549655459119124) (lf 116558434197588) (lf 116558434197588))) (node (node (lf 8338730055520019054755) (lf 868380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 9150593972437638709312) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 1103486373316771876) (lf 1859763) (lf 1859763)) (node (lf 963875882433953856) (lf 8560199065293870940192) (lf 963875882433953856) (lf 963875882433953856))) (node (node (lf 103915460059277) (lf 8043645206227906461748) (lf 103915460059277) (lf 103915460059277)) (node (lf 1744981) (lf 13691076684) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 1130517869235929162) (lf 3383707) (lf 3383707)) (lf 123155503644700)))) (node (node (node (node (lf 1597579) (lf 954862087250280500) (lf 1597579) (lf 1597579)) (node (lf 167130062790700) (lf 8043735278220454035508) (lf 167130062790700) (lf 167130062790700)) (node (lf 7986667543) (lf 126458065109076) (lf 7986667543) (lf 7986667543)) (node (lf 3309863) (lf 5903588682303826657288) (lf 3309863) (lf 3309863))) (node (node (lf 9731940489) (lf 14362542166) (lf 9731940489) (lf 9731940489)) (node (lf 12685058221) (lf 8412679167994082541622) (lf 12685058221) (lf 12685058221)) (node (lf 123710025212113) (lf 1103472077786349576) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391845) (lf 5682263784414951669772) (lf 3391845) (lf 3391845))) (node (node (lf 14631002250) (lf 105560230330396) (lf 14631002250) (lf 14631002250)) (node (lf 8412670172895966150788) (lf 1117019159478976570) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016073) (lf 1103509462121775126) (lf 16712016073) (lf 16712016073)) (node (lf 1105948) (lf 1044916484390453268) (lf 1105948) (lf 1105948))) (node (node (lf 161635054829607) (lf 918828889097732140) (lf 161635054829607) (lf 161635054829607)) (node (lf 936861435992506508) (lf 8412670170690432434248) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781975) (lf 1130517866820010022) (lf 16577781975) (lf 16577781975)) (node (lf 112159246762060) (lf 1071947978161979430) (lf 112159246762060) (lf 112159246762060)))) (node (node (node (lf 10000343173) (lf 105563317338170) (lf 10000343173) (lf 10000343173)) (node (lf 12148170899) (lf 8412724202890844700724) (lf 12148170899) (lf 12148170899)) (node (lf 12691900403601495457864) (lf 126458199326806) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3408183) (lf 7010438362724686807048) (lf 3408183) (lf 3408183))) (node (node (lf 12013707411) (lf 126454038610022) (lf 12013707411) (lf 12013707411)) (node (lf 35738356162593) (lf 100064014712886) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1103503963624030216) (lf 15369789603) (lf 15369789603)) (node (lf 3408249) (lf 7010456379322219577356) (lf 3408249) (lf 3408249))) (node (node (lf 516119) (lf 1117004865827602460) (lf 516119) (lf 516119)) (node (lf 7047159881) (lf 7822338327135587500096) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 1130525562596212762) (lf 1957999) (lf 1957999)) (node (lf 12080734260) (lf 999881586957287446) (lf 12080734260) (lf 12080734260))) (node (node (lf 15637733513) (lf 1035922479409578028) (lf 15637733513) (lf 15637733513)) (node (lf 114912858317001) (lf 125357748158536) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056381) (lf 1103512761998884906) (lf 2056381) (lf 2056381)) (node (lf 14630871130) (lf 8560289153779092930622) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 145140366778372) (lf 1035933477612863552) (lf 145140366778372) (lf 145140366778372)) (node (lf 11437512784544503578646) (lf 918834384642457654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 1117012562812010586) (lf 14832853205) (lf 14832853205)) (node (lf 3227973) (lf 720650713075810312) (lf 3227973) (lf 3227973))) (node (node (lf 954846693886673028) (lf 1008905279020367900) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 614467) (lf 963880277192015930) (lf 614467) (lf 614467)) (node (lf 1099004218327990436) (lf 1103478675124649996) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 10201686044) (lf 8560145011103226118156) (lf 10201686044) (lf 10201686044))) (node (node (lf 1335331) (lf 119855223881756) (lf 1335331) (lf 1335331)) (node (lf 114362699776136) (lf 954868682575216704) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056437) (lf 1103496268653133856) (lf 2056437) (lf 2056437)) (node (lf 109960491499578) (lf 7674584212968361459744) (lf 109960491499578) (lf 109960491499578))) (node (node (lf 94569476931722) (lf 864790088797077556) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933443) (lf 981896877409255500) (lf 5704933443) (lf 5704933443)) (node (lf 3187075) (lf 1130517868430622782) (lf 3187075) (lf 3187075)) (lf 9329164394))) (node (node (node (lf 112711552868493) (lf 954875281389813836) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953493657) (lf 8412580088802280210486) (lf 12953493657) (lf 12953493657)) (node (lf 122610245099727) (lf 136354743648356) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391829) (lf 7674701293364533772296) (lf 3391829) (lf 3391829))) (node (node (lf 84122774184073) (lf 105557411708956) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840311491) (lf 116556688949306) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365787996326) (lf 1103492969312894996) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 119856969113690) (lf 7010483405318030360596) (lf 119856969113690) (lf 119856969113690))) (node (node (lf 10773348923200854310916) (lf 136347898544156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981897982089117834) (lf 1026926276613275712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 1103492970386636836) (lf 2007269) (lf 2007269)) (node (lf 105562445267008) (lf 1044923081460219936) (lf 105562445267008) (lf 105562445267008))) (node (node (lf 792728653582860428) (lf 105565196386356) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522515988) (lf 1117004866230616140) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293449) (lf 1130534361910591562) (lf 3293449) (lf 3293449)) (lf 1245212))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1008900884732313644) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12819243183) (lf 8043681235024925491252) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364932) (lf 119860995244116) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3375389) (lf 1130534362313244752) (lf 3375389) (lf 3375389))) (node (node (lf 918828891648401546) (lf 1117004867975446604) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 2040001) (lf 864791192469504054) (lf 2040001) (lf 2040001)) (node (lf 122610177982670) (lf 1117019159881777254) (lf 122610177982670) (lf 122610177982670)) (node (lf 3359067) (lf 7674728314962298044424) (lf 3359067) (lf 3359067))) (node (node (lf 88520954912905) (lf 7114014748) (lf 88520954912905) (lf 88520954912905)) (node (lf 125908377215173) (lf 1026940568519524410) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755017) (lf 1130488178931875862) (lf 66527500755017) (lf 66527500755017)) (node (lf 136349643497592) (lf 747678907909849108) (lf 136349643497592) (lf 136349643497592))) (node (node (lf 11611185285) (lf 981879282807029804) (lf 11611185285) (lf 11611185285)) (node (lf 5167996941) (lf 1116998268758081600) (lf 5167996941) (lf 5167996941)) (node (lf 8121147495) (lf 1103509463061299236) (lf 8121147495) (lf 8121147495)) (node (lf 963880280480464968) (lf 8560081973902582349860) (lf 963880280480464968) (lf 963880280480464968)))) (node (node (node (lf 1089541) (lf 98966247915572) (lf 1089541) (lf 1089541)) (node (lf 11879702701) (lf 9150539922645040398388) (lf 11879702701) (lf 11879702701)) (node (lf 135254830145686) (lf 14228111444) (lf 135254830145686) (lf 135254830145686)) (node (lf 3178801) (lf 630578720528236552) (lf 3178801) (lf 3178801))) (node (node (lf 11879456905) (lf 14630977626) (lf 11879456905) (lf 11879456905)) (node (lf 69823350956091) (lf 981884782781349942) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345375905) (lf 1130496974085505032) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342697) (lf 6493920523659648335884) (lf 3342697) (lf 3342697))) (node (node (lf 18143888187405) (lf 963880277192015900) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229559387750466) (lf 16643981370) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 7181459499) (lf 1103472078994309146) (lf 7181459499) (lf 7181459499)) (node (lf 864785695515344940) (lf 8191075027137100775446) (lf 864785695515344940) (lf 864785695515344940))) (node (node (lf 15503646887) (lf 116559775957036) (lf 15503646887) (lf 15503646887)) (node (lf 14966989007) (lf 8265105225299742343240) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988264484952) (lf 1130531060959739942) (lf 1693419988264484952) (lf 1693419988264484952)) (node (lf 14228185172) (lf 882798991359115306) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 13221601413) (lf 125354526933050) (lf 13221601413) (lf 13221601413)) (node (lf 29140480991253) (lf 1026919678201331764) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154224275482) (lf 14362329174) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440955) (lf 8191029983444245594120) (lf 3440955) (lf 3440955))) (node (node (lf 12013756563) (lf 1245310) (lf 12013756563) (lf 12013756563)) (node (lf 12953575601) (lf 918839882200645690) (lf 12953575601) (lf 12953575601)) (node (lf 57731139264549) (lf 1130534357481406472) (lf 57731139264549) (lf 57731139264549)) (node (lf 3539321) (lf 7010501415318493364236) (lf 3539321) (lf 3539321))) (node (node (lf 6509830173) (lf 14227767324) (lf 6509830173) (lf 6509830173)) (node (lf 48933166948361) (lf 918839884214009920) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040902830) (lf 1130493677161185312) (lf 16040902830) (lf 16040902830)) (node (lf 900819990092513334) (lf 720660608680460314) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 1908913) (lf 11543756844) (lf 1908913) (lf 1908913)) (node (lf 123709085556881) (lf 136352864600136) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007229) (lf 1130514568956166192) (lf 2007229) (lf 2007229)) (node (lf 15033491552) (lf 1044942872669519940) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 13490135177) (lf 918844285347528776) (lf 13490135177) (lf 13490135177)) (node (lf 105015642742935) (lf 1026920777309962294) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 126458870415456) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 7231862342004387381256) (lf 3342663) (lf 3342663))) (node (node (lf 1237015) (lf 100059450884124) (lf 1237015) (lf 1237015)) (node (lf 15235375299) (lf 1008918473160097850) (lf 15235375299) (lf 15235375299)) (node (lf 7047274535) (lf 1103492968776024076) (lf 7047274535) (lf 7047274535)) (node (lf 100065759780918) (lf 5903633724897170210836) (lf 100065759780918) (lf 100065759780918))) (node (node (lf 11208532131) (lf 1035953265466703900) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 8412697187890150195264) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 1130531060557086752) (lf 2023651) (lf 2023651)) (node (lf 1138746) (lf 7674701306558673305632) (lf 1138746) (lf 1138746))) (node (node (lf 3288703019) (lf 1008905279020417076) (lf 3288703019) (lf 3288703019)) (node (lf 14295916691) (lf 1008918475173527628) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 1130531062570352702) (lf 3293443) (lf 3293443)) (lf 100065759117340)))) (node (node (node (node (lf 1335429) (lf 1116987275789402156) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 9150485879449511854132) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269653250196) (lf 1008922871877861460) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3522845) (lf 134706147213400) (lf 3522845) (lf 3522845))) (node (node (lf 1695889) (lf 1008922874964869204) (lf 1695889) (lf 1695889)) (node (lf 34638576050203) (lf 112162400469046) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 1103458883646619656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539291) (lf 936823495189987336) (lf 3539291) (lf 3539291))) (node (node (lf 720660063086346376) (lf 918839882200645660) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 117111747289221) (lf 15033172026) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608659657) (lf 1130494776001740822) (lf 128108608659657) (lf 128108608659657)) (node (lf 100064618266652) (lf 7010555462912068419604) (lf 100064618266652) (lf 100064618266652))) (node (node (lf 99517413499013) (lf 105564659515436) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912724082829) (lf 1116998269160849472) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800663) (lf 1103478676869480486) (lf 8523800663) (lf 8523800663)) (node (lf 1117002667811340360) (lf 1071946878650351652) (lf 1117002667811340360) (lf 1117002667811340360)))) (node (node (node (lf 4630585349) (lf 100065759150134) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 9150548929844295155764) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 9150566962934502342742) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326257) (lf 7231790284410349322248) (lf 3326257) (lf 3326257))) (node (node (lf 14027202705) (lf 1035951069798908000) (lf 14027202705) (lf 14027202705)) (node (lf 8523341883) (lf 1008906380545622070) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564843680) (lf 1130507969201946632) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309935) (lf 7674512144379207122956) (lf 3309935) (lf 3309935))) (node (node (lf 270363) (lf 1117002666804314140) (lf 270363) (lf 270363)) (node (lf 5436416069) (lf 7822320312737077985344) (lf 5436416069) (lf 5436416069)) (node (lf 13355938164155175485482) (lf 1103478676064174106) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 1116987274916986924) (lf 855766398478565398) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 11208532105) (lf 9150548925446248644652) (lf 11208532105) (lf 11208532105)) (node (lf 16040845519) (lf 963880279876485192) (lf 16040845519) (lf 16040845519)) (node (lf 17249018103) (lf 1130507971483648042) (lf 17249018103) (lf 17249018103)) (node (lf 1008923973335646294) (lf 909831584239665214) (lf 1008923973335646294) (lf 1008923973335646294)))) (node (node (node (lf 7231862348606289805445) (lf 10201579578) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 169328347742228) (lf 126455917625396) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066907) (lf 9150593986731289870426) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375425) (lf 7674539163777948139528) (lf 3375425) (lf 3375425))) (node (node (lf 46732801187861) (lf 819754091852234780) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953559201) (lf 1026926274868150330) (lf 12953559201) (lf 12953559201)) (node (lf 57731139018789) (lf 1103469879031496716) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359103) (lf 6494019602851450667020) (lf 3359103) (lf 3359103))) (node (node (lf 123708011454617) (lf 1008923970718318620) (lf 123708011454617) (lf 123708011454617)) (node (lf 57730333745161) (lf 7896161332227578953792) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407076245678) (lf 1103478676466827296) (lf 131407076245678) (lf 131407076245678)) (node (lf 1008906381149601846) (lf 7010528444612839030810) (lf 1008906381149601846) (lf 1008906381149601846))) (node (node (lf 58827831877675) (lf 7822239241346715402292) (lf 58827831877675) (lf 58827831877675)) (node (lf 941365585509941392) (lf 116561923440716) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884563640382) (lf 138000521166896) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 1117018060974129252) (lf 1071967769371279434) (lf 1117018060974129252) (lf 1117018060974129252)))) (node (node (node (lf 1400971) (lf 1008916277895102536) (lf 1400971) (lf 1400971)) (node (lf 1581239) (lf 1116992771199549494) (lf 1581239) (lf 1581239)) (node (lf 6510338135) (lf 123153758896224) (lf 6510338135) (lf 6510338135)) (node (lf 3244363) (lf 747672310840082440) (lf 3244363) (lf 3244363))) (node (node (lf 118209782145171) (lf 981884780365135900) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042054213) (lf 13690830906) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 1103464382010146836) (lf 131407277777063) (lf 131407277777063)) (node (lf 105563317919808) (lf 5903651739295679725588) (lf 105563317919808) (lf 105563317919808))) (node (node (lf 11476983971) (lf 125352782102556) (lf 11476983971) (lf 11476983971)) (node (lf 1486246157188948034) (lf 8412724209487914467392) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 2056403) (lf 1103475378200330276) (lf 2056403) (lf 2056403)) (node (lf 918839886160166976) (lf 882793493800976416) (lf 918839886160166976) (lf 918839886160166976))) (node (node (lf 3288703013) (lf 7379562419573154644020) (lf 3288703013) (lf 3288703013)) (node (lf 14698569923) (lf 1035940071595622476) (lf 14698569923) (lf 14698569923)) (node (lf 3449251) (lf 1103509465208782916) (lf 3449251) (lf 3449251)) (lf 116558433779740)))) (node (node (node (node (lf 1597575) (lf 864790094702706740) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 112162266251316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 125358553464916) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162407) (lf 5460866824533992112136) (lf 3162407) (lf 3162407))) (node (node (lf 1695879) (lf 116558434123860) (lf 1695879) (lf 1695879)) (node (lf 1414162721943142426) (lf 116560447045686) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457250336) (lf 1130488177992351752) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490145) (lf 1071931485487562760) (lf 3490145) (lf 3490145))) (node (node (lf 6107389979) (lf 1008911876090232860) (lf 6107389979) (lf 6107389979)) (node (lf 7822338331541218279556) (lf 125352782102586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899593) (lf 1103486372377247766) (lf 136904835899593) (lf 136904835899593)) (node (lf 117656804573212) (lf 909808494495481876) (lf 117656804573212) (lf 117656804573212))) (node (node (lf 1368103) (lf 109962706092076) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 112163608428616) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130791) (lf 1103489671985922086) (lf 16712130791) (lf 16712130791)) (node (lf 13691347020) (lf 882796792335859750) (lf 13691347020) (lf 13691347020)))) (node (node (node (lf 4630683653) (lf 1035927980054724662) (lf 4630683653) (lf 4630683653)) (node (lf 3959873587) (lf 119858847760436) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 9150593984532266614870) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506485) (lf 5682272789415183171592) (lf 3506485) (lf 3506485))) (node (node (lf 1812111379) (lf 123155503890528) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550638) (lf 126456051843126) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181492323) (lf 1103496267042521096) (lf 7181492323) (lf 7181492323)) (node (lf 3424627) (lf 8781316788803793485836) (lf 3424627) (lf 3424627))) (node (node (lf 221207) (lf 1026932871938015260) (lf 221207) (lf 221207)) (node (lf 5973352521) (lf 109964048269376) (lf 5973352521) (lf 5973352521)) (node (lf 827469) (lf 1130514567479771162) (lf 827469) (lf 827469)) (node (lf 963869285364187188) (lf 909809594007109654) (lf 963869285364187188) (lf 963869285364187188))) (node (node (lf 15637815463) (lf 9150593961442522431532) (lf 15637815463) (lf 15637815463)) (node (lf 184723389907016) (lf 9150593976835685220424) (lf 184723389907016) (lf 184723389907016)) (node (lf 2056411) (lf 1130525563669954602) (lf 2056411) (lf 2056411)) (node (lf 1117010364392734806) (lf 999903577189843006) (lf 1117010364392734806) (lf 1117010364392734806)))) (node (node (node (lf 1122313) (lf 981890282084319296) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 1116991672091082804) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 14630600794) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522881) (lf 7231844327605877866504) (lf 3522881) (lf 3522881))) (node (node (lf 117110136316053) (lf 918833285130780700) (lf 117110136316053) (lf 117110136316053)) (node (lf 1597507) (lf 1116998268757737530) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 1103473177566429196) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506559) (lf 7010555458514021908492) (lf 3506559) (lf 3506559))) (node (node (lf 123158188531864) (lf 1008926169741606940) (lf 123158188531864) (lf 123158188531864)) (node (lf 128106595131529) (lf 954868681233039424) (lf 128106595131529) (lf 128106595131529)) (node (lf 679987) (lf 1103489671583268896) (lf 679987) (lf 679987)) (node (lf 100064618856502) (lf 8191210137324945391642) (lf 100064618856502) (lf 100064618856502))) (node (node (lf 96218878664867) (lf 100067638165556) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728595) (lf 117661435084876) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 1103489673596534846) (lf 17248821441) (lf 17248821441)) (node (lf 1117019160485757030) (lf 1044957166320730200) (lf 1117019160485757030) (lf 1117019160485757030)))) (node (node (node (lf 1206988891270258692) (lf 13423018056) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 2039991) (lf 7822284278442500816950) (lf 2039991) (lf 2039991)) (node (lf 123710025195735) (lf 126459138850916) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244369) (lf 7231916385199915925512) (lf 3244369) (lf 3244369))) (node (node (lf 963870386017198214) (lf 12214255644) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 117111478853827) (lf 1026937269984591930) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870068535266394278) (lf 1103478675661520916) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 116558434230356) (lf 7010456383720266088468) (lf 116558434230356) (lf 116558434230356))) (node (node (lf 1351717) (lf 136347495776284) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1026926275271098432) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 1130507971080994852) (lf 1728691) (lf 1728691)) (node (lf 981890281211904064) (lf 936836689329520672) (lf 981890281211904064) (lf 981890281211904064))) (node (node (lf 103915728511117) (lf 8265006135112823734324) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369429) (lf 112158642618444) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178761) (lf 138002265997386) (lf 3178761) (lf 3178761)) (lf 125354526933020)))) (node (node (node (node (lf 1335443) (lf 963869286505037876) (lf 1335443) (lf 1335443)) (node (lf 20401496108) (lf 8265096207105371308084) (lf 20401496108) (lf 20401496108)) (node (lf 135254830145746) (lf 9150621005030519259220) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326247) (lf 6051162634893771505672) (lf 3326247) (lf 3326247))) (node (node (lf 10805715085) (lf 1117010365533585494) (lf 10805715085) (lf 10805715085)) (node (lf 105565801316524) (lf 117659958689846) (lf 105565801316524) (lf 105565801316524)) (node (lf 141302345490641) (lf 1130493675550572552) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457383) (lf 5903624713299868942348) (lf 3457383) (lf 3457383))) (node (node (lf 119857170497674) (lf 12885426204) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412670172896167501956) (lf 126452293746746) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1117020816129425608) (lf 1130531059885998102) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 136348502523932) (lf 1071938082557329428) (lf 136348502523932) (lf 136348502523932))) (node (node (lf 1324114369164140578) (lf 112161729380396) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 990906280989769868) (lf 116561655005256) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577781943) (lf 134701315194918) (lf 16577781943) (lf 16577781943)) (node (lf 963886877550231636) (lf 8560289140584953397286) (lf 963886877550231636) (lf 963886877550231636)))) (node (node (node (lf 11074084997) (lf 109961363914810) (lf 11074084997) (lf 11074084997)) (node (lf 12282388643) (lf 8486511179185817124916) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1035945570495938646) (lf 1794139) (lf 1794139)) (node (lf 3424567) (lf 7231799291609604079624) (lf 3424567) (lf 3424567))) (node (node (lf 14161191059) (lf 15436284006) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 136351656640566) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1130525561388253192) (lf 15504007363) (lf 15504007363)) (node (lf 3424633) (lf 693631314334793740) (lf 3424633) (lf 3424633))) (node (node (lf 778263) (lf 112158642372636) (lf 778263) (lf 778263)) (node (lf 5973286921) (lf 7896125303430559924288) (lf 5973286921) (lf 5973286921)) (node (lf 69826438324327) (lf 1103509462390210586) (lf 69826438324327) (lf 69826438324327)) (node (lf 1116991672695062580) (lf 1044917583902081046) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 1450149) (lf 126455380754476) (lf 1450149) (lf 1450149)) (node (lf 123709085573325) (lf 9150611991234194735176) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105589) (lf 1103486374122078256) (lf 2105589) (lf 2105589)) (node (lf 1117012563415990362) (lf 8781695118660283990078) (lf 1117012563415990362) (lf 1117012563415990362)))) (node (node (node (lf 17717329929) (lf 105563317682240) (lf 17717329929) (lf 17717329929)) (node (lf 12282388631) (lf 954863182198292534) (lf 12282388631) (lf 12282388631)) (node (lf 14832853197) (lf 1026943867457142880) (lf 14832853197) (lf 14832853197)) (node (lf 3162439) (lf 8191075019440519381000) (lf 3162439) (lf 3162439))) (node (node (lf 954862087250813074) (lf 1026919677798285340) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 13624713411) (lf 1026930672914726970) (lf 13624713411) (lf 13624713411)) (node (lf 1099005867796758692) (lf 1130500272888872972) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 94568201642028) (lf 8781505939988143390732) (lf 94568201642028) (lf 94568201642028))) (node (node (lf 2617548835) (lf 1026943867054456860) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249731208) (lf 8265105220901695832128) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007267) (lf 1130517866417356832) (lf 2007267) (lf 2007267)) (node (lf 112159514787898) (lf 738678305724858400) (lf 112159514787898) (lf 112159514787898))) (node (node (lf 95668988559498) (lf 900818886352912436) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107619411) (lf 8412724216084984234060) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 134702925807678) (lf 3195139) (lf 3195139)) (lf 16644104312))) (node (node (node (lf 112711552835717) (lf 963882480644571212) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482905) (lf 8486367065097252634678) (lf 1482905) (lf 1482905)) (node (lf 1008928926708973774) (lf 15301853284) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3424597) (lf 855758701897170952) (lf 3424597) (lf 3424597))) (node (node (lf 10268893333) (lf 109955995090972) (lf 10268893333) (lf 10268893333)) (node (lf 125908377182403) (lf 117654858416186) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 134700107235348) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 123155503964256) (lf 720657310145576980) (lf 123155503964256) (lf 123155503964256))) (node (node (lf 11611185315) (lf 98967589650476) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 126456722931776) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 1130514568150859812) (lf 2007253) (lf 2007253)) (node (lf 12886007872) (lf 1071944679627096096) (lf 12886007872) (lf 12886007872))) (node (node (lf 846773498580123788) (lf 9150449850652492824628) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531270608053633044) (lf 8265105231896812109908) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 134704133767248) (lf 3326217) (lf 3326217)) (lf 136349643374620))))))
set_option maxRecDepth 524288 in
private def p25727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3484849821d03c634340988d468bdb3484844852d218a17b408f9093026e08740f190cf038641e469450cf8ada159427b8c8109ca41e46a04d479ace070c6a3421d82c60872866c28504ea0aca6b3c56d0aca13dc82b8d66a13341542d45089a18a422483a909902623532865c15f0335426684182c9011a0acc13a8152a113426c844907921314226844806b218a08340ef9083003e41ac864c131026e3492862c5ed1a42426c08f9093218a3444037820d03be420c00f8d0b20d604bc68350c58a5a058c68f81c31a1a078c851c1d30c46429c10f4d1f8ada159427b8d1f20af13946404107807a041a405c02b00b117b66909093023e426c8628d8d0a5a16f415090c91a960b24159827504ee09ac2f681c303f635b40f1880a8c67415c2d445ed8ada15942ae84f71b4e32045908c8914a2428c2818233058231e432884db0bda05dc3198248a193424c84d81311a1d431e13a88c0a18b343c037820d03be007c861d06b026e34aa84dd0b5213543062748d98a137426c8598d212126430486190c503aa14fc86346038d96180a863c5b718b6045c59441d5a12634842718da7212616dc08f90c7043e189c2ee81d518ad431e0f181c31ad9431684d84e91a41430e2748d2a83ab188408b81d4843b074c31086230bba1784313861920e6095c15982bb0439430684d8d21212613a46c650bf8d96188a84ec06b0146020266fccdf1901426e84e90930aca15b427f90b3023e426c6958d910c2e17743138daca137424c2b2856d09fe426a84ed0b5212615942b684ff2166427285ec1ed043d42ee035803b0101426e2db909aa17300a42f4805d033617dc0028dcb8bba197c1924379874a0de22f4c6170c3a17742f485f70cca372a85ac20d20f942762db8d2d213731546e7c1171635372e84e805c8cc71ae43314dc78c3a1a443324dad99022c6c0e7821e9b23058c0cd4d5189d20b74195437980d616dc1bc4cdf839e2c6a08fccdf00d6424c6c88d211a2a36b484680992136058c85b90b31a6216dc30e85e90cca047c09d8d511ba23ff46e78dca9a2b08348464cdf9a42424c6c8908919be41d46d690b50572024408f8d512136058c2db90b31a6204ec2748dd103363ff46e38dca823f04bc0988d31023e345285bc4e9033542d68498d21216a372c2db909b216634c409d812f1ba23ff46a850b59b22422483a8dad02c6095c0cc8cdf213642cc698813b1b8e3742859c06d023d371e30e85e90cca18642f0866d1b9e0eac6e3852d07060b741b64dcf8b6e121c2088dcf066e42c62748328a13741e484d50af937e270429f89c6a15b01dc855c21b2153180c853c6cb0c51429603883a50135428e5c68b850a7e2dfa316c5e90c59428684f8d3d027e341a84fc1370276346a84ec0030649426e69881371a29426669681371a2141c603590709af735ec19a8c9ea12f095c15d9090a12b405c10d50938422098415c507fa0fe185a848c21b202e0662847c6c90c2d423615c826f0569422e10382c7056942262de81ff040601bc106816903bd421e364865e8597081c16582b4a10b185c01685dd0bee0162841c2c90569420605c80f0a0ff1b242fb507580de41d283ec26305710de61c78378a02701c4809507b8bd21872354c6cd0d51047e2db811ea0eb08340ed4d21a0ea35a483c8d43026e348413182c9056541e62db907780da047283ac5b7025e04c46a18d2100da047a839c1630331047e060811ea0e3010c040506f811a0ae2836c5850b9e3fb42d3506b8b6e41a6036811e9fe316147f846418afe0c0423284068be717cc320503da07a190a833c3fd0d0216ac2f8c5f10d8917d62fa86cea0cb0a4c2ab8446a0c70e2424b50618b0e141c2d3505f822a04a282ec681046617c431b824aa0b7032c08750598b0a174281ad0350c85415e12590558d7a414e3668632a0a31af42d545ef8d7e17bc32982be8beb17d435d85aaa09f155c125504d8b0a16aa825c5f50c9d41261ed8446a08f16442e850458bea193c160504385820974327863b8da218ea820c14b058118d631a82c10bde194a81fc6cf207b1b44318503b8462092a81cc06706c51ade35b85588cff1b0433f50378cf61a1e3688686a06b1b4435d50338bde18fc12e50318c1640be3608634a05b007c01084c2a057082c0ec43d589261afc360869487970f2c04783d489b315f426c50298856409e1ec83faa04b03ec811c0b901b540865fc850317e1407e80f83391d1d407e19b833d1d214076000901b8336406610f90178c2e1b2431350158536172a083c051014a041c034416d8126025c012416b82d605b42bc501387560df2808c0a50202054a807c3af01350fce05f83f2a01b118c1cf500b88c60e8a804c08b02b1401e25083a707a540161da865f0d9219d2213c4270ad21082801c4a7094a172a800c49f093a172a65fccb5088632fa7ffc5810316137a7fcc07105be3fe27fec4a1074e120a7fdc05101520d540344ff987160e941ba469d8d9a1a727fbc56f0ac23fd623185ca9fe70f041e4809a9fe316a47f7c5cf1fdb1aec7f5c6d10d9d046e064811a9fd33fa4608842d18693fa6218843718013f9e2c585aa9fcb0f941f380249fc73f8c29a818b14a13f8e0c4818b12fd3f8611b82a305213f7e0b7820b03553f761ef844496bf2d7c218843316692d7e598843b16bd) (q (ReplayFast.packedGroup 6 0x334609c813b1bc5178666885e102723624674812f023e352e2db8d4a99d3334467481391b1216dc097854b042a352e6ee8ffd1aa933462db8d8919d2120c2448487082204e419d8d4b1bd233426a5c33b0b6e362467484830912121c2088139163233466d981171bce353258cc33b0a9608541078daf1b2a058c4ea832305ae0b746ce8dda93ab1994348861d13aa066a2f0c1b30bc1241e13382b88cbf13846a645e1827236246a5812f0bc2197c6ad8d55040e357a32fc5b71ffa0b2c6ee45e1827233a45c48db31a9636242f08113022e04bc32f86c90c020d9c58c8cd1005201e41b489068bc316dc24384111ad20b5c16e8d9d218217841944d9d8b6e0df6038837c9ad316dc243841106460cac19f84e91b41352e09c8ce9171236cc6b484e91b2a0b2c0978d4a9ad333a46c485b7090e104424184890676353619486758cbe1b2433a83b899d304e46c483af1b660eac6a68ce92126376c29681171641353609c8ce90d7e424c6d74ce99b120ebc09c8db30ada159427f81171bce2c6a575caed15e614fc5754b198b6e15b42b28b8909fe33a47fe8d5b1ad2352c2968b1899d337d4703852d1b3933462db8ce91ffa35346868cd099d333a46868db49b3b15b42b28dbb1b3937b619f83351bd937de1d78de98426152a6f3cb290a7e2c826e0c52d051e2c826ddc4ff163313a458c4d0d840a34326c4c13b0272378c6c4908b023d360e016805c9abf360c1658d5e9b0701c42db83a5015e360c1be4db39a4237a26d8c533076d36b6014807a9b4f01741bc86249b1304ec6c482150272378a6ccc2dd1b1b0cec1924d89827604e46f1907d213d22f683988bd0bd1360e00b809a9aff0eb42a54d7b842a152a6b8c20f0a95336e08e8cdb1a8535b6296836e9acf042406e46b58d9a1ad42ac4d47805a086c02c8d1586f218aa277c2bd04450776277854e82d305a40ee465d8d721972333c64d0ccd343603581f303b52e26104854a8d7f01bc35f41f18e560b0a0eec06f03e207725bbcab7055a3212592c3790c092b4e1ef8469088d2a062348c6494d70a9c15f48c38da6191636686448e57186c32946bf82de082c0ef45e78d22179a2f8c5f10d011a262c285a88cfb1b343444643a08a190a30dc6c10d7d1576366867c858f08cc125411d858e157430d872b0239186e30d8d3316ee230c15d8a8114d62c92461c61b1a662ddc569828516420abc4614b778c3634cc137827516422ddc1578b8896ef0a9c4614ad395022b4a395c5bd00de01ac0ff872a9387027c0a94983826634ca30dc55d20f2186c698455d858e157486688c08abb2c842ae8d3316ee0a9c645455d964215c42b290b3036609a42ae8a810452270c156898295032a0415182ad17112a0655e82a7150115762b6855d037e071c26d90b30ae215940d982691aee379c5bb8d0d099a2ac2686cb21043208dc686829296ef2ddc5c24d0d857e412c3214b7784522702535c2ab14d50b1e1638b2093f7415412449d589c21512413c58f08da1742163c2c71a164232163c2c713f62ddc32186d10c9e209c6e081bf1aee0afc4ea4827858e27ec69981e1104e36bc5bb86430da218c40f18d0d1a2308cc12442c7a0f20b1a413c06d1a210b1e11b825713f62ddc32186d10c6207846999075056634b4866827b058e34c40f18249104d34460ee801f20d52dde68889fb855e322a4eac55d0ada071c26d89fb15022ac40bc89d493f709bc13589fb02f22dda688c293046e08cc686cd0d1a1f41e4699411d8b6e0472686cd0b056a2756137827b13a9342e10a8207023d341e11b82ad0525337e04f90708d9f1b44367905899b734b42968d36997f32fc64b4cd5875e152a4dec3a9013522f627085468c43027485d461b8c360854846461b8432047a2f2c2330bc9185e8648d07025e342a2fdc6c90c4117b635c861a86f31ae42fd411fa12616dc84d85ed023e366468780710262352c841809906fa0084861411fa1363484849856d0aca047c0e184f702ee16dc15084e906f242bc0c28c551636293c11981170bcb092481e82928bbb1b44321437989d234548668cdf1a2204c46a69083059207560468152823f17b408f90931a4216f42b6856503aa13dc1bc8d891a2a13940fd8d7119be42ba1bcc56d0aba136c0e585bd06f234540fd8071215e078c0f68cdb1b7613a404e803b18ee021426783911b610de60af90c1203607840f190751b6507560e481d50bda3484849856d0aca13fc2ee8d7f193e13a41bc8d8306762f0428d853118ed0de664f85b706f23fe466a8d7b2171178619f8df68bbb348486681d50bba14fc46345dd82be424c2b2856d09fe066c30b85dd0c4e421408f821f1b5a078483a8ca6843b00b402c41d5a126047c2f688bd0bca07342b282b304ae34842de85b70ada178403884ff1a8e343410e81c3210607ec6b6809903c60df44de802103aa41ac6954d47a12615942b68d2109fe351a2f0c56d0aca36640b190730c32178431181d303c635fc0e184f720ae37ea2f2c2b304ae348415a820d1b1a13a40ce861b0bca1ab42a04d1f841a0ad245ecd1f212634842b6856509fe22f46c6820d04de0ae245ed0cd09d222f26a3c4e91901347e84d90931a4215b42b282c9043a13dc6868d1f0262359a686cda709c6320210ed09b2126087468781311a95087608f81c32136) (ReplayFast.packedGroup 6 0x3786035809f0135377622f84589bb7011c0414d0d815a34326e8c2dd068237020aec0ad02b9373e09380769b8f00bc1a4805a9b830c946ddc65f00b536de0608b889b6b11f41f48452889f030408c411b889e046a6d9c4e30a8112be25785c1095536be07f80f09b4702ec08c46cb83c61b2a6d0c5f700b5365680181569b13130c2bc4d7f87c2101a6bbc53b00f135b60af821d20fe06626b4c4a102b5357e33c83b89ab703fc06d4d5580a6026a6a6c09907991ae60b081d30d7205f26a5c3e10c81350e16c83229a7b02e407c4cc780a6331a69dc19b000a0c9269cc3af1a1d34de10a900e9a6b08cc1484d3388ca1022698c08d056934b60a1810e9a57008c18c4d2982c6423c0cc82570561349683f90729a430de402d4d1b8b0215ec1464d0f842a1532686c4a102b133a605f8640808b011404f81f901012dde15d82b08da30de402c46cd88260c8a365c16121451b2617182e10af11b0610a82b68d73184c31246b7806607b485646b382be07b40cc908f0c4e086c15d90108d630674357cdc706491aae280901e8d4f15ec5bb46a582062c62351c6c10d6d18fe360863e8c131b3430445e38d72178a34cc6b90d45184e35c86128bb71b242ed466b8d921aaa32cc6c90cd5195e32c86568c97196432546398cb218e2307c6590c1d1a5e34c86968d1b1a6434646818d321a02306c6990c191a7e358869e8cd31ac433445598da21562326c64d0d4d1a1632686848cf3193433c46918d221aba32dc6910d49185634886148bbf1b2c2ef46118d96196a2f5c6cb0c2115663598558800f17ac00345e38bc6001a2efc5df000d176e2ed800699c701bc8154cdb815a401a1bac07106e90216035808489b715f426d42558b0209521bbc07106ed0dee038837a835701540d541df80de077a0ecc06f03b116d62bd85b4881315fc20444558b6e115222bc5b708ad11662db845888a716dc22940f180a603c207bc05301ed03e602980f880d30144034408380d6020a040c06b0101021e035808681eb014c07a40f380a603ca26fc57d09bd13762be84dc881f15fc207440b8afe102a203c57f080d10362bf840c823701b408d411980da046245ec3671179334602a8fde9977017465d4cb580ba32d2655c05d1955328e02e8ca2993f017464f4c9b80ba326a64ac05d1929325e02e8c96998701746614cc7842a26f265fc053020603c2657c05301f64202653c395079d2e26029810101e10b4e16985ca96ef16642da4623a14e188a4eac15f03da40640cc4221857a08824c1c483090a0fa422c4907815a0f3a339c64d0ce522f684582ae8c3b07b401980768bcf001c2f3861c8c2f008418e42afa0f20aba2f0c0bb00490abe02e82af0bc206e464b45e1855e01742f082af0372260c1478907055e1afc45e89d5035a017465585bd0b6e327c0fd86169633015413280f093ab01746fb8cbe917b017465a88bd198d260e15786bf00ba06e4653490783660aba33ac023063917860dc8cae855f19d46998d37120e17844c18d431a56017464b856d0aca072427b8d4109ca0aba4c1cd2b0b6e0ebc69d848708223ff469c805d192e07044ea8d288bc319d42f08d32920f19d44c18d248ceb04e46ed8907163236cc6ca856d0aca13fc33a84e91b9d2c660a18d9500ba32bc6688d4b1bc22c640e08d76963316dc1d78487082227560af82dd066e27524c3c0411ff5241e09c812f1aa922f602e8dc1194d19b65bb8b1a8c2f078c4c342cb9b8e066a0edc0af02bb0e9c04d411d8b6e15942b78b1880bb017408e82110572099c0ae82cb20f2185a0aec1db20f2017408e82110572099c35f90a11bee22f208ec11d02ba076e02e811f00ba08546bf415da0f2047402e81db1a5634c4336806f20ea08340ef81e1056a0ae40ae90968cdb076c69b805d117a34b410a82b904ae41cc30e854b0a8e1a441d484e10cca366469c411da11601760ed8d0f0b6e04740ed85e10756121c6ce8b8908220b5c16f90b31a6a37b4017866d00b9047608e89070d7e41e445e4907823a41e42b2856d09fe076c6a18d2b09d20abe58d82af19090476483907903b634dc0ed8d711a5a14a408e4b8983b616dc2b2856f0bc22c66212848693ab2754191490783b60ebc2f048bd83b6336a336c3230cbf421c2fb45e1827a050468d90b31a790e0e0a984ac83b70e0c2f0811f0bc208540ed813b0cda152a2f0c1db027204bc6a58cd083b717842b68565117a076c8498d2109fe19d20edc8bd03b60cec2f085b7027233446d98487090619d420884890cbd22f60ed8d7b03b637a42db813919a2121c2088b1883b717842db81db0d7e22f4849813919a236cc6d783ab1bb614b462b48bd83b602641d78cd1120e427a0edc5e10ada15940ed84ff027236cc33ac5b718b6315c29f8c5483b7026419d8383075e04ec6688da31ba20ad415c82bb04ae076c45e8db683b7026404981df03b605740f090908cdb0ebc1d48e02870706cc84581390bc20e0c5c48db31b2a16dc2b685650ce90e0e1c181391bba36542f085b70ada15941d484ff0cda36ca33ac4ff0cdb13a462a43838272365466885b70706121c2418b890822122419d867519c50e0e2f083af075636cc6ed84e905ba36641c186618cc21b2c3364ce3867633a21c1cd6d06d636bc1c18d0d19c533a6191832905ae0b746ce90c11bf9))) (q (q (ReplayFast.packedGroup 6 0x3cee02981728dcf0a1c02a8f3b1f36014c79e8095051609dc3738259056e3eda79dd0fb00a6440c79d828b21fe0cfc37986ff08521bd404b808b00a214741b0830107a1440e20c90faa1ff014c0288e930832391a87dc053084e43e614586f8a1ef025c0298485090616647edc3e908493e86009800901b93e7e7ed8f9f09c63e827edc4e709d23f6a879c54b09f943be1559047057e43b632b86d8a087414c1254695a05e1a52380c7010de60c8437c501580aa12e427d4f858a320c6a7a7c09701160f4a2f4c5e90335348609b813920851a462b9857702e919be16c833106450ed61da8d210ced00ee01d809d00d1197632e866e8ce30db42a086910ce13d36045808905be012c01240fb81f603ca7a5c04b06c60c626dac43f022a41dc727437188be0dc46da4f498626012426e4f458a662a3a7a1cbf50a762702790c53317e13c3e05684ac979f14cc5e74f0b8a66221277ecefd0c913c2641287f7019e2242782c05300a2053c08746e38db61bd406786e29e03014c079801901353bf634684469df70f8477ac5a10af13bce2eb90148f9b15442a987cc9de30f8c25084551b464222775c5850b4d1dce25c8772861708f4069825485f30be418580248c2f003430b4ee985560b02772c06b00de06441004ecf860e0d823b9c50f09b11d66049808900e201ac87c471b878612c2381c51506c11bf635e9053058d1b860a1812885a30b443b982850dc11bde12586e58c721b1c2d542d185a21b92376c59d08491b9614286ec85a7118482542d184f60a1477287110112006400580db0e060b4416482cf02aa1c6c37b86fd1dd21b942bf846105a51bf600c800b01b601ac08a828f0dfa3aa40f28f0e8def0b2416886e90032002c06d806b00de01b43ac81151d9e1bf475281ed0ded1bf637287450df91bde37b8f0b1e0209640d68f048eb33aec7908f4d1e9e09640f68f4b035a3d22381c2850dba0064142800b04f6036c3ac81cf0e053ba6035806d1d3a07940f48ef5037e3bc2773c2ad1fe13b3e035806f1d9e04947844ed783d2078c76b4ec78d7a414c6884ec19d8e07947c2475980de1d647608123024a3bea760c75900d601bc75281211d813b96048807105720aba761c50109b53af61ed83fc8e8b01c4036845d0e891bde75e8ec305923baa372c6dd0dca033c37b4ec39dca3a6c0918ee69d7b3ba41478ee48f9b0ff43ddc24b0ecf18e434141ff80d601bc0ff474587c6116238cc06b00de0802388d0ff0e8a1c4400c80f101220ac438c828b0e411d3614e874c8e33040c38c47458ece43fc3a24773853601ac03787ba8e231c44396475980d601bc0368ebb1e86049c77947458ee61d6415387448e231c44037806b0b9208040df81fe8e3714d438d472d8fb214d439647bb845207fa3d0c7cd0a621f623a6c18504011c6607f806b00da1c5676190ee8e23006407c90f30ece024487b87110e321c5415c874c8be7162c2f9474d803203e4879874d209603c43dd806b1d7a3b0c0a787a11db73c4c0928eda9d8743b477e81251d853af6035806d1eaa3bdc75e87a1024e053c7a247158ece1c643a6858b046e039c048806b05621ddc15190f104ba43b414986450c791c4600c80f921ee412c3b3809100d601b487f82b10e2a1c443a281150eb20a9c77b8ebd024e32fc7a247158e2a1dce15190fa8e2b039c38a8115046e01ac03682931dee3af432481270d1a43c43b983db088e11d43c247158b1608dc38a871307b60a8c12e863d0c8a1ad47f085270e35440681986d4a1df43bc7a250ff80320a1407845f384ba16ac2f986c68533160414c50fd9e8e049c75f50fb855a1e1287cc3d3073d43de00c8daea1eb11ac22350f380e201b43e1c3e908b11eee15687c28f431e8421b87baa1e3162c11b82a3208543be77b81271d7943b609081231d511d8e0928ec48ebf1d7c29b87628d2703b40b9c3e1084905c60b881730af1198633e869309290dbe16e832b0cc20dba875c0af07a143a60af85da82f7057c0bd50e78b1a173a872c0ab013500fe01f8068a1c714245e050e18a7231fa86fc5070a062ef286ecc7d0a722712367c6cf0d75436e02984268d0b37dc7f346738d0a17fa003c673000d4366056809f1d5d435e16481d5056d1b463688604a1ab2c9403b50d380de083404d45df85b6177c2fc50d1809a0092867c4bf219b167c2bc50c9811e02342a546238436188c0e850c582c2078c0e950c389c60c92860c0c101f142ee10682b0a17340bc32950b387b210a41fe50af8d2e1b5a853c461080d03961f4845481bf039400680dea1470ba41fd50a1880e427e2b984d8a1370f8c320509787c6101a849c0a307a10c7e28c85b4862b0c54008831e810b028c0425091808e0e4416f8316a11b15d426e508b88d61252844c45d07c61022842c3d90aba0fea14ac2a70529420e0c88254a1030c34206507d8426153a83ac30720d70f842055067860e103a82bc23105560972825c3e108110a6614c85caa08b0c3426e502b8c8e407e81782c6a03710b483350118aba11b4807c6930925401e2d080ed08453fee18384d89fbf12f4012436580ce0d92703c6930d2a157430d83fd0aa216aa6fecdfd0495380e25e84bb004937f62a985aa9bf715f42e54df78e560b026fac0cf025537b62ee86069bd308cc14b4de78c3616aa6f1c3db0895) (ReplayFast.packedGroup 6 0xf3423283930762020423390db00a6014400980091f42038c141827d09561b4420d8e45066a3cd2368c7af0f3e1c5c3db87751c0e052c24d44ab865a1e24251879e893b017404086df08ce12ac78d90db065a014424e8789067e0cdc20983310f3e1014743449d80a61c9c24e44ab8026002425784611acd0176040805300a2017436f88bd095604fc72244ab88ce436c1968051066e104c25590fb0f5e042436844aba1b612ac08486f8917b014c19f8727867604fc79c405d8102119c1968053196a01748878335067e22f470e8eed0e4e400c09a8f249c3b020420d84671c3932d6040846700a6014465a8e450836387686d87b4996b020423390db08261ed2398c57309b91c9e2e1873109591c0604b808b07a60b3e2eb85cb059e12b236fce2900a238c2368c48d1cb5076602881d88d2b0cd41a0833f1f8d046e19f811a893b119c86d805300a239747478e45091e106c3d741d983b20cdc19e833f1d21076608d80510d563a5208dc33b06823f4a040c32d0e021a5408d833b066a0cfc04087271f8a12747e0408182361c0434a81d90da2020439884b081031c0434a811b0da20cfc19a80530e6202047b781311e6909467be81311e7d0206380869502360cfc368873100a602047928053067e368c0978f2281031c04398811b0dbe02041ca81e11969020608d86df0102387412885390f950946380801300120c3412880e29c3b0cb404b808b079e32d619f837f093e04c4762449f8052127a368c32d066a0cfc45e81d90da122f687f8dea8da301742e546938b421a4a253c0950561128e219842b0f51127e3688dac83b3014c19d833f023a3f4479e84a702623dea08ec0530946127c7bb81311e71046e34a87010236014465a811d065a387465c8e8f065e3a2439388bd00a2014c72284a303b138760288cb5023a0cb402983370662390c7438e1d094604c472d4e258d9e1a2270ec72700a232dc45ec4b10b961cc608480130012094406d4727802e0024202872588c60c5a08dc32d012e022c08d83ce8dbf0cb471542cd86623a2a08dc695196a12840298051023639140ecc1311cb9020604580090101046e3808695196a0764166811b023a127404a805100260024198833d1cce3a2c0e38e772002094436f8ef31b46036c726827502720ac473d46df8116014400486df03da020471246df80a21b7c14282751d261cc43938725055639ea166c05119720b161988cb084a70cf465c411b8386094c02880130012038c853811b058a0cc419e8e8a858b014c0288e45026e39420ecc7010d2a32d40ec84a11b4601441628e5d025e3942162c051067a39840978e52823b025c029811c83b30cb487f839506fe1a543808cb5094201440e1910503b222f480082c5059a368c73a81391c9522f602888bd1955076615d81d900a2014c70e90ab1c7604c472a50ab806642ac03d4e1d80a2014c70e81311c31076604a8051002a07840ec91171c3e078c71051158b16426481d51058e020cb487f8695196a0e2c88a900104a2441288bc1e503da398a882cda3012e4484201830d1bba121c88b91050a3d4486009800901c5445604a82b5055d43fe00b80090afe15f418d4cb5a1b643fc3da48bd812e014400b8d9d117a32d2372c6e5058d1a5634a87c69e37022c08481549c6b1af4716d053207534b62ae84008e0334b41a0833f1e3a34b419687011e9e38a619f833b1e311c061968d2d066a0cfc19d8e291e363c6404b805300a2128478a810f0e0238b484484869c5b005c0048511063538ae04b808b079d38a678d82d308ee3c640288053002e00242508f151dfe043c18b839521ee3ac477c81230db534b634a80511c6a34b47148e2b065a3d3c7184e2b80a6014488a810e9c531bfc0288477222a38b487b812f1c5534b6696805100a638a48908e32a24b156435d512188321be288ac4a11c6338cc19b8e309a5b014471a80531c521a543bf8e2d1c660cdc20c8e3109421eba3bfc05100a634b234ac32d012e022c02884890efe445434a83d31c611a56244877f0dce448421d86950e0e0a1488c51218efe4454890512386663a1a890c32d012e022c02883d31d1d1a5621d8435085e1c1c3d487b701ae3cec39f85a10eaa125c34a903aa23f12e426d511d8ae6159c21251198e3e052c3c05115a22a14043bf833f2222446288dc19b04ae1b0288cc33f222a1dfc19686e7012e022c02a83d31f32070c7c5802d02be1c1c02c8d6d050a09d42fb86c1211e066a88bc59d1e75445619f83410efe0cb404b808b07a63f4a27ed053049d13e627e856709f1444e232904aa2230f542d6510f865a3d3a840c3e108ca4202886c5850b99442e09985d08eff1b9c3ef8339066e16b4363865706761c1402a805300a23914737828504ea1dfc3a98259221304c41605107854e4162881c2dd06d543de00990689d27025416282b68dfb1bf42d64e1b9c3638740928e489c37049c0908e1a9b8318d416346f3800a00046e046e7a2061b9c37990f700a20cec74946f38dce0ec4883828b0de5440e37383b10516441c881859921f5441e028851d06c544162cc8f3a8f131e2421484350f0d1e263c4842b0f5d345668a821e8d83014c79c825909d23ecc3608fd48dcf43dc37351038dfe43ec3798f3b086a1bd27edc09700a612147ed8482a1f71bfc379842f0df1)) (q (ReplayFast.packedGroup 6 0x14fc52a480ba09e0ff23e4cd61091e38223e2c435086e283a3dfc43710551ebe52487ad8a6229423d5ced71d811e961d3848480f700cc03d428386820a0a3d1c4611de11e7e2bf8efa8f13140c87147698062373a20ec2d3083901e601880788ec70aac8234761853a3b923a7c4e90bd11ce61d7820f01351c9616c8326810f028c043470783c608822a4c3ad041e15222f4c6f30bd11c0637f8c790a6e2fd237fc5330a622fa237dcedb1ea91bae3f787ed08721ffa360c6c10ec63d1a36fc4610811164e2c985890b1e321a355c11b0d551b4608d8e91066e3a5233dca0b173a033c4954613977e437c5dd45458052151206ec03d017203f406e45db87c611522a3c4c1004905be0b78ce28a8b435402c44ab8a8a02642a344a78a760eda167c5eb0c310a660aa8ef302a506760ce87a308621e7a0cec437085a1eba0bdc3d106b9047625a850300bb44942d4401780a60cb402e80170bb60cfc19d8f391e9e014c02a801700ba176c19f8f2b065a014464a833b1e720cd479a83411e7e071c7968ca71d7200ac06584ab033a3cf4250811d021e3c940e1812702663ca414c8f2f02f609dc253419d865a014c2ed833f066a3cd4028833b1e72329c75c80cb033a043c70e8f24833b0cb42ed833f00a60cd479a84ab1a32014464a8467059e022c0a9805300aa176c19f8f2b06823cfc19a8f3503863ca40af846721b60cb419d8f3901961e2479b82dd0056202c2fb819d0276422487b8f228bb7014c0288c9501960cb40458c931c8a0cdc1988e431c7e1e246538e411c32443c25585db21b61c0472384130c261edc2ea84ad0516054a309c05300a2391400984390e4a1eb422190691c6d176e0298051019612840878e1d1c7101de093807683b31814309817c833b423c0cd84e103b2176c13f80cd033917d6232840c87f70f6c1fd45ef8bea1732252c5ef0b5912662289068879b0254045828504590c5e2be8ef283b31e7c19087a4833b1cdc1908738802f01740658055062e0cfc19d8017033a07647cc83cd1e0a202c2fb908f03863e2c6b6815f22350f361968017062e0cec19f8335033a3f0425581d900ba12947e8811d096201547cc880b0bee423c0e1813d1f163ecc6b6815f0592446a08ec33b067e04720cec01700ba0c5c19a833f016a032c02980510932043c25283cd033a1be416984770dea1bec1ed83fb0cf61a1c09b8446833b0c5c24c8335067e06740988f6e833b0c8402e831709320cb419f8055194e1b447b1880b0bee423c074819c8da31b4402880cb00a6043c36d86c1824e048475f429980a2032c029810f00260a6408c86eb0db61b8c84486fb022a43f21e6c32d067e0cd402e80cb1f8a1e241e644a588ce106c86d86f88933126400b84a1062e0cd419f813f1f89126602e80cb002e12841968317016a1e2409f83cd86820174015833f00aa3f5c7cd8fcb05ba202c2fb90e903863e3200bc017079a119c20d90db1c561be21e6c017079a0c5c19f805d0676032c02980510dce1c1c087814309321a6c32b82850f0204f416043cd8f920f343734017865a025c04583d3002d0f36233841b21b61eba00bc05d062e0d0419d8335067e032c196805303b23f041e6842708ce107488880170dfd10760298427012e1da200bc0551f32005c004831b050a09d4288874f0d821f121e6c31706760cfc19a8fc103b20d0402e80cb065a025c00b8009079a0c8420d841d1fa2169c23f86c521121a5c18d84930a221f121e6c05d062e0d0419d833f0196014c02887af0df216b408786c502861a5c24d431780ba032c0288d67066e0cc420c83cd1d0e129418b87af08761d8218bc32d012e014c00b8009084e1b7c18b8769a112120a3b0c32d1c5643ea252cd6706620cdc02883cd1d0e076402e841901960cb4252876121f2005c00482d31f091d8602880530f6e109c23b871f0f7e36d43b444a59ace0cdc02883cd00ba0cf420c80cb00a6004c21c8725094a109c16984670f56389483481391c9d129602887ad0e2e36d43b043cd80ba359c19e8419019601540298e1b028638a41e684a509423c1486d877505161edc21c879f081215a42bb8e2f05820a84134874b05561ee2717c6530c361a243dc43cd865a025c04583cd0dbe1ebc21d8e2b85161eda36fc053084e444c23386e70dbe10d421c87c89c53014c37c842708ce12847144e1b88320cc4065832d00a6014408786f9084e119c71484771c3604c472b4e1b994e43dc70d4e298dfe1b9c21d87069c37014470d86da9c3b049c36d4d6780a204dc3688e50996b15a42bb8268994f025c0458ca6917b07bc0be4789802e00241c58ff921120c5a0bdc1ed02be1adc03b82bb0c0a184c2f6817b0332091412b828c80ef07b403b4079824e01e2393d0db0f6d1c9602990890f3e109c23384770dce1b7e3d1843b0f511b4600981188957005c00484610e49128e2b9840c893b11941f0840c85070ce4891407b83da01ea13ec15f033102060e78fe080bb0174040846721b60cb400b8013001209f42318461062e0a0c36880e304fe0372144c5890b550a0e00980090512038c06e828309461e7c21c87b68513014419f83311c5d09f624e805d0102119c86d832d012e022c0298051079a0e4c232827d0da243ec255810f05124022368c0511c660cd478a427d80ba0cb424e80970116) (ReplayFast.packedGroup 6 0x20ba89fc3e307ce41a287ac4bd0306136a070c04b01c12dd689f8b75189d30fe8cb8b8e9663168487a45938b2630fa597cb2f085a10e459851a388ee03928d0c4770959467e17f83e508193e8e29d853515d93e062a985d09da314ec29a8b468f571eac7d18ed103da3e028cec07123393bd6153829298870fa477a49839306115a617c0c101e12f666178bd91885467616f8024a33708340ef4d9d9b3a0aba31ac6350491110632286b508820a4a8cccf51057a3d1a82bc59120ad465e59582a31585465615382c0a327167c4db8578a31346248c94fb5854e296a7b5cfb51ed51b462d086d0847708ec11e8024936f08fc8ca4999933226dc21a89a8a32b0904012486f90d210dc4374fef8b0a3fba2f7c5850bdd464e56b82ad150946461d9849a96eb11b46174b398616095411d8024966b16841f682410af1298615382ab14c1280e5018b3916b610d45ba4a03940610e421b8b3495bb10e456e518f854e0a428c6c2a3109d462e56482ad14ed462615582a714dd461e5b5846b16e902f605e80bf0af12996119823114c93b1e7638688987f161c61f4e419c82443243cc8791129461621c888a969f200c2168804965f2cbc2198b4e913f091c1ff487990f210ac44f518381e210928c0c58522ff1624623517d8a06293a8bdc569080d45e604682b6a2ef14146414bd986d22f628bac9c502f2294a8b9d0ed0b9d45c60478486a2df10c444d45478b3a15e425fc4bf0a8d3ae62608eb893df27c46a589ee9cab161472a516d8b3e069c8b5c4bf09f545a60338360a2cf1a1c82446018cb21802828c58b20a122662168898a05340a431849c1938214d429889b8a2cb1d8c81f9128a17342e412543c5877a0f128b1c51d0d4d458604784849fdf3fbc2d5515f8a2e1a9a8a1c0c501e9056e056815aa1eb0fac2bc50298d0e111a808c435202240a2866c3ab06ed3ae60d184fa87ab0f542d54c378afa12e48664bff87b643d24cdc99b22852d4e0c684de948710dc21c886e943f308429a89a684b708c42c5825a941332bc2104a0397fe2d4a3e2c7c5141e290c21a8a268f8b28243e2843b140528265048439143d2ffe21d8b2e976f22d443c843511292eb65db8bad1d72457a5dbcbff186e2eda5ffcbff182610cc5cd4c37885a10e45d34bb7976e10ac61b515f980610bc5d0515d8b0a162c2c38ab89f4312f40c084dc95a72b4c2348fa0a2b713ec27a81a50a9545664118431103d3ed6218843b10d53dae437843311313d9e7b38fb509223daa7b3c48d09163d9a247cf691f66123c7db501ba0360e828abc2df06ed45566458535138d3d0e7a185330a6a267a62bcc570a6a26c28a9cc890a6a27128a8c535130914462cf81a70972144427b514f88e644324cdc5350a66266a8a6c0cb0ded452e29a89b4a29316944ba9147a24a322284bc45d212d0dee16f837a9dcb0f8477249c198f214e44e05145829612528a1cbe10a7626ca5d4c43108762ea2615c46b185545062cf84c10af144fe239846b186d124e1d984929ceb052c73a513d88e630c289dc433186144e622e83e3080e422416f913780960c6289ac4bd0302136a5f9c5850b0e2fca546c533151944ce026831aa26314fc2c685cca0a308c435a9050a25f052c887512d8ab6157c27a47bb8f76100232dc65b0cc93f7e23685cc8b2b08c42ca8558947f10dc51f431189be136c1888fdea257167c88849fb93f63f9a370c60d0dc143fe2c390fea25308c4124512798ca449621b9123819e3c6a890c21903f5446e21b8f1aa22f0e942545111834e13ea78dc7cd1e35443e1558efa98bf443c62f853717c1443e299853117bd441617384c2a1ff140c2d44a47942a14cc523504fa09e0ffa873c53f21cd43f62808e24a1f706240fd50f9885a253a4fdc23113f543de232838b074a101c1f283e306f9438e1d283d2a1bf0b1c125823114cd43560a588ac9ca30a6c7284e939d2616aa855c50914194156284892ca0370df41d283a2a01f15442e847fb82961fea2f0c071080e102416f85e0985711b46154de78c8e16146f350038176036a619c43b086630ca725ce4b19113f4615186848f1f005c3c74fcb85561a127e2cbc9190a141463f4fa18cfa403a7c6c53118fd0f161e2809a9f0b050c16041f183e216aa7bdc0ed084d3d3e2c882ab0b9d3ce62ce841e80bb12dc2c3805c9e6f40f469a4f35858e41543444e419c821b52796c3ed00493cae2b98567083d3ca618187729e3716ac405c6bd20a615744054f05815a0f4a77dc63520753bc628c8e2a9c3b08a470e4ee58b32107a76dc53f17813b5e29f8c1c9d83033c4004eb9886210ec5cc4e9389fa1af2368c3ed0af11aae35586d09cef033c3f54e7585861cac2d44e4787b2391a733c2a70b9d395636785aa96030a9c5804e518452080a723c0cf1c8d393e18184dc9c9b144426d4e4b8a6231f2723c589203538d671a8fe69c8b0c44721c19309b9390630d86889c7f25e40678c249c7740bc81d4e31819e1fd2717c18909b938ae0c484de977f10d421b8bbe9c53062426d4e1d8312080a70dc14b0251386628a84f89b9f019c0874db5990e25d26b6c51b09bd359e6538b849ac714c461c4bad886a10dc2148bac99c710c44454ca78a622de264ac22b0405321e298896a977714c463047c98f92122c2488d62941714c460b492b949e)))) (q (q (ReplayFast.packedGroup 6 0x107c0d38213075e03c4388800d0042026c032836306c20f1418e49678a02157c2ad8f9112ce069427d49678af63fcc641857d0b023e6c8048a45019e259a804cf9b0b0245f406789709fe73fcc793500783f62702525c57d0af615fc2c08a4a9fe7140c7cd8ff30afa25aa7f9c57d0b02033c5244f919e1e3e447934f9b8afa15fc60b850318393e4628080671e7a156c2bf8561084a107c1b180ed0e223fcc1428f9112c610dc4a34f9188ce039c2c08f91086e033c5204f918afe160454b8b59144a309c11882ab0e193d9e2ad8561083e0e9c1b14a4b9832292c067896c9e7b156c2b091ce9e4f15ec4bc857b0afe160461280cf14a53c3e7878581145a033c4a94f0f8afe3002445c0a3013a0d8a3f8c57f0b02207c3f880cf111539a62cf8268889b0a8c7f082bf039a4482172c2e5089a0df2726c33f1cd134ae0078d2a9c73032c8254e2d88ca0c342034d9da35a00926adc1cb00ce0a3211ac2350495345609b812f1c711ade15e86b6992f16845c1c0ed08492d3e2bf85b723991976235910c86db1fbc13a88ec85e70b6c1b6865d05e52126147852d10912c066ce82df055d2b461f0904b080e012c3c04a7f87c2401a403c2d308c2200e02584068fc70ab411b82908faf07b480c4085808602123e7c06f041e46f2358c4e70d611f1e5c18ad1055a29fa3dcc465081d1ede8768ee88f673c3c25447a996c62c046234125824a348c0938ccc824b04940908cce82473ac477c81231dfd1abe16c83310d5d1e760b186ae83b300cc0f681d900f51e4600f80da8f1f02f406d4787887e41a23c1d079192d1e0605c8d5a8eff0b741924779818a03e23bac3a522ad1dbe006876e8ee308dc149462382c2078c311476f80420c62121c0230042090c364476d87160f3a247cf67091d1d5e06080f28eab00f481144e589ca432c30f864d0a151d2e43288b7029620022a0c5350a811d2625c8e4c82f7149c0bd40f5817203d223cc479222e114a3a3cd1500b517c681385f105111d0e02681948e83032c36f42e78ae6115422c82e721991cfe403843710051cde5a7880e8e6b11941d1473387da1092393d013083d1c7e1c790928e2f17542da470f885a4214826470d8b22440482346f9843e0edc33c862e8deb01bc105809a8dcf0b7419144998182126236dc2d906620fe4178437581460e941c7808300220dd235cc7870ca1176e22e85da883b0b1c3b390b282f7132435c40979c5a1b4a04ac09523a2166437387c700a601448048097021e1be204bc0950026002414580da812b02548e887c7012e1b6c2188437087605ec3ba87710eda436c6a584830ede425c18385370ef105ee3e380950db610c40bd91d120121f1c04a86db087610dc04b80130012168486d84830e1a036c20e86f48e1b436c233805300a2004c004810f01c6425c387870d0e8e352c18387488e1f1e446a5879c8e1b015402882ab0ec643bc71286d90432140432b81cb0e1a05dc8b246dba3a21f1c88c86da8ddf40fc16346db8e7e474437780950e3e402436d87b70f8e025c02987cf090a106479346db8b421d543f1910f0f1e033c3d445cda1da465204ac09523a21b6c38780970822121437387e30f8e1bbc02a80531f363cf42e686d70d2e451438f4095a3a21b6c377870f0dce025c04a80550f6e16842ce87550fae1f8c15b82ab1f2213a42a68fba8e1f474436d86ef0f8e025402a84670e1e1c9c2cd85970b320adc3ab87b30f720aac7c885b109ce3ee2387c6db0f8e10443e7828b0f8e104437c46ef8f8e1e0437385990e1d1b6e8e886db0dde119c3e390db0e1f1dd423687828db71ccc3e3814b0db61f1c377870f0b061ccc0a5871704621bdc065877e8e47014c028810e8e2f1f1c233871708da1c8a38bc71700a6109c3a547338e661bba38bc5a10e2d1cce2c185ab0d8e195c0a082c08e1f1bbc38787408e1b4104386470f88ce1f1c029846d084e1cda377c6ef04ea160c2d586bb1fd61cd438787410ec61cca387c7350f8e160c2d586c50d2e451437791d100a60144804870f021e08c48a647358dde47442c1805300a21cd43a182312012416c37b47b18b4a0a32377c7c723a2160c37785ab0d8a1a5c8a286da8f27057c35747878c8a1f420cec0cf207505ee00b87870ad2025c0458051033a19043c9817b002e1e1c18387b08fa308cc14947b18a6e1ec23cec3070f3a14dc3e845cd8b0617442e6825909d21d542cf87d68e130cd47e146f98e1211b437c47cf8fc611b43db47578e9611b43ab47998c8a0a423c7c599012e1e3c6a590db0f32120c84b83070a6e1f3a3a8c465080d1d263a485370ea1474e071810ea3a30a1438251cf80a610922acc2330ab1368601690e91b41473622e85caa10b421435e51cb82e2077a2f3c15f0bce09f270ec29b1c3901de0188076a2db14548b651a388b6468a07dc0b901f534860978d208d5f13a435790b6a393118425851c78312447a8e2c03d00d1470e26c913505f1470606782c6a37f0a742e551bd815a26f28ddd05f206340c41634df79bee16a285cd0b9232946e6644853317f11b3e3678eeaa36f01ac03883a0a36b01b40388458a3671a5474483331d2946c6077911ca35f03bc21251ad936e1b428d5c30d09b146a625c912aa34f12ec17f84d8834312f40c081a102e913ce2798578a34b119c2565197854e) (q (ReplayFast.packedGroup 6 0xcec750802d00b617dc2ff866b0cf236c46d94c3f86761d3c617c1bb1d4530660828bb79c2e1e7619f8eb085630ac474f8cbf0206030474e813921ae3aa2158c12f02663a747548c2f0f3a3a8c108828505611e7686090b51d4a30bc0828e171d620cfc208879d1d6e085415c479d8f3a42c40018dba865713a416c832a963f40ac3e84a4394863a2419d8fc094870cbc19a8e8e90df2edc4378a430876223a55cc7ef0fea10dc3ff47c78f8e2c7c1518ab897432ad45be82a3162d2e765ce8a7d055a2b3a5cec2ab054e299a534c7c705560a9c534483b906246344324831906220ea5cdd189187d2e6665482bd195927de21b89f7086e033c48b49a196b6248406789fe901f14dc4d0473f8e7e203a493c927112d2d96248833707712c1670a84e91b49281602180e292cf011c2be857f12cd260e02580e292cf0b7c69746758afa15fc0078674925f139c2718da8925300046484831a32e20c2493cec110591b7624186dd0135249605491c48fe30aac7da47e195362bf41518b5c8fb32c1455082a316c91f5619d832f1d151f160a5905e84e71e84396850104e6062426f83030f2d09ce3c682730a02141c8e387d48f6f062c3a447978f2e14cc3ec476587b210b41fe474d9fce40d47f04075839e01d2360c06b00de1d3203ac07100d601bc03680751da63aec1b481150ec9048e36081228e23119418691b68e170c1c6bf46f188c2419a374c7b70ec50e7e038806b073d1b762db809300e201b44c146db80d601bc2e1820084e709cc14087e084e71f8414582728d7308cc85c427384e602240a986b884e709cc16846b98016006406d809100d601b436e870b04ee0a1c37482b70de20aac38a466f8cde1ae470f81e31c451ae60f281e91cc91ace75084cf1d551a762e086a68cdf388473181ed1ce1128e232830d0946411230ec02107de04646ee44d38626390a25ac2010142020a1dac4bd03064112165c2a722e64652124c2a70d724652123ccc10676381201fc0a5007d067e27f851e82cb157c2ad9110824b057c0b28248823b057c0cf40f18b16426489440798cbe1b9a02ccdd31b0e33b43598da48003000402c896700021fc403c857f019e224a03cc57f0b0215f4784857b0fde1ffc37587e507f20fdc03c87f9096a161c2d4811d0d7a091c34e84d280f3145407840598b0220a2000c9670002072408681051aca04c468e4037866237ba000c61d006e0164000857d0af601e402d85f70bf2421c8478611024a147c0dd84e10e4a0c9c6cb8005033504964b3857d0afe37bc1fc86db0a6e2e7203ccc190d290166000805900f20cfc1654079867e15fc2be8315072a0e2c1bf805b0bee17e484386031a4601e469340598afe15f418a837f00b20d2c165812521220ed46bb41258b8a04941cf42cb8ab615fc2c08561020610945cc8a05019e249a092c0cb0b8a156c2df857b0afe16042b0810f09621f145d6892f0cde107c21b8499024a249202cc00100b217dc4b38e05067e0b2a337cb9b019e24a2165d0870afa15ec28f84e1065100de30e82cb006e32742be857b12ce330428f84e1037632840af819b0c3e199c6588c190e4900de1658c9d0c3a15f42bd89671982147c270857f062a0dfc0dd81c7194232a40af819b0c32187c301866700f6323c02380368597259c0e18cc0806f15f42bf803706620cdc6588cb7072a0c5201bc57d0afe1c941938cb105ae0c6a000c9670afa15ec2bf8001005600c401b8035198232c46478c9d0a3e0c540d884e1072a328465b833705960ca230ec0670c3a33340e1866f005600d464e466f80ce2e84065810f04ea1c4430e8ccd0376070c337835d0afa15fc023832d1be60c746bb8cc7092237dc65b4cc780ce2e84065810f04ea1c4430e8ccd0376070c337835d065a37cc2e285bf096215f462f46af98221f2469f8d5c8cdf0cb405183530d5e00dc33746af9962355c6cb874f026637c46638dd68cdf028c337805b1932328464e815f0d5e33146638e01826632b2337c5f7210e19ba6fbc05b0bee421c6fb4df39aee0dfc1c883b5196e32cc24890050dcd0ed6015805b0bee421c3738df309220ed26bbc0470afa15fc64c802b00b617dc84386e71bee34bc6ac4d3f891a12447004d2f87220c72666c06711170d841b1888b0ed30e546ed461d80ce2e841968967199a00ac02d87690bee421c30e86e71bf11876196896700ce2e84666802b00b617e430185f7210e1da40e181c70c3a34bc0938d278dce356230ecd270c3a34be1968d238dce339a30ec61d1a45349e19686e71af9348e19686e71b8933362e38cc11932323c0e181c7024e32741018ca903da232a3b4cba10196019c13a810f0ab615843b490c10932107a3b4cba1024a0cb4015805b0bf2259c3018769199a04bc6674ccd805635dc2a247699a4634fc66681c3038e1da469381ed1a5d37de16b832297433c3c2ad856102061092497c57b0afe16045d08a0f019e24ba60cc331067e07246584bbf8b1637da4ccc5810af615fc3e2857d133205e460c8bbf18c5259e4b38f270afa15fc80990092033142460b50138afa15fc2c084390cf6160485580cf125940262bf8b9e92cf3c3c280896701e23e6c5224ff38af615fc6124f9b8afa3e4645c8503117d3cf621b88b2948b15ec46240f19e7a15f42af855b0afe158427a84fb084a) (ReplayFast.packedGroup 6 0x72475a827300a2139c2718ea31d6e084c4de4151864a072475a81510672139c1dc86770cc617b469d415189163a7c2488eb082033a8c1b78ea102023adc31382d702a10dbe24c8eb7075a0ebc7568eb30d3204d474f848b0c5e385c1b786e68203040436841679d6e0ebc75981671d42331c133c13f0282099a064c0c1076e3aa40648e9b0d4a13c60998e9e819303241dbc08d035a3a841308cd116ee3a92103c02d0e9e016c75185f700aa17ec862874f1d4a1bd475141dd9d6a30bc75a80c71d4e077474f81c90386385c750815f043a17dc2fe908f0c5a066c27784e11d5234e409a8eb283bb3ac41d4820709e23a942fb83b71d46084c0ee44f18916385c228c33f00bd0ede060908f20e6095c65f8e9b04b23aa410a82c91a51081e2458e17015a0ea4037820f0f9e355400b8e9b1d62106402f865f0dce3ab42a481b589c2150c35940c7838e3ad2060c0c11d36004c00c88731d6606d41038eb7075e026c06390d91325031e0608e9b1326122c34c8e17018e0dbe333832b8bfe017a063c0c71d461a641038eb710e63acc2458e170bd2138461f86e7076e3ab2103c0c71d4621cc75981b501823a6c009801902623a7c245815d1c2e189c75741b5987e031c75180c11d3606d41b78eb709d204f47548207041a3a9c7528da91b223abc30f86671aa20cac7568ff91d550dbe060836f1d3506d60608e9b036a3adc1b7c215019106d62788e9d10e63acc2288ead087e30fc0638ea301823a6c274813d06de3aa4296820d1d4905463928eb4818f031c0608e9b0422032609e8ea8818f21cc75984f11d3a03240608e9b002600640da8eb7075e026c098813d1d3e3aa4063848502a20ad20dac1b516c930fe0608ccd1d352d964398eb301823a6c00980191d5e05744c9c1311d3d21ce06086ad827e3a6a279cd391d6513c606081371d350c960dc8ea2827706cc75140c584b20662060c0c5011a030474e8013003204ec09781391d663a7c7548d370916084475b8e171d461e743a740c589e23adc00c8013064a026c0628ea301823a74279812f1d3d13ce24590d90d321d3c70b44f18a960c962788eaf018a3a8c3568ea501823a7419284f31d6d0c960b180c11d3a42dc274861f0cce04ec1928eb305ba0eac75644f181823a741d384f0864b1a6419246ad803e077a279c3af09e304ec75940c584ca03120dac1b5187e385a062ccc919960314061801f035613c475b80c11d3a13cc0dc8e1702763acc1d38665987e3aba279ccc919960314061801f035613c475b80130032026c2798e17036a02a475744f39992332c06280c3003e06ac2788eb7018213cc74e454183623a82279c0190026026c0978e9f187e4362278c4f109e50ca60a082b1035f098c75441a59d46057c85b861f0cce06bc35681a51d5e3ac4751815f216e187c33c848b16ca3a7a0d7c4e9065206bc75981a50d323aba0d7c48b0cc9069675883a709163a7c0e48eb5067a07140d2854102663aa20d2ceb51d6e138c7538051015209cc04d88730dea06bc0d28ea503fa3a840f1899290e73ad475b84e309163a7c27c88730262041474d475784b209f2392c1c91c2d1ac63928eb503621ac2392c34100bd1ace3928eaa8d630874750465b9d560b6432d41b5836a06f475382d71d69122e0dc8eb10d663a8c0e48eb504e602940288db11d560d142458eaf07520b643ab8ea521a6083c7548d551d36096435847579d46072475a84e70d66122c7578db11d560d141398051237a0854754810d1b66364474d861f0cce1c94208875702723a726d9c25920e6187c33384190e49122e0e4848b1d691ace3598db1821a3ac40e48eb5130e122c75746b383923ad47518eb71d563ac41a281c11d421acc2724da9842208347518ea509323a846c890170cd5099e74d82671d5135ee83f805a96ef078c5bb8d46998f04fc09d81351d363a7474f8db70da3331c70b40c78422332c664801f018e35ec2bc86d10b3a06aa6bdc01f042213c413081aa9aef07047504d3f9d66098c0a08ea89a5f066483f805e9a4f09947514d238d924342080c15f075e0eb47598ead0202199609a8e9e82031a64080866520f6066409f813b04ae3a6c6db8e9c82030b74080832509ce3ad2663c699005a016c2fb9087187e3adc1d783ad1d663ab431786e682030b74373832502023adc27481bd1d4504062088cc7199a040474d4ccd88323ac2080c0a502021d5c7808e9d042a3332663c3af0d5b18bc759448b84e6029402886ad05ba3ab4663848b075a348c2738ea30426026a691c0a50d32014419484110832104c74d8eb302021d5c69b8e9d199b04e475446ad8d5a331e75b82d70ee91ab6052869909160c9419184e7082210642098ea31d363acc1098101075e3c02245c273014a0144332907b0d5a198c33b8699075e3acc24583b88eeb071475346ad8136083c1098ea51d46058c273819a8d330cdc758466b83c6087a32dc4e31d561acc19990c30cb6142a317c4131d610b961d582e489331264313c33b0e9d150e1c587748a830e9c6bd44998382385a1dbcd391d5204e409e8e9d09323a6a16bc2d7043e138c1db86ad0a810ede16b821f09c60ce434c85390a150b5e27183390c56189c31786630cd619e486183290a860edc1dc82d705ba11b41bf8ead219a3aca61fc33b0e9e3a8c0d68c3f1d6a))) (q (q (ReplayFast.packedGroup 6 0x2ec458b9088999b22cc430814b0ff92c5e58b8bb106fe332e1f485c9080e0bfc278829d15a243342104c7b8ad610925d8cb171762170c18fc599063d2ec62998c7b1762332c5904bb1853a294c51284371482468c23b8bb0999731ec299829b0b92170c6658979184a2e2c0678c8d0d72050c0a591a118e1332e14d8c21086e2e94233847716e6258c63980cf0ddf1bbc8834cc98242465263dcc7b199214cc610912312e933262998c88998f0ba41034c7b8a660a745284c43854e395261fc96b1492305c8918c7c9863052c35c4ba19836449c4b74b9d973a2e8258bc29b053a14dc58b8ba508ee30be4b58b79149231fc60b8c6102964494067910f18fa2acc13c88b8983302547ed4bb79c3637b45bb4bb1889e109a58bd08916fa2e942338b16974b1724072c3e901ca113c2104b7d9b46468a5bbc2a70fa12c5e29b829d053642240658b1718c225ac84480cb053a0a6c5bc8a4902961ae458a4b178a6e2df458b896f18ca29340a582c70c6e183434b906302592d9682a896a8233046422c449388da124a5a9c2ad208d2cee6b18c409543162c2c28aa096332dd462e47d581a2035401246a588c21a92275c58d09d51d562c78fde8c3b0ce43ea41658a2a05921b9c3730c3911e622d8478829b0a740a640fd81fa1d5253cc02900b5290e2ce916a8e3f0e9438f45938b4a164a403c3e1100d15962b2856d09f612aa3b4c0a30ed12826230840e90f316dc62145938b0a164a358c6b110f11c6e231871a937b08fc8a04993974a2ecc2368bb0924b027c6ed489f81b6037c02590969133042c4924887808e0b7c1c883188edb0e943b6488194860cfc19b83311d0d21f623085d50951217e23183c306060e6a3fdc7fb10bd21ce0a586e88ef31de469e8408875b146c1d6486b85ee101a434c3031077146c71548318a36184a413c1890f9f41142b98e2c8f3b15f47fa479988c212a23c4c2a30ee2048434246a594fe0b4c1f086a48eeb1cac8ca4725853608a487d470f819e04a237acc5b022a25ea373cc5d022a25f2368cc830a7e32221d4c3a907a513ae25b853f09d51ade5ae80cf12451ace26081de8d631ac421991848d6321a4216886a8d5b09d413580de8d4b28242564699884a02e48c1467784660932335c55d113e1ad2332c70d0da6191409b8ef48cc3352c563465b96b609e442a462f88764132313c5250f31188e15388268c2b0ca4261902d001e036a309c30309bd17ee82c86d30c8a19f483245f59dda04c477f45e785460ab459d428f857a0a3c3114541866a36ec37344f38a6e14cc63d44f19b461f0a24cce0303221372245c29d03222ce2041c09f0086020a0eec1910b920774846825488a3298453c43b988d6198422343b796ea31d2055c0ab076e14242838c76876f45dc63e43ada38644d470182f916a50eae18785f486f717041d1436f834e38621a6c58518b50d2e14e90828653008400880da864f01c41d5809a815f02bc76c8ecb03c63b52191c3c320150b5e5ed853718a10ac646282b11132223a158c43719c5099e43e8881086e221a107c3e11c59081e067905d0801077617f8313080a2ce20dac581237d06be68582b4834b0c043dc41998ace3fea0c7cbd50a6e30c20b3d03f208d0546174870e829b063c06c8254827706243a4410187220dea064c83110760aac156883c818f049c35b40b5816a030612c85e6815f02bc7d281e91f0d02be0f681e51f0502ae3098789178d00160028e9b026e3a740608118800b02bc75180ab211e0ac412b90731d4a00140b4827d1d4102be13282b0815717dc0638005015e3abc0a88e171d620d2c02f400581923a8c0558411027617dc843908f029a059c080819b000a0c9a0b3c0ab082204ec2fb9087029a03247518151018e423c06080b1064600140cc8257197d05360a88bb68277054470b84511d6103260608b1902a2385c06485f70d6103260558ea70822031c0a88e170182421c3528c1901621b9c75681b5019102ae06080f91a4e02ac06080f901e6031c047815102760404058814d090a34fa09dc1511c2e03040798c190bd102ae06080f9035e031c05584f0818f04ec75180c71d5e04040a88e170f3a17a2080c4e909ce077475b40c7818e04ec75181511c2e189c080833b1d6e17a427081671d4a01bc107809b00a63a6c09e81a51d51059e09d8ea302a2385c063833b0bd213843138eb70202059c6878ea8834b04fc279416782763a8c0b181511c2e0cec09d8ea31a5e04f474d8257056104ee0a88e170276084c75b86650276082c75282131d6e031c0a88e1703763ad40d68ea10d9619ac296862b1d5a0de42a18dc71d5504ee02a81671d5e429475681671d5e015409d8eb3074e1bd404d8ea504e6077475b852d04e6077475b8eb5074e031c0a88e170f3a081c2a0416780aa031c0dd8eb504e6026c0d282d71d6e059c1d781ab04ce3aca0d2ceb509c2054470b834d018e0b5c0d28eb682770ca435640c79d4e04ec063432582be00b402d817d0c2a17f209dc13b09ce0c9208ec11d005a35ea192c13b02a2385c1a085e8834b0eb47568d990cce17fc0a8805f1c2d05463ba81511d5e02a40e48eb504e6122c74f8051064a069475b83a90136084c10782151d463a947548d910bda18ac3838d76834b054475781c91d6a0704750865b06aa06e40d243258152) (ReplayFast.packedGroup 6 0x27c37d80b703ef059c1538421102d059e0b38814816f04e477c40a3802a41dc14e80df1ffa048c035837503ea07e40fb8769014617d404d80b704260a3c77c8f131e3e3c5c4248f0c851f03040908f691ee63d944248f7e816f0a3c05b80c1922e3d1a05bc121016e3c947b48f731ebe3dbc7b182db006a0302147ceff1df23c4c7818f0d051e3c422fac0df0dc617d2427c29b0b92170c1c187fd002a0a742e485c320ee2194258884f11ea22ac08a8931127a037c4938ef8927b0f8485349318ed2048c02580db0172245e0988f2291eb213c432801520ee1ff47a388b1822a22aa432c01511621ff414e829b0b92171c2de8299013e213c0ea82b5094241dc432814311ea037c4938f19000a46ec605820707120ba48058bdc91eb050c1f0880705a6032c81288f51eaa04544378af318b923d616980cb054646ec55388c38b4205ca458c29d10591ece1f08af287071ecc1c1487995e605cc2d0828c90e7050c8d2486f8582194432990530c3637f2421d05d1d791dd608b82928ee717242e385bd0b861ecc14c84ac8d9f277468389ca889f40bc227467ba20e230c5bb447d9f023bd2227c9a1058e27fa17cc2a30ee1099e15382a311f5097e4868435122d03968ca87e1058100c60a59194802b039413b8ba508ee119c0728015162e0fa414e829b089e00c412f88b104ce03b43768bf308fa0be459e843716810be628085a90d763fac17c91070ee911f6571843715cd0be64f091071435097e45885010d9e0be412f8b3d15c624c40a5884285f32d0433d8ae684bf1404367912504bd00c62278031174a11dc23380e50b42005458b83e90b9246d414e829b08fa43d417c8b8304ce097c4398bf30b561b1434b886f10a50be62de8773186e405412082f890df19ec8a28ae68cf727c4621877488fb1c04227c031174a11dc00a829d053621a4227403181ca16841f48b830061113e3d78c2f0a6225d4610914718d500c658b80311109097e480890f11ae24fc49e8233140500c601882178276075a018c5c9174a11dc14e80e5183211f45d8829b02ae005406f84670b420fa48da85c703c2109422780ef0f8609dc12f826304ca21bc43c8031024607d40fc909100fa01fc50c86dd1c06085c29e867b0e9617bc47a8a0e8cf73bfc7af8f6f09a219ea018c86f0fda28640ab80df00623d1c52ec1391ed100c60ab803102663c4a018c12f1eaa3d4475f9199006242b250cc03b071e42444404a1585de081a501c58518861bdc57180cf120127c64f08c43143527362988bf691eb23d44e682c71342033c60f8c13184630a42c6853f02960b2a4e6cb1115ae2cac5918b1d228a42bc89848f58c6218dc7f5869711ea45145c08b8722622e3a47acc6918da44c463a48b1927a21ce5e88a19019e2bc2421c63f0eeb2f9c49f912517a51b3e4f889e11436286415386ce8dab379c5bb46658a622c8231fc775209913c6818870e8843033c42a43738a3238a2148c90b15fa449459541678fd2033c42140e5802a0a7414d829101ca2b542e488b102ce0c7e57c8909019e27aa0b3cb0f1652242489789ea81cb0a4414d85c9002a2c5c14e831f171a0dcc1568b3d13e2243c07280cf08ce059c163437385220a6c18f8b8d055a08dc1f483730ace4474210841e86e70dcc4348015053617241b9831f05220a745c682ad116208dc1f4863f1406062471484dd0a020ba427890470d9e1b4c4d08d2d16b518fe2cc841f084a108623380e70e190c7e2e4829101ca119c2108477063e31ca210c2a3046e19943b1431f8b920a44151831f01ca119c00a88730ec61b5436c863f0cae1082439cc2712f6052c0678efa863f0a74148831f0b9213c452a887311c10c7e2e488b114810a4614e89d7002a0dcc4e685c30522297c4739125063e29ba148c01506e627342e18291153623ec892831f15850a4614d8a83002a2734153823307d2172447a88f70296033c12482c10222194432784550c8a3fac2338a95142a0a4247ac2a70466092c35c863102963fac2ee82930522044422a846711ea285629285d2939b172455588b188ee03921b9c29d053617241b947ad95ee0674482437386e61a9e7c68c8a86e7359c1b984f188ce03921b9c3730daa1b6431f86570f5e0dc4210c2ab2212415a1b9c76306e32acc2988aba802b0fa42e4829d15e61eb400a41d7918202c629888b8802b1a9c1b885c906e60fa48da829d05360a3482588b1080e2df456884f10216042400a817f07220e2c2108bb1016207f40eb809a926f01fc06d41b7836e1afc0fe47ad853a2a42353c5c914ba422427880cb0b862df46bf82f7139a1a9c6658b17053a0a6c57887ad15d214c457647ad962e1eb414d8a15168624dc5f686b902962f7a50ac2c70c721b1c58b83e90a6243fc8668f3917dd1eb614e87ad1429297666585c922720fa427881190ede10324e6cb17053a0a6c2e4850107d242245be80cb15222bcc57889cd14b92bce2cc8ac795a21092548d08907d2168434984250172227a52ecb4d13e23cd456349cd94ba286c46b89cd13c2284c153814b177d29765488af315ce29748978900952308cc79a86330b162a42578ca19127a2bc45a58be518622ff2665c5c9212e0c34665904a818b057c3eb80c49763089c11586dc91630fa48da904b16fa1f5404ac0951e751fee3fd88b0962f)) (q (ReplayFast.packedGroup 6 0x6c00a829d03b60a2c41682a30b1a0b1c31885dd0bf61dc22c6c0cb05a6249a23ec23720a61914125877101960454169854483b72ca4089c29b0b92170c089816788ce05ea089c599053a17240ed801b053a044c3b185910da619140b382371a42341a0b3c7630da6414c145816720762052089c2b50036044c153828b105d044e15a801b002a0a7423e81130516037a23ec1f90b1a274446789cf022a0f6c223868f0d1a192c36b847c8b1b08cc2c688ed1526045477a85d38c92192c34686d9201e111a2c6c0cf05161f9a089c2b505360acc00a90771dee1634531811311cd163615a8015053a193c47788cf058e18c431b8feb0d0e1a042e985d10b1a23b41ed844507fe148c16d83850ce1193e15a829b0566005483b8ef7022a0a2c41945fb916220022fac06b03f9177e08a8c09019e28e22a7c2c10e561a2215ac2750569151660580cf147514b62998a1689e30a9c35c82c10ca2193c3048feb20b20b8e51c905f11c50ad61718015053a0a6c2e485c3095213c4296838308ce20044558897056a20b2296c29d124d13c614e801500360b8c13b84a909e223143b98467054e416436c8657232a1ff405181210bf513c6171801b053a0a6c00a8277095217242e184f108ce0e0a278c2a70a5a13c4415452d8dde22543ff88a9022a0f6c77e8b7689e31f940fb88208953201c16980db0172230a210cb2106eb14cc57742e384ea212a117ce030951076e1f08ac680e72bbc29b8b14803716f414d807306ea006c11785c30b8e172414e80150f660b4c065880703b6092c31886390bba1b1c171842109e22482210c24b0c721b1c31b860d0c621a1c344892316da417c08a8143095a119c22385510c650b8e56c868915ad08be117823104661e7c52c41db8536172414e80730f66076c56b82e3159e142429b86611589076e14d801500e60b4c06585bd0b8e172414e87b306ea006c40382c70c6217740ed842109e32dac5c781150fa24624254cb350d26036a210c07305a6032c2e4829b053a00543d983750036076c16386310bba0b8c2108d4b16f211ee29b8b4888432cdc284885b16ce09d408a8b9d0fa10b8e280801b1c51076e280829b1242076c714891883b7142429b890d1a96243a049c34d0c65006e21080730ace3cec49e82e30b8616f42e385c905360a7400a82d3100e0f8400d8093098618540b8816b0d4a05cc81284b10ed207f411381da8127159c79d8e030172447200dc2e300da006c048809304e61c4c3ad87770f0a1dec3be84c30a9e045429f84d51eb5108614d84b91acd0dd614e829b13f905ee21384ad02060e0a039c17b0b92170c14d80730705085608a80cf09e101ce0bd85c90b8601ca0bdc015053a0a6c233817b042a215a147d1631665085642a87eb042a20f2126d163158908561ed824c82f70a6c5c6829b002a2da40bd80ed0b4208541eb8424842b085414e817b04f2119c14d828f16b627cc488858504660454223868b0d1e1a8c3258de90a4e2d5a147c215053a0a6c233891f049b27f408a824c82f70054233829d05360a3c145817a856b04541ed9029058d0a6608a83db04cd05ee14e829b03c2085448f829914f605ec53b4299855a0a645ad81f716a10a662c882ad02f627d42e880cf012d093622380cf203e1a2a0bdc3db022a111c345868f205e183c3258d070d9e37a45428233019e37d42c2824d0d4600cc0bd428f950e248c56c8a0116da2d7435b83db022a111c71d868a84cf3bf43b8421d94b206744ee421585362b520fbc1150bf5048e03f83050645027e32d89ff16d62684421405780ae09d404f40c1853a0c7a02bc09f0b92170c02b84b1028612a4233801520ee0a7414d82b30212040c1698123018207dc77c81371dd907de0fb86e903f3272447380cf14bd07de4f6890b019e2bf2060c0c103f2058415181f683f30a9c0fbc1f71ea905864ed88fb019e2a6a060cef91e26030415382a3022a2a9a091d07702c2048c0fc88e9139629ec53b80cf108507e61568f55055a08dc0bfc1370e19058683b8ac911fa277456680cf02263be2091cb6d14022d7435b884280af027c13a809f002a41dc02b829b05663d540998f47020604f479140b782fe061c0124057813e170c2e4805700e712b4081842680af01cc25080b7013e005414e812300ae04bc7628eff06ea07d40fc8a050ed23dcc7b28f5f01663dbc0b0802d0bbe087202bc0570536032c08780ed056604bc52e40c184ce03044914123813e128409b812f1cba04147924073813e078409784a100e6044409b8f25020a03fc72e81230a8902de04f829d0536172456885c30d4a128405b82d281830ab447440b7816e1a4c15981f6816f368c060409f85360a7405b809e83ef04e409b8f2e816f1724169880701b602e41f08878813f213c3fe8015053a037c3b9847b20ee027c02980b71df207dc0978efe83ef41dc77c8053053607546f082b502721bea05bd077053a037c14d80b703aa37840fb82b50df502de14e81670146045483b829b1e8e02dc0a28816816f033c0a28854814722340678820813f005483b829d01be1ff414d85c90b86027c69882b51a3e054c10a84b102460dd405181670182045409088a51eca3dfc2968f7281473bfc0978ef8813f00543b9907708f60a7406f884f0ffa0a6c2e485c70b7a170c05184b10532) (ReplayFast.packedGroup 6 0x4b600d829b16e6025c02b8073058e18c42ee801b002a258c07381151899039e5bb8c72812b01ec85490bc80e7006c58780e700e6015c04b8095086e2be204acf1b1206052c04a40e780e6025c02b829b22362b22039c29b15aa025c02b85c900e6039c21d88ff1a961c2c48085371209039e3f480e70d7a414c12582310d26239a094cd4b0e01039e826890a80e7025c02b814b00e6025604a82c303e219442a99042812b039c04a8e930b0a2ca204ac14b10de133409485ab0aa6092c31b860d012904a635e86c50c12414c34b812d046a126c1c481d881cf052c43785ad0d7a182404ac139025101ce21d80e70b92412c14e843b025e034400d809507c2101c025809700ae171c2de80732082194432990530c3640ec125824f0aa616a4266813714b608bc56f41378e161a4c86f412f907e352c38588410a6e211a073c5c90eba352c385875e80e71a4c03980e58fe22b82039c5c91a961c2c03940a38a6e2bba04bc0570036005414e829b0b92025c07280a313ce27744f280e713c604bc21d89df1a961c2c4f0853713d104be0a5813705821a1432a89c90d2e04bc53f41378d26272415589ec825f119c8a240e7829610dc703813681470a7400d8a4101ca025c00a829d0536169402b80a313ea052c09780e708ce13c451d40e787c229fc4e882a321e22efc34282c101ce140421d86530846281c30d859d033228d487f8a32825f025c00a829d0536028c4fa814b00360a4c31f8a3a8147025c14e829b00ae0454051814b025e059c4f984371d7a40dc824416785360a7402b809701ca028c097814b02ce1a4c4e582ad1401059e14d829d012e07dc500412f8296099a051c11520be182c303860f0c1a19fc343869b0caa028c09789f302ce099e2358a0082cf1254224849708760e044f7412f854a0b02072c0970036005414e829b00ae20544108823102e045470d860d0caa00c441640c1a0ee3bba051c4371d79025e00d829d0b92237404b843b086e235446c8d4b0e16099a04bc29d11a20a6c46980a3119e0a8c11b8fe70be6025c35e40a3853a09d43f2405781ca04bc00a829d00ae059c06080a311b5059e14e812f01ca015c40e40c1853a006c0978057104603042d2829b0f7e205c0b3882c80af09d402b4293946210dc50e4057825e015c14e88cf01ca273c00a89d10536006c4e589d30296030408a843707b60ee44ed426791be14dc46b425b852e099c12d844884cf14a45ab425b88d62d72097c12f00ae0a6c12d80cf11d209d43f5425b81ca0a6c5ac812f825e032c02b85c92096033c54b812f0196172482580cf04ea224a0cbc50f223d05fe153854e82932f3c610412f825e032c2e4904b00ae052421b836c8293006c06585c92096015c478894504ea38c2097c0c1003605244b2863f025e1b520a4c0c1002a006c0a4816712f505264ab895d029218fa0bdc13b16c9059e2358c4282c31424283895f02762582060c0cb0b92412c0604137a11627b202bc5c90196412c14e8057063d044e06588fd13ba033c8258ac880af006c14d805701960a742e48113209627dc5ac4113802a0a6c02b858b053a044c09b891511a60f6c4fd90510b5605dc26484b30d7a24642ae90a309b904de06789fc82270a6c02b8b5901cb172471c40978c8a04dc3b84057854608dc2c580570c7a1944884825c80af0a8c165401b802a0a7414d805700360ad40898161012e08dc151817f052a162c07282930c8a05ea072c5c30b92032c1698295054603944ae894b07b61bd40b3826681cb170c2e480cb05a60a642c582a3056611f406785450c7a194435e80e5022a096c15f85a920ee050c2f2819704321404258871502ee356c3b48ba3068a3d4a14cc2a30b92170c22388e5147628a408a82990ee2119c32284ad0ca23e12223c2a305260b2e3228771046e162c690429581960b4c15185c30b920a5452b8a3911c6289c23a8298852b0a5461480cf12f90a5615182370b220a548ca824905961ba432885df12b611042908976852b0a8c11b8143095a119c098870c82ff058400d8097054608dc2e185c90226005414e817f052a092c318863b0bba1dc437386b905c704c482b429594ae28e447181151a0e1924325860d0db20b8c439876282ff058400d8097054600542e185c902260a740ed8a55052619143b8817f028613c4878846701ce109a0bfc2a3046e12b4233817e852717242e186510da60b04439910683b7162c1518237049618c42ee817b9a421dc204bc1db003605840bd8467053a2ca44f580970ec505ee14d85c30b9205ea0edc29d01960b4c18f416180360a7415a8015022629b42e185c902c20a9c0ed8467052a0a4c37788f9154a04542e98b7685270a9c14a80cb05a60a4a14ac9d1119e07dc4ec4293852a033c1498a99024219ea14ac233054e23bc47c91070da619143ba41db8b861724256814303b6032c16989d711ee0a4e0678a93022a09220edc2a70d72274446789d9022a417c2c286071fd617742e782950a4a29420b0caa711f6276c0b08115058e18c431b86870bba18346f48129028612b423384490a522af2089c2b5002a0a7414d85c90b86044c0ed8a71154e23ec4ed811502c20b1c14986370dc212b20b0c0cb05a60582149c46713b608cc47d8aa7022a0b1c31886870bba111c14983d707b62bcc3f041db8226))))) (q (q (q (ReplayFast.packedGroup 6 0x241d643858012467211dc00904750e060048b3886db00244db431f80120f12188c00906210bce00485e08597002487242c38012434a15ac0091bc10576004815c84c7002469b409b8012026a012c009004909560048fe4849314c45e1422d84c603da050c0a10459043e17d87508107020c06d8ce901bd038e16c879280131c1414280088117064410140558aee31ea028c05104a9014e38b85690dbd01462bb840c802f3efc2738f9480131c1413a801700121e2a009c2491e61002615a87a7056a002400981c300a20d8418082c28027070c3d380511d9d002602a805300a2004c004808b01c609fc28d81cb079a20ec18391d281c70b0c045805300a209fc1658501021e0144009800901c60c041b042cb84fe0a2c3a982f301960b2a179c08b0e450b2e39d91150fbd022e045810902b20b2c0d286f105850b2e15a87a685871f2c29b8794856b09fc3a982b50586162c16585010b521af4829903b0e750b2e1fa80090026038c0288053021e0d8c1b08d0d05d2109c15287b485871c74067873a856b0a2c3ef42a5885a17c214cc41b1e810a5e1248f2e852b26e429d8be8852718743848e908523145c18385b50b824282147c957129e11cc4b24279851e444c13c428fa23e0c6a13cd11f0631099e7e3832f1fa5097e3e985310fb909362d08425223a15bc2bb824c84b71624550424d96623672124c41b08323eda11ac7d5081508761f8821c845f1bb41f58f2c843b0fbc012421588060fca0fbc4331139076e62283211905074e7f48c71188a10a4612417b984a081c529416782c6074a0b0cd151c9204c471b4139885a224a09bc06f0e7104be80e8746825b44f4632412b88d611a45d741139fce3fb47a740e787d2108a060c7fd019e20a204fc6d11919025e04b8beb0a7626ea04bc539101d01ce29c8537133d006e1f38936802b030402b89790036015c00a80c1013e01cc0738b110b92044c60981370196025a089cc4f022a033c8e086310c6e1774306812a81cf0054060805718b2030402b80e7022a2c9a073c07301ce033c1fa809f0296015c00a80c10e1e182c303902f0cfe1a1c2ee811317fe0a4433b812d1bd1044e8e08b0a81cf027c0a58057002a03040898c0915f6045402b80c1013e2bec07380728227027c02b8015018201cc2e481130272052c0978115154a412c15180cb1b8104be82580cb176e04bc56141398226027c02b8015018201cc2e48693115238e409c41138182015c42685c92096032c0608057013e01cc34981608183027c039801b002a0a7414d85c90f66044c0b3817b0516055c06f85c30516458c0a581db019e07dc41f8115018107de1ed843507fa1a0c30787c51095076e145889282f70a2c3fe4167802a059c14587f282cf172414e87b3002a059c145888c82cf170c00a9163051621b414e85c90f660a2c06f8073019e044c04f814b0536006c0ab84351dfd044e00a801b053a027c03981130516228a089c5c90f66044c14588448227044c14587f48227044c145888e8227051410a409f80360a6c5b98015053601cc02b829d0b92170c04f8b6b122a2b343d98b5102262d9c14784351429044e04f80150536170c2e4829d00ae2dac3d98b51159a2454039915f166610d46638ef0813f015c14d8b8b0b920a6c14e809f0f662d6204fc01b053601cc2e1809f086a044c2cc85b5049a059c28e825e82cf045410a91c1091a459c318411387ea015c00d8015053a0a6c56b8921022a059c824844f0d15027e0398057002a0a7414d83f50b92044c0bd8279013e2b5a0bdc17b0d0618e473b82c7107905ee73b8ebc82270fd4089884302f62682089c8fd022608743b38ebc82f7033c14587ea80e70a7414d817b00e60a2c40b4073853a05ec00d801503b627ac5208a3702960454414827900e6275a0edc29d11c105ee14e805714a5059e8c38b8e82c329bc8978b2a827340c43e24137989e04540978aad0d2622ca097d03b207a0be2096c3db1d7a378c1ff84350a520e14268803905e504ae5bb8e1b18e9039e1248c28812f412c60940738546190c17c405781ce04ac04b807300ae04b421d86fd0a0e1424097829b16fd04be14d813b16f1039e095809700e608cc02b801b002a0b1c31886870bba04bc09b80e71e6a18cc2a8834d022a37a4225852918dd039e00a8057012e01cc095812f026e076c00d85070a12039c21c8139181a2aa434988ae827304ec63040e78256005402b809700e604bc09b82c70c62177400d86e5069a04540734137858e18e436386370c1a18bc37a8e1a825f025c02b80730256006c09781611e6a2592097c09700ae01cc16386390d8e04ac196843b0c5e16b4830817b12e504ae04b807300ae00542e4812d0256076c097813702721c2c094413991d61a4c3f64137858e414c32886370c1a00c43e28bb30b921c2c6a582d6825f025c02b807302560b1c31b860d025a005409b87c5025d04de02b8097025a446c4a3412fa2360b1c8298651128600c4605412b825a025c02b829b025e446c59b8b59012e015c03980150536352c095813708f61a4c42d412b858e18dc30686310d0e08cc14d858b0dee11ec48c8b671686045482f812b091a0e1c224413794fa14dc53a412f802a0a6c096809700e6015c2e4812f0e162cda097d11b058e18c42ee868704662d44488811504b5) (q (ReplayFast.packedGroup 6 0x137a25cc5f1089f0b9c283850918ee0c4428085e10312137c186823486230b9c28086430caa10a43058b9f031238a426f82e9125a0b9c25c82310852194c2168877089e0c445d5865b81d6447232ac64305ce018c28085090a0e31dc5278ab7183a0624118843909be0ba44b88653819e1eea321c5f10bc3141c17385e08973018c544418d983a063463342e7897204ec173842882330464844463d8c7a264429989948c7b14d429d8b9485cf0b9c2848643097218f4219813b00c62acc61c88b905a609fc3178c7f01962d945248b79028a443a31ec4b902761424031863c89733d0c28082e7138212e48d546438c8604ec280864305ce12e48d58f428c9f10ec45946438a12018c5598c610c862de44b5864988763f9c363865705524102321c5090c5d0f362bf83cc8bbb0f84232810f07e6412a173c2e70276287c2ee84390be117762ee817705ce018c7f189fb22a22aea2eec5dd05cd18f663f8ab30c7a18be14288b88c1f448c4b545e58a1231fa173c2e70c1e22e2173c5e505ce31fa2f2c62f0c1e1794214462f8c1e0a14317863da09a1aec7f58b790c6f1d8c09a8fca8c5f018c559444b88963182307c5090851179621c8c1684c309840e544d9861a113e22782359e4232020a8c3ed0b19018e031815109b20c1c2f28235060e18ba23ac9eb14aa11d44fe460b941a141c52745e583161792227c507089d181e41d8f42889f183c5e142358c1609140a8806304e6140411a84d9060e181c46388c1117e227429f844f1166429c26f83e50be70f9c2f94607860e45a226cc60b04ea181a11ac15100c616841f08637060e41d411a84d9084918de0a886930c0f22fc283887682a309ac03181510c0e293c2838a0d14a218bc181852c8c5f294441d85108c3b14ec50b460d94a2144629a897e830314ec5fd41518c16060403185010a22054460e8507173e18740a4415182a2311c723897a82a318340a8850100c618742838f43031209d4304461d90d20c0c1e1835f00ce17ea0a8c507175605445e1460f8a662e5a0a8c0630a0214d40a889968c1b30f403185010bc205460c4815109bd144630581810c1a30446138c211dae1442306c60b00c61404307860d04ea141c2fd81890c11183e6428c8b0a0e2f248aa853310d22fea10ec21d08a518360c080630a02320461e8c670bc214cc0c48bf109be184c1748bc106724042305c0630c0f14048d44511889e30020c0c06303020624303418180c606042888501117e141c304c8c110ee14cc30988848c0f06042fdc8c10a6a20322a8c551142d1596442853311810da679e8892849b285c5288369146d06368928970830303b4031857d04e615940c68181049917c65e18535132d159607680630a02447426d45118afa140425c81a70a22290c2b28b350be117ce0c68181004917c613985010e9244d40c680248bcf0fb48d745e58a02137a069c4bb097a034a2f0cc810a6a26fa2efc08d01320f422eec4b91d85174e06983f08b2343e44a2458d8b4246ba2a8c53314a1136605c80db0092154211ac501234e09cc26c8573097a08d22a8c2730a02137c26d83130759151e186909f1c590c46139850109be0bf4188454588da45120acc08f02b114a645684371121116e22d85ca8a4311b41ea412d825a312a287c6150f1d13e65d48bb482330f8c22e811901761162278c57f0af216ec20444cb8afe16dc1f18578898f140427c44bf88fa0092259c2e9204d126e22985c50af1083610686b285e711f417940d381b2034a24cc46507ca09541f9830f081d11f64018408888f10e440c42e78a12111a0f8c8a1085a225a031c47d00c6140c13a88be80c711f4284806304ea21da031c06303e10a262988c2083e309bc23e81f10a0622fc23e81f10a062dfc2d280ab0512307413f917d1636140c61e91810b4a0b9c62a83df098e1b4c24c8c8485cf426c25f428983e211f42818c3d085a12ca0f8c275093609bc0f88275113907c623e850904ea21dc0f88275048a167c144813905ce2184453884b07be11f48c084c70da6231c24cc473220d0a2624c827509e211f40f8918105121af435d90530996212a278c2751c8e224a263d0530466344426386b489971b9421184ca89670a2435e855d0965132e68884c70ab112fe29b902083e309d44598275113a09bc24c847d04ea125c0f8449b84d620a20f8c50910c216240a5828903e21b1434b849b0a7214dc37c44b38996409a24cc2750ff9125e45984311139122e2988c40841303bc12640638b4209cc28081a722da44ac1b78eb923623cac0128cd500c608241b0804d039511f613a88b881a7034c012447b84aa0fcc36f42e788b616dc2bf909b2112227c05d82e7017911d61538fee889f11b421885ee889725ac60b91251491039e23b80e68893264c2358473174d111e2988bc4886b0ab47f585dd208e119c3b881110bb510a61248bbc884f09fc43b40e581ca29cc07285e71589039607282a30fe22a2a211c3d70e810f361f083cc8807095420443ff844e08ac04d43fd811a056209bc08f02a500260048136849b0024126421d8012087211ac009046908be004822e816f002405b43f380121f521f8c0090915077600481dc87df002424c432780120c9a1f5c009097d0f360048546878b002469143b98012464a1d6c0091c050e2600486dc870f) (ReplayFast.packedGroup 6 0x8f62988b6f16aa449448c40519182014441c42178a622a32028c0510bf502c60658531207627e2028c58b00ae014414e80b1032221842d486bd0d8e191432b8578832f142443b405180a2015c10b823d032e20742998531088e206c4348824832f162c2d486bd20a608c4078903b02ee14c47848197033a224a0cbc5a50dd61fbc0cb83f700ba1fe211ec28d0a66206c26388190866207c107823c851b162c02b8461046218cc06582d3081e14c414686f1061a14cc43f843310cd0a3644d84330a6621c42638882842f16942c5805100ae16a435e9053042e2ae4449819d0519085e10b84651e150a3621b8822842f085c411915908760f8440c8407060e08f62988824842f162c2d486bd20a640ec065840f20963dac2988307089d062e0c184dc80a3014441c40d394da2adc56082a721cd014602888c0811726cc8c8899c80a3162c02b85a70d763fac028808b0c6e4552045c3d900a3014414684b3042e015c2c585a70d7a15740458381047a062c26e80d302250e060458051051a015c2c584b30b4e1af42ae818b16b2034c26e823d8ae615d42b386990695034e1748401019608f41a5408b851a12cc3608051002a015c2c585a70d8e195c35d8feb0d7a19140c585a501a605342e9831305fe0e0420281c7039232ec0da808b0bb224943b484af08ce112c2268763165112ce2fd80570b16169c35e90530966030481d88288183030444944b380ae162c14685a710c2014409d86bb1fd61af482983770a6640ec06590811109044e613811318390dde1bb8f4f14a90f6629a898e851b1ec410b83d9194d08f62b5823c80a323040288217051a12cc5448a9f064220da028c28d00a22a7c54b88f71c8e204a146c5fb0f62132c1468fe70d8e195c14e818b0d7a19142bcc44d1095132e26587b089671ec42598f4506e2146c0c58612896712cc29985310a6a21fc44d8869100912ce7f386bd0aba01443d8889303ae146c25944cb851a085c1ecc53107b112ce2598ffe851b169426582170519132e5b184cb10ba0c8442844cb8f62329c28d818b0c26112a1f8c533167d014602883ef83ae0c2e28d830706c2070426f421587ae1022028c0510f61034e822871101a50146028821503160c2a192cfa313110c2e3968f43208a034e06984a2842b2704028c5a5051a075c0c484c503c2183c2d285d300a2055c3e783cb199a08520a6c29d06160fbc26e8575029908567af8f77037607247b18e5d01b30cec19240518312174c3b0857f08c2168c02882ff062613541f8823b099608542bc81c91975014614e830b07de036402845d38ec2469c87a84df0626174a12dc51b04b5145e28a912a85c3145c0cc421585c20852329c0ad1ad1190e2de82008a8300bc2a043f18ec20fc20eec76103b90fbe3b083ee859f0b3c0be460f842e1ec2305c7fb0a6218263fb90d510b516462c884370862250210bc27f042d01f603e8c948bc3004403f804b203515de03f82018406080411381de842f085c3db89c08a4310e444b45098872224a272c4e5175e10b45d144e5886610e46024479982e183c524444fa2de22b2173c1891e85015e1738056889714cc5a4425b8786096a173c27f05cd0f6663c8c7718fe044e29f811286ef24ac52842e785ce015c0eb850103160cb43044365a12e426c1f1847902320bdc1bb408191ee25d4465891f0102242202bc05705ce0d940eb88690bf50d9602b8564860b14c464042f5885a254202bc05705ce140481c414f8bae053c38d41398272227212dc30306c904a60a4843704b503ae1ec895280af03ac09485010a8e03ac17381290a02184c1e1805700c63f8c1178c21229231aa117c22f0a6a232a117ca1f229614d406784371c6a2612094c0571e8503ae4e0805785ce03ac094805681d70b9c2bb805705ce03ac094c83b0ed23872075c2e701d604a41178057050a125a12dcbe30a6631aa117c2e701d604a407583b105ce018c12d82f514922acc71a870101960692075c70101d63fa4173844b06d2140c227818d22f903ae182870108960b9c117917d0b3a03ac414444f8b3a03aa182c3b100c6112c12d82f5845e2904516852114a908be03184e481d709cc28091691d720bd4182802501d608ba1c9cc17085a30e2188ca41086e2892152c5890b162a7202bc39300ae0b9c1e182a5060214041b08067098d0a9617388690a120c440c685030895015e02b82e70e020c1c41d4057854a015c1c982e700c6169428087010afa0624714856d1e56113c1d3900121d50a961c984ab05ce018c380818910760ba42a1835505660a9426c85e0854b018c3d482a515f21f84153918a8bc339fc7dd8f891f5e00b42718dd089b3052421683f397ae14cc620439387260b9c26c83f3098f0c042328641034a426c1f283e7126e406a1f9c3bd04e6069432080d107ca02dc13983f303461a446b884c6872704ec17383930aef0f0c380439385ce169428085d909b20ef42bb80570b3a456c2b6855f0b960e4c8b48369027614222bbc13b1fd2142603185a50f5e30fc272c4cd0a6227ec55d44d982761c02267c4cf09c912e6204886b07e504b6615812c86230c442818a3d086e2882227cd5b19a207ea213ca690f8d0c4651f8a22847b15dc11e918285cf0c4421382e70622141c13f88be86230b9c2808311089e10a425c818909b2))) (q (q (ReplayFast.packedGroup 6 0x9761418292845f1a541664215874e12b20f3c30d079507760af87d70335067676d8bc8830b0ecc5fc414d81320ae2073c5a101da039a0a4c3ad06da1e7a094d171095d048659683211689034e219889a8163019c1e1835c8117433c1f583b881032ddc66482c680a3020455d805104fe020404580b100ae034c47b8a9713ae048454440d39e8a3ca48ae85a90d762a0c7f580d2824310e489140d18e22128c82280d101aa0eb2045c08101624544028834b011502c6040837081173d14040c08b029204a4040858b00a2015c0c280b10b521af436386450cae05340908b2119163f840f38a6a824307742c580570b521b1c32b86bd0aba191446489a513120a8c17c82c1022204540908c570eca468c4d54185829204a4040858b00ae2944118814d01e216a431981770d7a032c2519053143e06744ba414d82523d0a045c1290102022c0a4858b00a2015c0c280b10b521af436386450cae077410a8b0d029a26ca10aca1f086e25d40a58fd11641061609480810b16015c05885a90d7a1b1c3228657064a266c1518fe105820afc0a581e71191022e0408129029229442c580570b5208c431980cb0d7a414c8948177030a1b1434b808b0a7607bc10a84a312ea067473a8c0e842b015c4cd8e751271022e4d988c9224a052c4d284a3045e18f421d808a830b26345b8891d224a2d5c2518ed0829b0a8c7f081e7057d05264e081298b160204094829d0162015c2d486c70cae1af43228b21030a1132094c1290102162c028805714a208c40a4834b029a18ca0a4c08114a208c4094858b00ae18cc0a4814d92ea033c610414994a231e402b80f108ca08c42c58633019616a435e84c9042a1ad2094c0810b1602c402b85a90d7a04a43808645053a1b1c32b819104b904a62c580570b521af4829808114a20524094858b0162015c2d486bd20a60204528903b01960b4c38086f112ea015c2c585a90d7a414c81d864518822f0c2198789164104a602b808114a2162c2d486bd20a604a40a4c14d033a0522094c701010202c402b8a5101e205dc2c585a90d7a414c81d80cb045e04a400a858b0162015c2d486bd0c8a020452880f102ee1b1c32b825d889a2c820a6c08112e904a65fa897518d6162c02b85a90d8a1a5c0a58ba923222f0a058cb8501030534058858b00ae16a435e86450102455415581450a9d02c6028827f00ae02c40a6825d0252083c2c585a90d763fac171828d02760dda146c58b0b521aec31d86bd20a60674146897a85c7162c2d486bb0c76309c512828d85560b8c2a7425d8b16053402b85a90d763fac35e86450a621a9c58a8fe10a4a3d3a0a6c05104fe02c40948057194e083c14641299e8602c42c58057002a112c2d486bd0d8e191432b87010252064422683748253162c02b85a90d7a414c0588129029a162c02b85a90d7a414c1c082d2829b14cc12e852c82533d0c1818051072604a40a686fe87270c0c094853317c6015c2c585a90d7a414c18180b10a6610ec3808b9720ea0e06065903b0a590c0e2258fe70d8e195c2998be3127641041558bfa85eb14c41c941dd81ae063618687b8829b035c0a641138a662ba2058c3f700a207740588113031a08ec512842d145906362968113816207742c580570b521af4829805101e205dc0c687cf0226096c075819d087224b2154cadb08662bd2089c0f102ee044a0c6c58b00ae16a435e9053031a14cc12ec149033a24ea0c6c05703ba02c40c6858b0b521af4829903b01961bc4299823d87e610cc5cb418d8b1616a435e90532076032c0788177031a1644299819d179a10c45e5418d8a660634117c3070e62102a0c6c18d087610cc5ea418d972210c45c941138f9e16944188bac81d730042198b9e816302c428881dd01d6097405880510276096c0c640b183ba0974075823d0162015c02880f102ee044c1548a1f0e92448c11742a986060f0c191862106b9044e089912304b604ec117c953125a0c844b841138276044a0c6ca2d141a0c8452740eb8162015c075858b0b521b1434b88e1148228b4237914481d7097411e81dd0162015c117858b0b521aec09d8869031a12dc2ca82a9224603aa154c947182219245cf425d847a14b42998149224624ea11ec1dd00a208f411d852c847b162c05880570b521af4829903b0196077407881770946015c2c585a90d7618ec118823d07e5077602b81dd04ba0aa42988a2b085a2882154c58b0b521af482985311416067417a425d83ba14c423c41dd83ba14c43d7858b00ae16a435e90532076032c3808c39034a10cc21441dd8a62097405887af0b16015c2d486bd20a60774293874d162909763d7858b0162015c2d486bd20a640ec0658701034a10a45dd8649190d08f615480e904b9077681d842320a102c61fb8ca70162014402b81dd080208f409d83d8847b162c2d486bd20a60e0411e89fc8803096c225434b8e220ed424c8e2c83bb07741ec423b8e220c347168fa10931077665381890f9e112a0a6c1dd0ec206440a6834b233e0c4c11d40b181620fde13f8050816302c402b8ca7051a27f42c58b5f0b4e1af4829903b2252032c0bb84a308950e0648689130642246a058c05701620a364fe858b0b521af4829891f047b06745ac40b18162112c28d8546816302c411e89fc8163162c02b85a90d7a414c22580b10349) (ReplayFast.packedGroup 6 0x624822826b06fe078426281c9037609d43568427018200140ec8f02884f109c764815f1d9905ee4bc817b164d07660ec8f1081b303047818f191c66036478343999c7e294a08fc5cb0732080a080c56d0b6e16f409d81891c5212ac26e811f055e0404330411f838e047a33bc189040119561c58ff90eda34ac18a876f1e9a422214bcf09073a2312009c013052d190600787908527018c1ce428d85260a3231ccabf0be30e74559453b887e120222cc4591301092602b8ff0832f24b431c8641178e065c24d8b970a6e14ec5de8189132d065e3208bc704922e7c06785f10ce2065c88a8275151117c63208057178d09261248bbd0f1a09542f843b59e6e0b1a12ac3b504aa38b2320c28b10ed17362e686228c7309ac50644938aba414c249441b8826106c79f42a385460cdc72643b78cae18e43258080808f0134023437786ee0e74096c3b7025a30ea199c3330c810ede09683b6871b0e342e5464f916e20d415588588027104c00946499ce60cd47d346418682395a31bcf6f066a3972166c00d0599181e0468d4c8beb11940394121906204822f9c30d09bd128e25181208b2342641274577803e00340ca41cf839e1f6a1c9c481072515160c58255214d135e1d684d70aed0e4e1bb839289a711ac2a2418b897a062a12ac57309a6095223dc0b703f90bfe230847b04aa0bfc2034547821e1f3c2f98e2c88f325bc52680cf183511664d480cf1199102e23c83ca872712ac1c943199a660c6420542b988b211fa0c2cc71030a2f1a0b8c1710891018623285470571013e030804e803b002c00e831b236d0c8e2628d66809f01fc06a830f009d02c603785f4803709ac1808641034a0c8c058801a8aa32c9453c4437886e225a25cc4e91f251266232849909710e762a8805085cb0f0c23183010f32429c50484b105ca337c1ce4565898a1a9a2acc53912fd1546298828511811516236894c8a670bbc31b44f98d7a1b1c82986450cae020214fc015053d126e15487008927033c12784d1209d115e13582e180e22922087c3e5021d0a461708290816b00d405a41b78b6e126a041c043010506c60d881b6884310e433843858a6e2fea038c537142d01b6036807108ad0aa6090813b1e8508f6154842d15b908d632a89a2843b0e1410e4215842a12c2090c421024208f42c88234847b108411e81210b2210842b286930c9e19242998874847b0484210856504d612a42a28235847a14cc1f98433178504862108121060e181a090c4f904d619ec02b8421092608d45fd85ad0d8e195c36286970d763fac35e864520a6048211ac5a50bb216b435d8feb1e8608d400a8b4f17f62fd429f8be30cba2f6a249c4f90aca19ec02b85ad0d8a1a5c21085510d2614cc33b83f31786124c63545518b5a1b1434b8533178631ac3fd919089f3108427c8545860e1cc485344f989f209ac2b28421095208d41f98321172d13e633b826b0cf6015c2d686bd0d8e195c32290530aa214cc5c2897501022c821f8cc3309f104862ac812107e215143408623010224d2340cae715d61d522accb4712722f840188aec87e31564499808114210486299812107e112a634984a88a8b284c2a288d68ab32b942998afe87e30fc45b043df87be1562210c26b00ae1a04210468388b610e40ce468184ea1592210c5510182108479a88c68cff0c4c17f81488b1b0f84825847d0b1a036a33dc26f0ac919de2998c8a8c3b18744bf4671819e1f3440585a68acb0144142856483ef07dc43b4427893e39ac0af8e6e81cb112c0728321084d19860e382028cab14ec4e34649972e10ec5f1463d97b614ec4d84437886e22da290c52110f50fde2eb83f68c6f10e41fd46139f46262a25ac6c90bf512ce86e84b5096610dc60b431f863e0d8a307c465034a1d6412a45fb82d63622003c2dd000e440a2e9c9850a762a3a2d1cc6312da052c5bd459582aa0b522b5c56b1389011e023820083b7076c5e34591860e35b22a7c4610a9e1e6203ac7db0e421dac397879b00ea1f022bccd2b0d92130a2b5c53b17f103ae075842d08722eaa2a7d171095d151e84e839a896712cc29c8437134d09fe58a8539131509ae135827e8a5b39747bf8f631ede0cd43a7428186021cd213fc28104f6014413f88c48a4f263c29c8b788a1314dc44444ff82722312214c4290ffd0be617c8e26899710ac4a444c7808201a225acc61096714e44da44af82a612c21dcc4af06620ee2257ce7b067e3eaa0acc1591e0911e687183a088df026415b445b984e3b5c6104451811a023c2a6444b8fb211441568a611595099e133833d06620cdc7e1426784ce0ccc19c8fc0889312d40fd4447873208020e7c72f039e1daa214c8b50296218a211c8850a6e22e2200ca8f17f60ab457743f78b6e116a1ecc537151d029e053820287730cd473f437586ea20321dbca8118a50ece29c8ab28727027c7ec429597f214dc63e407380e60a521c0c53918f90dde5ba83b7163211a462443758a7222e21b8d15d0b510c966578424860716741f584fe85f30cec77042e388863a32117d1b3067a08ba166c02106350afe73c833b1f5105d60ba800909fd06760ce8bc2857311941d042a39cd60cec7c54293867e0cdc7364283850639ba146ce6f06763e62141c3351f2d05560468154829b053483783d2825711244c9812b1771)) (q (ReplayFast.packedGroup 6 0x11948db82010bba036c24e4047808e08fc12080e700d6009417d85710cfe1c02073c239095208fc12080e70e0208fc00a867681cf0f846a584650eb2039a023c23f002a011a100c01507c201fc1d580490401029e01d80a700d107de13581df81be10142c641758b3a003c0ba90c9060506d6208828f08da111a01ec40f007a0eb2010c3e12306008421240c390520ed4425402181860fb4010800d20d613c426a8318808b08bc0cb403f83be170c14d81570b9200fc36f83e507ce0fc42578089016d00fe2e1829b02ae17241c185c30b9216f40da81df00920eb414d8137007e0ca41be804502ae40340fb85c30b9216f40da832906fa40340c49136807f077c2e1829b02ae0d943d1803f0b860d940e182b58d56065a0efc5c30b7a0a6c0ea81370b9206d417a874505960ad40fe908903be007c44f43f18b860a6c0ab85c9070712841c142f58536055c17a84a10ee50e5e1a08196869714140cb42f58536170c0ab80150a9d04e62b78b01214d03ae075813905ea2cec11d83f285eb10cc0c680eb032e006c0fbc7010f2e0e5c7a1401b8602006a075c1f7085a308429881f7085a03ac17a8c1483ef03ac17a8c4081d703ac0c6813904b613620c6cfe904d6015c0c680cb03ee294462084310b1218cc1198b0e83ef14c40fb8c3908622eea0fbc139031a032c1358057066605dc1a5853503ed0d2e21885890b2229020fbc3f3069626b20c6c18d07e2317c0d281f6831b0fc4199818d0312266a1f8c43b08622eac0d283f2831b06940c681f787e214c42514139892e231c09c81d7066605dc02b85a50d121af482981f70de2032c127812984d60e4200dca09003604a2251d13b032d12061638b0e88eb09ac520444788d22572213c3e10d310ee603185a8875b02fc20743338f9e0aa205ec04b0652036c89b84d50179090e199824283eb00340fa4397860e15120d8c347036104863a4812087271c442a3439180e2294a0bac4c102e90dee3078d32843b02e4079406d80da08721b5c69d20950cbe0168d7b04f90c860bb80cb0e92128a068c18901a20aa2188c42118210b9631f8b0e82530c046a583c3214e0b941bd83e320e2337c09442719f7204cc7be4255991a0a9c5c5424d99820cd46f7424980c6067464142439ee20cd4730423786fe126a0bfce510bb105161219136823f02fc2b98f4880f33ec47998e831dba01e47dc40e7821e12fa038c60d00e2295402b86890d763fac0738a370cba453c5208a2d002a047c0a2407194a2148c038414594aa039c12482a1055e05141268070828b1ebc2be81451fea175c23a411f86ce01c652a858513d6039c51b8071144a238408a8de30d161a3c30d864b0b52341c19040e78f5e039c08f82a8828b1ebc0388a2508720c4442f819681cf01c4512814508720c442168197105228b40a780e700a105164f5814513ae08dc02b8a5114aa3bac15686bd0c4e41b20a2ca55028a29044f580570b5a23843638657006227f41388828828b29444f5805711c2144422f87af0b6e15f477989fd14aa05140bf411f83121872038c2550c3a01c45248255023d01c603882558f5e2944288873d04a90c8603189d685fb010c8014195804600440ca4283a18a00b46d3423d822a341a104c2b11c15081e6928a7883eb006400f820883b718041b541d9887e3fe20d8c02f00b5068603382b0833b22e428188c480f30cfc20c807914f102fe06f80db017e101a0bdc26b01b5058e6818d010b9504ae02b80f0823f062415440d980c63892068c26b031221a40688e290ace047c06c85b50be6037c26f80150d62058c0608f1c81b3062406884df023e15f408080d9051621a409d812a82c70ba402b817a8257005413a805103b5047e2be81010312034426f90f5088e172a06cc29b0452047a068c12b0a3204ec6418869020215f4068845f01b2172a068c519027604ac641886901a2036600a8bc706423112068c18902c6034409580d9097a1464434813b02021e7438c84d70cb62eb41c9416382561464462412b81b212f40c48101025600543ce871909ae058c0a8805082c712f411487252336077c1428594825706243e7813b10d2036426a8519020215f40b184ab033a0a6c70e85cb0f3a117c1cb8bad09023f547e48fd9065e04aa0cec4ab00a209ac13a86ad0d62030478f4163838e04ec06c88690d06067429e84d5097a06240b181fd1c3a01440d8919b03be09d40ea81c90a5a04cc1dc4163831202c409d80d910d21a0c22d819d09aa1404135810106fe15f403f83ad016607244408397071e172c14d81f500a219242d686bd037609d4356855d0506030475e81631e063c5c78a8039000d03664348189027604040f0857d098a391482284dd05fa071c058811f002a0a6c0ec81f507220e54103805106da068401280b3047a1a0c0dd826b039209d435680d8847b140425585930b521aec7f5842709ca2cbc733823c884f3f547c78fcf039206ec16e8e971f3a0cec6d04207831213742be8101038e047c822886902760ba428c8207002a2f1c622842b1849081e4bc8c83002a09ac5e38321040e300a0ecc1c70a3207640e48426840f2c0c1038a2e884f06242be810109ba047c14d813b06fe078402884ab05662e6c04f8edf093e3a120ecc189038e15f408084dd023e0054822851910d2076413a86b083b3) (ReplayFast.packedGroup 6 0xb641fc8b59057a345c0dd8d9303d30cbc6d08257016603e20b4ccf9026633c20aec06b1a9e04cc6df403982d232c401c8c9c823b12840ae811d050a0ff20edc275073906ce2be857b03660d4c28f41b3809201ac6608dd31b0e3794016819519b60574250832d0bbe016c1bf83950bf233b4301807a832b04cc6b24049838606b42bd855b0abe13ec0248c83095601364978b04809301240d6855b0386157c02684fb03660ba42be857f0b02015c2558df91982369470a82dd09d2116c2f4832d0872060418a91330d7a0dfc1ca81950aba33b40f083fb03b636b20e7c4e719e907162bd857f09fd012602481c3032e09340e281970692073a0e2c1c3032e32c40e28dea836715f42bf82df07160c7204cc57b013d01be075809e80d706cc04c850100d615f42af855b0af601ba04cc099038e01ac0cb81e9067e382a0f4c06b072d073e1a28cb8838b0d3c1a38dee837f37ac1a48e0a82d300bc0168d788133071c0e28cc080df13ec055406b813201bc2e3827300d60cb42be857b036607140e381bf1b4a33046dc8ced1b0e1c640e781e9040e05a43944099838e0262050c57f0b02030204cc099038a06fc2bd832d0142231412f8cc10412017c24485ff0cf208dc24d83c30776381212fc57b118a15f40318d1b04520dd2104c57b0afe082212ec57d0af6392a04cc0a100ce097404c857b063e46e407580571c1509761ff822b8afa2702113c4cd0b450286050855f0ab6071c0d984fa8143071c05042058afe0da2050c0a1040a15ec255809f1c29081610282270456097404d857d0af602ac0e28f66840b15f42bd80a121b907ce2bf858101bd05a612b839c814315f42c080570956385412f8169040a361c13c828f073a095c29b853114a205e40d9826f038a3694660827d0c32180c6d68ced03e60282147cc790a7e31fa13cc57d060a31da12fc0570956385402b8db90a4a15f463c90c7073909762be87a0848332842748cc4847f03c41909114843707b410d4239873a318211aca410622257a10bc0550d7a414c0388d1104fd08060e081c909b507e63d681f8829309ac0a4861c83ef269c29c8c16816f10e405b40ed82ee03b20fac463003a0f0c1cf41e584d601c20dacfcd1fae110c7ac40a385c2344405141af893605dc82982e11a222c520d4c057093605dc078819f842e2ac2076c0ed0c39061e29a897482eb104c14c4017802630f40ba8016830b06d414784d312a9060602a837082eb138c25c41659f7a12347b6412388c6040418b40ed9a22184a02ac0630d1201548bf83b880ab015400880630d12271c07680630d124382076c055041e015400880630d1208d40318689030102de21d8c1080ab0ee42c380630d12321403185ad0d12015413a852080ab45b4031819f0d12061c0c280b700aa03b4091816481db061405b80150e320ee42c185e707d6145a02ac0150e320ee42c180ed1ef6015439981af004a06a40ba41af8246126a0b2c509117502de0cf80630d1206140b281f504be02da0cfc13b0309061e03185ad0d1209d421b418580c61a248aa417f8abe15f40cf4093819e024a0bdc189024105c6067824f069a42620b6c16d03d207b46d5416d9ade07946b9416b8b7e171c16a8d1a82ab015c7254151918a018c14b414993f6174a0a3ce4f055104760aa815c81df051c238849481cf05dc24d40d181be15fc3c740a790520b1c425408b89022902024c1c306c1011e0238d4b10761c02023cd4b060e1c02008c3e10b42011c06880110d260124026808b0ada05c4278408b8032011c06880110d26012417b804d0b420f842bf816b096a1bb407783c502da02442a5836e809335fc83585bb00921e7c05383e102921bb200cc26f0d2615fc1f085a1008e0344008801904ee022c25a893d0f3e05ac88281c102ae10440e180ab0c163dd473085411ee1022e13584a902ae07040e18c9b0116018c214408b8382330a00cc011030e011c08e80e70032022a073c11d01ce11940238693079a1d640bd82d2823b00442b685a1035a070c27d40118d2600446a580e781a21c02053c26b0c2900461378151002209dc24e849b23710046053801109c2011c0a882d304ee095c1f0857f01ce16ec23290cf02ae126c13c84290082069c1e581851eee3de472d8f5d1ec20d3c08e40e787c2054420440a782a2034400a83e1014e16ec206866104ae039c44381af055d039e0f082bb045207ec10186bf0076328c64f8cab212a09f2053c015014e071c0fd40a7802a1c6400880470f3e13b41f0857f137a034413b8151014e0f341d58200814f1684077919b04d1004606882770a3e00441f081511a65004600a804702a20b4c06885a107c215fc053840d0b76065c3cf80e702fe004430391cb0891029e0a880d104ee011c0fb80ab014d07de2d0857f0af21e7a053c01507c216ec661840d0082029a0bfc0d1008e16842bf879f0af2011c3cf80d10b4200541f0857f04ba029c00880e682a305fc461408b87c215fc0a8808a82ff07dc0688277212e052410084650bc10526077817a81a3040413b801507c206240a48313100e03446fd840d008605fa068c2770b82119406891b8829300540c48719008e04043cf84bb02a205220b8c26b02a2036a073c4c30bf6003c0b840478aea011c71780e68403126c14a40e7847208fc12080470e02)))) (q (q (ReplayFast.packedGroup 6 0x37fa042c0850afe160406f806b01fe042468981311a9d02160358cf70af615fc2c08085073209d41ce857d0af615fc2c08391182e033c4b5408580d6028467b4075992604c464c4003835a000c0f0816f03c206ec2be857b0072015c86e403980d6374c6c381e31b71000e0dd81ad00d6000c2be857b00723344130827504ca09246f2813d1a3900e60dd81ad00d600742e381fb010a091c0dd806b0b8e06b40fd808500ea00e2042c57b00ae271203ac06b1ba6021c6c34039835a000c0dd8cc100ae15ec2be806b18fa16042e38c9d22ea07ec668826104ca32b409e8c928007000c04881bb00d6007401c800309c2171c7028247010a06b403a4087805a07bc3a3403980d6007404381a30072000c270857d0b0206ec12380850e861bcc6c3802d00b617dc2fc90870bd61dfc6fc896702de36e40578283013314c40be408780060242042c24706be065a03ac2031b0e259c016805b1bf2197c6cc4039800600740358dd31b9232a419d8515032d000e01c84e1003a069c1cb832d010a1384350864d210e17fc02d8d830006363403a407b865a01ec042c50d073a142a03dc64d065501d60d68d808073007465b803900df0ce40cb404992ce1dfc65940398a020d8c00ec01d0a0202141b08039003a140444580848073021c33a807b00ea012400e803900de026c66980290131026e33a806f005a02662be857b1ba213840d582750339021e024801d010a00e403782730a020c7a03dc075010a0cb4024806b00f60dfc1c583951afa37140438ce680f700740428501111615f42bf8617009216044c1849b0a8601ac2e382030af615fc2c08d7d1b8a339c67e81ed08b101d602480751966259c1c5807a80df14042af855b042613d40374075803a0214280888b00ea012403dcc9d00d632a464781ed0b8e080c2be857f0c2e15ec2c08983093611646484075810a0b7403a8049193a01ac6548039065a00741bf8395191e01ec302866321861dfc66284e120f9021600e81970682094a03bc06b02da337466981e319b101be2bd806b0b8e082c0fd8057138a02646ea8d8b03c636f201cc01d0a02012403b401d807200742be83bd0e0100e6037801d065a00e402480851c1636141a98deb018e027c016805b0bee421c16c855b0ac20cbc07190e904ae383c0598d39083e03e46a180e91a3102162bd857f010a074c042825d0ac2081464b828500a102160248039003a0f24161857d00d6171c803406f803a01bc03accb90abe156c2b1857b0ac20e941d383bd078232cc65e841f036e06342098bd880df00746608353009200e419685151a1e33140dd8084803b00e4024857d0af6065c0a0851f09c201d465c82c5193a32e40358ca90b8a15f42e3857f062a0e541bf801d0406323c037807b077e0f1c30285ed0136432c1088ca080eb15f42bd80490282147c2708141032e01ac2be857f00ea022405841419982022470540918376330201cc039009202440a085151b0d05060488039028214546604141805a00e4048832d09c2157c2ad815d06a6379427d912d032a084c02d8141015a17dc7089087064e1dfc6fc415d80721c0c048411d865a016a063c32d09c2382c65c8353005a37ac02d82d91b9617da048c03909c20124035857d0afe065c03a80911c1632e4058cdcd066a37ac18a839519d6077404fc1bb1b3d02460448cad0266050464c8cdb1979022619f819680eb327419f8d8480df065c2bf80b7133100e601c857d0e0100e6024806b0afa171c2bd822b040607ec1ca80890ab601d42b08091083e01bc35f8038812337940a08e108113065c28f824c810f154403d4085996232740718ca080ef01ac0e54039865a12ac024855b0af615841a98039083e016c2fb908700ee027c075874f1b3d01de7078df11c260b64366406f895615ec65c806f198901d6024806b0b8a15f42bd857f0ac20e9c03b8089012246d4058838903ea126c03a4077874e012403581b3007201dc6f78cc11ba6361c04280ad19b612841e8832d06fe016c2fc86030c2201ec676871f1bf20b6c17885c50b8e16fc2c08e0b07f2058c041c109010502160358077198201246c381b31bde00e46b280870bfa18b404281ca810f016c0d881be810b01ac6e98de50e0e08846dc81e102dd01de02481b3007215f42bd851f065a04740ae80770786021402d85f70bf217f432c86030c5a031c1bf83a700f6021c0998d57199e0e3c6ac85412206104421f847e810f0e9c6eb8ce1071e37642a08411090902167008c9880ef012401c857d0af6147c196815d00d601dc0b48087196232646568c9d17320b640dd8ca102be021431585ed0bc609f43ab80b304ae36bc64940858442086c0f08085191d021e2bd857d0a3e0cb402d85fd0c5a021c063cd7509de3512043c57d0af6147c196805b0bee423c03585c70b7e0b540438d5303763524197875704ae342407f8d1a810f15f42bd851f065a04cc0dd8d93065e095c68d80ff0262345a03bc0771b0a32e46ef8d61057a031c6a3808719d501de03585c70b7e0b5401c857f03d201dc6588c9907f22e645ac41e980d6171c2df82d50afe35e46ba8d4507f20af45ac40778002104403585c70b7e0b5403b8d5708320b6468481bb03d2352203bc05b0bfa18b42fc860300ee081c6eb8ce50442021e0f08086840f000420c84110afe) (q (ReplayFast.packedGroup 6 0x244001801d00460cb400480050b8a171c2df80011a0a33ec0e081b9039233cc67a84cf02c5008e001801d06ae001489680090b8a156c2e385bf0af615fc2b08067004e1044212800101ba34140b18f9b0045009e001801d00ce0714004401d80120014001855b0af61584013801d0052261c082912d084a06e4075804d190500a600280030afa157c2ad857b003a00a40cb80370011009e0028197001215f42bd801d225a02ac19b8e0480130014001857d0abe156c2bd80270012382c014c0ab037213da013c009000a383c001857d0af6382c89684e31906019c7c8402389c6320a00ec0050006156c2bd81bd02fd00260e48002800b15ec00488c50056000c2e285c70b7e065c013810b0392001467f833d02c500160048ff3004e000c014806b0b8e00141018285039202740ff81050046065c00485c50afa16fc2bd801d1ac236147058d19027a377c13184ad044d00a60e08002800b000c3108003004e042c0828023032e00242bd857f005201dc00280331a8a334c6c2812709960002019c003004e042c01180091496041401481970af615fc2c0817904ea0a1451389ff21760074032400580d633cc67b81ed000900a60cb855b0af615fc2c085611352116467f842b084a26ba013c0091489008e00480030af6043446240098006008c0868027001215f414988ba8013000c011810d004e0724004857f0ab61584705841f03e1009e014805b004e00a40018023038204342be857b0afe160414980330072020c0a88cfe807301ac2e3820300d615f46e68ceb03da2022019c00303823612013c53d00523fbc15080030046070408680a5032e041c034803b001a009c02081c9037200cc5c4839d0072141c0248d8500d601646e18d1319ee363c17580b480b301646cb8cd705da025202cc15f033618642f588bc807301ac6768dd31b0e36940628d1c8067000c035855b0ac6095c031805904d100a60048003004604342ad857b0afe158420f84fe801314f4233800900ae3902004c06b0b8e000c01181c1014a00240fd810d0afa22ec1498811039200e2011c57f0a7a160401184670052017c7208927005600ca032c06b1bbe373415e8d6080bf00cc011800300d609cc031806504c6019c0b540338052008c233853d0afa065c019805f0bde179202fc029032e00cc02dc0030392382a019c433000100a600185c50b8e16fc01481970066042c67f8439009207240b140498afa15fc80c4033800601ac01d81c1046e016c67b8005012a33ca014c02308ce15fc29e80030b8a171c2df805b19fe00a402b81631c820d6425884368053016c02f8002804700cc001855b0ac2008c02d802906b2107c024806d1c22382c209800080db016c2bf80030afa15ec2c0815100bf04146e74049800615ec2bf81a119fd00a601180330afe14f42c080290092017c6b08dff0f92304452080cf12ca04cc7f7405f8afe0fe4357404980b6000c0338cff0ab615ec2bf8561083e0ac2014c0490051016e001857f0b02042c06f40498afe000c2ad857b0ac2107c0d04029800615f46ff8deb0f920d5c70580630471008e019857f000617142be855b0b0215840cb80b7005238246ff80490f9237ac6088a4100820b3418d89830046107c67f806d019e0612024c57f016e15f42c08dff0f920d0c60882ef046900a60148002806717142df84ac8057019c001402981520ea200ec42b0001000e0198087010a000c15d82230c560de402f4003810a00740018087006600a401580491a36095c197807500b6218203acd45038635940318a4480b704d415e8a4501b2231a024c085003a021c019802904ea017c2fe862d043e016c03a8d5d09de012409a8d5c80eb0214043803300be17f4316821f0bfe19e4253405b8afa0eca024c05f0bfa18b410f80490af616041c8806b00660214001808700be17f4316821f044609d40cb857d00b605dc0bc81cb21fa31fa02dc57b0b020e442be916501e231fc281807a8057366c6a4805f1b3e17fc2488d5e805300cc0438085000615f42bd8029057609bc14282c90c7202640f0809b044618ac1bc805b005601d204dc57d0b02088c31583791b06016c01581f319e633e42bb8259197e33ba04cc5c50b8e16fc112862b06f2360c02d802b00ea04bc0f98cf30386073c0b140758afe160403a4029828601ac0198087032e021400180990396140428a809b0e8e16040158029005a33cc0418cd28137026c024857b0b020e442be81810a721af43638b7918fe414c32b81251dd234ba04dc1ef1ad502660e1801d010e0d8c0cb407581be33d2024c57b0afa0e02019c033010e065c00e835c806700cc0e1857d0af605546604033810e15ec2bf8cb90066012403a8091882213fa03accb9032e15fc2c080011922038417e808301720582024ccb900d6000c64e8ca1010a00742e2855b0b8e16fc2bd857f0ac2080c64781ed0fae1cfc39b827d0962104412b8325125100ce0018087032e01ac0e580490482328428a8c9d010a01d44b385490cde323c6528033012218a485e409182be42fc2f5809902cd01d613a801d197202440008c91021203fc03a4091997217142df8561082210642098c93197a040c86083af09620ae2024c0870006328464e815f010a066c0ee861f191e199c0244087803a021c65b83371971021e00e833b067e) (ReplayFast.packedGroup 6 0x65c232800504d6008c007800b001a013c187807f08fa034c01e83a30742103c321822f074a00dc01f86370376071c304847b078e08741618cb480cf000c0358067034e167c36d8075061e0bec1b685c30b72009c031801b0032065c135802300f6034c03e878101a239a41508083000a008c10c84a510b5020e0d38e69041a07ea03ec00300d6006c00c86db00ea0c3c17d836d00ce069c03d802700aa1af4322846504d60c6420183e70d2207340798e69054220a469a884a80cf000c03a830f0b86019c013806b003601f413a806880fb01ec001801b00d60064031819706fe078401185a501a6147c0cb86ab1d2a1da424f8ee280f7000c13a806a80eb000c035846504d6425c20785e104ea02fa02bc3e30039009e1c98002801309ac076849a800b09bc1688003000a009c00480030a3641d40cc8387017205ca004c0270012000c00280eb024205dc0358148801309bc003c003000e01ac135849b02ee0022001c07b00ea015c0bd81970006079444984210ff901ee00180231171000e03a807d050a000c011807a80fb09d40034075a2aa015c34486bd20a6287c0f2807502ee093c067807c80eb015c50f807503ca04840cb842100fb061c465407583ee020c03e807481070794067802312d501f603985a509660dd421c81970046053c001807b84ea2aca03acf1b03c9001e0bd800680c3008c02a86c50d2e182403a8011089e04b424a806080eb008c304801d0a5201d203bc02318fd01d645d908b00c101ae00d8004806b008c2d2896b072213e45bc400980ae008c52380091d8e044c5894023873a09ac02a86bd20a6008c26280e70145008e035853103ca0e7402a86bd004600d40088493184100d62988c41006a01ae2628db4806b0e740f2856500aa01ac2988075032e10cc36286970d8e008c59083b706460a6c01a80ef18d501ae0f2839d00aa1af482986bb003a19946888077099201aa03bc077073a008c008848a80ef0e7402a86bd003a157403a81970a660a2203ac1db00ea006c1ce80550d7a079427e9053058e092c2aa85570aa613443358af880eb006c0f282450181008e011826f073901c6229801c80db176c00e40238a7213142938023073901ae2c483de80470154262826b0a62085c13f85590046271a033c07d09350196133819680c32dbc1728c6480bf07247be405d819e2c7a02dc88106ba065a02cc537113501364e184b0800300046ca40498002143a021c0010289010600080bc806f00041c6403580020fda00dc26b003500ce58f8b0e8037006c1458032803709ac02480351a96006c021839d054a426c020844f003a0c0423283770b561af433e8036809301041808465080e047c0d24043918a010602480350036010c1ce8301034a0354020806106ce119420383d70196426c00e8d4b07260ddc222868b205e437a024c043034a035c038404387264374020c465060246dc24c818b034a032c06b80351a96392c07585f11c6a0e4201cc26b0c8100de22788ad07aa0ec41cd83671fba226a01ac27504d600ce1808465006600341d6403384d60694232830101b6010c14090f7074100c6232826b04ea0eb2003c189000d00160188393000900c600382e7000900ae1e58881032d001e0028333000e01441428892800f00143a48057032e10e4154837f04d645742d386c30d3e1af435485a5072219c44ba88f712e225ec11880f1222a12dc29f84eb00ba00d40668ee702be0f741ed85e3000e189429a81d10a5d00a622f801c800b0e74002800315650016002828506e9009e1ce862e800b09ec0138029000a065c11480b70b4a0e7414d863913f638d45d0904d02ee1af40fd90530c8a07343f181f8800b0e740148c61032e0014018802b003900c600285a5073a18e40cb843b209a1aec21a8b14805710ec82686c50d2e1aec7f5858508d6442c84540298bae0a6c013839d04f6015c0148ab50462162c078863302ee032c23c802b093500a600080570bae0a6c013839d04f600a40188ff707ee00740198689222a1af48298645047a032c36f81f8806700040138029053600c41fb801d08c63bcc83c839d00ae299c08a878303923502018c39d035100a602b839d11e625a411886890d7a1aec7f580010c8a161414d83f7120a00747738b53055a1f8c2958440804f0e7413d8a48804708cc01b401d803a316414588a6803b229c00e802700aa008c4ac80290d7a31442498c068053009c4ac8023180e018c00e8031224605c421c8177032e126c0a3885f0ae6159c25d872701d5009e0188029003a008c603802712b2448c21c825b032d008e584801d00660e7402a86bd20a6344411985310046316c5b480378d8e195c35e864514d61b2c8c7403384d628dc4ac8033006e209c01b80310936064c0c187bd05fe229a01bc63d0476229a019c02900aa1b1c0118b67160e0edc62d4031989a09ac51b8b090466008c5b489590296316c01882a70b9a1ae43288635185a032c067864502ee0a7c603918f20d607340f5911313620b5c1898448804709bc011402b9fee1b7a011c28700463164014c39d18a1008e143802318b1009e24d817702562a8a011c01d1546256402b8231047e024c603401d84d628da004c4f3139a2fb2002c39d18fd000e12b80508003007400180670afe160406f8003003a019c2bd857f0012))) (q (q (ReplayFast.packedGroup 6 0x4401880290101024608480ad007d01be0da808900dd003e0078090813f01348794091802a0134035808580b600c2031c00700221de200bc047002d00ae0158091010a39fa00bc0170cda025c0318f9e8107020c072409b8106056a04cc0830c9d025e041844a80a7020c09b400180a60002043c0831999020643e800080ff020c0ea407b81062e7203bc083019101d6041874a80e7020c32940718e2e0002035c5b5000101762d9800080b7175400040558b5e0002028c59b000101362cb8000808f020c159403f8106054a01ec08310a500de041885a806b020c43040318106055a016c11d0ce600fa014c083026e01ea013c0151051008e13b800080431474000401d8a32000200cc9870152102a006c00d00fe021c73f400d9f56022473d400b800e03d48a18408800f1194230800b001a001c039400d80020034005846500320ad41488072803300042e0800d0b6a11942b38201001601ca006c0010a32003200ac28b0001003e2898000801b17d4005c00108ca0a2c00585190845002e000828b08ca17042da856706e6108a004c1c900b5001e00082910795000e2d880018006025c000400580ae01c2000c005000604a403a8035001e001c011811500020172003c007001200540808075005237ec011806b006a003c00085d900ba01dc00e40078046001c016803d001e09ac1c880550839001e0058535007a00c400680350046009c000858f000e173c292826b072201541da4007806e1b4c36c90530c8a195c003801901020e4200cc29d032211341368018802300440108002805739f40448fb2804300440109081000900860088021061a0012010cd7f004210142328461008e09ac07e802a804301342328020809b44742028e2e808f011c00d802180a20046145804d209617048b1836b0b320044010404d85161664213801184ee0044107804c80230044028404d84d609dc04c8465009902668258d7f0d26077a026c0110099025e003823b000901f603e8ad281070a1c03ac285000d01be74c82e31ca5019e0338f79072e396a033c08500de398200fc501009e01d42cb87170136007c00d8700803f007c1d3850100ea013c2cb87170b6a19542e0848500ce368c1b5401f8a0201d402785970e2e007c1438158803f007c03a8083051601d2041c2870a0201d402785970e2e333200fc0751dca007c03a809700da076404140978516261a041c099072e39242218e58803f140403a804f0b2e1c5c1e58083012e1e1c00f80bb06f502661cb8e5e812f140403a804f0b2e1c5c89f86550f4a01c2041c50100ea013c2cb871706120c3c1e5407580060c34027813b00a101c603a8070809f025c041809b009e02aa04bc2870106027c1e584650136026412b8501015e028404b87a50ef2004c05140af8106026c04f80af01320aac7e240af96fe0d2c5bc40a3987a0d2c61c40a1a2f211bc1e9409f8106026c04c801b013e0a2c45c409f850e140412b85df056e025c14587a501ee027443082ab07090276009889c8133020c13b809b01322aca04dc30703cd026613b80990696006c1ec409984ee2ada04bc28b06d6166421340958196024e02b80750811020e04183070126025400d8456812b013c14380950516218204ac50100a60a1c2ea828b019640ec3188feb08c2025425684670ec6231a049c083060e024c13b804f8036013a049c01b07b2067a041c093051622fc04982870a02014c2ea84610696025c1c18082812f0c3445c40838baa085444c83cf08a2020c27183971d2d02560568152812702ac003831304e6140489a82fe803b044400e403f865a00fa048c337032d021e19a8196810b0cec0cb4083867a065a03fc331032d01f6217819680f710fc243401d88aa007203bc477003901d622e801c80d70fa400e40698b6e0072033c4850f86120a032cfb908323cca031c17509c6106a030c243032d017e1ad806480b3016443f403380662902000c00104a90156000839880a300042b5404f80020a52026c001012d00fe000843c807b0004622403780022e2a01ac00112f100c600089c4805b0004638402780023232011c001164d00660008abe801f0004612400d800200140918e4a8017000464440098002454a003c0011189001600091b88007392c000c00500a2000c0038393000a0154000826b00ee00d413f400780aa1af48298009000309ac0118001093606240038055035e1af2000c00b0312000c00d819700d60064011807b01a6018c0e1800104a208b41384001800601ac031800b0312006c0cb8019004601ec06981c103863a547068005023600fc000400b801e000c006806b005a009c13a800a804f000c03582570036065c35582a30376071c14689d5057d002e0018465001a002c033802700d6018c00d8005004601a405284b10c12017a016c00d000601ac031801b032e01ec01682f903923b8a016c26b0006002c23283ad001a019c013806b00360014026888702320182006c00b0006009c03580550d8619a40318257003600640cb81e100460ec400682e90ed201ec069835100623b8c76481bb005a3b340af82cf04f900c6001801b032e01ac031800b0032003417483b100aa1b0c3348027004601ec069835106fe078424f400f800601ac00d801901d50036001803100d5002e001810f00ce009c035801b0032) (ReplayFast.packedGroup 5 0xe00180070002004404b846900ae01b400282f3002a00e40494003801200040238003000e122400883f5091e3edc0068e8100160d4c2078fad1a7a00bc009802c8017123c003801900d6002c2b4801f080d0036003801906b20d548bd806a8013000424480190022001c004806b0ad201342048d3d001a0ad408581b9238a023404791610a9a005a006c019001201ac02680070ad2101c0008489008e00443d2801f0106002e0b28fb8801300440008489008e000c004853b002a0044005809c8013000424480470022024c0e4802b0f4a368c03640018002000e00a80768003011c0048001001e1184031803f015a12840018093081e1b7c0ec913f003a012c006401d9f5e3edc2218f54801b0224740813f1c79000e014800c800300240238025001e00040068899003e000c74180891f71000600e8000804b0114007c011004a30d2004c011004a0c2c00d800f001201140c74009800e006402084070ad20024035400f808e00840038019002201ac2b48409080e34f4007801f1e6604c47b640138022004a012c025002200ec02380150016004e3d280128077011c01d801f0092007600a801d03ad000e1a9826b0006011c00c8461042a04e40658015003a071c0e180c3008607341ca87ab03fa2032024c011000234f4032403b808e006450490a70ad201ac010800d91320032012c047004a00ec01fc0490002017c01f802880770094023801100c600ec020801300564584025c10d098d00ee0038011080e015c29d8012804b011423a8045161e011c1228a650076009402581171eaa3d5c3e88473082a105c3239033155d012e00890c100250096022806d012604440658024808b00648e4403b802214ec233824518e6163c2e886d320a602540454019803200541f7403380360c2c200853700f5009624780328033170402d8015004a00ec00c8025002a06e400880230016017402d805f098e023404791610a96027c00b4025804a016c00a804b00ba021c0334025808a0054025805d00b6015475c8025010e0182012c05b0b820f2c3ac810f00221e9402e830f003e0e2c0128403000a02ec03740458022008c00a800b00ba016c15a83b1029a0f2c3d28045009e0e2c1ca800500de01e4088809900fa2272025c0150109012601081c90055010600a8031007f003c00384090ad20084038400f8212003c052803e801f00a400d82f7061600847a5810900820144039801104d6003c255810901f601fc32081ab002d0106038809a80530124186810704d60424029890700520ad4034800300810126007810701220ad4001826b0096042404080690091020604881090053)) (q (ReplayFast.packedGroup 2 0x9c01a8839118e030481d86311fd618ec3b1813f20ad000601180150002000c244803080070024019800900360c2c00a8003006e14dc01e40038002000c00884890a76024c00280150196212c13580a70c62414c7f586510c4601d416040058012004400d830b002a0162001c0090002011c00180210015) (ReplayFast.packedGroup 0 0x9ac0008023002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25727 : (runProg 6 (evenMask 217) (s25727,get4 s25727 0) p25727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h8 h12 h15 h23 h28 h30 h35 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s25727 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4750 u12 12) u78 78) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1127 u118 118),(R Z5351 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5758 u56 56) u120 120),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3372,Z6678,Z3372,Z3372⟩⟩,⟨⟨(R Z294 u78 78),(R Z4852 u12 12),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5439 u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3713,Z6853,Z3713,Z3713⟩⟩,⟨⟨Z577,(R (R Z4968 u78 78) u93 93),Z577,Z577⟩,⟨Z1749,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1749,Z1749⟩,⟨Z2666,Z6162,Z2666,Z2666⟩,⟨(R Z4030 u12 12),Z7083,(R Z4030 u12 12),(R Z4030 u12 12)⟩⟩,⟨⟨(R u84 Z894 84),Z5206,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u54 Z1927 54),Z5645,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6382,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4462,Z7503,Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4791 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u56 56),Z5376,(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3517,Z6719,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4875 u12 12) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1553,(R Z5480 u127 127),Z1553,Z1553⟩,⟨Z2489,Z5978,Z2489,Z2489⟩,⟨Z3793,Z6887,Z3793,Z3793⟩⟩,⟨⟨Z653,(R Z4989 u78 78),Z653,Z653⟩,⟨(R u35 Z1773 35),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u54 Z2720 54),Z6232,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨(R Z4116 u78 78),Z7176,(R Z4116 u78 78),(R Z4116 u78 78)⟩⟩,⟨⟨(R u84 Z945 84),Z5266,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1975 u118 118),Z5670,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3060 121),(R Z6436 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4560,Z7631,Z4560,Z4560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4815 u12 12) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1277 121),(R (R Z5400 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2308,Z2308⟩,⟨Z3579,Z6758,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4898 u12 12) u56 56) u117 117) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5507 u56 56) u120 120) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6022,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3861,Z6934,Z3861,Z3861⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5012 u78 78),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R u35 Z1828 35),Z5601,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R (R (R Z2848 u23 23) u39 39) u56 56),Z6288,(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R (R Z2848 u23 23) u39 39) u56 56)⟩,⟨(R Z4310 u127 127),(R Z7289 u108 108),(R Z4310 u127 127),(R Z4310 u127 127)⟩⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2061,(R (R Z5699 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u126 Z3202 126),Z6500,(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨Z4644,(R Z7808 u108 108),Z4644,Z4644⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4835 u12 12) u56 56) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u92 Z1372 92),(R Z5422 u93 93),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u126 Z2386 126),(R (R Z5840 u56 56) u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3644,Z6791,Z3644,Z3644⟩⟩,⟨⟨Z490,(R (R (R Z4949 u56 56) u78 78) u120 120),Z490,Z490⟩,⟨(R u65 Z1694 65),(R (R Z5531 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6066,Z2613,Z2613⟩,⟨(R Z3984 u12 12),(R Z7027 u108 108),(R Z3984 u12 12),(R Z3984 u12 12)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5037 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5621 u117 117),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2952 121),(R Z6334 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4386 u93 93),Z7418,(R Z4386 u93 93),(R Z4386 u93 93)⟩⟩,⟨⟨Z1076,(R Z5329 u93 93),Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R Z5734 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3320,(R Z6588 u108 108),Z3320,Z3320⟩,(R (R Z4724 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4778 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1165 71),Z5356,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2185 u108 108),Z5766,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3452,(R Z6690 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4858 u12 12) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 Z1439 92),(R (R Z5451 u56 56) u120 120),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2454,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2454,Z2454⟩,⟨Z3735,(R Z6859 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R u92 Z584 92),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1753,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1753,Z1753⟩,⟨Z2680,Z6174,Z2680,Z2680⟩,⟨(R (R Z4046 u12 12) u127 127),Z7107,(R (R Z4046 u12 12) u127 127),(R (R Z4046 u12 12) u127 127)⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5231 u93 93) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u54 Z1940 54),(R (R Z5649 u117 117) u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3021 57),Z6396,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4486,(R Z7535 u108 108),Z4486,Z4486⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4796 u12 12) u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1219 84),(R Z5381 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2243,(R Z5788 u127 127),Z2243,Z2243⟩,⟨Z3546,Z6731,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z367 71),(R Z4881 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u15 Z1559 15),Z5489,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R Z2501 u108 108),Z5986,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3803,Z6892,Z3803,Z3803⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4995 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R (R u35 (R Z1790 u3 3) 35) u39 39),(R (R u35 (R Z1790 u3 3) 35) u39 39)⟩,⟨(R u54 Z2729 54),Z6240,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z4232,(R Z7211 u108 108),Z4232,Z4232⟩⟩,⟨⟨Z958,Z5275,Z958,Z958⟩,⟨(R u71 Z2013 71),(R Z5676 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6446,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨Z4582,(R Z7723 u108 108),Z4582,Z4582⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4822 u12 12) u93 93) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5405 u56 56) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5816 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3595,Z6764,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4933 u78 78) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1638 92),(R Z5511 u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u54 Z2567 54),Z6030,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3866,(R Z6955 u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u15 Z768 15),(R Z5019 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1834,(R (R Z5605 u56 56) u120 120),Z1834,Z1834⟩,⟨(R (R Z2874 u117 117) u120 120),Z6298,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z4326,Z7308,Z4326,Z4326⟩⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),(R Z5313 u93 93),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z2074,(R (R (R Z5706 u56 56) u120 120) u127 127),Z2074,Z2074⟩,⟨(R u126 Z3209 126),Z6514,(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨Z4666,(R Z7814 u108 108),Z4666,Z4666⟩⟩⟩,⟨⟨⟨Z189,(R Z4839 u12 12),Z189,Z189⟩,⟨Z1393,(R Z5426 u93 93),Z1393,Z1393⟩,⟨Z2402,Z5845,Z2402,Z2402⟩,⟨Z3656,Z6801,Z3656,Z3656⟩⟩,⟨⟨(R u15 Z512 15),(R Z4953 u78 78),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1712,(R Z5536 u93 93),Z1712,Z1712⟩,⟨(R u35 Z2632 35),Z6084,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨(R Z3992 u12 12),Z7041,(R Z3992 u12 12),(R Z3992 u12 12)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5043 u78 78) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,(R (R Z5629 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u121 Z2956 121),Z6348,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4414 u93 93),(R Z7457 u108 108),(R Z4414 u93 93),(R Z4414 u93 93)⟩⟩,⟨⟨Z1082,(R Z5334 u93 93),Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R (R Z5740 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3326,Z6600,Z3326,Z3326⟩,(R (R (R Z4737 u12 12) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4783 u12 12) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1172 71),Z5364,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R (R Z5771 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3489,Z6702,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z325 71),(R Z4862 u12 12),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5463 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2472,Z5958,Z2472,Z2472⟩,⟨Z3756,Z6876,Z3756,Z3756⟩⟩,⟨⟨Z599,(R Z4981 u78 78),Z599,Z599⟩,⟨Z1757,(R Z5570 u93 93),Z1757,Z1757⟩,⟨(R u84 Z2696 84),Z6188,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨(R Z4064 u78 78),(R Z7124 u108 108),(R Z4064 u78 78),(R Z4064 u78 78)⟩⟩,⟨⟨Z908,Z5247,Z908,Z908⟩,⟨Z1957,Z5654,Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6408,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4510 u127 127),(R Z7601 u108 108),(R Z4510 u127 127),(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4800 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1239 57),Z5390,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z5796,Z2248,Z2248⟩,⟨Z3563,Z6743,Z3563,Z3563⟩⟩,⟨⟨Z386,(R (R Z4885 u12 12) u117 117),Z386,Z386⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5495 u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2506 u108 108),Z5998,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3830,(R Z6897 u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5002 u78 78),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R u35 Z1820 35),Z5589,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6252,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4250 u127 127),Z7262,(R Z4250 u127 127),(R Z4250 u127 127)⟩⟩,⟨⟨(R u84 Z1000 84),(R (R Z5289 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2030,Z5680,Z2030,Z2030⟩,⟨(R u92 Z3106 92),Z6464,(R u92 Z3106 92),(R u92 Z3106 92)⟩,⟨Z4598,Z7785,Z4598,Z4598⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4826 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 Z1326 92),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2336,(R (R Z5825 u56 56) u120 120),Z2336,Z2336⟩,⟨Z3615,(R Z6775 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z470,(R (R Z4938 u78 78) u93 93),Z470,Z470⟩,⟨(R u92 Z1649 92),(R Z5516 u93 93),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u54 Z2579 54),Z6044,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3881,Z6973,Z3881,Z3881⟩⟩,⟨⟨Z804,(R Z5023 u78 78),Z804,Z804⟩,⟨Z1844,Z5609,Z1844,Z1844⟩,⟨(R u57 Z2940 57),Z6308,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4346,(R Z7349 u108 108),Z4346,Z4346⟩⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5319,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R Z2080 u120 120),Z5715,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6524,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨(R Z4690 u127 127),(R Z7843 u108 108),(R Z4690 u127 127),(R Z4690 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4843 u12 12),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1426 92),(R (R Z5430 u93 93) u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u15 Z2411 15),(R (R Z5850 u56 56) u120 120),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3668,Z6818,Z3668,Z3668⟩⟩,⟨⟨(R Z540 u79 79),(R Z4959 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1734,(R Z5540 u93 93),Z1734,Z1734⟩,⟨Z2652,Z6110,Z2652,Z2652⟩,⟨(R Z4000 u12 12),Z7054,(R Z4000 u12 12),(R Z4000 u12 12)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R Z5634 u117 117),Z1899,Z1899⟩,⟨(R u121 Z2960 121),Z6356,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4430,Z7466,Z4430,Z4430⟩⟩,⟨⟨Z1103,Z5341,Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R (R Z5744 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3337,Z6626,Z3337,Z3337⟩,(R (R Z4742 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4787 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1182,Z5371,Z1182,Z1182⟩,⟨(R u35 Z2198 35),Z5777,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3500,Z6714,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z332 71),(R Z4869 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1539 126),Z5471,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2479 u64 64),Z5970,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3763,Z6881,Z3763,Z3763⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4985 u78 78),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z1761,(R (R Z5577 u93 93) u117 117),Z1761,Z1761⟩,⟨(R u84 Z2707 84),(R Z6218 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R Z4092 u78 78),(R Z7163 u108 108),(R Z4092 u78 78),(R Z4092 u78 78)⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5256,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨Z1968,Z5663,Z1968,Z1968⟩,⟨(R u121 Z3047 121),Z6428,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨Z4546,(R Z7623 u108 108),Z4546,Z4546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4810 u12 12) u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1265 121),Z5395,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2256,(R (R Z5804 u56 56) u120 120),Z2256,Z2256⟩,⟨Z3570,Z6749,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4891 u12 12) u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5502 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6014 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3854,(R Z6913 u108 108),Z3854,Z3854⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R (R Z5008 u78 78) u117 117),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u35 Z1824 35),Z5596,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6276,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4294,(R Z7283 u108 108),Z4294,Z4294⟩⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5300 u56 56) u120 120),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z5692 u127 127),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨(R u126 Z3195 126),Z6486,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R Z4618 u127 127),(R Z7792 u108 108),(R Z4618 u127 127),(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z4831 u12 12),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1358,(R Z5418 u93 93),Z1358,Z1358⟩,⟨Z2346,(R (R Z5835 u56 56) u120 120),Z2346,Z2346⟩,⟨Z3620,Z6787,Z3620,Z3620⟩⟩,⟨⟨Z486,(R Z4942 u78 78),Z486,Z486⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R Z5520 u93 93) u127 127),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨(R Z2607 u118 118),Z6054,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3886,Z6990,Z3886,Z3886⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),(R (R (R Z5033 u56 56) u78 78) u120 120),(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1863,(R (R Z5614 u56 56) u120 120),Z1863,Z1863⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6326,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4368 u127 127),(R Z7393 u108 108),(R Z4368 u127 127),(R Z4368 u127 127)⟩⟩,⟨⟨(R Z1072 u117 117),Z5325,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),Z5723,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6578,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,⟨(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z7850 u108 108),(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R (R Z4712 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4847 u12 12),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R u92 Z1430 92),Z5434,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2429,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2429,Z2429⟩,⟨Z3696,(R Z6835 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R Z545 u79 79),(R Z4964 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1741,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1741,Z1741⟩,⟨(R Z2662 u99 99),Z6134,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨(R Z4014 u12 12),(R Z7064 u108 108),(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩,⟨⟨Z882,(R (R (R Z5054 u56 56) u78 78) u120 120),Z882,Z882⟩,⟨(R Z1921 u117 117),(R (R Z5640 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2964 121),Z6370,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4446,Z7481,Z4446,Z4446⟩⟩,⟨⟨Z1119,Z5346,Z1119,Z1119⟩,⟨Z2151,(R (R Z5750 u56 56) u120 120),Z2151,Z2151⟩,⟨Z3352,Z6666,Z3352,Z3352⟩,(R (R Z4746 u12 12) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4774 u12 12),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1128 u118 118),Z5353,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2171,Z5759,Z2171,Z2171⟩,⟨Z3373,Z6680,Z3373,Z3373⟩⟩,⟨⟨(R Z295 u78 78),(R Z4853 u12 12),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1436 92),(R (R Z5440 u56 56) u120 120),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R (R Z5866 u56 56) u120 120),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3715,Z6854,Z3715,Z3715⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4969 u78 78) u93 93),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1750,(R Z5557 u93 93),Z1750,Z1750⟩,⟨Z2668,Z6164,Z2668,Z2668⟩,⟨(R (R Z4036 u12 12) u117 117),(R Z7091 u108 108),(R (R Z4036 u12 12) u117 117),(R (R Z4036 u12 12) u117 117)⟩⟩,⟨⟨Z897,(R Z5218 u117 117),Z897,Z897⟩,⟨Z1928,(R Z5646 u127 127),Z1928,Z1928⟩,⟨Z3018,Z6384,Z3018,Z3018⟩,⟨(R Z4466 u127 127),Z7510,(R Z4466 u127 127),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4792 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),Z5377,(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R Z2238 u108 108),(R Z5784 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3519,Z6720,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z364 71),(R Z4876 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1554,(R (R Z5485 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2490,Z5980,Z2490,Z2490⟩,⟨Z3795,Z6888,Z3795,Z3795⟩⟩,⟨⟨Z654,(R (R Z4990 u78 78) u127 127),Z654,Z654⟩,⟨(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R Z5582 u93 93) u117 117),(R (R u35 (R Z1787 u3 3) 35) u39 39),(R (R u35 (R Z1787 u3 3) 35) u39 39)⟩,⟨(R u54 Z2722 54),Z6234,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨(R (R Z4118 u78 78) u127 127),(R Z7184 u108 108),(R (R Z4118 u78 78) u127 127),(R (R Z4118 u78 78) u127 127)⟩⟩,⟨⟨(R u84 Z947 84),(R Z5267 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1976 u118 118),(R Z5671 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3069 u127 127),Z6440,(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨Z4562,Z7634,Z4562,Z4562⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4816 u12 12) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1282 u93 93),Z5401,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2310,(R Z5812 u117 117),Z2310,Z2310⟩,⟨Z3589,Z6759,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4900 u12 12) u117 117) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5508 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6024,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3862,Z6937,Z3862,Z3862⟩⟩,⟨⟨Z758,(R Z5013 u78 78),Z758,Z758⟩,⟨Z1830,Z5602,Z1830,Z1830⟩,⟨(R (R (R Z2850 u23 23) u39 39) u56 56),Z6292,(R (R (R Z2850 u23 23) u39 39) u56 56),(R (R (R Z2850 u23 23) u39 39) u56 56)⟩,⟨Z4318,Z7295,Z4318,Z4318⟩⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5309 u117 117) u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2067,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2067,Z2067⟩,⟨(R u126 Z3203 126),Z6502,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R Z4648 u127 127),Z7810,(R Z4648 u127 127),(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4836 u12 12),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u92 Z1373 92),(R Z5423 u93 93),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u126 Z2388 126),Z5841,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3645,Z6794,Z3645,Z3645⟩⟩,⟨⟨(R Z491 u78 78),(R Z4950 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5532 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u35 Z2619 35),Z6068,(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨(R Z3986 u12 12),(R Z7032 u108 108),(R Z3986 u12 12),(R Z3986 u12 12)⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5622 u56 56) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2953 121),Z6338,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4400 u93 93),(R Z7419 u108 108),(R Z4400 u93 93),(R Z4400 u93 93)⟩⟩,⟨⟨Z1077,(R Z5330 u93 93),Z1077,Z1077⟩,⟨(R u121 Z2115 121),(R (R Z5735 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,Z6592,Z3321,Z3321⟩,(R Z4730 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4780 u12 12) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1167 71),Z5357,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u108 108),(R Z5767 u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3454,(R Z6694 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z319 71),(R Z4859 u12 12),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5453 u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2459,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2459,Z2459⟩,⟨Z3737,Z6861,Z3737,Z3737⟩⟩,⟨⟨(R u92 Z586 92),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1754,(R Z5564 u93 93),Z1754,Z1754⟩,⟨(R (R Z2689 u20 20) u56 56),Z6176,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨(R (R Z4048 u12 12) u127 127),Z7109,(R (R Z4048 u12 12) u127 127),(R (R Z4048 u12 12) u127 127)⟩⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1951,(R (R Z5650 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u57 Z3022 57),Z6398,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4502 u56 56) u120 120),(R Z7557 u108 108),(R (R Z4502 u56 56) u120 120),(R (R Z4502 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4797 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1220 84),Z5384,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2244,Z5790,Z2244,Z2244⟩,⟨Z3547,Z6732,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4882 u12 12) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1560,(R (R Z5491 u56 56) u120 120),Z1560,Z1560⟩,⟨(R Z2502 u108 108),Z5988,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3818,Z6893,Z3818,Z3818⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4996 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R Z5586 u93 93) u127 127),(R (R u35 (R Z1791 u3 3) 35) u39 39),(R (R u35 (R Z1791 u3 3) 35) u39 39)⟩,⟨Z2732,Z6244,Z2732,Z2732⟩,⟨(R Z4240 u117 117),(R Z7223 u108 108),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨Z969,(R Z5281 u117 117),Z969,Z969⟩,⟨(R u71 Z2018 71),(R (R Z5677 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6450,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4586 u127 127),(R Z7772 u108 108),(R Z4586 u127 127),(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z4823 u12 12) u56 56) u93 93) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5406,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5817,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3596,Z6768,Z3596,Z3596⟩⟩,⟨⟨Z440,(R (R (R Z4934 u56 56) u78 78) u120 120),Z440,Z440⟩,⟨Z1640,(R Z5512 u93 93),Z1640,Z1640⟩,⟨(R u54 Z2572 54),Z6032,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3868,Z6957,Z3868,Z3868⟩⟩,⟨⟨Z774,(R (R Z5020 u78 78) u127 127),Z774,Z774⟩,⟨Z1836,Z5606,Z1836,Z1836⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6300,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z4334,Z7320,Z4334,Z4334⟩⟩,⟨⟨(R u84 Z1019 84),Z5314,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2077 u120 120),Z5708,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6516,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,⟨(R (R Z4682 u56 56) u120 120),(R Z7837 u108 108),(R (R Z4682 u56 56) u120 120),(R (R Z4682 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4840 u12 12),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5427 u93 93) u117 117),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2404,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2404,Z2404⟩,⟨Z3661,(R Z6802 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z523,(R Z4954 u78 78),Z523,Z523⟩,⟨Z1714,(R Z5537 u93 93),Z1714,Z1714⟩,⟨Z2635,(R Z6086 u108 108),Z2635,Z2635⟩,⟨(R (R Z3994 u12 12) u93 93),Z7044,(R (R Z3994 u12 12) u93 93),(R (R Z3994 u12 12) u93 93)⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5044 u56 56) u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1893 u5 5) u39 39),Z5630,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z2957 121),Z6350,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4416 u93 93),Z7458,(R Z4416 u93 93),(R Z4416 u93 93)⟩⟩,⟨⟨(R u54 Z1083 54),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2123 121),Z5741,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3327,(R Z6614 u108 108),Z3327,Z3327⟩,(R (R Z4738 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4784 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1174 71),Z5366,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u35 Z2194 35),Z5772,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3491,Z6706,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4865 u12 12) u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5465,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5962,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3759,(R Z6878 u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z603 15),(R Z4982 u78 78),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨Z1758,(R (R Z5573 u93 93) u117 117),Z1758,Z1758⟩,⟨(R u84 Z2701 84),Z6190,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨(R Z4072 u78 78),(R Z7141 u108 108),(R Z4072 u78 78),(R Z4072 u78 78)⟩⟩,⟨⟨Z909,Z5253,Z909,Z909⟩,⟨Z1961,Z5656,Z1961,Z1961⟩,⟨(R u57 Z3032 57),Z6414,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4518,Z7603,Z4518,Z4518⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4805 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1242 57),Z5391,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,(R Z5798 u117 117),Z2250,Z2250⟩,⟨Z3564,(R Z6744 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z387,(R (R (R Z4886 u12 12) u56 56) u120 120),Z387,Z387⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R Z5496 u56 56) u120 120),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2507,Z6006,Z2507,Z2507⟩,⟨Z3833,Z6898,Z3833,Z3833⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R Z5003 u78 78),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R u35 Z1821 35),Z5590,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6260,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4254,Z7263,Z4254,Z4254⟩⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z5294 u117 117),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2041,(R Z5686 u127 127),Z2041,Z2041⟩,⟨(R u92 Z3115 92),Z6472,(R u92 Z3115 92),(R u92 Z3115 92)⟩,⟨Z4602,(R Z7787 u108 108),Z4602,Z4602⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4827 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 Z1328 92),(R (R Z5415 u56 56) u120 120),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2342,(R Z5827 u127 127),Z2342,Z2342⟩,⟨Z3616,Z6777,Z3616,Z3616⟩⟩,⟨⟨Z476,(R Z4939 u78 78),Z476,Z476⟩,⟨(R u92 Z1651 92),(R (R Z5517 u93 93) u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2584 u58 58),Z6046,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3882,Z6976,Z3882,Z3882⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R (R (R Z5026 u56 56) u78 78) u120 120),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1856,Z5610,Z1856,Z1856⟩,⟨(R u57 Z2941 57),Z6314,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4358 u56 56) u120 120),Z7362,(R (R Z4358 u56 56) u120 120),(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5320,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R Z2081 u120 120),(R Z5716 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6526,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨(R Z4692 u127 127),(R Z7844 u108 108),(R Z4692 u127 127),(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨Z247,(R Z4844 u12 12),Z247,Z247⟩,⟨(R u92 Z1427 92),Z5431,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2413,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2413,Z2413⟩,⟨Z3670,(R Z6825 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R Z541 u79 79),(R Z4960 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1735,(R (R Z5541 u93 93) u127 127),Z1735,Z1735⟩,⟨Z2657,Z6114,Z2657,Z2657⟩,⟨(R Z4002 u12 12),Z7056,(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5050 u78 78) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,(R (R Z5635 u56 56) u120 120),Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z6358,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4432,(R Z7475 u108 108),Z4432,Z4432⟩⟩,⟨⟨Z1105,Z5342,Z1105,Z1105⟩,⟨Z2131,(R Z5746 u127 127),Z2131,Z2131⟩,⟨Z3339,Z6654,Z3339,Z3339⟩,(R (R Z4743 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4788 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5372 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u35 Z2207 35),(R Z5778 u127 127),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3501,Z6715,Z3501,Z3501⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4870 u12 12),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u126 Z1541 126),(R Z5472 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5972,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3764,Z6884,Z3764,Z3764⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4986 u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1762,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1762,Z1762⟩,⟨(R u84 Z2708 84),Z6224,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨(R (R Z4108 u78 78) u117 117),(R Z7167 u108 108),(R (R Z4108 u78 78) u117 117),(R (R Z4108 u78 78) u117 117)⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5261,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z1971 u118 118),Z5665,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3048 121),Z6430,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4548,(R Z7627 u108 108),Z4548,Z4548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4812 u12 12) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1270 121),(R Z5396 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,(R Z5806 u127 127),Z2259,Z2259⟩,⟨Z3572,Z6750,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4893 u12 12) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1606,Z1606⟩,⟨(R u121 Z2541 121),(R Z6016 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3858,Z6920,Z3858,Z3858⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R (R (R Z5009 u56 56) u78 78) u120 120),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u35 Z1825 35),(R Z5597 u127 127),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6280 u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R (R Z4302 u56 56) u120 120),Z7284,(R (R Z4302 u56 56) u120 120),(R (R Z4302 u56 56) u120 120)⟩⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z5301,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5693,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u126 Z3198 126),Z6488,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨Z4624,(R Z7793 u108 108),Z4624,Z4624⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4832 u12 12),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R Z1363 u28 28),(R Z5419 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3633,Z6788,Z3633,Z3633⟩⟩,⟨⟨(R Z487 u78 78),(R Z4944 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5522 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u118 118),Z6056,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨(R (R Z3974 u12 12) u78 78),(R Z7005 u108 108),(R (R Z3974 u12 12) u78 78),(R (R Z3974 u12 12) u78 78)⟩⟩,⟨⟨(R Z809 u79 79),(R Z5034 u78 78),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5615,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u121 Z2949 121),Z6328,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4372 u93 93),Z7397,(R Z4372 u93 93),(R Z4372 u93 93)⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5326 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R (R Z5729 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,Z6580,Z3317,Z3317⟩,⟨(R Z4716 u117 117),Z7852,(R Z4716 u117 117),(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z4848 u12 12) u127 127),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5435,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2432,(R (R Z5859 u117 117) u127 127),Z2432,Z2432⟩,⟨Z3707,Z6848,Z3707,Z3707⟩⟩,⟨⟨Z573,(R (R Z4965 u78 78) u127 127),Z573,Z573⟩,⟨Z1743,(R Z5549 u93 93),Z1743,Z1743⟩,⟨(R Z2663 u99 99),Z6138,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨(R Z4018 u12 12),Z7070,(R Z4018 u12 12),(R Z4018 u12 12)⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1922 u117 117),Z5641,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6372,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4452,(R Z7483 u108 108),Z4452,Z4452⟩⟩,⟨⟨(R Z1124 u118 118),(R Z5348 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5751 u56 56) u120 120) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3353,Z6668,Z3353,Z3353⟩,(R (R (R Z4747 u12 12) u78 78) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4775 u12 12),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1158 71),Z5354,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,(R Z5760 u127 127),Z2180,Z2180⟩,⟨Z3375,Z6682,Z3375,Z3375⟩⟩,⟨⟨Z296,(R (R (R Z4856 u12 12) u56 56) u120 120),Z296,Z296⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5441,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3732,Z6855,Z3732,Z3732⟩⟩,⟨⟨(R u92 Z580 92),(R (R Z4973 u78 78) u93 93),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1751,(R (R Z5558 u93 93) u127 127),Z1751,Z1751⟩,⟨Z2669,Z6166,Z2669,Z2669⟩,⟨(R (R (R Z4038 u12 12) u56 56) u120 120),Z7095,(R (R (R Z4038 u12 12) u56 56) u120 120),(R (R (R Z4038 u12 12) u56 56) u120 120)⟩⟩,⟨⟨(R u84 Z901 84),(R (R Z5219 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u54 Z1930 54),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z3019 57),(R Z6386 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4468 u127 127),Z7513,(R Z4468 u127 127),(R Z4468 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4793 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R Z5379 u56 56) u120 120),(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R (R Z1208 u8 8) u20 20) u56 56)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5786 u56 56) u120 120),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3521,Z6723,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4879 u12 12) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u15 Z1556 15),Z5486,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2495,Z5982,Z2495,Z2495⟩,⟨Z3799,Z6889,Z3799,Z3799⟩⟩,⟨⟨Z657,(R Z4992 u78 78),Z657,Z657⟩,⟨(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R u35 (R Z1788 u3 3) 35) u39 39),(R (R u35 (R Z1788 u3 3) 35) u39 39)⟩,⟨(R u54 Z2723 54),Z6236,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z4194,(R Z7198 u108 108),Z4194,Z4194⟩⟩,⟨⟨(R u84 Z950 84),(R Z5273 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2007 71),Z5672,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6442,Z3071,Z3071⟩,⟨Z4570,Z7641,Z4570,Z4570⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4819 u12 12) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1288,Z5403,Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5814 u56 56) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3591,(R Z6760 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4901 u12 12) u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1633 92),(R Z5509 u93 93),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2560,Z6026,Z2560,Z2560⟩,⟨Z3863,(R Z6942 u108 108),Z3863,Z3863⟩⟩,⟨⟨(R u15 Z761 15),(R Z5014 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1832,Z5603,Z1832,Z1832⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6294,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4320,Z7298,Z4320,Z4320⟩⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5310 u56 56) u120 120),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2069,(R (R Z5704 u117 117) u127 127),Z2069,Z2069⟩,⟨(R u126 Z3205 126),Z6510,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4654,(R Z7812 u108 108),Z4654,Z4654⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4837 u12 12) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u92 Z1375 92),(R Z5424 u93 93),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u126 Z2391 126),(R Z5842 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3649,Z6795,Z3649,Z3649⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4951 u78 78) u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u65 Z1703 65),(R Z5533 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,Z6070,Z2620,Z2620⟩,⟨(R Z3988 u12 12),Z7037,(R Z3988 u12 12),(R Z3988 u12 12)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5041 u78 78) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1870 u108 108),(R Z5624 u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2954 121),Z6342,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4408 u93 93) u117 117),(R Z7430 u108 108),(R (R Z4408 u93 93) u117 117),(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨Z1079,(R Z5332 u93 93),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z5736,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,Z6594,Z3322,Z3322⟩,(R (R Z4735 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4781 u12 12) u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1169 71),(R (R Z5360 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z5769,Z2187,Z2187⟩,⟨Z3456,(R Z6696 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z321 71),(R Z4860 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1443 92),Z5458,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2461,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2461,Z2461⟩,⟨Z3739,Z6872,Z3739,Z3739⟩⟩,⟨⟨(R u92 Z589 92),(R Z4979 u78 78),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1755,(R (R Z5568 u93 93) u117 117),Z1755,Z1755⟩,⟨(R (R Z2691 u20 20) u56 56),Z6180,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨(R Z4058 u78 78),(R Z7114 u108 108),(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩,⟨⟨(R u84 Z906 84),(R Z5243 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1952,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1952,Z1952⟩,⟨(R u57 Z3029 57),Z6404,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4504 u56 56) u120 120),(R Z7561 u108 108),(R (R Z4504 u56 56) u120 120),(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4798 u12 12) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1232 u120 120),(R (R Z5387 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2245,(R (R Z5793 u56 56) u120 120),Z2245,Z2245⟩,⟨Z3550,Z6733,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z369 71),(R Z4883 u12 12),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1566,Z5492,Z1566,Z1566⟩,⟨(R Z2503 u108 108),Z5994,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3821,Z6895,Z3821,Z3821⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4999 u56 56) u78 78) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1818,Z5587,Z1818,Z1818⟩,⟨Z2735,Z6248,Z2735,Z2735⟩,⟨(R (R Z4244 u56 56) u120 120),(R Z7244 u108 108),(R (R Z4244 u56 56) u120 120),(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R (R Z5282 u56 56) u120 120),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2019 71),Z5678,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6452,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨Z4590,Z7773,Z4590,Z4590⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4824 u12 12) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5407 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2332,(R (R Z5820 u56 56) u120 120),Z2332,Z2332⟩,⟨Z3613,Z6771,Z3613,Z3613⟩⟩,⟨⟨Z450,(R Z4935 u78 78),Z450,Z450⟩,⟨(R u92 Z1643 92),(R Z5513 u93 93),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u54 Z2573 54),Z6038,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3875,(R Z6967 u108 108),Z3875,Z3875⟩⟩,⟨⟨Z802,(R Z5021 u78 78),Z802,Z802⟩,⟨Z1837,(R Z5607 u127 127),Z1837,Z1837⟩,⟨(R (R Z2876 u120 120) u127 127),Z6304,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4340,Z7332,Z4340,Z4340⟩⟩,⟨⟨Z1023,Z5316,Z1023,Z1023⟩,⟨Z2078,Z5710,Z2078,Z2078⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6518 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R (R Z4684 u56 56) u120 120),(R Z7838 u108 108),(R (R Z4684 u56 56) u120 120),(R (R Z4684 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4841 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 Z1423 92),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2407,(R Z5848 u117 117),Z2407,Z2407⟩,⟨Z3663,Z6813,Z3663,Z3663⟩⟩,⟨⟨Z529,(R Z4956 u78 78),Z529,Z529⟩,⟨Z1723,(R (R Z5538 u93 93) u117 117),Z1723,Z1723⟩,⟨Z2643,Z6094,Z2643,Z2643⟩,⟨(R (R Z3996 u12 12) u93 93),(R Z7049 u108 108),(R (R Z3996 u12 12) u93 93),(R (R Z3996 u12 12) u93 93)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5045 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z5631 u127 127),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z2958 121),Z6352,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4422,Z7459,Z4422,Z4422⟩⟩,⟨⟨Z1088,(R (R Z5339 u93 93) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2125 121),(R Z5742 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3331,(R Z6616 u108 108),Z3331,Z3331⟩,(R (R Z4739 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4785 u12 12) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1175 71),Z5367,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2195,(R Z5775 u117 117),Z2195,Z2195⟩,⟨Z3495,Z6710,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z328 71),(R Z4866 u12 12),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5469 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5964,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3760,(R Z6879 u108 108),Z3760,Z3760⟩⟩,⟨⟨Z609,(R Z4983 u78 78),Z609,Z609⟩,⟨Z1759,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1759,Z1759⟩,⟨(R u84 Z2702 84),Z6192,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨(R Z4084 u78 78),(R Z7148 u108 108),(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩,⟨⟨Z915,(R Z5254 u117 117),Z915,Z915⟩,⟨Z1963,(R Z5659 u117 117),Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z6416,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4542 u56 56) u120 120),Z7604,(R (R Z4542 u56 56) u120 120),(R (R Z4542 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4806 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1244 57),Z5392,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2253,(R (R Z5799 u56 56) u120 120),Z2253,Z2253⟩,⟨Z3566,Z6745,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z389 1),(R Z4887 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5498 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6008,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3835,Z6899,Z3835,Z3835⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R Z5005 u78 78),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u35 Z1822 35),Z5591,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6264,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4262,(R Z7268 u108 108),Z4262,Z4262⟩⟩,⟨⟨(R u84 Z1002 84),(R (R Z5295 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5689 u117 117),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z3118 u108 108),Z6476,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R (R Z4610 u56 56) u120 120),Z7788,(R (R Z4610 u56 56) u120 120),(R (R Z4610 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4828 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1339,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1339,Z1339⟩,⟨Z2344,(R (R Z5829 u56 56) u120 120),Z2344,Z2344⟩,⟨Z3618,Z6779,Z3618,Z3618⟩⟩,⟨⟨Z481,(R Z4940 u78 78),Z481,Z481⟩,⟨Z1656,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1656,Z1656⟩,⟨Z2589,Z6048,Z2589,Z2589⟩,⟨Z3883,Z6980,Z3883,Z3883⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z5028 u78 78) u127 127),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1857,Z5611,Z1857,Z1857⟩,⟨(R u57 Z2946 57),Z6316,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4362,(R Z7366 u108 108),Z4362,Z4362⟩⟩,⟨⟨(R (R Z1047 u5 5) u23 23),(R Z5323 u117 117),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R Z2082 u120 120),Z5718,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3302 126),Z6530,(R u126 Z3302 126),(R u126 Z3302 126)⟩,⟨(R (R Z4700 u56 56) u120 120),(R Z7845 u108 108),(R (R Z4700 u56 56) u120 120),(R (R Z4700 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4845 u12 12) u117 117),Z267,Z267⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5432,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u15 Z2417 15),(R Z5852 u127 127),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3689,Z6830,Z3689,Z3689⟩⟩,⟨⟨Z543,(R (R Z4962 u78 78) u117 117),Z543,Z543⟩,⟨Z1739,(R Z5542 u93 93),Z1739,Z1739⟩,⟨(R Z2660 u99 99),Z6118,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨(R Z4010 u12 12),Z7057,(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩,⟨⟨Z859,(R (R (R (R Z5051 u56 56) u78 78) u117 117) u120 120),Z859,Z859⟩,⟨Z1919,Z5636,Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z6366,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4434,Z7477,Z4434,Z4434⟩⟩,⟨⟨Z1110,Z5344,Z1110,Z1110⟩,⟨Z2136,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2136,Z2136⟩,⟨Z3341,Z6656,Z3341,Z3341⟩,(R (R Z4744 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4789 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),Z5374,(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R u35 Z2209 35),(R (R Z5780 u56 56) u120 120),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3505,Z6716,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4873 u12 12) u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1544 126),Z5475,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2482,Z5974,Z2482,Z2482⟩,⟨Z3776,Z6885,Z3776,Z3776⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z4987 u78 78) u117 117),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨Z1763,(R Z5579 u93 93),Z1763,Z1763⟩,⟨(R u84 Z2712 84),Z6226,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z7168 u108 108),(R (R (R Z4110 u56 56) u78 78) u120 120),(R (R (R Z4110 u56 56) u78 78) u120 120)⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5264 u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R Z1973 u118 118),Z5666,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3058 121),Z6432,(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4550 u127 127),(R Z7629 u108 108),(R Z4550 u127 127),(R Z4550 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4813 u12 12) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1271 121),Z5397,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2266 u12 12),(R (R Z5808 u56 56) u120 120),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3574,Z6755,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4894 u12 12) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1614,(R (R Z5505 u117 117) u127 127),Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6018,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3859,Z6923,Z3859,Z3859⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5010 u78 78),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u35 Z1826 35),Z5598,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2825,Z6284,Z2825,Z2825⟩,⟨(R (R Z4304 u56 56) u120 120),(R Z7287 u108 108),(R (R Z4304 u56 56) u120 120),(R (R Z4304 u56 56) u120 120)⟩⟩,⟨⟨(R u84 Z1006 84),(R Z5303 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2057,(R (R Z5695 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u126 Z3199 126),Z6490,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R (R Z4640 u56 56) u120 120),Z7794,(R (R Z4640 u56 56) u120 120),(R (R Z4640 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4833 u12 12),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R Z1364 u28 28),(R Z5420 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),(R Z5837 u127 127),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3635,(R Z6789 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R Z488 u78 78),(R Z4945 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5523 u93 93),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R Z2611 u118 118),Z6058,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨(R (R Z3976 u12 12) u78 78),Z7007,(R (R Z3976 u12 12) u78 78),(R (R Z3976 u12 12) u78 78)⟩⟩,⟨⟨Z811,(R (R Z5035 u78 78) u127 127),Z811,Z811⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5616 u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2950 121),Z6330,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4376 u93 93),Z7406,(R Z4376 u93 93),(R Z4376 u93 93)⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5327 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2091 57),(R Z5731 u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3318,Z6584,Z3318,Z3318⟩,(R (R Z4720 u117 117) u127 127)⟩⟩,⟨⟨⟨Z289,(R Z4849 u12 12),Z289,Z289⟩,⟨(R u92 Z1432 92),Z5437,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2438,(R (R Z5860 u56 56) u120 120),Z2438,Z2438⟩,⟨Z3708,Z6851,Z3708,Z3708⟩⟩,⟨⟨Z574,(R (R Z4966 u78 78) u93 93),Z574,Z574⟩,⟨Z1744,(R (R Z5550 u93 93) u127 127),Z1744,Z1744⟩,⟨(R Z2664 u99 99),Z6146,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨(R Z4020 u12 12),Z7073,(R Z4020 u12 12),(R Z4020 u12 12)⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5056 u78 78) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1923 u117 117),(R Z5642 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6378,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4456 u117 117),(R Z7484 u108 108),(R Z4456 u117 117),(R Z4456 u117 117)⟩⟩,⟨⟨(R Z1125 u118 118),(R (R Z5349 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5752 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3357,Z6672,Z3357,Z3357⟩,(R (R (R (R Z4748 u12 12) u56 56) u78 78) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4777 u12 12),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1163 71),Z5355,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2183 u108 108),(R (R Z5765 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3451,Z6688,Z3451,Z3451⟩⟩,⟨⟨(R Z297 u78 78),(R Z4857 u12 12),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5442 u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5868 u127 127),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3733,Z6858,Z3733,Z3733⟩⟩,⟨⟨Z583,(R (R (R Z4975 u78 78) u93 93) u117 117),Z583,Z583⟩,⟨Z1752,(R Z5560 u93 93),Z1752,Z1752⟩,⟨Z2674,Z6172,Z2674,Z2674⟩,⟨(R Z4042 u12 12),(R Z7103 u108 108),(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩,⟨⟨(R u84 Z902 84),(R Z5227 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u54 Z1934 54),(R Z5648 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z3020 57),Z6394,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4478,Z7520,Z4478,Z4478⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4795 u12 12) u117 117),Z35,Z35⟩,⟨(R u84 Z1209 84),Z5380,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3545,(R Z6727 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4880 u12 12) u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1557,(R Z5487 u127 127),Z1557,Z1557⟩,⟨Z2500,Z5984,Z2500,Z2500⟩,⟨Z3800,Z6890,Z3800,Z3800⟩⟩,⟨⟨Z663,(R Z4993 u78 78),Z663,Z663⟩,⟨(R u35 (R Z1789 u3 3) 35),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R u54 Z2726 54),Z6238,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z4202,Z7199,Z4202,Z4202⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z5274 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2012 71),Z5673,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6444,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,⟨(R (R Z4578 u56 56) u120 120),(R Z7663 u108 108),(R (R Z4578 u56 56) u120 120),(R (R Z4578 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4820 u12 12) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1296,(R Z5404 u117 117),Z1296,Z1296⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5815 u56 56) u120 120) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3593,Z6761,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4902 u12 12) u56 56) u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1637 92),(R Z5510 u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2564,Z6028,Z2564,Z2564⟩,⟨Z3864,Z6950,Z3864,Z3864⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5018 u56 56) u78 78) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1833,(R Z5604 u117 117),Z1833,Z1833⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6296,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4322,(R Z7303 u108 108),Z4322,Z4322⟩⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2071,(R (R Z5705 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u126 Z3206 126),Z6512,(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R (R Z4662 u56 56) u120 120),(R Z7813 u108 108),(R (R Z4662 u56 56) u120 120),(R (R Z4662 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4838 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1384,(R Z5425 u93 93),Z1384,Z1384⟩,⟨Z2401,(R (R Z5844 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3651,Z6798,Z3651,Z3651⟩⟩,⟨⟨Z493,(R (R Z4952 u78 78) u93 93),Z493,Z493⟩,⟨(R u65 Z1704 65),(R Z5535 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u35 Z2623 35),Z6078,(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨(R Z3990 u12 12),Z7038,(R Z3990 u12 12),(R Z3990 u12 12)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5042 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,Z5626,Z1871,Z1871⟩,⟨(R u121 Z2955 121),Z6344,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4412 u56 56) u93 93) u120 120),Z7456,(R (R (R Z4412 u56 56) u93 93) u120 120),(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩,⟨⟨(R u54 Z1080 54),(R Z5333 u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2119 121),(R Z5737 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,Z6596,Z3325,Z3325⟩,(R (R Z4736 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4782 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1171 71),Z5361,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2188 u108 108),(R Z5770 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3458,(R Z6698 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z322 71),(R Z4861 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1461,(R (R Z5461 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2463,Z5954,Z2463,Z2463⟩,⟨Z3741,(R Z6874 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R Z594 u108 108),(R Z4980 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1756,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1756,Z1756⟩,⟨Z2695,Z6184,Z2695,Z2695⟩,⟨(R Z4062 u78 78),Z7119,(R Z4062 u78 78),(R Z4062 u78 78)⟩⟩,⟨⟨Z907,(R (R Z5244 u56 56) u120 120),Z907,Z907⟩,⟨Z1954,(R Z5652 u127 127),Z1954,Z1954⟩,⟨(R u57 Z3030 57),Z6406,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4506,(R Z7563 u108 108),Z4506,Z4506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4799 u12 12) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,Z5388,Z1235,Z1235⟩,⟨Z2247,Z5794,Z2247,Z2247⟩,⟨Z3551,Z6740,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z370 71),(R Z4884 u12 12),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u15 Z1569 15),(R Z5493 u127 127),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2505 u108 108),Z5996,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3824,Z6896,Z3824,Z3824⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R Z5000 u78 78),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R u35 Z1819 35),Z5588,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R Z2745 u61 61),Z6250,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4248,(R Z7261 u108 108),Z4248,Z4248⟩⟩,⟨⟨(R u84 Z999 84),Z5283,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2023 71),(R Z5679 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u92 Z3104 92),Z6460,(R u92 Z3104 92),(R u92 Z3104 92)⟩,⟨Z4594,(R Z7783 u108 108),Z4594,Z4594⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4825 u12 12) u93 93) u127 127),Z87,Z87⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5409 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z5821,Z2334,Z2334⟩,⟨Z3614,Z6774,Z3614,Z3614⟩⟩,⟨⟨Z459,(R Z4937 u78 78),Z459,Z459⟩,⟨(R u92 Z1644 92),(R Z5515 u93 93),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2576,Z6042,Z2576,Z2576⟩,⟨Z3880,Z6971,Z3880,Z3880⟩⟩,⟨⟨Z803,(R Z5022 u78 78),Z803,Z803⟩,⟨Z1838,Z5608,Z1838,Z1838⟩,⟨(R (R Z2877 u117 117) u127 127),Z6306,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4342,Z7334,Z4342,Z4342⟩⟩,⟨⟨Z1032,Z5317,Z1032,Z1032⟩,⟨(R Z2079 u120 120),(R (R Z5714 u56 56) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6520 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨Z4686,(R Z7839 u108 108),Z4686,Z4686⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4842 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5429 u93 93),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u15 Z2408 15),(R (R Z5849 u117 117) u127 127),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3665,(R Z6814 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z535,(R Z4958 u78 78),Z535,Z535⟩,⟨Z1726,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1726,Z1726⟩,⟨Z2646,Z6102,Z2646,Z2646⟩,⟨(R Z3998 u12 12),Z7053,(R Z3998 u12 12),(R Z3998 u12 12)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5046 u78 78) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1897 u5 5) u39 39),Z5632,(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z2959 121),Z6354,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4426,(R Z7464 u108 108),Z4426,Z4426⟩⟩,⟨⟨(R u54 Z1089 54),Z5340,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2126 121),(R Z5743 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3333,Z6622,Z3333,Z3333⟩,(R (R Z4741 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4786 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1177,(R (R Z5370 u56 56) u120 120),Z1177,Z1177⟩,⟨Z2196,(R (R Z5776 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3498,Z6713,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4867 u12 12) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5470 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5968,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3762,(R Z6880 u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u15 Z615 15),(R Z4984 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1760,(R (R Z5576 u93 93) u127 127),Z1760,Z1760⟩,⟨Z2706,Z6198,Z2706,Z2706⟩,⟨(R Z4086 u78 78),(R Z7159 u108 108),(R Z4086 u78 78),(R Z4086 u78 78)⟩⟩,⟨⟨Z917,(R (R Z5255 u56 56) u120 120),Z917,Z917⟩,⟨Z1965,(R (R Z5660 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u121 Z3046 121),Z6418,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4544 u56 56) u120 120),(R Z7608 u108 108),(R (R Z4544 u56 56) u120 120),(R (R Z4544 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4808 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1248 57),(R (R Z5394 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z5800,Z2254,Z2254⟩,⟨Z3569,Z6748,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4888 u12 12) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5500 u56 56) u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2518 57),Z6010,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3837,Z6900,Z3837,Z3837⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R Z5006 u78 78),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u35 Z1823 35),(R (R Z5595 u56 56) u120 120),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6272,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4278,(R Z7279 u108 108),Z4278,Z4278⟩⟩,⟨⟨(R u84 Z1003 84),Z5296,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z5691,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6484,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4614,(R Z7791 u108 108),Z4614,Z4614⟩⟩⟩,⟨⟨⟨Z141,(R Z4830 u12 12),Z141,Z141⟩,⟨Z1341,(R Z5417 u127 127),Z1341,Z1341⟩,⟨Z2345,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2345,Z2345⟩,⟨Z3619,Z6785,Z3619,Z3619⟩⟩,⟨⟨Z482,(R Z4941 u78 78),Z482,Z482⟩,⟨Z1659,(R Z5519 u93 93),Z1659,Z1659⟩,⟨Z2590,Z6050,Z2590,Z2590⟩,⟨Z3885,Z6983,Z3885,Z3885⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),(R Z5029 u78 78),(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1860,(R Z5613 u117 117),Z1860,Z1860⟩,⟨(R u57 Z2947 57),Z6318,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4366 u127 127),Z7367,(R Z4366 u127 127),(R Z4366 u127 127)⟩⟩,⟨⟨Z1050,(R (R Z5324 u56 56) u120 120),Z1050,Z1050⟩,⟨Z2083,(R (R Z5722 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u126 Z3306 126),Z6570,(R u126 Z3306 126),(R u126 Z3306 126)⟩,⟨Z4702,(R Z7849 u108 108),Z4702,Z4702⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z4846 u12 12) u56 56) u120 120),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5433,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2428,(R (R Z5854 u56 56) u120 120),Z2428,Z2428⟩,⟨Z3691,Z6831,Z3691,Z3691⟩⟩,⟨⟨(R Z544 u79 79),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1740,(R Z5545 u93 93),Z1740,Z1740⟩,⟨Z2661,Z6126,Z2661,Z2661⟩,⟨(R Z4012 u12 12),Z7059,(R Z4012 u12 12),(R Z4012 u12 12)⟩⟩,⟨⟨Z864,(R (R Z5052 u78 78) u117 117),Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5639 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z6368,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4440,(R Z7479 u108 108),Z4440,Z4440⟩⟩,⟨⟨Z1116,Z5345,Z1116,Z1116⟩,⟨Z2140,(R (R Z5749 u117 117) u127 127),Z2140,Z2140⟩,⟨Z3351,(R Z6660 u108 108),Z3351,Z3351⟩,(R (R Z4745 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4790 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),Z5375,(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56),(R (R (R (R Z1205 u8 8) u20 20) u23 23) u56 56)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5781,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3506,Z6717,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z362 71),(R Z4874 u12 12),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5478 u56 56) u120 120),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2488,Z5976,Z2488,Z2488⟩,⟨Z3789,Z6886,Z3789,Z3789⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z4988 u56 56) u78 78) u120 120),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1764,(R (R Z5580 u93 93) u127 127),Z1764,Z1764⟩,⟨(R Z2713 u120 120),Z6228,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4114 u78 78),(R Z7169 u108 108),(R Z4114 u78 78),(R Z4114 u78 78)⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5265 u56 56) u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R Z1974 u118 118),(R (R Z5669 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3059 121),(R Z6434 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4554,Z7630,Z4554,Z4554⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4814 u12 12) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1276 121),Z5398,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z5810 u127 127),Z2295,Z2295⟩,⟨Z3575,Z6756,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4895 u12 12) u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5506 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6020,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3860,(R Z6928 u108 108),Z3860,Z3860⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R (R Z5011 u78 78) u127 127),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u35 Z1827 35),Z5599,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2836,Z6286,Z2836,Z2836⟩,⟨Z4306,(R Z7288 u108 108),Z4306,Z4306⟩⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5304 u56 56) u120 120),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z2058,Z5696,Z2058,Z2058⟩,⟨(R u126 Z3200 126),Z6498,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨Z4642,Z7796,Z4642,Z4642⟩⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R Z4834 u12 12) u117 117),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u92 Z1370 92),(R Z5421 u93 93),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u126 Z2382 126),(R Z5839 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3642,Z6790,Z3642,Z3642⟩⟩,⟨⟨(R Z489 u78 78),(R Z4946 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5526 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u118 118),Z6060,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨(R Z3982 u12 12),Z7008,(R Z3982 u12 12),(R Z3982 u12 12)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5036 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1867 u99 99),Z5618,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2951 121),Z6332,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4380 u93 93),(R Z7407 u108 108),(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5328 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),Z5732,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z6586 u108 108),Z3319,Z3319⟩,(R (R Z4722 u56 56) u120 120)⟩⟩,⟨⟨⟨Z292,(R Z4850 u12 12),Z292,Z292⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5438,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2449 u79 79),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3710,(R Z6852 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4967 u78 78) u93 93),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1746,(R (R Z5555 u93 93) u117 117),Z1746,Z1746⟩,⟨(R Z2665 u99 99),(R Z6154 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z4022 u12 12),(R Z7078 u108 108),(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5205 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1924,(R (R Z5644 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6380,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4458 u56 56) u120 120),(R Z7485 u108 108),(R (R Z4458 u56 56) u120 120),(R (R Z4458 u56 56) u120 120)⟩⟩,⟨⟨(R Z1126 u118 118),Z5350,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5754,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3359,(R Z6674 u108 108),Z3359,Z3359⟩,(R (R Z4749 u12 12) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25727 ok25727)
