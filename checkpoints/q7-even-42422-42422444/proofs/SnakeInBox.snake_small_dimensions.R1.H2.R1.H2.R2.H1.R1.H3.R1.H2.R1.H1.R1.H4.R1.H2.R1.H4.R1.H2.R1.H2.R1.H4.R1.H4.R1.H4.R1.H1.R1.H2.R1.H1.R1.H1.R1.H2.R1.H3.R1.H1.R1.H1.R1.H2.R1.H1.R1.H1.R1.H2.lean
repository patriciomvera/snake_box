import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31868 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105563317338136) (lf 155653) (lf 155653)) (node (lf 810742502000967812) (lf 126458065109076) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 62128917192783) (lf 1130517869235929162) (lf 62128917192783) (lf 62128917192783)) (node (lf 1720444884563640414) (lf 7453340383171314171946) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269899) (lf 10470015004) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 918839883811356736) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287348761) (lf 7231889363602151653384) (lf 53332287348761) (lf 53332287348761)) (lf 3178801)) (node (node (lf 83417800140907063963435012) (lf 8486457129393218813992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015911276699) (lf 119855224012890) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025212121) (lf 7674593209172499939340) (lf 123710025212121) (lf 123710025212121)) (lf 3219847)) (node (node (lf 6862900449933387776138) (lf 105565196386356) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4899512329) (lf 1130517865746268182) (lf 4899512329) (lf 4899512329)) (node (lf 62129856929895) (lf 7453250302382673575962) (lf 62129856929895) (lf 62129856929895)) (lf 1008908580441292858))) (node (node (node (lf 1204363) (lf 83569595187224) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 14630764634) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069898653840) (lf 7231754255613330292744) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195149) (lf 8191264192615101841456) (lf 3195149) (lf 3195149))) (node (node (lf 7527046280383705464964) (lf 1035913683316555804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446953) (lf 1008922871206674504) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232909840411) (lf 7453367386077380771848) (lf 52232909840411) (lf 52232909840411)) (lf 3309887)) (node (node (lf 7822230218758660702340) (lf 102266124582956) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819316894) (lf 1130485978969063432) (lf 12819316894) (lf 12819316894)) (node (lf 7047274595) (lf 8560199054298754662412) (lf 7047274595) (lf 7047274595)) (lf 83572212432920)) (node (node (lf 120956816408724) (lf 1080962874132430900) (lf 120956816408724) (lf 120956816408724)) (node (lf 58829040083011) (lf 1130494776941264932) (lf 58829040083011) (lf 58829040083011)) (node (lf 16108085478) (lf 7674593222366639472676) (lf 16108085478) (lf 16108085478)) (lf 112159246762060))) (node (node (node (lf 9463472261) (lf 981868290106933272) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 864793387868880954) (lf 92919941079177) (lf 92919941079177)) (node (lf 1531272257522401300) (lf 7674521149379438624776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211543) (lf 8781560010671462629438) (lf 3211543) (lf 3211543))) (node (node (lf 3288473609) (lf 11274879016) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564863656) (lf 131949851967560) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14832853149) (lf 8560289124092278980616) (lf 14832853149) (lf 14832853149)) (lf 3375445)) (node (node (lf 13745439023113) (lf 837764095804915756) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161584323) (lf 1130488178260787212) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 7453250299084138692628) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 92368037019688)) (node (node (lf 1297089471120080912) (lf 112163071557696) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 44535388921925) (lf 1130522264866586662) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 8191291207615796346916) (lf 132507124760752) (lf 132507124760752)) (lf 123154363039840))) (node (node (node (lf 40134926016521) (lf 756690507761254428) (lf 40134926016521) (lf 40134926016521)) (node (lf 1342104577746755618) (lf 8043744288718243676218) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 6376054807) (lf 7453223270889304653832) (lf 6376054807) (lf 6376054807)) (node (lf 3178789) (lf 8781587038866296668234) (lf 3178789) (lf 3178789))) (node (node (lf 3422740499) (lf 8265006128515753967656) (lf 3422740499) (lf 3422740499)) (node (lf 12148162708) (lf 981902373625217110) (lf 12148162708) (lf 12148162708)) (node (lf 69825364451407) (lf 8781316788803793485836) (lf 69825364451407) (lf 69825364451407)) (lf 3457381)) (node (node (lf 119307280507017) (lf 963864885371519020) (lf 119307280507017) (lf 119307280507017)) (node (lf 112163408068740) (lf 1130496974890811412) (lf 112163408068740) (lf 112163408068740)) (node (lf 131957033582760) (lf 7453277321781414592534) (lf 131957033582760) (lf 131957033582760)) (lf 12886040640)) (node (node (lf 29140078370853) (lf 868424) (lf 29140078370853) (lf 29140078370853)) (node (lf 990904631520952460) (lf 1130517867491098672) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 8560145025396877279270) (lf 8523800679) (lf 8523800679)) (lf 6641584554839210524696)))) (node (node (node (node (lf 548883) (lf 117657945423896) (lf 548883) (lf 548883)) (node (lf 161635054714919) (lf 119861129461846) (lf 161635054714919) (lf 161635054714919)) (node (lf 62128917192777) (lf 1130534361910591562) (lf 62128917192777) (lf 62128917192777)) (node (lf 3195139) (lf 7674755355251759988778) (lf 3195139) (lf 3195139))) (node (node (lf 42334217805837) (lf 8043618171436002656284) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 981890278997311552) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972287513) (lf 8560054936911655288840) (lf 48933972287513) (lf 48933972287513)) (lf 3309873)) (node (node (lf 99516339626131) (lf 8855401018067335692328) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126002723126591642) (lf 1035951068054077536) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709958095056) (lf 7231889365801174908940) (lf 123709958095056) (lf 123709958095056)) (lf 3408255)) (node (node (lf 8043618172539877081226) (lf 123157382692916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7047159881) (lf 1130493676758532122) (lf 7047159881) (lf 7047159881)) (node (lf 69826572574799) (lf 7674728324857902694426) (lf 69826572574799) (lf 69826572574799)) (lf 117656804573256))) (node (node (node (lf 1597587) (lf 918817893981454360) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 131956428636256) (lf 57727112241161) (lf 57727112241161)) (node (lf 6107619411) (lf 7010429355525432049672) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 8560226095687728234544) (lf 3162383) (lf 3162383))) (node (node (lf 1187979) (lf 94569274638376) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333628944) (lf 117654858416200) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 122610379350219) (lf 8560172030501967134728) (lf 122610379350219) (lf 122610379350219)) (lf 3162439)) (node (node (lf 152833727062034) (lf 116559775957036) (lf 152833727062034) (lf 152833727062034)) (node (lf 4362592305) (lf 1130496974085505032) (lf 4362592305) (lf 4362592305)) (node (lf 7449927719) (lf 8781587004781436207116) (lf 7449927719) (lf 7449927719)) (lf 1008889888475185176)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (node (lf 12175256455500821782594) (lf 1130511269615927332) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 7584210993) (lf 8781397866791225835556) (lf 7584210993) (lf 7584210993)) (lf 1008923973335646294))) (node (node (node (lf 10000375941) (lf 83569998069784) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 8265006138411358617658) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510599237781) (lf 6051225685288554807304) (lf 121510599237781) (lf 121510599237781)) (node (lf 3326231) (lf 8191327250706466537534) (lf 3326231) (lf 3326231))) (node (node (lf 5436219409) (lf 119858042454056) (lf 5436219409) (lf 5436219409)) (node (lf 3959857203) (lf 112157300392012) (lf 3959857203) (lf 3959857203)) (node (lf 14832804045) (lf 5682263784414951669772) (lf 14832804045) (lf 14832804045)) (lf 3490133)) (node (node (lf 5972893719) (lf 864785694911365164) (lf 5972893719) (lf 5972893719)) (node (lf 1017928978064244931) (lf 1130500272888872972) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 62129454243913) (lf 7969876226739257507860) (lf 62129454243913) (lf 62129454243913)) (lf 1035920282332479528)) (node (node (lf 2617548835) (lf 123158187999296) (lf 2617548835) (lf 2617548835)) (node (lf 114912724082885) (lf 1130500274902138922) (lf 114912724082885) (lf 114912724082885)) (node (lf 1666396739890462770) (lf 7453250308979743342630) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131950724382820))) (node (node (node (lf 9740205152083120300036) (lf 774704904928591900) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 837764100167843978) (lf 8486484160886587736122) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 135804653068439) (lf 8560027915313891016712) (lf 135804653068439) (lf 135804653068439)) (node (lf 3309861) (lf 8781650096957661364312) (lf 3309861) (lf 3309861))) (node (node (lf 14161191059) (lf 864783495888109608) (lf 14161191059) (lf 14161191059)) (node (lf 4362510361) (lf 1080981566769725526) (lf 4362510361) (lf 4362510361)) (node (lf 123710025195679) (lf 6125012663782550487052) (lf 123710025195679) (lf 123710025195679)) (lf 3342697)) (node (node (lf 118757524684948) (lf 981879285223211052) (lf 118757524684948) (lf 118757524684948)) (node (lf 6912860233) (lf 1130514567077117972) (lf 6912860233) (lf 6912860233)) (node (lf 61030076604459) (lf 7453367393773962166294) (lf 61030076604459) (lf 61030076604459)) (lf 14362402902)) (node (node (lf 88253503491431971867082756) (lf 117661435084876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6376005711) (lf 1130534360165761072) (lf 6376005711) (lf 6376005711)) (node (lf 16577781975) (lf 7674755353052736733222) (lf 16577781975) (lf 16577781975)) (lf 7822176175558769311768)))) (node (node (node (node (lf 1138821) (lf 126454038577176) (lf 1138821) (lf 1138821)) (node (lf 126455112851590) (lf 14362165334) (lf 126455112851590) (lf 126455112851590)) (node (lf 101553901350691461298454544) (lf 1130534362850115672) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3350935) (lf 7231979457584931782704) (lf 3350935) (lf 3350935))) (node (node (lf 112710479126669) (lf 864776897476165660) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768634470564) (lf 105560230625344) (lf 96768634470564) (lf 96768634470564)) (node (lf 15101272279) (lf 8560081958509419560968) (lf 15101272279) (lf 15101272279)) (lf 3227961)) (node (node (lf 99516071190661) (lf 1035920280117870632) (lf 99516071190661) (lf 99516071190661)) (node (lf 1432213955031851066) (lf 126452293746788) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15504007363) (lf 7453340366678639755276) (lf 15504007363) (lf 15504007363)) (lf 702645113813434392)) (node (node (lf 15944730714125) (lf 131953475846196) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 1130507970409906202) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 8191264180520473935898) (lf 69826438291535) (lf 69826438291535)) (lf 126452897726536))) (node (node (node (lf 872488965) (lf 8043744270026546003992) (lf 872488965) (lf 872488965)) (node (lf 2751766537) (lf 16107044964) (lf 2751766537) (lf 2751766537)) (node (lf 14295916691) (lf 7969660047360073564168) (lf 14295916691) (lf 14295916691)) (node (lf 3293455) (lf 7674728344649111994430) (lf 3293455) (lf 3293455))) (node (node (lf 1302663) (lf 774711501595705384) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 123152416637000) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029675210) (lf 8560199052099731406856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293511)) (node (node (lf 118208171548823) (lf 11543543852) (lf 118208171548823) (lf 118208171548823)) (node (lf 1581246) (lf 1130514566271811592) (lf 1581246) (lf 1581246)) (node (lf 131407277777063) (lf 6125012668180596998164) (lf 131407277777063) (lf 131407277777063)) (lf 83571944439832)) (node (node (lf 14966579351) (lf 119859250413626) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 1130531060825522212) (lf 120410282221763) (lf 120410282221763)) (node (lf 7583965233) (lf 7453340379872779288612) (lf 7583965233) (lf 7583965233)) (lf 1035947770123173978))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (node (lf 128104984289417) (lf 864793391492759610) (lf 128104984289417) (lf 128104984289417)) (node (lf 990910679573217428) (lf 7674539163777948139528) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3277083) (lf 7969930296323065118788) (lf 3277083) (lf 3277083))) (node (node (lf 11879456905) (lf 11275157544) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 112158642618444) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 6493920523659648335884) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 204821) (lf 918828889097732140) (lf 204821) (lf 204821)) (node (lf 55530505183301) (lf 1130517865075179532) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129453998121) (lf 7453178242589612261398) (lf 62129453998121) (lf 62129453998121)) (lf 963864887317676076)) (node (node (lf 11476967587) (lf 131954281152576) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 1130517867088445482) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 7453277330577507614758) (lf 2023603) (lf 2023603)) (lf 131950724382826))) (node (node (node (lf 92919001325701) (lf 105563585773596) (lf 92919001325701) (lf 92919001325701)) (node (lf 102266058326154) (lf 1008908579568877626) (lf 102266058326154) (lf 102266058326154)) (node (lf 1108004270019068054) (lf 7010510420318724866056) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260711)) (node (node (lf 12013756563) (lf 981877083783888936) (lf 12013756563) (lf 12013756563)) (node (lf 171528109326360) (lf 1008926171754922074) (lf 171528109326360) (lf 171528109326360)) (node (lf 123160269373598) (lf 7674539165976971395084) (lf 123160269373598) (lf 123160269373598)) (lf 3342703)) (node (node (lf 32437539397651) (lf 1035922479141126188) (lf 32437539397651) (lf 32437539397651)) (node (lf 1468220762757857346) (lf 1130488178931875862) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 876589) (lf 8560199059796312801302) (lf 876589) (lf 876589)) (lf 15436144742)) (node (node (lf 99517413499043) (lf 126457528238156) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731147) (lf 1130522266477199422) (lf 7449731147) (lf 7449731147)) (node (lf 2015448) (lf 8781559997477323096102) (lf 2015448) (lf 2015448)) (lf 7527046284777389129752)))) (node (node (node (node (lf 1138823) (lf 918817891968155672) (lf 1138823) (lf 1138823)) (node (lf 2751782949) (lf 14630551642) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353681) (lf 5460866824533992112136) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260681) (lf 8781505959779352690736) (lf 3260681) (lf 3260681))) (node (node (lf 112711552835717) (lf 918820093004709916) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 105561572851776) (lf 1450033) (lf 1450033)) (node (lf 14564368537) (lf 7674701293364533772296) (lf 14564368537) (lf 14564368537)) (lf 3162431)) (node (node (lf 117110136283269) (lf 1035920281728499752) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565935583390) (lf 126452293779558) (lf 105565935583390) (lf 105565935583390)) (node (lf 6778806341) (lf 7969876222341210996748) (lf 6778806341) (lf 6778806341)) (lf 810731504870522904)) (node (node (lf 121506572230805) (lf 963869283015376948) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874249) (lf 1130522264061280282) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538450182222) (lf 8781650062872800903194) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 963882479503720524))) (node (node (node (lf 1409392645) (lf 8265123213309972791320) (lf 1409392645) (lf 1409392645)) (node (lf 7046832169) (lf 15436071014) (lf 7046832169) (lf 7046832169)) (node (lf 14698569923) (lf 6493929528659879837704) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 7674755366246876266558) (lf 3227925) (lf 3227925))) (node (node (lf 139277) (lf 810740298614734888) (lf 139277) (lf 139277)) (node (lf 132504104607913) (lf 1080990361923141704) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956382669815962) (lf 8560226073697495678984) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178833)) (node (node (lf 963857191877664902) (lf 11543756844) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 565315) (lf 1130531058946473992) (lf 565315) (lf 565315)) (node (lf 9076870068535266394278) (lf 7674539170375017906196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 954848891969896476)) (node (node (lf 6509797401) (lf 12483117114) (lf 6509797401) (lf 6509797401)) (node (lf 119860459298954) (lf 1130507971215212582) (lf 119860459298954) (lf 119860459298954)) (node (lf 132507191877809) (lf 7969903257133114802212) (lf 132507191877809) (lf 132507191877809)) (lf 119856096591962))) (node (node (node (lf 1368199) (lf 7895963154052764991516) (lf 1368199) (lf 1368199)) (node (lf 1044931881915957384) (lf 1035930175722291258) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6376071255) (lf 6125057697579801018376) (lf 6376071255) (lf 6376071255)) (node (lf 3211553) (lf 8560289157077627813956) (lf 3211553) (lf 3211553))) (node (node (lf 1204243) (lf 864783492264230952) (lf 1204243) (lf 1204243)) (node (lf 3557187605) (lf 116556689080404) (lf 3557187605) (lf 3557187605)) (node (lf 53332690001999) (lf 7674512144379207122956) (lf 53332690001999) (lf 53332690001999)) (lf 3318163)) (node (node (lf 5972893705) (lf 8855392013067104190508) (lf 5972893705) (lf 5972893705)) (node (lf 117111747289283) (lf 1130485979774369812) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175145191) (lf 8191102048734865047574) (lf 16175145191) (lf 16175145191)) (lf 98965106786356)) (node (node (lf 12013854883) (lf 14362001480) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 1130534359763107882) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 7231979452087373643814) (lf 1859795) (lf 1859795)) (lf 85772107743256))) (node (node (node (lf 756683911430455428) (lf 10469802012) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288703019) (lf 1080966172667363386) (lf 3288703019) (lf 3288703019)) (node (lf 53332287348821) (lf 7969741112153366380552) (lf 53332287348821) (lf 53332287348821)) (lf 3195179)) (node (node (lf 29139004497941) (lf 7822338313941447966760) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 1035947768177016922) (lf 1531963) (lf 1531963)) (node (lf 6510338137) (lf 7231862344203410636812) (lf 6510338137) (lf 6510338137)) (lf 3506547)) (node (node (lf 1270046982634954770) (lf 1035922479409578028) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1468229559387799618) (lf 1130500273559961622) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 827469) (lf 7453223280784909303834) (lf 827469) (lf 827469)) (lf 1106046)) (node (node (lf 6641602578041397330052) (lf 117661971955796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 1130517868833275972) (lf 1712209) (lf 1712209)) (node (lf 2056379) (lf 8560289140584953397286) (lf 2056379) (lf 2056379)) (lf 8855211858086892765208))))) (node (node (node (node (node (lf 286725) (lf 10201137176) (lf 286725) (lf 286725)) (node (lf 810742502202318980) (lf 14227947604) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 53331750395977) (lf 1130522267282505802) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884563509310) (lf 7969849217236121141290) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1400971) (lf 7084387479601361141788) (lf 1400971) (lf 1400971)) (node (lf 3288703013) (lf 8855355995265201438784) (lf 3288703013) (lf 3288703013)) (node (lf 48934106505241) (lf 7453250292487068925960) (lf 48934106505241) (lf 48934106505241)) (lf 3211569)) (node (node (lf 83418980840614172431630340) (lf 8043744278822639026216) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911211163) (lf 1080983765792981082) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179345) (lf 7969741114352389636108) (lf 123710025179345) (lf 123710025179345)) (lf 3416479)) (node (node (lf 8043492070650799079562) (lf 12080185396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5973352521) (lf 1130525562327777302) (lf 5973352521) (lf 5973352521)) (node (lf 69826572574827) (lf 7453277323980437848090) (lf 69826572574827) (lf 69826572574827)) (lf 1035930178205564986))) (node (node (node (lf 1335435) (lf 1080947480969412632) (lf 1335435) (lf 1335435)) (node (lf 57727649128487) (lf 15033204832) (lf 57727649128487) (lf 57727649128487)) (node (lf 131956429430928) (lf 7453115184498247565320) (lf 131956429430928) (lf 131956429430928)) (node (lf 3244301) (lf 8560199074089963962416) (lf 3244301) (lf 3244301))) (node (node (lf 7527046286980775231620) (lf 8855473069064303984668) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132547092496) (lf 116555346772040) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1558297154224275530) (lf 7674728314962298044424) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 7822230220957683957892) (lf 105564659515436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581121) (lf 1130488177992351752) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 8781559983183671934988) (lf 7449944167) (lf 7449944167)) (lf 954846692946640920)) (node (node (lf 120956816408716) (lf 98964503035956) (lf 120956816408716) (lf 120956816408716)) (node (lf 58829979623499) (lf 1130496975964553252) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958118) (lf 7969741127546529169444) (lf 1958118) (lf 1958118)) (lf 1035944471588290644))) (node (node (node (lf 10000343173) (lf 8855446045267516456984) (lf 10000343173) (lf 10000343173)) (node (lf 128104447402149) (lf 7527136375461634375738) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311307530389) (lf 7969669054559328321544) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227927) (lf 7969930293024530235454) (lf 3227927) (lf 3227927))) (node (node (lf 5435957257) (lf 112161460944936) (lf 5435957257) (lf 5435957257)) (node (lf 1080961228892078224) (lf 8043744298613848326220) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101305045) (lf 8781650052977196253192) (lf 15101305045) (lf 15101305045)) (lf 3391829)) (node (node (lf 1677910037) (lf 837764097147093036) (lf 1677910037) (lf 1677910037)) (node (lf 15235326147) (lf 1130493675819008012) (lf 15235326147) (lf 15235326147)) (node (lf 1908841) (lf 7453277320681902964756) (lf 1908841) (lf 1908841)) (lf 92368305455144)) (node (node (lf 1297089473536032784) (lf 116561118134336) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 44535388921869) (lf 1130525563401519142) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085498367650955440) (lf 8781587017975575740452) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 126452897726564))) (node (node (node (lf 40134926082057) (lf 7895981168451274506268) (lf 40134926082057) (lf 40134926082057)) (node (lf 1342130966025822242) (lf 8265105217603160948794) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 7986667543) (lf 7674584199774221926408) (lf 7986667543) (lf 7986667543)) (node (lf 3195173) (lf 8191327260602071187536) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 864783494143279144) (lf 10134659219) (lf 10134659219)) (node (lf 99517749035156) (lf 117654858530902) (lf 99517749035156) (lf 99517749035156)) (node (lf 12913153249393756520526) (lf 7231799293808627335180) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3506533)) (node (node (lf 119307280490633) (lf 8855401020266358947884) (lf 119307280490633) (lf 119307280490633)) (node (lf 116561454579844) (lf 1130500273425743892) (lf 116561454579844) (lf 116561454579844)) (node (lf 7449960523) (lf 7969786155846221561878) (lf 7449960523) (lf 7449960523)) (lf 1105992)) (node (node (lf 55528357437477) (lf 16107044936) (lf 55528357437477) (lf 55528357437477)) (node (lf 990906280989720716) (lf 1130522265537675312) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800663) (lf 7453367402570055188518) (lf 8523800663) (lf 8523800663)) (lf 92369177608216)))) (node (node (node (node (lf 548899) (lf 119856968712216) (lf 548899) (lf 548899)) (node (lf 161635054706722) (lf 123159664394326) (lf 161635054706722) (lf 161635054706722)) (node (lf 101553310987325458780586000) (lf 1130525566220091472) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3219847) (lf 7969903260431649685546) (lf 3219847) (lf 3219847))) (node (node (lf 9887652997286160605188) (lf 8264979100320919928860) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 95119232770189) (lf 8855419045659984740416) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287234073) (lf 7231916385199915925512) (lf 53332287234073) (lf 53332287234073)) (lf 3326257)) (node (node (lf 117110136283283) (lf 963862687690440744) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 1080987063388291168) (lf 1564735) (lf 1564735)) (node (lf 123709958062288) (lf 7453250294686092181516) (lf 123709958062288) (lf 123709958062288)) (lf 3441023)) (node (node (lf 1286173) (lf 12080414772) (lf 1286173) (lf 1286173)) (node (lf 5973286921) (lf 1130494776270176282) (lf 5973286921) (lf 5973286921)) (node (lf 69826438324327) (lf 8560172040397571784730) (lf 69826438324327) (lf 69826438324327)) (lf 119855827861576))) (node (node (node (lf 1597603) (lf 8855355973274968883224) (lf 1597603) (lf 1597603)) (node (lf 3288670245) (lf 15033417824) (lf 3288670245) (lf 3288670245)) (node (lf 14430150867) (lf 7231790284410349322248) (lf 14430150867) (lf 14430150867)) (node (lf 3211535) (lf 8560289146082511536176) (lf 3211535) (lf 3211535))) (node (node (lf 1187975) (lf 774711499716657192) (lf 1187975) (lf 1187975)) (node (lf 106114751766697) (lf 117656200593480) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610379350171) (lf 8781532959386884407304) (lf 122610379350171) (lf 122610379350171)) (lf 3211591)) (node (node (lf 1252047977019793426) (lf 117659287601196) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 532529) (lf 1130500272620437512) (lf 532529) (lf 532529)) (node (lf 131407277777123) (lf 7010438369321756573716) (lf 131407277777123) (lf 131407277777123)) (lf 83571944226840)) (node (node (lf 12819095707) (lf 12482838586) (lf 12819095707) (lf 12819095707)) (node (lf 12175328513094859710530) (lf 1130514568150859812) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 62129856913457) (lf 7453250307880231714852) (lf 62129856913457) (lf 62129856913457)) (lf 117656804687958))) (node (node (node (lf 11074117765) (lf 1080947480969642008) (lf 11074117765) (lf 11074117765)) (node (lf 97318121808009) (lf 8486367067296275890234) (lf 97318121808009) (lf 97318121808009)) (node (lf 119311307415701) (lf 6125012661583527231496) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162395) (lf 8781650082664010203198) (lf 3162395) (lf 3162395))) (node (node (lf 9731940489) (lf 123156577386536) (lf 9731940489) (lf 9731940489)) (node (lf 12550840499) (lf 1080976068271964236) (lf 12550840499) (lf 12550840499)) (node (lf 14832803997) (lf 6051198665889813790732) (lf 14832803997) (lf 14832803997)) (lf 3359063)) (node (node (lf 1677910025) (lf 94564711465004) (lf 1677910025) (lf 1677910025)) (node (lf 1613893) (lf 1130507969470382092) (lf 1613893) (lf 1613893)) (node (lf 57731273269289) (lf 8191237155624174780436) (lf 57731273269289) (lf 57731273269289)) (lf 92368305733672)) (node (node (lf 2885984291) (lf 12885721152) (lf 2885984291) (lf 2885984291)) (node (lf 121510062301387) (lf 1130507971483648042) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056439) (lf 8191120071929467584550) (lf 2056439) (lf 2056439)) (lf 9060728932))) (node (node (node (lf 9740205152083657228297) (lf 98966515908636) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 94569476931722) (lf 981886980462428218) (lf 94569476931722) (lf 94569476931722)) (node (lf 1108007568621101266) (lf 8781388844198808289288) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3162407) (lf 8781695136252470034526) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 918826688061177896) (lf 10403111059) (lf 10403111059)) (node (lf 3557105689) (lf 8486511200076538052698) (lf 3557105689) (lf 3557105689)) (node (lf 122610245099679) (lf 7010456379322219577356) (lf 122610245099679) (lf 122610245099679)) (lf 3244399)) (node (node (lf 118757524684936) (lf 1008900881242652716) (lf 118757524684936) (lf 118757524684936)) (node (lf 6912925769) (lf 1130517865612050452) (lf 6912925769) (lf 6912925769)) (node (lf 925803) (lf 7674728322658879438870) (lf 925803) (lf 925803)) (lf 15033491552)) (node (node (lf 88255274378863047984037892) (lf 119860458373196) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449747535) (lf 1130511271360757822) (lf 7449747535) (lf 7449747535)) (node (lf 16577798361) (lf 7969903258232626429990) (lf 16577798361) (lf 16577798361)) (lf 8264898033328603856920)))) (node (node (node (node (lf 1204357) (lf 10201415704) (lf 1204357) (lf 1204357)) (node (lf 126455045701766) (lf 131955757547606) (lf 126455045701766) (lf 126455045701766)) (node (lf 132506252353741) (lf 1130531064717836382) (lf 132506252353741) (lf 132506252353741)) (node (lf 3178761) (lf 7453340386469849055280) (lf 3178761) (lf 3178761))) (node (node (lf 112711552868493) (lf 864776898818342940) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470540) (lf 1035933474525855808) (lf 96768634470540) (lf 96768634470540)) (node (lf 123709622509721) (lf 8781442887394336833544) (lf 123709622509721) (lf 123709622509721)) (lf 3277113)) (node (node (lf 117110136316053) (lf 92366091092008) (lf 117110136316053) (lf 117110136316053)) (node (lf 174830805057599) (lf 131948912394340) (lf 174830805057599) (lf 174830805057599)) (node (lf 15504007331) (lf 7969849200743446724620) (lf 15504007331) (lf 15504007331)) (lf 702645114081869848)) (node (node (lf 1946329101) (lf 12080627764) (lf 1946329101) (lf 1946329101)) (node (lf 57730333745221) (lf 1130511268944838682) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503521126143666995278) (lf 8560199061995336056858) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 9329000520))) (node (node (node (lf 1409359877) (lf 8265105198911463276568) (lf 1409359877) (lf 1409359877)) (node (lf 7046766629) (lf 1032292) (lf 7046766629) (lf 7046766629)) (node (lf 14698602707) (lf 8191020976244990836744) (lf 14698602707) (lf 14698602707)) (node (lf 3326223) (lf 7969876249829001691198) (lf 3326223) (lf 3326223))) (node (node (lf 86871083401350) (lf 98967321215016) (lf 86871083401350) (lf 86871083401350)) (node (lf 132504104607917) (lf 123153758814280) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675162) (lf 8781559980984648679432) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3342663)) (node (node (lf 711652314142883974) (lf 126455380754476) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953567408) (lf 1130517864806744072) (lf 12953567408) (lf 12953567408)) (node (lf 131407143526567) (lf 7010456383720266088468) (lf 131407143526567) (lf 131407143526567)) (lf 756690508633669660)) (node (node (lf 14966841503) (lf 123157785346106) (lf 14966841503) (lf 14966841503)) (node (lf 119860459299010) (lf 1130534359360454692) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129454063665) (lf 7969849213937586257956) (lf 62129454063665) (lf 62129454063665)) (lf 1035947770391609434))) (node (node (node (lf 13221798021) (lf 7084306414808068325404) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 981886979388538938) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 972894631594852500) (lf 7969687068957837836296) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293467) (lf 8191291225207982391364) (lf 3293467) (lf 3293467))) (node (node (lf 14026940553) (lf 131952670539816) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 8265105231896812109908) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (lf 3490139)) (node (node (lf 1677893641) (lf 8855355984270085161004) (lf 1677893641) (lf 1677893641)) (node (lf 55531042054213) (lf 1130525561656688652) (lf 55531042054213) (lf 55531042054213)) (node (lf 108807456308923179341512744) (lf 7453223278585886048278) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 1035922481355735084)) (node (node (lf 12013838499) (lf 12885934144) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 1130522265135022122) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 7969786164642314584102) (lf 2056419) (lf 2056419)) (lf 6198808653873847435288))) (node (node (node (lf 92919001391241) (lf 10469572636) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 1035930175990972474) (lf 1417261) (lf 1417261)) (node (lf 1108007568621101206) (lf 7231871349203642138632) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3309863)) (node (node (lf 14161240211) (lf 1008898681950765096) (lf 14161240211) (lf 14161240211)) (node (lf 171527303921688) (lf 1035947767908565082) (lf 171527303921688) (lf 171527303921688)) (node (lf 123160269340830) (lf 7969687071156861091852) (lf 123160269340830) (lf 123160269340830)) (lf 3482023)) (node (node (lf 50029725442067) (lf 94565114347564) (lf 50029725442067) (lf 50029725442067)) (node (lf 1468229558850879554) (lf 1130493676490096662) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 925797) (lf 8781559988681230073878) (lf 925797) (lf 925797)) (lf 15436177510)) (node (node (lf 99517413531813) (lf 13691076684) (lf 99517413531813) (lf 99517413531813)) (node (lf 778319) (lf 1130525565012131902) (lf 778319) (lf 778319)) (node (lf 16510681304) (lf 7969930279830390702118) (lf 16510681304) (lf 16510681304)) (lf 8043555118842196099096)))) (node (node (node (node (lf 1204359) (lf 954846689523990552) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 126458467762266) (lf 22542605918217) (lf 22542605918217)) (node (lf 131956429430988) (lf 5534653800828964536328) (lf 131956429430988) (lf 131956429430988)) (node (lf 3293449) (lf 7969876242132420296752) (lf 3293449) (lf 3293449))) (node (node (lf 112711552966797) (lf 963856088875843612) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605737) (lf 1080969472141819968) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272217) (lf 7969849198544423469064) (lf 15101272217) (lf 15101272217)) (lf 3211583)) (node (node (lf 6641530511650192507012) (lf 1080956277062713384) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12886466746) (lf 131949851967594) (lf 12886466746) (lf 12886466746)) (node (lf 57731139018789) (lf 8781532961585907662860) (lf 57731139018789) (lf 57731139018789)) (lf 10201653272)) (node (node (lf 121506572230797) (lf 8855401024664405458996) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 1130525562596212762) (lf 1663051) (lf 1663051)) (node (lf 16108085478) (lf 6272640672762163413028) (lf 16108085478) (lf 16108085478)) (lf 981896878281670732))) (node (node (node (lf 2483134469) (lf 981868288362102808) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128457) (lf 16107044970) (lf 57727649128457) (lf 57727649128457)) (node (lf 8043744303020015894674) (lf 7010438362724686807048) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3277077) (lf 7969903271426765963326) (lf 3277077) (lf 3277077))) (node (node (lf 3288473613) (lf 810740300359565352) (lf 3288473613) (lf 3288473613)) (node (lf 132503030800529) (lf 126452293746760) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101305051) (lf 8781587002582412951560) (lf 15101305051) (lf 15101305051)) (lf 3211601)) (node (node (lf 963857191810515078) (lf 7084387488397454164012) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5033730115) (lf 1130534357481406472) (lf 5033730115) (lf 5033730115)) (node (lf 1071984270166999206) (lf 7969687075554907602964) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 11275395112)) (node (node (lf 6510092317) (lf 131953878499386) (lf 6510092317) (lf 6510092317)) (node (lf 981896882577490058) (lf 1130511269750145062) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132506789224625) (lf 8191264186018032074788) (lf 132506789224625) (lf 132506789224625)) (lf 123154362826848))) (node (node (node (lf 1122313) (lf 8043537106642709839900) (lf 1122313) (lf 1122313)) (node (lf 1044931881915941000) (lf 1080966172667084858) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 52232775720983) (lf 6272631650169745866760) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244321) (lf 8781695121958818873412) (lf 3244321) (lf 3244321))) (node (node (lf 1543675923) (lf 7527136365566029725736) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 1080980466318524500) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701911) (lf 7969660049559096819724) (lf 69825498701911) (lf 69825498701911)) (lf 3408225)) (node (node (lf 729113) (lf 954857687458938924) (lf 729113) (lf 729113)) (node (lf 117111747289221) (lf 1130488178797658132) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404841) (lf 8560036930209727168534) (lf 132506789404841) (lf 132506789404841)) (lf 954862086109429812)) (node (node (lf 15235080355) (lf 14630469704) (lf 15235080355) (lf 15235080355)) (node (lf 990906280989769924) (lf 1130507971886301232) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859763) (lf 7453340380972290916390) (lf 1859763) (lf 1859763)) (lf 702645109585575960))) (node (node (node (lf 756688309476966532) (lf 126454307012636) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 24741897609229) (lf 102263037968442) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106603593) (lf 8191102041038283653128) (lf 48934106603593) (lf 48934106603593)) (lf 3244331)) (node (node (lf 46731190542357) (lf 8265060171711282511912) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 8855473103149164445786) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 7453223273088327909388) (lf 6510338129) (lf 6510338129)) (lf 3252619)) (node (node (lf 1270064574820999186) (lf 1080958476085968940) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 5436416069) (lf 1130507970141470742) (lf 5436416069) (lf 5436416069)) (node (lf 827437) (lf 7231871359099246788634) (lf 827437) (lf 827437)) (lf 1138814)) (node (node (lf 810742502202319010) (lf 119860995244116) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535523156041) (lf 1130522266879852612) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056413) (lf 8781650069469870669862) (lf 2056413) (lf 2056413)) (lf 98966247473176))))) (node (node (node (node (node (lf 548869) (lf 112160387203096) (lf 548869) (lf 548869)) (node (lf 161630893957154) (lf 131955623329876) (lf 161630893957154) (lf 161630893957154)) (node (lf 62127843418185) (lf 1130525565817438282) (lf 62127843418185) (lf 62127843418185)) (node (lf 3162371) (lf 7453367404769078444074) (lf 3162371) (lf 3162371))) (node (node (lf 1663115) (lf 837755297430192156) (lf 1663115) (lf 1663115)) (node (lf 3288702989) (lf 8855401031261475225664) (lf 3288702989) (lf 3288702989)) (node (lf 53332287332425) (lf 7674611221371986198536) (lf 53332287332425) (lf 53332287332425)) (lf 3244337)) (node (node (lf 99516071190675) (lf 8265105207707556298792) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998078634) (lf 123152416669792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890961617) (lf 8191102043237306908684) (lf 123709890961617) (lf 123709890961617)) (lf 3359103)) (node (node (lf 8043618172539944263818) (lf 112162266251316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7047094345) (lf 1130531059885998102) (lf 7047094345) (lf 7047094345)) (node (lf 62129856929871) (lf 7453340374375221149722) (lf 62129856929871) (lf 62129856929871)) (lf 102263642112058))) (node (node (node (lf 1597579) (lf 8265060162915189489688) (lf 1597579) (lf 1597579)) (node (lf 2751782921) (lf 126458870415456) (lf 2751782921) (lf 2751782921)) (node (lf 5839167571) (lf 7674476113383164837896) (lf 5839167571) (lf 5839167571)) (node (lf 3260685) (lf 7969930285327948841008) (lf 3260685) (lf 3260685))) (node (node (lf 647185) (lf 1080949679992946716) (lf 647185) (lf 647185)) (node (lf 11216124826914660876304) (lf 981902372551442504) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1558297154224275482) (lf 7969876220142187741192) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 7822230220957885309060) (lf 11543314476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362592305) (lf 1130493675550572552) (lf 4362592305) (lf 4362592305)) (node (lf 61029942616103) (lf 8191291194421656813580) (lf 61029942616103) (lf 61029942616103)) (lf 963853892201398296)) (node (node (lf 990878240020267148) (lf 8855473082258443518004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979639883) (lf 1130500274499485732) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 8191102056431446442020) (lf 1974385) (lf 1974385)) (lf 1080980467862077524))) (node (node (node (lf 11074084997) (lf 1008889887871205400) (lf 11074084997) (lf 11074084997)) (node (lf 97318121824393) (lf 7896071256936496496698) (lf 97318121824393) (lf 97318121824393)) (node (lf 121510330785989) (lf 8191029983444245594120) (lf 121510330785989) (lf 121510330785989)) (node (lf 3277079) (lf 8191291221909447508030) (lf 3277079) (lf 3277079))) (node (node (lf 401425) (lf 116559507521576) (lf 401425) (lf 401425)) (node (lf 1080969475564863632) (lf 963882478899740748) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101305037) (lf 8781695088973470040072) (lf 15101305037) (lf 15101305037)) (lf 3424597)) (node (node (lf 1677910025) (lf 7896071249239915102252) (lf 1677910025) (lf 1677910025)) (node (lf 14161633475) (lf 1130494775330652172) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 7453340371076686266388) (lf 57731273498697) (lf 57731273498697)) (lf 963862688294420520)) (node (node (lf 1297089473536000016) (lf 117660629778496) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 42336231399437) (lf 1130531060959739942) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506722107568) (lf 8191327236412815376420) (lf 132506722107568) (lf 132506722107568)) (lf 9329000548))) (node (node (node (lf 9740061028098951421956) (lf 8043555121041219354652) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1342130966965354539) (lf 8855401027962940342330) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 103367511432038939215151126) (lf 7969732104954111623176) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227941) (lf 8560289163674697580624) (lf 3227941) (lf 3227941))) (node (node (lf 10403094675) (lf 864783494545932328) (lf 10403094675) (lf 10403094675)) (node (lf 12148048020) (lf 117656200708182) (lf 12148048020) (lf 12148048020)) (node (lf 12913288357932669026382) (lf 7453160222693544607756) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3228009)) (node (node (lf 84122707067016) (lf 8265123224305089069100) (lf 84122707067016) (lf 84122707067016)) (node (lf 954875284410613892) (lf 1130507970007253012) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960491) (lf 7453340372176197894166) (lf 7449960491) (lf 7449960491)) (lf 1138760)) (node (node (lf 55528894308389) (lf 1032264) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465227) (lf 1130525564072607792) (lf 5436465227) (lf 5436465227)) (node (lf 2023655) (lf 7674728331454972461094) (lf 2023655) (lf 2023655)) (lf 7084306412609045069848)))) (node (node (node (node (lf 1161964990027153412) (lf 123155503644696) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 92370185240710) (lf 14362116182) (lf 92370185240710) (lf 92370185240710)) (node (lf 101553901283135817486237712) (lf 1130531063778312272) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3252619) (lf 8191264189316566958122) (lf 3252619) (lf 3252619))) (node (node (lf 9887797112474236461060) (lf 837755299711893532) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 97318390243469) (lf 981890280339488832) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709622509781) (lf 7453277314084833198088) (lf 123709622509781) (lf 123709622509781)) (lf 3178809)) (node (node (lf 86321931657349) (lf 981877084857778216) (lf 86321931657349) (lf 86321931657349)) (node (lf 69823350956091) (lf 126450951569508) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709823844560) (lf 7674611223571009454092) (lf 123709823844560) (lf 123709823844560)) (lf 3506559)) (node (node (lf 1946378261) (lf 126455917625396) (lf 1946378261) (lf 1946378261)) (node (lf 7047028745) (lf 1130496975293464602) (lf 7047028745) (lf 7047028745)) (node (lf 61030076833871) (lf 7674755346455666966554) (lf 61030076833871) (lf 61030076833871)) (lf 123154362794056))) (node (node (node (lf 7158066364012550996100) (lf 7896161310237346398232) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 15435874404) (lf 26940786647049) (lf 26940786647049)) (node (lf 14698586323) (lf 7453151213295266594824) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 8781695110963702595632) (lf 3244303) (lf 3244303))) (node (node (lf 1302673) (lf 7527046293573482151976) (lf 1302673) (lf 1302673)) (node (lf 97318390276241) (lf 1008926169741606984) (lf 97318390276241) (lf 97318390276241)) (node (lf 121510733439179) (lf 7674755336560062316552) (lf 121510733439179) (lf 121510733439179)) (lf 3227975)) (node (node (lf 152837887819799) (lf 119858310889516) (lf 152837887819799) (lf 152837887819799)) (node (lf 12953567408) (lf 1130507969201946632) (lf 12953567408) (lf 12953567408)) (node (lf 128108608643239) (lf 7453160227091591118868) (lf 128108608643239) (lf 128108608643239)) (lf 1035911486239457304)) (node (node (lf 14966579355) (lf 112162668904506) (lf 14966579355) (lf 14966579355)) (node (lf 12175328519692063703115) (lf 1130517866685792292) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129856716849) (lf 7453277329477995986980) (lf 62129856716849) (lf 62129856716849)) (lf 1080981567373705302))) (node (node (node (lf 13221601413) (lf 1035911484293300248) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289445) (lf 864793390150582330) (lf 128104984289445) (lf 128104984289445)) (node (lf 121510330671253) (lf 7231817306008113594376) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195163) (lf 7674755369545411149892) (lf 3195163) (lf 3195163))) (node (node (lf 11879456909) (lf 11275108392) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 112158642569292) (lf 12148170915) (lf 12148170915)) (node (lf 14832738461) (lf 6124985642184786214924) (lf 14832738461) (lf 14832738461)) (lf 3490135)) (node (node (lf 5972893719) (lf 7896125292435443646508) (lf 5972893719) (lf 5972893719)) (node (lf 55531042021443) (lf 1130511268005314572) (lf 55531042021443) (lf 55531042021443)) (node (lf 62129454227529) (lf 8191291198819703324692) (lf 62129454227529) (lf 62129454227529)) (lf 837764098019508268)) (node (node (lf 2886000675) (lf 126456722931776) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 1130511270018580522) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 8560054953404329705510) (lf 2023651) (lf 2023651)) (lf 1080990363466727526))) (node (node (node (lf 84122371432581) (lf 810733699665920028) (lf 84122371432581) (lf 84122371432581)) (node (lf 102266125508746) (lf 8855419042361449857082) (lf 102266125508746) (lf 102266125508746)) (node (lf 999917878962176150) (lf 6272640657369000624136) (lf 999917878962176150) (lf 999917878962176150)) (lf 3211559)) (node (node (lf 12013723795) (lf 954855485617012776) (lf 12013723795) (lf 12013723795)) (node (lf 4362412057) (lf 1008926170412744794) (lf 4362412057) (lf 4362412057)) (node (lf 123160269373654) (lf 7231817308207136849932) (lf 123160269373654) (lf 123160269373654)) (lf 3285391)) (node (node (lf 118757524668552) (lf 1008900881645305900) (lf 118757524668552) (lf 118757524668552)) (node (lf 6912925763) (lf 1130525562193559572) (lf 6912925763) (lf 6912925763)) (node (lf 876645) (lf 7674755344256643710998) (lf 876645) (lf 876645)) (lf 1106020)) (node (node (lf 88255274414891845003001860) (lf 123158993305676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 647243) (lf 1130514569895690302) (lf 647243) (lf 647243)) (node (lf 16510681304) (lf 8191264187117543702566) (lf 16510681304) (lf 16510681304)) (lf 756688306993168408)))) (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 14362329174) (lf 1384489) (lf 1384489)) (node (lf 123709085556881) (lf 1130534363252768862) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211529) (lf 7969849220534656024624) (lf 3211529) (lf 3211529))) (node (node (lf 95118293049477) (lf 954848888547246108) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119165653132) (lf 8855473088855513284672) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564384921) (lf 7231979435594699227144) (lf 14564384921) (lf 14564384921)) (lf 3359035)) (node (node (lf 99516339626117) (lf 1035920280386322472) (lf 99516339626117) (lf 99516339626117)) (node (lf 174830805049402) (lf 8456585316) (lf 174830805049402) (lf 174830805049402)) (node (lf 126459072495778) (lf 7453367388276404027404) (lf 126459072495778) (lf 126459072495778)) (lf 756688309341978648)) (node (node (lf 1279038238836817932) (lf 954862082686779444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259970569) (lf 1130514567479771162) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584177088541573198) (lf 8781559990880253329434) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 131950455947336))) (node (node (node (lf 2483101701) (lf 963853889852588056) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 15435907174) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134467) (lf 6051207670890045292552) (lf 14430134467) (lf 14430134467)) (node (lf 3178773) (lf 8191237178713918963774) (lf 3178773) (lf 3178773))) (node (node (lf 1187857) (lf 7527082322370501181480) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 7114358856) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956933029609626) (lf 7969930263337716285448) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195211)) (node (node (lf 7895918115861830975622) (lf 11543593004) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1581232) (lf 1130522262853320712) (lf 1581232) (lf 1581232)) (node (lf 135805726941351) (lf 7231817312605183361044) (lf 135805726941351) (lf 135805726941351)) (lf 810733703893778460)) (node (node (lf 999903581552459926) (lf 12483067962) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 981896882577490058) (lf 1130496976098770982) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507192074449) (lf 7674728330355460833316) (lf 132507192074449) (lf 132507192074449)) (lf 1080983766665396314))) (node (node (node (lf 1122439) (lf 756690504137375772) (lf 1122439) (lf 1122439)) (node (lf 1044931881915957412) (lf 1008908577555415098) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 990909030104334484) (lf 8191047997842755108872) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3440925) (lf 8560226106682844512324) (lf 3440925) (lf 3440925))) (node (node (lf 14027202705) (lf 11275321384) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 116555346903124) (lf 1482805) (lf 1482805)) (node (lf 53332690034767) (lf 7231790286609372577804) (lf 53332690034767) (lf 53332690034767)) (lf 3539291)) (node (node (lf 5972893717) (lf 7896161321232462676012) (lf 5972893717) (lf 5972893717)) (node (lf 55531042086981) (lf 1130531059214909452) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282128667113555558440) (lf 7453232285785140805654) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 94567328989228)) (node (node (lf 15235063971) (lf 13690830920) (lf 15235063971) (lf 15235063971)) (node (lf 114912724033677) (lf 1130525563669954602) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 8191147093527231856678) (lf 2056403) (lf 2056403)) (lf 6346382606463792283672))) (node (node (node (lf 6198790635083801870468) (lf 112160655638556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 8855473085556978401338) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108007568553951382) (lf 7453232278088559411208) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3326247)) (node (node (lf 7748434236364146507923) (lf 92365688209448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 171528109228056) (lf 119853881786458) (lf 171528109228056) (lf 171528109228056)) (node (lf 122610177982622) (lf 6125057699778824273932) (lf 122610177982622) (lf 122610177982622)) (lf 3391859)) (node (node (lf 50031738724379) (lf 1080958476085919788) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468229559387750466) (lf 1130494776001740822) (lf 1468229559387750466) (lf 1468229559387750466)) (node (lf 925773) (lf 8191291199919214952470) (lf 925773) (lf 925773)) (lf 1106026)) (node (node (lf 99517145063557) (lf 131955086458956) (lf 99517145063557) (lf 99517145063557)) (node (lf 909391) (lf 1130531062570352702) (lf 909391) (lf 909391)) (node (lf 1900760) (lf 8191291208715307974694) (lf 1900760) (lf 1900760)) (lf 774702705502683160)))) (node (node (node (node (lf 1335431) (lf 963853888912949272) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 14630600794) (lf 57727112241189) (lf 57727112241189)) (node (lf 123159329734800) (lf 5682227753418909384712) (lf 123159329734800) (lf 123159329734800)) (node (lf 3326217) (lf 7674755358550294872112) (lf 3326217) (lf 3326217))) (node (node (lf 6346382602072256233604) (lf 8855401011470265925660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 1035940071326974024) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008925627905638552) (lf 8191210127429340741640) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3244351)) (node (node (lf 7822122132367603810436) (lf 98967589650476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105565935583390) (lf 1130480481410842632) (lf 105565935583390) (lf 105565935583390)) (node (lf 13134550210374361710628) (lf 7674755338759085572108) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 10201686040)) (node (node (lf 121506572181645) (lf 1035926877187637300) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829174317131) (lf 1130531060154433562) (lf 58829174317131) (lf 58829174317131)) (node (lf 16108085478) (lf 6494001601647080685604) (lf 16108085478) (lf 16108085478)) (lf 112159246549068))) (node (node (node (lf 4630618117) (lf 8486484142194890063896) (lf 4630618117) (lf 4630618117)) (node (lf 7046766601) (lf 1032298) (lf 7046766601) (lf 7046766601)) (node (lf 1531272257522516036) (lf 7231799291609604079624) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293461) (lf 8191264200311683235902) (lf 3293461) (lf 3293461))) (node (node (lf 5435957261) (lf 102265856147496) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607889) (lf 131948912394312) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853205) (lf 8191327221019652587528) (lf 14832853205) (lf 14832853205)) (lf 3244369)) (node (node (lf 1253401) (lf 837764093523214380) (lf 1253401) (lf 1253401)) (node (lf 614467) (lf 1130484879725854732) (lf 614467) (lf 614467)) (node (lf 1108013067185963174) (lf 7453223277486374420500) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 837761898727817256)) (node (node (lf 6510092313) (lf 12483280954) (lf 6510092313) (lf 6510092313)) (node (lf 119860392116362) (lf 1130514568285077542) (lf 119860392116362) (lf 119860392116362)) (node (lf 132507124957392) (lf 8560199067492894195748) (lf 132507124957392) (lf 132507124957392)) (lf 1035951068658057312))) (node (node (node (lf 40133852209157) (lf 8264898035527627112476) (lf 40133852209157) (lf 40133852209157)) (node (lf 1400875) (lf 102263037689914) (lf 1400875) (lf 1400875)) (node (lf 5973401623) (lf 6493992579054663139336) (lf 5973401623) (lf 5973401623)) (node (lf 3277089) (lf 8191291228506517274698) (lf 3277089) (lf 3277089))) (node (node (lf 1812111379) (lf 7822284270745919422504) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 1080980467258097748) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909938767) (lf 8191020978444014092300) (lf 52232909938767) (lf 52232909938767)) (lf 3490145)) (node (node (lf 84122774184073) (lf 8043744281021662281772) (lf 84122774184073) (lf 84122774184073)) (node (lf 116561924366530) (lf 1130493676355878932) (lf 116561924366530) (lf 116561924366530)) (node (lf 15638257833) (lf 7453250300183650320406) (lf 15638257833) (lf 15638257833)) (lf 963869285364187188)) (node (node (lf 12013887651) (lf 15033172040) (lf 12013887651) (lf 12013887651)) (node (lf 936861435992506508) (lf 1130511270421233712) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 7969849215037097885734) (lf 1728691) (lf 1728691)) (lf 7526974227183351070744))) (node (node (node (lf 756688309946753158) (lf 10469851164) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3020251173) (lf 1080966173606936634) (lf 3020251173) (lf 3020251173)) (node (lf 48934106603545) (lf 8560036922513145774088) (lf 48934106603545) (lf 48934106603545)) (lf 3260715)) (node (node (lf 46732801155093) (lf 918826689671823400) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371814629402) (lf 1035947769519194202) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510288977) (lf 7231871351402665394188) (lf 6510288977) (lf 6510288977)) (lf 3449251)) (node (node (lf 1270064576834273307) (lf 94566456573996) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 5973286981) (lf 1130511268676403222) (lf 5973286981) (lf 5973286981)) (node (lf 630829) (lf 7453232287984164061210) (lf 630829) (lf 630829)) (lf 981886982408585274)) (node (node (lf 774711505958748292) (lf 123159530176596) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 53331750412365) (lf 1130525565414785092) (lf 53331750412365) (lf 53331750412365)) (node (lf 2048220) (lf 8781695105466144456742) (lf 2048220) (lf 2048220)) (lf 810731500642664472))))) (node (node (node (node (node (lf 286739) (lf 116558433779736) (lf 286739) (lf 286739)) (node (lf 1324114368224616482) (lf 14228111444) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 62128917192781) (lf 1130531063375659082) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 8560172049193664806954) (lf 3187075) (lf 3187075))) (node (node (lf 1155085) (lf 7527109337371195686940) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 8265123235300205346880) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287332377) (lf 7969759126551875895304) (lf 53332287332377) (lf 53332287332377)) (lf 3260721)) (node (node (lf 117108257235091) (lf 963862686348263464) (lf 117108257235091) (lf 117108257235091)) (node (lf 1126004372998078618) (lf 1080987063388242016) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709958095064) (lf 8560036924712169029644) (lf 123709958095064) (lf 123709958095064)) (lf 3383707)) (node (node (lf 8043618171440365453450) (lf 117659824472116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5436416009) (lf 1130534358420930582) (lf 5436416009) (lf 5436416009)) (node (lf 69826572574823) (lf 7969849208440028119066) (lf 69826572574823) (lf 69826572574823)) (lf 102263910547514))) (node (node (node (lf 1335443) (lf 918817893578801176) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 15033253984) (lf 7046766631) (lf 7046766631)) (node (lf 6107603027) (lf 5534689829625983565832) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 8191291214212866113584) (lf 3293453) (lf 3293453))) (node (node (lf 18120032272) (lf 85770363551772) (lf 18120032272) (lf 18120032272)) (node (lf 11216124835161333661712) (lf 1008923970718318664) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1558295504352788506) (lf 8191237149027105013768) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178821)) (node (node (lf 1237015) (lf 112161729380396) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1130494775062216712) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 8560226075896518934540) (lf 7047274535) (lf 7047274535)) (lf 981868290710913048)) (node (node (lf 120956816359564) (lf 1080962874132480052) (lf 120956816359564) (lf 120956816359564)) (node (lf 58829979607107) (lf 1130507971080994852) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584211025) (lf 8560036937906308562980) (lf 7584211025) (lf 7584211025)) (lf 981902375571374166))) (node (node (node (lf 13221568645) (lf 1035911484024848408) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289447) (lf 8043645209526441345082) (lf 128104984289447) (lf 128104984289447)) (node (lf 121510599237829) (lf 8559964864919107715080) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293463) (lf 8560226103384309628990) (lf 3293463) (lf 3293463))) (node (node (lf 663569) (lf 117659019165736) (lf 663569) (lf 663569)) (node (lf 1080969475564830864) (lf 981896877409255500) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (lf 3473749)) (node (node (lf 204823) (lf 864785693569187884) (lf 204823) (lf 204823)) (node (lf 15235375299) (lf 1130496974353940492) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498665) (lf 7674728321559367811092) (lf 57731273498665) (lf 57731273498665)) (lf 1008898684568207400)) (node (node (lf 1335331) (lf 119859653066816) (lf 1335331) (lf 1335331)) (node (lf 44535388872717) (lf 1130534359494672422) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 8560289139485441769508) (lf 974899) (lf 974899)) (lf 131950455947364))) (node (node (node (lf 9740205143287027277828) (lf 8486276978811053899804) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1342130966965346338) (lf 8265123232001670463546) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 122610110881943) (lf 8191093033839028895752) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260709) (lf 8781650092559614853200) (lf 3260709) (lf 3260709))) (node (node (lf 12013707411) (lf 8855301938875533361192) (lf 12013707411) (lf 12013707411)) (node (lf 4362510377) (lf 1080981565830152278) (lf 4362510377) (lf 4362510377)) (node (lf 12913288357382577635406) (lf 7674521151578461880332) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3309929)) (node (node (lf 972861642219094152) (lf 981879283881033772) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 116561924366468) (lf 1130511268542185492) (lf 116561924366468) (lf 116561924366468)) (node (lf 7181262891) (lf 7969849206241004863510) (lf 7181262891) (lf 7181262891)) (lf 14228185172)) (node (node (lf 55528894341157) (lf 116561923440716) (lf 55528894341157) (lf 55528894341157)) (node (lf 663631) (lf 1130531061630828592) (lf 663631) (lf 663631)) (node (lf 2023639) (lf 8191237165519779430438) (lf 2023639) (lf 2023639)) (lf 756688305114120216)))) (node (node (node (node (lf 1106053) (lf 10201366552) (lf 1106053) (lf 1106053)) (node (lf 1035920284480454790) (lf 126458199326806) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 101553901350691461298487312) (lf 1130534362313244752) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3318163) (lf 8560199070791429079082) (lf 3318163) (lf 3318163))) (node (node (lf 9887797121270329483268) (lf 8043645193033766928412) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 792728653582860428) (lf 1035933474257403968) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564384981) (lf 7969786148149640167432) (lf 14564384981) (lf 14564384981)) (lf 3211577)) (node (node (lf 99516339658901) (lf 1008898683964227624) (lf 99516339658901) (lf 99516339658901)) (node (lf 174826644299834) (lf 1080990361923141732) (lf 174826644299834) (lf 174826644299834)) (node (lf 6913040483) (lf 7453277316283856453644) (lf 6913040483) (lf 6913040483)) (lf 3539327)) (node (node (lf 1946378253) (lf 12080463924) (lf 1946378253) (lf 1946378253)) (node (lf 57729796874309) (lf 1130500273828397082) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 7969903251635556663322) (lf 69826438324303) (lf 69826438324303)) (lf 9060515912))) (node (node (node (lf 1089541) (lf 8265096191712208519192) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 868452) (lf 57727649128485) (lf 57727649128485)) (node (lf 14295916739) (lf 7674512142180183867400) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 7453367415764194721854) (lf 3260687) (lf 3260687))) (node (node (lf 1302667) (lf 7895981175048344272936) (lf 1302667) (lf 1302667)) (node (lf 132503030833321) (lf 119855223881800) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610245001371) (lf 8191264170624869285896) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 152837887811602) (lf 123156845821996) (lf 152837887811602) (lf 152837887811602)) (node (lf 12953567408) (lf 1130511267736879112) (lf 12953567408) (lf 12953567408)) (node (lf 135805726957799) (lf 7674521155976508391444) (lf 135805726957799) (lf 135805726957799)) (lf 1080947482513244184)) (node (node (lf 12819095703) (lf 117660227125306) (lf 12819095703) (lf 12819095703)) (node (lf 12175328519692063694914) (lf 1130525563267301412) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584161873) (lf 8560081973902582349860) (lf 7584161873) (lf 7584161873)) (lf 117656804900950))) (node (node (node (lf 11074183301) (lf 6641584557038233780252) (lf 11074183301) (lf 11074183301)) (node (lf 128104447385737) (lf 8855301948771138011194) (lf 128104447385737) (lf 128104447385737)) (node (lf 990910679573217476) (lf 7453178234893030866952) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3244315) (lf 8560199085085080240196) (lf 3244315) (lf 3244315))) (node (node (lf 14026940557) (lf 126455112319016) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 1080976068272013388) (lf 12148170899) (lf 12148170899)) (node (lf 8265136760400524181660) (lf 6272559594774731063308) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3359067)) (node (node (lf 1677893641) (lf 918828888695078956) (lf 1677893641) (lf 1677893641)) (node (lf 46734412161093) (lf 1130514566540247052) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139051561) (lf 8560262109091584475156) (lf 57731139051561) (lf 57731139051561)) (lf 94567060275244)) (node (node (lf 11208532131) (lf 12885770304) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849541) (lf 1130514568553513002) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023635) (lf 7231916401692590342182) (lf 2023635) (lf 2023635)) (lf 126452897923174))) (node (node (node (lf 92918464454789) (lf 102265050841116) (lf 92918464454789) (lf 92918464454789)) (node (lf 837764100167843978) (lf 981886981804605498) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9076798002144061571222) (lf 6494001586253917896712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227943)) (node (node (lf 14161207443) (lf 963862685005971496) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271601672216) (lf 8855446081551400173658) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 1008928926708973726) (lf 7453178237092054122508) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3309935)) (node (node (lf 1269787) (lf 8855446056262632734764) (lf 1269787) (lf 1269787)) (node (lf 6912925775) (lf 1130534358286712852) (lf 6912925775) (lf 6912925775)) (node (lf 876621) (lf 8191264178321450680342) (lf 876621) (lf 876621)) (lf 1138788)) (node (node (lf 99517145063587) (lf 13691027532) (lf 99517145063587) (lf 99517145063587)) (node (lf 6375989323) (lf 1130517868430622782) (lf 6375989323) (lf 6375989323)) (node (lf 2015464) (lf 8560199068592405823526) (lf 2015464) (lf 2015464)) (lf 94568200896536)))) (node (node (node (node (lf 1597573) (lf 10201579544) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 123159932829786) (lf 26940786663461) (lf 26940786663461)) (node (lf 132505178579089) (lf 1130534363923857512) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227913) (lf 8191210149419573297200) (lf 3227913) (lf 3227913))) (node (node (lf 112710479093893) (lf 981870486714122268) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768634421388) (lf 1080969471202246720) (lf 96768634421388) (lf 96768634421388)) (node (lf 15101272277) (lf 7453340364479616499720) (lf 15101272277) (lf 15101272277)) (lf 3522875)) (node (node (lf 117110136348821) (lf 8855473075661373751336) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115691405471) (lf 131949851967588) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139264549) (lf 7674728317161321299980) (lf 57731139264549) (lf 57731139264549)) (lf 774702708119928856)) (node (node (lf 86322065875085) (lf 8486421107193269551156) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852041) (lf 1130517866014703642) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584177088541540430) (lf 8560226083593100328986) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 9060728904))) (node (node (node (lf 4630585349) (lf 963853891597418520) (lf 4630585349) (lf 4630585349)) (node (lf 3288670217) (lf 131956831289446) (lf 3288670217) (lf 3288670217)) (node (lf 14430134419) (lf 6124994647185017716744) (lf 14430134419) (lf 14430134419)) (node (lf 3195157) (lf 8560172060188781084734) (lf 3195157) (lf 3195157))) (node (node (lf 1140957193) (lf 7822230227550390878248) (lf 1140957193) (lf 1140957193)) (node (lf 106114751733905) (lf 126450951569480) (lf 106114751733905) (lf 106114751733905)) (node (lf 9224362949183415074970) (lf 8191291192222633558024) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260747)) (node (node (lf 963853893275631750) (lf 131952938975276) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1597507) (lf 1130525561388253192) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996386) (lf 7453178241490100633620) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 85771235688476)) (node (node (lf 4362313753) (lf 126456320278586) (lf 4362313753) (lf 4362313753)) (node (lf 112163810721930) (lf 1130500274633703462) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192074417) (lf 7674755351953225105444) (lf 132507192074417) (lf 132507192074417)) (lf 119855828156506))) (node (node (node (lf 1237127) (lf 7822176177757792567324) (lf 1237127) (lf 1237127)) (node (lf 1044928033423917192) (lf 102261292859450) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1761367) (lf 8559982879317617229832) (lf 1761367) (lf 1761367)) (node (lf 3178785) (lf 8560262135479863541828) (lf 3178785) (lf 3178785))) (node (node (lf 936845489248239752) (lf 7084387486198430908456) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557187621) (lf 1080980466318475348) (lf 3557187621) (lf 3557187621)) (node (lf 69825498701915) (lf 7453151215494289850380) (lf 69825498701915) (lf 69825498701915)) (lf 3277151)) (node (node (lf 204809) (lf 8486457131592242069548) (lf 204809) (lf 204809)) (node (lf 97926681079912863791333380) (lf 1130534357749841932) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960348811304) (lf 7969741119849947774998) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 12080701492)) (node (node (lf 11476983971) (lf 14227767368) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 1130531061228175402) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056371) (lf 8560081975002093977638) (lf 2056371) (lf 2056371)) (lf 6641530511643681980440))) (node (node (node (lf 684626317392527492) (lf 117658213859356) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131661) (lf 1035930177333149754) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777753) (lf 7674593206973476683784) (lf 1777753) (lf 1777753)) (lf 3162411)) (node (node (lf 1220629) (lf 92367433039912) (lf 1220629) (lf 1220629)) (node (lf 1405158271601672216) (lf 1080983764853358682) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 1843297) (lf 6272631652368769122316) (lf 1843297) (lf 1843297)) (lf 3424627)) (node (node (lf 50031738707987) (lf 94566456524844) (lf 50031738707987) (lf 50031738707987)) (node (lf 1468229559387799624) (lf 1130496975025029142) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 925741) (lf 8781650060673777647638) (lf 925741) (lf 925741)) (lf 16107233392)) (node (node (lf 99517413499013) (lf 13691240524) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449862223) (lf 1130534361105285182) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 8560226090190170095654) (lf 2056411) (lf 2056411)) (lf 774702705905336344)))) (node (node (node (node (lf 1597575) (lf 1008889885857742872) (lf 1597575) (lf 1597575)) (node (lf 3288670247) (lf 131956025983066) (lf 3288670247) (lf 3288670247)) (node (lf 131955422757008) (lf 6124949611188743929864) (lf 131955422757008) (lf 131955422757008)) (node (lf 3178765) (lf 7969903263730184568880) (lf 3178765) (lf 3178765))) (node (node (lf 7526974222789667537028) (lf 8486484144393913319452) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 963886874261880904) (lf 62126769446957) (lf 62126769446957)) (node (lf 1794139) (lf 8560145008904202862600) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 7822230220957885309074) (lf 810742497637990444) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12886466718) (lf 1130484879457419272) (lf 12886466718) (lf 12886466718)) (node (lf 1892455) (lf 7969903243938975268876) (lf 1892455) (lf 1892455)) (lf 83571943997464)) (node (node (lf 86321998758028) (lf 98963160858676) (lf 86321998758028) (lf 86321998758028)) (node (lf 50032947060803) (lf 1130534358689366042) (lf 50032947060803) (lf 50032947060803)) (node (lf 1966319) (lf 7453232293481722200100) (lf 1966319) (lf 1966319)) (lf 1080976069815566412))) (node (node (node (lf 2483200005) (lf 8855419023669752184856) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824421) (lf 16107159664) (lf 97318121824421) (lf 97318121824421)) (node (lf 1531272257522515988) (lf 7453160220494521352200) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162391) (lf 8560199081786545356862) (lf 3162391) (lf 3162391))) (node (node (lf 139273) (lf 105564391079976) (lf 139273) (lf 139273)) (node (lf 864788446778294416) (lf 8456585288) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14832853197) (lf 8560262102494514708488) (lf 14832853197) (lf 14832853197)) (lf 3342673)) (node (node (lf 1677910037) (lf 8043618180232095678508) (lf 1677910037) (lf 1677910037)) (node (lf 13624713411) (lf 1130485979237498892) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365787996326) (lf 7453232284685629177876) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 864783496492089384)) (node (node (lf 1297071878934036496) (lf 12885491776) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 1679437) (lf 1130517866820010022) (lf 1679437) (lf 1679437)) (node (lf 132507124957360) (lf 8781559996377811468324) (lf 132507124957360) (lf 132507124957360)) (lf 1080987064931844192))) (node (node (node (lf 40134925950981) (lf 756690506419077148) (lf 40134925950981) (lf 40134925950981)) (node (lf 58827831877675) (lf 8043699252721969889338) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151127) (lf 7231862342004387381256) (lf 5839151127) (lf 5839151127)) (node (lf 3293473) (lf 8560226109981379395658) (lf 3293473) (lf 3293473))) (node (node (lf 1812127763) (lf 7896071247040891846696) (lf 1812127763) (lf 1812127763)) (node (lf 12148162724) (lf 981902373222563926) (lf 12148162724) (lf 12148162724)) (node (lf 69825364451415) (lf 8559955859918876213260) (lf 69825364451415) (lf 69825364451415)) (lf 3514795)) (node (node (lf 119307280507029) (lf 963864884968865836) (lf 119307280507029) (lf 119307280507029)) (node (lf 954875284410613892) (lf 1130494775867523092) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175145129) (lf 7010555464011580047382) (lf 16175145129) (lf 16175145129)) (lf 12886007872)) (node (node (lf 15235113123) (lf 819272) (lf 15235113123) (lf 15235113123)) (node (lf 990906280989769868) (lf 1130514568956166192) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1126035161941164210) (lf 8191210143922015158310) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 702645111867277336))) (node (node (node (lf 1155211) (lf 131951865233436) (lf 1155211) (lf 1155211)) (node (lf 3020251149) (lf 105559827742784) (lf 3020251149) (lf 3020251149)) (node (lf 53332287348809) (lf 8781397851398063046664) (lf 53332287348809) (lf 53332287348809)) (lf 3309867)) (node (node (lf 46732801187861) (lf 954855486690852904) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276715) (lf 1080983764853407834) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457315920) (lf 7453232280287582666764) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3187075)) (node (node (lf 1270064576834265106) (lf 1080958477025542188) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 7047028805) (lf 1130514567211335702) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 7969741122048971030554) (lf 1957999) (lf 1957999)) (lf 981886982677020730)) (node (node (lf 810740302977712260) (lf 14227898452) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 53331750412361) (lf 1130534361507938372) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438225983) (lf 7453277332776530870314) (lf 69826438225983) (lf 69826438225983)) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p31868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ca47cf4fa9839a3e34131866d1f4f1c0433c4f6b9ed619ba7d2c58315f93e8e0c780a7011a3e8631486ff0c3d3e7e03f804101393e762fc8a770b0629ca794c0570bf63ca47cdc5fb0082010c0d24f998d66184605386110c65183631680a68c0f029c314862d0c0e183430986ad1ec73d8c0344f97814e0dcc3168f958df61ab27c9c28b04d93e4633986d90d613e3e0e382709f1b07341034f8b87ea17dc7868bdf1f1313d422b8529067a0de2786c07f0bee3c327c3c13d00ed3e1619e846106f13e0e01382709f0315a419e84a1075d3bf60408efc9eff019400081289efb01147454f659eca029a7bdc04500f13de604582a30c423dde38086829eeb010c03a4f73810a02ca7b8cf6d014d3da67b480a69edf1bec3214a9595362a5c2c58a9491cf03141958efa91cb2394474858311cd3db63218f6b8df618b27b4c62f1d3e04a27b3c23704722ce27b2c631054e183e30786889ec700141b94f618dfe18fa7afc07f0316063404e804916b93d7601a80bf1eb70514781c0651deb029c77a8612921b17e44864e898dda19425d4cba907022c92486c33506351ade2fc8e888c1717e435b860b00fe3c0c7a4890d05223a260eb8270921b3d2402c860b00fe1adc2fc85f705122f64744831b06420aac0d981ab041a30545cf802b077a3024250856712193d6619181be9d133c0c7a480591766182c744821504623c9c59d4f499e062ecc5e382191e913d5675182a29e932f1c2fc8f4917d23d5419086b70c160a245ec81b3182a0fcc053862d1eaf18343378efe9eab1adc3058f4917d23a242fc80bf16760154020831b055601e27a4cf030d6e09cc14c82911eaa03147a44f558bf2182c03f8271003a3a241f980b3036630527a4c5f91ea93c0e30586b704e617e41468be91e9206cc60a83f3018a3c0c5e3821f1eab3bec7a9c32306353c0e7a4860b0d6e0a345f481b3182a0fcc06280a70c52181c34080b104e6073c78182a3042a0832781c60b0d6e0a347814f159e2a19aa7a8c05500ed3d3e12080789e9b0cac1514f4b8dfe19aa7a4c60b0d6e0a347a1c5f91dad3cfe02a80748c17182c0578f088c172d5c35b8f3f0172182c14a8f09036606bc0d58c15170e2e7c0c78f47027a051409f8f429e8f0fcc7904f45847e08327a1cb6f1676013c7534f418e021932305cb570d6e3cfc05c82730bf217dc143827117660054013802b03ae00ec5e38f1f173e063c045861f0c0e192c305831d036606bc1de8c15170e302406f84a102f5182e78f8bb30d6e3cfc13985d706460aac16f821916ae00ec05c85fb173e068c0c7808b109e188416d860b16de196408d813d037d3cfe2fc8293052e3cee0418f3a9e7b0a5c79dc1d104e13a2635b85f9015a0c741588334879b0efc2fb83d1079a2ffc60783e706720dec79b8c1509e213d427b84571d113ce637f86a89e6f0f9c05386290c5a181c30686b90d5a102c26983709e6b1c0431546b79e1202b405781b3035e06ac60a8b87173e0fcc0a38eed01be3c8405c80bf018e2d5c59d8c0f008202841df83cd07aa30245ff84a1067605ec1d486510dda1ada799c65703813cbe19580c51e5d3cc610f832b040a06fc33586ff0cad3cbe0df8f2d814e3cae77a86569e5306840ae80769e4f010403c4f258bf217dc791c08103093bb6776818f00fe2d5a790c0df014e18a4315862d0c0e182c30686570c9a190c0e0817b09a604aa78fc1ab1da13c761028f1b8c8a1bb43384f198252019478bc63f1e2b1bfc30946378e0218da789c0a70c52181c34682f09e2317e4787c08304d93c361e683b89e17183c3394f098bf20c82783c6731e0b029c30786309e070cac5f44efd8bf217dc77e42038bf209b20fdc1fb002a080a780c0811df93bfe0e682049dfb03ac0c44efb85463be60538ef78d023bd637f86289de7032415186810c0e18a4778c3e7014d3bbe12683349ddb062c0c6818f16de2d5c775c04901393ba62fc80b106413b9e2fc8ee5815a0c82771c0591dc3073c1064ed980aa3b6276fc05500f53b762e585ee9db7112c0904ed98bf201e405680d11daf0cd418e4ed5808e39fa769c0cb00f13b462fc85f71d9f02040c44ecd8992113a765c48f0be1076e0ec81db0bbd3b2615c85c49d8f074c0164ec583660c7a761c5e7092a17c2760c10f1d7f0b2c1704ebd89fe1b0c38186da8227044c1704ebb884e10fa75cc4bf0bf91bde37b85c88d8b1bf43624eb785c2013c0fe4eb58ab23ace2f285ee8d9f1b0438386ce8bdb15642f646cb8e0e1b2a758c2bd0165145601380290a293abe23d8ead884a10f2755c3091d53020c0e8826a9d4f0154068824b00e93a9602a824f00f53a8e3358ea18dfe1a02184c5f906111a6637f86989d3f1bb432241d585960b7a0e9c1d303aa177a74ec08507793a6e2f384ec887703a421d4e99898a0f7a74bc5e50be53a56071811c9d2713141f14e918ac23a3e2f285f09d1b0154068824b00f13a2e02a824f00f13a261b8840b1d0f1aa4742c6ff0d7111ce08281f100590ed604283b488db11cc2e7846c9d07108c05684f09d032cc42508b369cf3021419f8e789cff015473ec0d300f139ee02a80d300ed39e61e483b49cef13342fe426983ae09a273ac4c50bf91c16383870481e703cc0c14e73885e10c40164e718b0a029a737ce4b0a52377a736c1d70425) (ReplayFast.packedGroup 6 0x2bc2fb85f9028a417a835c16f059206b40d580af0bee17e45d380bf028a40bc5e5905d0dda191432e905f825206fc06c905ea0d313ec795c0a71e560712833d02f179602b405785fb0bee0b1c80685b70b762fdc2b48bed20cb0ee47e083bc9fd33bf40d58b7b065206b45c183f30bf2029c77d862904e61bfc101868116ee0aa412f85a51fd22942831cb810eaa2e1a1d0cefd015e17dc01480d901ca0ef40068b5916fe0e840c9808c8e1f3bf40d68b8307e602fc05386290dfe195c309819716b200cc0a78065042a086c5b9870f1ff1418681f8b3ea0bf062c0c34f5987de029a387c18b1dfa2dcc7ac870ea0bb07343178671014e082c28f858d0b460fcc60a505b81be0bec82cc1792046415e7b7864ea0ab3a8452650538db219fa828c5b70b393cee2fc8ba51e762f22827c6a1209b1b64318904b87e6029a823d047173d40be0e8902ea093015c0d884670269411e17d8bd8a08b0ef45ef504383fe074414950418d461aca81fc07f0bf20a24136503d87ea2f1c81dc5b70b3d40e618781790d421b643294fa19f42029a81bc62b014d3a1605384111d0a18a281ac0dd01b62e2c77e8b74a0672f2417d8bdaa063020c35b502f8bf2020c143826ea05b3f240df50098ba6172c804502b85f605e2813c0b7204d2d76018803316ba2cf47fc8b62a05302b415f50278116019c812cfc70c45408e06f8128a0430bec130497d92fa029a0c2c0810bf617dc2fc82bf015a03340c2901f9da203940d34b99810217ec2fb85f90026013c0258b98a03b02fc0df812920373dbc32d50198dda19f280bced101ca3bf40a2814f16b1405602a804301a201e2809c6ad06e5404633f86d90c4d403e5c4900d819a0a3415f4ff980fe03341468fac8c23184435f4fe99dfa06b42cf8b830bfe2e1a7bac01300822e660d3818692fb1bb43174947815a02c47ba42c985923a844b3830b06611dd62fd85d5128d1d562dc859e859317e416489b88e1f17ec056900d057d0b264be87750eaa08542eb85cb0bf21754164898f05be0b840278fd71dc23fa45c58b8f044a2c8c1908ea702c605740d98b9908de2dc45cd845b14210b263aa82c905fa1a5c352870f1ff20bac4094ff9947a172c2f88495093628448028a2692fb25f47fc500d851a069a368c7030da125f63aa85f906460c6c2fb85cb05da28f450e88130be2125424d8a1109da137c5f949618c62029a3fbcb911dfa2dea366c6cd0dbe1c32361c7030d851d5646884e189c21a543fb896112fa2f6c3aa81ad17e603148068bf70b3e16941f98fb4a01b0fdc473475592fa2f6c3aa85fb0bee17e40c48185003600a407281a7200e2fdc47383f120170ef45f650078166167c2d180cf0ab617127fbc5f904e13b5e1388bca92fb25f4750c3230bf21c1c4dc497d865e259a4b6c6771d420a8a4b3c5f912cd251e2468450928317e44a0897d061a251a4b3c7071499258634a87f7065e25823aac08300fe0a4c3aa49618d2a2e3c3fb8b910bf23fec3fb870717211fde34a8ed71fca2e3a34ac6951fe213847fb86950bee17e418d832105560ae40d781b312ce3c444bd8b7117362e340a384df09ae401c3fb896112da0914249816aa00f2e2c7d4851f0b0e16747a44ff78d2a17e44be82ab06351c1e51e830d139d1a5619889cf200e1a541868a3c8d2b172c8038ff70bee28742eb85cb05be2e9c4c782db05ae0ba417e88130d2a17c424c870708ee280c3608ebaa013167c29c44e189c2401e2fc89b89ff70c945264ed78bf206ac76b44e19ff63fc451e82731e222e3413e84e0a00b178c26d860289c309cc7fd8f11171a17e45c484e1200306bc19044e18bf20c845b885f703662e6c0a38a1d09be138409686450dda18bc33880a71dfe02fc5c5824116453fee7fd8b911dfa2dec1398203179640045dc8eff0ce61b6432385f7143a28f48028ed1035a2fcc26f8147025940167fd8b911dfa2dec1398203179640045dc8eff0ce61b6432380d901ca2d94801c143025140068008bdb065e0cac4e750018bae08fc5d382df131e079c5174fff97da0fc45fb42038102080a7fec1ab06413fee1858ffa9e1f3c3c5c64ffb947a0c347fcc331139d3fde12685ee9feb010406580551f0d3bf60d48efc832f02042fb85f9032d3fce04085f70bf200c40198b4b16ca065e0728197030d3fc60d58f089fdf16d42cf4fed971a15a45ca4feb843e2ef27f4c21f17153f9e7408b229fcb0a644864fe38ba6172c2d1859f0ab614f27f0c5f906353f7e5948bd7028a3f761c6806a9fb7010c76f4fd981963e7a7ebc0e51e3d3bae05680af1dd52d6e5ad8b3d031a2d025adc193031e2d6a7eacb5d027e2dca2c8c62f0ce2029c2c8820a9e6b029c79a86789f971bfc33b4fbf9f963efc5a34ea5808a3a927e9c03101193f4629482089f9f1bec3374fcd842e08845924fcb850209dc5d14fc98cb63f1e37d86169f7708847dd4a95952a17e42fb812b08ae0c6c19181c509ee13b42308bc29f8b05140df412f814e3db40974a9581b2037c54a4fc38bee115c23084f517853f0619f83e2952b3c7c5c54a9395262a542c38a989eef19e47bb82a49f7f09d45a14fbd947a28ec2c38a349f7700cc0324fb98a522ef2310c7010c413ede2fc8a7d04be3ed677c82a49f6714a45c54fb18b0e16045804faf819e3eb6025809c9f57)) (q (ReplayFast.packedGroup 6 0x37c09381b5028a02fc0569067025618fc37f861f0cae41ac0e084f7083a0efc1ea8fd3169541ae05680af031a063c5b28b4b00920f5404f50678bee115c276850308ba2fc2832c5f70c9e193437d87010c861964095905d83823bc622b84f709d90e861918145017e08d41d0858d1716408c32286ed0c5e3bc4053503d806a08c40324f8580624172778c5d30b960fd41f98bc71786168c0d98bb906522edc81e853c8b1b051405f8235015a02bc2fd85f71de2403c2c68b8f05923e145c4902f1e32085411482c7173a16ec2db8b9f20ca3fb27c2c145017e086c78c458da01e3bc40a280bf204618fc32286ff0dda184c31786710b1a2d247c2803104360192807c145017e088478c458d828a408c32286ed0c7e1bfc30f8ef1017e403c2c68f18a0bf147c2d1458d817e02b410a821b057e09cc2c680af0bf2071c0018271168e41760c7808a8b1b18bc05386710bee17e4105851f0b4641642c68591160229ec0ba88a6a0b32f648178bb2a01f051481186450dda19f4338862f017e02b40e680a71e32082c10a851f057e168c139826304c241742c682fb03662fda778c145017e02b477890230c8a1bb431786710cfa40d410a8221043608a47c2903f057e0b1c806827317462ec40e685b704c6029c105858d17653e1679d81cd014e082c1fa851f1753168c5f443a186460e842fd8235034605147789023206a086c11082150c861bec32780df03162ea40bd817909423e1479d8be504ba06cc8194f85a07e40345d78ba30366416c5d34ef1828a02fc78c8235042a088410d8f849753062c0a280bf046a17dc5d486ed0c8a1974811812d0382115c27b84ed08c22e6a5d4c5fb046a068c0c58145017e18647788065042a088410d8f851752037c82c4f85a01e2e3a778c62f0bf608d40d180bf015e17dc01b8f8507723c341e88ef117f13e1601a8bab206a08541108f84a06b051405f8f18975317ec11a81a300b6019403382150442086c5d48bab1f0b40345ef4ba9815e17dc2fc83b907a22ea404d900d04da243481943a18bf608d40d1818b028a02fc05785f71716037c811863f0c8a190c37f86ed0df6184c317864f02f60e845de83b91e1a0f445df8bbb070e00dc03343a189422f0c0d98bb91d420e940534235815e17dc2fc81ab035a0e8411a905f017e2ee45e1906b1f0a2ed4101827104e6009c0c3818b206a0ca483c8bb720ea40fc3768b450c4a022a81ac14520d602fc0df901d0cba40d43768b5f0c4a065c0458b44a0bf417c1f98235029602fc11a80af0bee17e4833818701b23da2836c62f014d419e0c5905f017e029c11a85f70c5218b431786ff0df61bb432b8643025a41d40e084db1441417e11a81ad03562fcc05f9067014e18a431686ff0df6195c321832720bd419e81881ad17aa08d40a280af0bee17e41f68c05077a00a419f83e707ea061c5fe8c0b182a062c01b83811e1a167c5a985b9204e09dc5f24f8587420fcc11a80bf02de0b24053862d0df61ab48338bbd0ad22f1c2d1851f1f0941ae0188033168a065c5af506787420fcc11a80af0bee0ef419b833f08c20dc41c08bba9ec70ca41544235874205bc16481ad1dfa2dd45c19031017e0fcc5bb80a70c5218b437f86fb0c261ab48338b7f0ad22e1c11a8f62a0cf02c405785f7077a00ac19b833f04262df428f904f87020dca7f4c51f041d3d8e2d1870f0a3e2e141c68f629f8313ec208470f8a62168a11ac2151dfa0e845ba903116ee05bc16480b1015e17dc770820d04222dcc0158235077a2e145bf85310ad22e1a1d0c16f059206b40d58efd015e17dc2fc8fc116f62e0c05f83f31fd21c3c0538b3f0c5218ac31680310dfe1c0437d861f0c1219bc7c7821b16e640bc5bb81cd0742082c0c3851f0316168c0458b8704be17fc4de4f8f815e17e477f82051f1e2dda7f4cefd03563f0405f816f05920ccc5bc82211fd13f0605f8fc1035605bc16481ad1fe6088410d8bdb17ca3cec82e86ed0c8a197483a904e9fe7051478ccf7f0db219cc102800700063c627e0c1ad015e17e47e080bf1fe605147bf86d90ce63bfc1028f8f17a93dfe30d86471efd3fce7f986ed0c5e412a7f9d0751fe53dae7b582089fe719743228fc11fe6413e83c905e9fe706ac0d680af0bee17e47f98bf3017e051403286130c2e186437f86fb0dda18fc32d9075025204b451080d909b641ca7e0c16f059206ac10a821b0452413c7e08ba720ce2fd27e0d06b015a085482782c7043608a405f816f059206b4836905d0dda41e483d8fc120ee40345d7507b835a41d460a85b7182541e62fb85f914420c344d84fc1842a086c11480bf02de0b240d680ad209e0b1c836905d0dda02bc2fd85f70ad241dc6028c1307720ef42dd8fc0a0ef17dc2ff8a2120eb197432280af0bee17e40a28129025a03642699073830e062c0e0506d8bf641b48178bd520ee2f5a836c5fb175e2ec42db85bb176641d45d6506b815a085482782c7043608a405f81ad13a641ac8369073175e2ec42ff85b71765413e10d8229017e06b4191906b20da41cc5d18baf04060acc2cf904f176617fc1895073835a17ec8178bd517ae41cc83bc5b70b762f645e890758a1217fc27d8a2aa0e740bc2cf8bd907ee17fc05383130c5e41c6376869ea0df0a342dd82c2a0db05bc16481ad20ba1bb4322865d20bf) (ReplayFast.packedGroup 6 0x17c2d185d30b963bdc2a1853c9ed73dac053504f87e6421a77bc0bf211e0eb402f859f0b4a0fcc82780a706523bdc154508f80be167c11082291e762f9c05f85b5209e0fa45f0504f8c22413a844cb8f20762e72827c05f0b3e169479d8be70b6a2f8427d8f85870e104279dc5a30ba6172c81d853c95270bec53343ad80be168c28f83a1035e3e3c76b8bf3017e0fcc843822104522f6c81d8bf480bf02fc1d081af1f1e02bc2fc805f178e2fdc60a83f3014e18a437f8613075a2f6413881d11766055c83343ad846a2e7c1f980a70c561c0433c864d015a02bc2fb82fb039a09841398eed02f205f40048001094230241dc83bd077e0cfc7d18bff16ae0e047868f37181d017e05f83a1035e3e3c11a805f17862fcc5cd83ad17aa0bec1fa83ad17aa073405785f7014e18ac31687010df619e435682670ad230141de8337067e14a48278bfc875b02bc2fb85f904e200ac0e381d1077a2ebc602821b07e2422202fc0bf074206bc2fb83f71f0a0ccc02f8a93014e18b437d86ad075a3cec5dc8bbd176e17fc8484f3ba126423c110821b1e75424e0d78333015e17dc2fc81c703923b5c1388f3b0bfe2f3c848c32909422a32847c3f7211142362508bde95270e840d7833307ee08d405785f917162e445c78b8d04420ca413881c71525017e1d081af1f0a0ccc1fb823500be2e2c5c88b8f039a08841948a929f0b0fdc05f8235015e17dc7c282c9171642347f680a7077a18b47d98337067e1bec5c986ad209d423611a80af0bf209c481781c71712422e10d90898a52421a7c2c3f7017e029c31686fb0d5a017c1d6862b0e021ad41d081af0ba6172c2a08f85177a128419e90618ac60eba7c2c3f7014e18b437d866f0c521bfc30f80af0bf214a4809827104da40fc81781c704e6081c10d8f851685404e2fb8bcb179e17fc2508afc875b02bc2fb85f9077a00ac19b833f04e22f348308bb480bf0fdc05f80a70c5a1bec33786ad0c561c0435a86790c521bfc30f83a1035e02bc2fb85d30b960eb41dc83bd0a820efc19b9013067e3c3402f906397762d1401b818f0119017e2948f8d06e6017c1c08fa316994186294904ea0273e3c1d085fb0a1202bc2fb81af07ee029c31587010cf21ad41d683b9077e18a437f86b90bf2404c2ff82fb14ee29c427d8529177d404e5f784fb070e102a1d6c3f720262ee476b8bed094215a41d650138bf217fc17d856514f50e867c783a1015e17e45ba8b8320c60fcc8098b7704e207445b9821b21122e1c2949087018202dc8308b78a1130e847c78b83015e17e48098b7704e22dd40e88b7304360fcc83185a30b3e147c84450879e0e081a809c3a11f1e2e0c1f98b7520c6404c5c385a30b3e147c8439089840e19cc36c8631014e03040618b790b722e02843c22104522de481d8b84a0270e845ba8f8f17060fcc831823516e2404c5bf84a10ad202fc053862b0e0219e435a83ad84c615f41d65013a0c602bc2fb83bd066e0cfc2948b7d07020dcc35886d90ce608941034f8f874208d42fc81b303622dec5b88b751f1e088410d822916f22dcc5c2902f16ee0bec81d8b87202626f42c589b8a0270e840d88b751f1e08845bc8229170a40ec11a8b7103662dec10d8b73205e2ddc17d85f92112421c8098a76a113174c2e585f90a8229ca809c1b107422dd47c7822116f208a45c2903b170e08d45b881b316f6086c5b9902f16ee0bec05f80af0bee17e484385690b06163c53a8b7f014e16ec1de862d17020cdc37d83872025421e2e985cb0a813e3e1d081b103662dec1938f8ea10b0f940535063815e17e40e381cd04e22dda7c7c3a1036206cc5bd823516e22dd405f80af0bee17e47c786730cd619bc36c86ff0df618c4340869d014e0c3c17d8b7704e209b40158273077a0a8c5bf8b7907e20f94831508384e609b2381c5a30b3e147c2d2870304112a4e06080a70c5218b437f86fb0d0219bc15482070b4a160428f8a92a103168c2cf851f0b4a081c381cea305511bd638186f50b9122f618688bca0ff09cc130507d8b760b1a54ac5f7138d0e8605f8145074206cc2c68bc307e6029c314862d0dfe1bec32b8643152941d61398eeaa0cf086c81ac03500c91636112903487430e840a280bf046a419c807858d17222f6c06f9023203a18fc0c5818f0dfe3f4c5a5861300ce3fe401a8ba68b1b419c80783a1028a02fc05785f91e32085410d822920ea09b483e80df20464074321818b031e1bec2c6869d06660c3c17d8b471ff22e8a83ec235015e17e413680ad171e2e745c682c3039a16ec2db8b97173e0fac0538fb30c5a3f3c1055075a0ce051405f8f190436403c2e583a1046a17ec2e9907505922e3c5c4828d03461634159859f173e3ecc2a08a390b0628da83ac145017e3c6410d85f701be408c80e86450c86062c37686fb0b1a18bc34e83330566029c187859f05f605d482c8a1d0b0a287a833c127046a06d41d08145017e2e2c5dc80df2046419c80e8643168a062c0c686fb16be1a747759075176a41ee17d830ea0ef168c2ac859ea0eb09cc81f828b176e2e84839c22d006a0a8c032906b9f8e1a12833c23517160e840a280bf015e17e40c781bf20ca197417d86ed176a189413682730062022a832c0df20ca05e276bc0af0bf2071c0e68ed69fa70e1c5f78fd307022faa7e9c2351722))) (q (q (ReplayFast.packedGroup 6 0x40747a28b6d089e0d641de802d07be071c775800d04e60cf41308bce96db038c2eb82df02452dae2fc8b6b16de2db427d85ff14e140762eb80e302be2d3416f811a9e8b02b405785f70772027c5a784a116a52d3602f8a9901620144024900b16993bce02f80b1039e3d125d8c05f20622a6438780a70c5a1bec321862b0e021ad47798fe917622f645e7833d1ece2f54250906097631c3c7798fe91532029c31587010cf2193417d901d04c209cc5d88009067a05e40c5818d031e2da47758b4ea03b017c54c80a70c521bfc30983a10162071c001820d042a2a2c1c6806897631c3c7798fe905f6017c54c80a70c521bfc30983a1015a02c42e985cb1ebe0e3454582c3042216ec29b4a8b842a08fc1238a8b17613d7e02f8a99014e18b437d86ad0c561c0432686290dfe184c1d080ad01620dcc28f8211042a08fc0348001006200d40bc8f5f1685402e053862d0df61ab431486ff0c2600dc1c0833906e601a428f821504213fa602f9031046a3f7e1648fed173d3f762b483ae9ecf08d402f9031171a06c454d8b769de702bc2fb83b9077a0f2478683bf153208d402f80b1014e3bb45c98b4d00623e8a776c62d0df61ab431486ff0c260cdc0158037070201a41b982151fd12a66387805f206208d41fa83f307ce3f4c5cf8bd90c1630546078f0d17ee06c45ab82fb170e063c52bc14520c91c3e1d0805f206208d405785fb0bee17e42cf870f0b722a641f983ed07ce302c5e88b97181a30040d981b1071a0ee41de8bef17020cfc17d814517f20f8c8328a570316146c7fc8bac95330e842cf85b90b4a168c28f805f0e1e02bc2fb8a99181a0e1c05386110c5a103437d83bf0d5a0ee41b9833d180d2a662d1851f153118ce31980a69ce32e5c5f3c4fb1d092a661c6823d0c0d0e861d08a99121a2f6a54cc05f20620e845e48235171e17ec2fc82fb15320fd45f4859f0e1e17145f3838d07da2f7c78681a3169222160c78884975309942be83aa874f0bec004800b02fe0e9c1334a998742029c31686fb0d5a02bc2fb8a9917ce0e345d48373066e0cf48224ba98a3e148c5d44a998c5e1bb434f862d0df6190c11a83a1171e017c3878be915322f940d88b79153705148114a99a0622f2417d85ff064e0c424a4c23b11cb0e3430348d784f2098a2c4c05f20622f2c05785f7006a072c0068263066e16162b4900a87430cac1d0805f0b3e2434199894911ae40c411a85f70bf216242c28b9f17b2411c49d8a47149a0a4c11b8efb1de60e946078f0d181116265fb85858b0a08dc77d45858b0a162454c48d78b3e017c818829f053a235c5fb8bcb0b56239413a8bf504862e9a46bc29f12ce0a7414f82730b3e017c8188235015a17dc2fc8a9b148e294446b8583173e2f64776827504ee2ecc5ab8243182e16cc0ab8c0f1e5e3c341d28c0895370a7414f859f046a017c818904704be39c42d588e50c522f5c12186ff1746184c545c1572069252602f83a10b3e24341999031046a17dc2fc894906562a6c5458a4f152e097c5ec8b8d179617fc0bb817517aa06c45bb81452039252602f90310742167c4868333046a0cac2fc8f651536293c54b858f208e2fda1d0c05f206202c484b83a1121a16fc19989491ece0a427e9c3f507da30224a4c15712913ade5f981b116f525262d2823500be40c42fd8fdf1d6e3f740d880870062068c84c827712922e445bd8fd3031e409a4a4c5f9065224ec4a08f651292163c5cf5099846a06c402f9031171a2f2c5bb818f0652037c80e4fdf806a08b403286170df61a141528f6304ea2f2a7eec05f206208d40568eb703623f745b98ba717122d0c7af8ba305f641927eec05f01623d9e0e7824304193ade5d782431d6d0e8684b805f0e1e171484c8fdf04ee055c7b381b318260e845a98fdd1e1a184c60286ff07da426e31480a69ecf017c387805b1ece42647ef827700be1c3c2e285a521363f747c78b5507da3c34603509ba1323f7c13b805f0e1e17142d286130c2e1bfc37d86290d0a029c7b183ed169641ae7868bec9fbf017c38790970b4a40c402d8bd517ae06cc0d8823b17962ddc7b1906b1fbd426602f870f0b8a1694818909b05263c3484c8bd7179e08ec84f509980be1c3c2e2903121360a4c78690970b4a08d485081b3213242741948b9507da3d92850c05f0e1e0e84602909f87da3ed284ec05f0e1e1714818909b05263c3484b85a50bee17e4199909906520bec7b282a7148e29343428683074a1bec3808c070c2e19e411d838d04c2000c034509ba12e16947f2833321320ca4491509980be1c3c5f98bf5036208ec1c68b7b054a0514344806b0db2186a49dc32905f624ea84bc3f30b4a08dc7c74eb78bae073c75b81faa12b029c7da86290dfe1a047b18bcb04ea2e9a7c7c0a70c521bfc77bc681075b0cac15443a180b63d9a02fc235015e17ec2fc8f8f074206bc02f859f0b4a0eb45c58bb917860fcc05f80a70c521bfc3408ef706662edc1948f631eca08ec1398bc504da16d45da8509177e0bec27d8a489def0eb405f8f8f17860fcc05386290dfe1ae402f859f0b4a40ec2dc8bc5177e13ec1cc8410875b017c7c780af0bf20eb477b80bf212e3cec5f283292102071c0e69094a12f3bdc02f8f8f044208a45f2903b182542561388bd4a127071c8435091971a423e0e690869def) (ReplayFast.packedGroup 6 0x3ed45f2504d975a2fca5c0c5f90d6e09c45e181d117022eba7f4c6ad0cde0dcc1c08bbb17ba0734110820696fb2df40534ef38d72103252ac1cd0442421a2c4c4a100be17e42c48a550b3e16942dc85b50e9a2fb45ef8c07063a030411d832305524134344474d8bee1d3252acef30bf617dc7f48085077a0cfc2848a5520bb0e1c1c08bf894ab17e452e84d714a93fa62c48fe8975b017c7844b859dd23ac22c4c4a11de6017c2fb8b8507f2167c2d185b90b6a147c5d485890e7a1d3604283bd003e3d7239ec05f0b3e16e45d485b50bf22f7c8308c0704761d3405980591fc61cf23a6cbdf0bf21d322c4ca570b122f5c1f980b712912ea62fc808304e200745d64b858616017c2fd85f71752097482e808507720ef42cf85a3077e00ac00f8017066e0cfc2d280b307c602d45c2474d80fe2d3c14982770e9941865ef8bcf061617e40678333200f2d3c1498f6784ee24ea7aec5f7010a3d9c1dc4bad8bf2020c1368271016607447ae4b85812603342e290070a6207f41f98b85175a2efc5f0821b212941762508c0101860fa405386290c5a1bfc37d86b90d5a167c2d185a50a3e41161f480c3070e10442698376a07b0dc40338f3788ae04f409a4ef39de6017c2fc8f5f0bf20bec79b8bd52017007400c82709de73bcc02f85f70b3e402c04283b9077a105c80ec01f01653bce80580850bee0ee42fd83bd067e0f8c19b801f077e3bcc02f80b3019a2e145f78fe517c1402e7798fe989423fa27afc32117e53cde02f85f905f62f5404186b704da3d141388bc3180a071c0e88baf04363cdc7af8c0a9e6f030c1f28f369fd3017c2fc8f8186422fb27b3c41701653d7e2cf80b30b723d7606782969e8b17e40418271005617dc1de4f378b46147c8434ef385f62ea61f984a10bee2ea41fc8bb1179e295c04283b9017e00c41df8fa29763174c2e580830d6e167c2d185b50a792ea61f984a10bf617dc2fc8b83010a0ee41de83bf00560cdc19f83e3010e2e141388a56970b030c1c38f36970717e45e78c01017e020c35b8271070e2ef40e88bab1703029c10d803516fb18b47e3806896d730542308b8696b32d4c7868c0a969b2d5c7868c0e95332fcc5f78b4b094241aa52bcbd5168e2f442508f0d179d1c3e2dc8b4917ca3c348464589979216e45e8405f817e017a1d0c2fb02fd08d6321902282ef0bec2b483a7175105c65c184a116fd017e54c805f16b2029a02fcb4d0e1e017c81885f70bf205c40bb8a6b046a06cc5e58bf716d615a45f642358bee05c42fc817714d629bc5d88a990e1e0e8411a85d30b9606d430580a70b16160c5c28a6914da162429b80df0b76294c1c38b8082ef05c45d88b4d02ee2df40d98a5716f52df654c80a716fa05de0b9858882e305c454c8177014e2e165d88b4d074202b4314862b0dfe1c0430986570c9a05ec00080df16f606cc5c181570382019c27b84fb071a2e0421185bb170905de0b88a9902ee029c5a685f70c5218b437f86fb0cae190c5be84d103663adc0a2905d16d92df631486ff0cae2ec411a85f9036a2df40a28f53037d2df65d88a9900be02c405785f7170612845bf83bd1dda0cfc5be4bb1969a2a64387805f2062049c0d78eb717962fdc053862b0e021ad45b58f8117d92dae02f8a99169a029c05880af0bee2d961de8eed067e2faa0b8c1710b1316240d98589035e0e840c58a99014e18a431686ff0df6184c321818f16ca2db42308b531ff22ebc1188f5c96cb2cfc0ab8ff9207a2dca2c4c18b169a2a6438783a117ee06340c780a716ca2d2c3158ff91dd61c045d382730c1219e42c44b4d9532029c5a68b5896cf091c2de4b5995321c3c02f8235016202bc2fb8fe9077a3bb419f8b92969b2ec402f903115321c3c053862f0dda1b5c31686fb0c862d345ec8bd116b23d9c5ea8b5d8bfe13ec2724b4d969a2ec402f8a99014e18ac38086790c9a18a437f8613074202b405882fb02f20024003826104e63d7c1c6838715163034108855905852d665d8805f20622a64053862d0df6190c31486ff0d7202bc2fb8bd1070e3d9c5ea84a109f62f3c2058b51877e0ee25a6c23500be40c454c80a70c561c0433c864d015a02c4057818b16b22d345ad8b5105f6402c0bf800701ba09845b38273009a02725a8c18d16c12d365ac818b17622a64053862b0e0219e432680ad015e2d7417d817f031e00240038b4d04c209cc04e8f5f070e2d425aec18b1762017c8188a99014e18a437f86b90c260e8405680af17a20e1c0c78b471ff2012404f8ba3077e00d420581b900cd2d660c5805f20622a64053862b0e0219e41d0829902ea3bcc0c78b59000600d45ae8ba3168641d41304b59976217ec5b584f70a1206c47a2818d203a2d627a2cbb10bf62dac28481b109ee017c8188a99014e18ac380867902ea0e84779818f031640747a25027877e102a80ecbb100be40c454c870f014e18a437f86570c26051403381c5070e3a84607856517a12dae54c80a70c561c0433c8175074218b437d8ef3031e05cc0c586430bee2dac0d884ed08ae40748135035828204aa813c18d16da2d6280ec05f20622db47a2cb77167e2dcc77581cb20fd2db60a2812a96d70e843878a99046a017c81880a7176205d47798173031618ac38086790c120c2c05880af0bf617dc2ea81b5031a063c5b580e3169a)) (q (ReplayFast.packedGroup 6 0x7f21ddc943182a0fd405386290dfe18b437d86ad0cde29dc02c862b0e0219e435c805f203a302c1dd906b0a3e148c8518c12877702142fb833700160eec13383bf214e160c2064a77982a2f0c0e68529041529c609e81388f0b16241888c15073e0fd40428bd50d6e2f0c2948785213a0e7a3c2c0850d6e2f0c4a187850c0e08845f249438bee0e041c38bfd1cf2302a3c2c08500be2e0480e838718150e7e05f839e8ddf2f0c60a85d30b9617e42d4c5410a5229ca1cfc311180a017c2fc8f5f0b120c4460a83f1014e18ac380864d0cf21ad41cf903102ee2f522cac267000e05e21cfc589062230541f880a70c561c0433c8bc3073e2f542b482fb039a099a1cfc3111786162460a83f1014e0e7c5f282210b520a0e04185f91f6a09cc13781d105062eba1cfc0830c561c0430486290dfe187c18885f9207e09b41388b5304e6071c18ac0312142022c1cf817382e60032188c0bf163216245a7831506222fdc04283f30bee029c314862d0c621bfc37d86d90c3e1ae435686ef0f0a24345ed85950b322a622cad0ab0b5a250c2ca47858b120fcc58c8b4f062a0c445fb80a70c5a1bec35686290dfe1ae402f85f9203a1e14857805f203a17ec2fc90ab14e1250e04285f7070e250c2c08a7692870e1c04285f716cd1e1602f901d014e18a437f86570bf205d43c290b517dd1e1605386290dfe195c35c862d0df61ab43c280850bee0e1c4a18a5d14ef104420684d3077e0dc419b83ba94bb160455f4943814e18a437f86570d7218b437d86ad0f0a18c436c86ef213d1e1602f901d0bf2135c855878517dd0c4617d8059010a017c1888597816a02ca188c25d0bee0fcc02f85f9014e18a4316862f0dfe1bec37686b90d5a1a7c2cb8a770bfe0c447db8fe91e1a39e43a6829314fa250c14f8bdd070229727f4c32517c13ede2fc8a7b0bee02141f983f90b8229f42c0838716cf41ac1bb833709a6409c1dd4a7787e6029c31786ed0d3e18b437d86ad0c521bfc35c861f17d229dc855906094ef02142fb8b4d0b3309dc5a890a08b2f0fcc05386310db21bbc31786ed0d3e016402f85f9203a16642ff8a7b06220c8c2cb851f0b0208445b38a7c8b2f01642e985cb0bf2165c53b85a50a6e419412380cd1dc20a54160459980be40741f980a70c521bfc3098059181e0e1c2cc851f042608440e78215176600d40344599814e18b437d86ad010a17dc835833707790c5605f8b190b120c545fb85f7169e02141f980a70c5218b437f86fb0c3e1ae485990b70b3242c47868e7907720ef41df83371fd214a4831459987e62fdc05386310db21bbc31686fb0d5a18a437f86b91f6e14a4822856b0b313ede1fc85c117ee2edc2d68b1b046e3eda85bc6ad010a017c2fb84d7215642c473c874d07720ef400f833701663fa420a858b0b0e2c2a859c58907e60c545fb80a70c5a1bec35686290dfe1ae45a7805f0bf617e480e90b1215629c405386290dfe195c0ba90b300be17e45dc90b5863a0c8c0ab81bea16718c436c86ef0a52427a80ec0850bee4072858c05f0bf242be1908bee8f0b0c7419181c2862b16245a78b1905f60c542ff85f914f6172c2e9854114ee160453e805f0e9a17042ff85f914f6172c2fb85d30a8229dc2c08a7d0f0a021402f85fb07720ef4059874d215b0cfc06683e2862b0c5405b80c316990c565e381cd0bee02141f980a70c5218ac316862f0dfe1c0437d86ed0c261ae433c86ad0d3e098418a8be91dda09dc19f8b5707a20eea18ac5f7010a0fcc02f83152156303c80ec0d5203a0ef2855c387010a17dc26f84d706e2102c19b83bf077542a61908bca96332c647a28b4ea14b160c2c38f9d02ea22825fbc60b17ed2c6658c8bad17953bb65e38be917fe088401b838100d12c665a780850b120fcc2fb909d1632016481880a7214a39e45e68eed0779429e2fc8a5ca14b40c45e8838707e6029c31886d90dde18a437f86b917b217fc84f851f0a462f5c85285c1179216b458d856f0819429602c90a3848e084284fd09f0b314276042805f0bf202d405b80c314ae09c400e80b2963316242fb8b4f010a0fcc2fc80a70c521bfc30f909d163209c401583bca14300c40474b198bfe16241f980a70c621b6437785cb0ba615045da85291632427e2b58596a13b021402f85f70bf22f64136827104e600ac0e883bb17660efc1e68035011e2d5a830c32506212d3e84e85890942302402f85f9169e3e045e785f905f617fc3c387850166035483050658bf229ec2e985cb058e29f412385810a6e29da5a7c589094230241f99065018202dc5ef903f169d42762508c010186162460483f300be17e48328bcf1f02302417d85ff213330042fd85f914e3142427d8a70a0cb17e404186b704e22ef40e381d11756086c7dc90868b13017c2fb858920ca02141dc83bd077e0cdc19f8bfd070242347ae8c0aa12f3f1c33d4f5d810a17dc1de801f1eba167a846c3e70186167c2d185a50a3e1034743906aa0cb41942c48c050b3e16e42da8be51826168c28f907581820fb44a450658b12301460583e520ca2f542c48c0500be17e483a8f5ea0ff0f9419e906aa0eb168c28f83e50186029c315862d0e021bec32686790d5a0e9c835c38706e541962cf85a50b12302c061805f0bf2020c35b826d04e22f0c139801d03a202cc5d782b50436) (ReplayFast.packedGroup 6 0xf9c0ac836d20d63ee429483af178616047e046b387f217ec28481590bee17e460a8a99091b13ec549436d82b217dc002800906da019c0bd81b915d50ece1b88377066e0cf45b38fb918110d7e5a5903f1795056605f81588623017c7a14173814e3db40954159862217dc02f84f508ae13c40b9835f076612343598bf7121a0fd4390838b02b22e1605386290c5a1bfc37d86130d5a2a2e033874d800a0dc2359c05f02e6167c2d1851f0a6217147ae8f0917b62fd483a8bec891b0ecc0b98311091a2fdc1fa8c02891b0ecc2fb831100be13c424683ed0d660e045d58085077a0cfc2cf874d17f11ace1af83b3062217dc02f84f508ae05cc02f85d30b9617e42cf85a30b4a147c29e85b517de2efc5f08919063a08841ba83230d6512361d9835f062217dc02f84f508ae13c40b985d30b9617e4246838b0e420c742cf85a30646169428f853d0b6a24645df8be106f20884359c6b305521a8c3454919866e0cf45b38c008e432fbc2818bf0891b0d7c18885f700be13d422b80a70c5218b437f86fb0c261ab41b88337000a0cf45b3806917be08845de43b386be17dc188805f09e213dc27a845702e60f9c1c38bff17ee24345ed85ad1d090d7e2fb831100be13c427a81730bf20ecc5e089190e422fdc7e98b85014e3e042b4833d00b2115c02f85fb0c5218ac31686ff0e021bec30986b50d5a0eac1b88379077e0e341c0851f1516083c00a80230056162406a850d17f212341af4b85a06217e4854472180be17ec2fc859f0b7216dc5f7850d181a0c74249838d170a055c390491980be17dc18884f1178205cc2fc8f81062217dc02f84f508ae0e1c1f389189d0f03342c44bff87ce167c2d185a50a3e2ffa1d9c17306223cec5fb83f50766300e7cc8a7987ea17dc02f84f508ae13c453c8337067a2d9c7dc8bab06ed2d9e2fb8e9c94f30fd42fb805f09ea115c278837106f20e2c2948b66876705cc79d8bf707ea17dc188805f09e213dc27a8457070e29e41d980a697ff0ddc743841087670fd42fb86290c5a1bfc37d86b90d5a102c1b88377077e0cdc1d98fb894f30e1c0b98f3b17ee0fd42fb831100be13d422b8919867a3e641b84917922a245c2c1891894eb29d453d858714f129d62fc8f9d14e905ce05f8172963315a44dc458980b202ca1e6cbd9207e2d5a0bbc57104c105ce2c485f70622017c0bb84f102e60bec1fa83e7079a22145e08a5b9eba24f658c859e910b02142fb83bd067e017c27883b905f6097418585f91e762ffc786850308260a4c199888517f6296c49e829f14812fee1c5838117f522162fd816f034617e45ee8b49070222125ffcbbf17c22fe41108037070201a45fec613169b1bfc3358efe879b02142fb83bd067e017c1dc816f0bf617e45ff83cd169a0e040d188848b1317dc188805f02ee13c427a8457010a0ef419f833707720efc05386290c5a1bfc37d86b90d5a16225e0c0850bee0ef419f801f0772407405980cd1d2516262c4837107160e045fd850317f105de0b9856502ed2eee20a80b28acb0bec1f683e71fa61cf460043a780d63f240e2417782e6029c31686fb0d5a18ac38086b50cf2193417d831100be17dc1d3817709ea13c422b8bab0aca0dc25d5c38b070e300c2818c008acb19e4005856504cd2c662d185310b890e9e0b980a70c521bfc35c82fb0622017c2fb83a71812167c39e84f10b4a300427b8f84874f05cc053862d0df61ab431587010cf2193418883a716322d0a5c1c38b18212c6602f85f7070e2c641b84b4380be17dc27a84f108ae0dc41bc838b0a3e168c6078503182116262fb838706e23bc42054173862217dc2fc8173010a0ef4015858904e21e1602f83f507ce2f647ae8bd08b1317dc04283bd005617e413885f7010a0ef419b8f990f0905ce2c483f50622029c31686fb0d5a05cc4a1d031179e40c419e878580be17dc27a84f108ae0dc41c583870f0905ce2c48311170605cc04180a70c5a1bec33785f916862ef47dc894317bd2d0e053833d062a2d0c5db4b679782140c5df4b43810618ac38086090c521bfc33086130bf209b41388273002a009c0e381d1174200d4116800d00ca07a403480dd027a0b541c5838116be2f0476d8bba862b0cf4053862d0df61ab402f85f716cd05ce04185f9205e40fc136827104e6071c053862b0e02182431486ff0c3e0c5401a908b177a2d1419e8172862b18ac38086090c521bfc30f8bab062a2d0a0b9c17301152e0e053862d0df61ab45e78bb500be2e062fb8f8896cf14a45acc3791633115c27a4589862216247e98bd901061adc5e380a70c521bfc3098a9917d2088402f85f716320e2c1c38c11181e2d3e28184f09633020c2fc8069006200d45ab8f9317652a6631686fb0cde2f6404186b7178e416410d8a7d839208122c4c58914ef0fb41f38bcf176230022c4c0a70c5a1bec3568588928709c411081c7040d16262fb805f09ea115c2c4833d20be0de23c2cbd10a062f4a2c4cbcf17622e0a1cfc0df025d0c462c48311073e1e1482683bb92860bec1dd4943816e030c5ac43bb982a250c2fb83f5010a029c314862d0dfe1bec30f866f14ee0eec5f28a9914fa302c786859916a529f62fc83f90b5a170453e858b14f12a66053862d0df61ab431587010cf2181c1b98215045a002c19c8baf04c22ff40e7805304e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2d5c5d9804f14f124662fc85f714de29ac2e08919181d25263be83af02ee139c81880a70c521bfc340815917b22f2c2fb832f064a08dc5448a8d0b060aa23bec3af09ce029c31587010cf219343be8a6d0b46147c298894917e929b602c817702b2017c2fb85f905f61dfc0bf800704c209dc49e8f5d0b4602cc39e851f0a62033c83a8b548efb40c42d1851f0a6225245eb44e78f6a1df4053862d0df619bc31587010cf2193431486ff0c260ebc0bb815914da139c57d82fb17722fdc11085291f192bee2e585d30a8205dc0ac85f70bf229ac537877f02fe05f4534800701ba062c2c5826116de3bb4139827700a22d5c53cc0cf0139139e2e5877d0ba615041d781590bee17e42738bb917962fdc11080830a522be48438afd038e160c13782731f69139e0ac87b50efa172c2e98541014e18bc37686d70c5a1bec35685f715f62f1c53c84e717852bee0ac81770f6a1df453680a70c5a1bec33783af00be08845d48fd117b129b62e585d30a8217dc5df85c1181e14a45368afa8efb1df453883af02b217dc2fc80a70c561c04326867916062ee417d877f02fe05f4003818b04c209cc13b8275168a3ebc5d04b038c5a1bec33786290dfe1a041108f8d0a3e149c2cd85a50b6a0aa483c8bf494e305dc3da81590bee17e45f782fb065e41e4523477d875e1df45d88b43071a3fbc5eb477d875e1ed42fc8bbf17a22fbc041826d04e629c21d7c3af02ee0c421d7c17717b62c0c053862d0df61ab431587010d6a1ed45f0815900be17dc5a8903117921df41d7838b07762d3c5f14b5197d229e45e04b03814e18ac380864d02ee1ed45f0815917622f24819877d02fe05f41c5838101b2037406f818b17c62f745b18b7902be0144225811c8f6b0f9c3da4a9985f626c2538c159044241e477d47b582ee24343da4a6d9f4a2be23dacb6514e240c40ac817707f2170454c83870bee029c314862b0dfe1c0435c86b514da2fdc5e585ad15c21ed42068b5117d929b65b28a712062029c31587010cf2193431486ff0d72184c0ac817707f2170454c838700be2c0c17d8a6c960717dc5ec85ad160610442ff84f709e22f52538c17716ca056405385cb0ba615041fc85c1070e017c2fb86290c5a1bfc37d86130d5a2fe422b84f517822ffc5b5805714e12ffe2d686b294e3115c02f8bc716d60884538806a9783172c2e985410bee2f6c5db8be917ca2e0e2ff852915f92d961c383f902ee05642fb893d1fc623c411b8225176d1df60bb80a70c5a1bec356862b0e02193431486ff0c2609740ac805f0bee17e4819877d02fe0364004800101be0dc40338f3716f12d0e053862d0df619bc31486ff0c262ed4110806915ff000c1024a6d82b217dc2fc817f14da00040038069053a098254cc5f70bf240cc5f48a6b14de24662c18a6c8f672f942308b788d6717dc5818aff0b162bea1d7cbdb07422fa20bbc05f02ee0f9c1f683f3075e40743aa8fd2875f17dc6058c01178213c21d0c5f70bf20bec2ff8a6e82ef017c2fc8321075e05dc818815900be17dc48c80a70c5618b438086fb0d6a1ab454c86b307420eec2788bc10f662eac19e8ae116851ace0bb83af1232029c02c815900be17dc2fc86b305f629bc3bf85ff0166035460749198b3e168c3aa85b70a3e2464606838d1f2d2a665e58bef17ee40745708bec8d670ebc0bb903102b2017c2fb8a9917a217fc80e8b010ac62f3a1d7c05f0bf20c840bb903102b2017c2fb83870d660ebc053862b0e021ad41d08bcb17ee2fcc57084f117822fb21d0c62d0df61ab431587010d6a19340bb903102b2017c2fb83bb09ea13c422b8bc106e21ecc00483a08777056460a8bd507762b8460243af870e05dc8188b5d075e2fca5aec38700be17dc27a84f108ae13dc5ff43af82b217dc2fc83af17a91ace0bb903100b205642fb8b83014e18ac38086b50d662f2c5fb8ae117da02145b246b38c5e1bb436b84d102b22d743594b83870e167c2d28be68f370f0c3cd4aeda0360712570c33d1fb929865808aed09b62b824a1c5f70bf229bc53384db14c11ece31686fb0d5a250a0bbc05f0bf20c840bb436d800601920bbc36d02ee2fbc06a815900be1d541d9cbf7177217dc2e985cb0a5215043d887b3016505de1b681771e76017c1fa8fd3203a303a0bbc36d02ee3cec053862d0df61ab453c85f700be13d422b84f1181e140c5c183b28f730acc136417786da056402f85f71e7605dc5e18bbf178e17fc06a87b70f7202ca0bbcf3b02ee029a784cc0b17aa035476d417782b2017c2fb85d30b9617e42a081770a521ec457c8a6915fa0bec2ff858317aa294c57d41778c561c0433c81590bee17e454c82fb039a05dc53544e78bfe139c57e836b155d3a1638086b486db0f9c742836c9db7020c0594e858bee017c27a84571e76029c31686fb0d5a2fe2601c08507712fe61c383b295d70894549c0a70c521bfc30980690006421a529c5f9010609b415a80b289cf17fc273436d82b217dc2e985cb07ce0e1c79d854106da2fcc5dc8bf70a52029c57e8af90c5218b42c186ff0df61ae4356841109b60eca1b6c3e706da029a1d7c2fb14a50db61f383871e7618b437d86ad076618ac38086b50c9a18a437f86b90c26172c2e9854102b217dc359836d010a0ee41de83bf066e10347d8906a86db0fe42fd8509070e) (ReplayFast.packedGroup 6 0x1aa62fb85f905f60e845348bc70a4e305a353c2510b7615822d4c05f0ba6172c2fc8b27165a2cc459d82fb0ad216a231dc227018e421a2c2c0c7180113960638bee877b017c0638b32873b2f642e985cb0a821e6c8094177979e3cec5ec83f100be2ca40688b8d00ae05dc05380b9168e0d5e03f80b2862b057403a417797b20fc42fb862d0df61ab40bb84f508ae0cf43cd837882ef18bc37686d717b20fc45da8bcb17aa17fc25084e509f605da0acd0090b390506376863a80bf2eb41ab805f02820c5402c8a5b0bee021402f85f9077a0e740ac44e78b5a10320acc15900be17dc5c78b71173e03041fa80a70c5a1bec3568b67066e0cfc5c9838106e2115c23084f517350ef60ac805f1dfa2e3c5cf80c107ea029c314862d0dfe1bec30986ad16ce00a419b833f172600dc1c0903c862b0d5c0a085f7010a017c2fc8315073b062401483bc862b0c540ac8b9f171e2e2c7d983f5018208845b3833f17260e04549431582b2017c7a28b6700520cfc7688b93171e2e2c5c680370702030411080690c261bfc314866b014e3e341f3851f0a4e2e5c2cd85b5173905061ce8315206202fc44b85f70bf2020402f818901ca3bf47e984e70b0a2dfc5b480330282029c31486ff0c26019c5d584f08b0b17dc2fc808100be062406c8efd02b20b242c280a70c5a1bec32184f508ae405c0954599865206fa273c8970bee17e4040805f0312039406c8efd1fa6056416484e7014e18b437d86430b0a16642b48b6b206a2dba2cccb610f6a2f522c2c7b1170d139e5bf8b69180a0504230817287732f7c5e4856917d10c561ab839d09ce17dc02f85cb1dfa02fc7e985d5077213d427884710a06124c80b8803070e2eac6078315177d0ee61ce835709ce020477e80bf0bee17e402f818901b203947e980a70c5a1bec32183b9073a0d5c2738efd0bee17e4040805f0312036405f8fd30b0a08844a485291ed516165bc87b3025d139e7e98159173e2e2c2948159171e08840608f6a875f2e342b382c8873b0d5c02f85fb0bee17e41d780811e4a062400d80e5073a24f405980cf034d0e761d7835707390ee65ba8b5f1f8640d21cec5f70bf2020402f818901ca00a4009801b004e3bf42e985cb0baa168c2cf8fe3016609c428f853d016a16d41ce84f509e211c43ba849306c6405c82e8802873b172c2ea8475073a2f7c5de8b7f180a088423088c6873b0fb41ce8bd1177e29545f043af86ae05645c78b95075e168c28f853120ea2e721d7c35702b22e3c0ac8b8b04420cf40ac82c90bee174c2e585a30b3e3f8c29e85b5172e0e1c84683a311e10d5e0ac82c900be17dc2fc83af06ae2e445fb8081031200a42c284e706af0ebc02f85fb0bee0d5c8188599110a225c1fc808507720ef4856858886af0ebc0ac805f0bee1f3c27a8457127e02141dc83bd077e00a419b833f1da22e4c5cf8fb3006e0e041fa83790d521bfc353835702b215b4164493f8bee017c3e784f508ae0ebc2cc8fd302b22e7c5c58b95112e14a419e902f06f22e2435881c904361b6433982068f9f0ebc0ac805f0bee1f3c04283bd00520cdc19f8ed117262e7c7d9838107ea0dcc35686fb0c5a02fc05347cf875e017c49f85990f9d25262fb85f90102017c0c480d91dfa2e1c5b580bf025d1f3e2e585d30a82056402f8b97173e2e2c5cd889701aa17fc29480830f9e02ca49fc3af00be16640618fd302b22e7c5c58b950a520e722ccc5fb0bee17e42cc489782b23f7a442c1590592017c5cb8b9f203a3fb23d8c56916ed1e6e5ec852917690ebe3aa815900be17ec2fb85f90f620ebc3aa81590f36167c3aa80bf07ce0e1c79d8b5d11091e6e2fd85f7010201fc0428b4107be1e6c5ca488582b201642d280bf00be162475882bb056a06147388b9a8f6b118481a43af8eaa056402f85fb0bee17e41d787b1972e16660408f250312006c072859901650ebe05f859f0b4a168c28f81590bee0f9c1c38b5d014e0ebc314862d0dfe1bec35c86ad208a10345cd8c05077e02041dc4599819a069a2b2cf390c25139e0ac805f0bee17e45c88bcb01023e0c0c443af82b20b241d18387073a029c28f86290b3a1bfc2d28ef2873b3e6483f431197722fdc2fb85d30b9615042948af882b302fc0ac41778bee174c2e585290a821ec457e85ff1e1105660bb8311075e05dc0ac85f70bf2139c1ce85990aca0bec199873d8652291a2b2c3af073a0fd45fb439d89ce0ebc02f8a6d0aca01647ae839d07da2fb21cec59f00be3d740ac85f70bf20bec39e8a6b0efe0e74059841714bd1596536894909ce0ebc0ac816f00be17ec2fb83ed07e615945f98bed09e23c3473c850303462d2c5fd818f112d15961d783f307da1ed40bb815905f624fc4428564927f09742fb85f9180a3c341498b5304ee24fa536ca7109cd25260bb8bdb02b224661998785a0f22a52273c3af02ee0564273859907ea2fdc199877d86522a522ccc3f517d1139e1d783bb0f0a29da1ddcf4514ed0ebe0bb831112921df43da83af014e18ac38086b50c521bfc30f81590bee0eec5f78bf715c22fb40428f0d0b322d2a1ddc9490efa1ed41d7817709ce40c4053862d0df61ab431587010d6a19e4326815900be17dc2fc82fb14d629bc3bf817f02fa002400380dd03160984139827704ea246453683a10b162d641dd4a6d96de)) (q (ReplayFast.packedGroup 6 0x10447888a10b8923c62ad8078910705dc19988a10f71070e0bb85f903862f7c5e782fb065e21be19289a88e0f0154437459b8bee17e45238a5100be2cc402a85fb180a137c26b8a45149221bc2834311979e2f7c2fc900683870c440bb805f0bee17e4199859b164e2ed45db805501a60bec19480c5149a291c1d284a1014e2f0c31484f10dfe13dc32b81c3038a06340c7813d16be2d1402480768b3705dc19983110bee228427884f509ee1cf4067870705f6073447888830082246402a85f90652031452683a3074a290c209859b00f2147c10a90869107140c02f85f70bf22cd41948a4d148e0e8c52183d511062cba478c1770622228419985f709ea13c427b873d0e0e0bec2818be312320c9c2fc8a4d0746290c1ea888317b91c1e2fb84f10a0613dc19985f917922f4c19480c512321c1c52683a314860f545e6888386fa2902383c17503861974376862f014e0e94383473d88ae17ec14981a311e224fc4a482fb0e7a17ec0d185f90652031449d8a4d110609dc7df83a516b601141cf8b3f02ba39ea4a4c05f0bf23d9c58e493f85f617e45a4818f064e220a478c5f717922d1c0c780bb0652070c448888f0cba0e944be48a182ee0ccc2fc889911420bec47889190652031452683a5014e18bc376869f20f523c644f8be49143021c1fc8a57123122662fd85f90526068c44c82fb11421cf42508f6716a51cf62fb85f90e7922862fb85f916922f940c784a1111122662fb8bc9168e2f540c783290942223a44bc05f0bee17e45948b2b1fce0bec39e431191322ed417d8177176e0c4402a85fb0bee17e4199839d019601041948a470942225c5e1489f8942246244cc177062201542fd85f706660e74065804104c2225e27884f50a1a21be249807684c3032c3dc82fb039a225c31587010c9a19e413082731f3e21bc0c5817d02f2037c0b84897912e2f8460580c51eb1225e1f280c7014d21be0658faa8f7317ec28485f717922f545e88329094213ec543431180be2ccc5948b2b01920f9410ec0a70c5e1bb434f832920f505de2fc8177015e02b41888b95043a3f7c5cf902f207e09b413883f117122d04139801500761ee405c808e8f73017c59183bf07862e5c73f82af083d08765c58b95015e0a642fc87550b4642245cb851f07ca21bc817903f04e22e245a081c7043a1ee2437cb950eaa2e5c1f285a30a3e0a648448b8b018e089c84847b9817a421a3c1cbef17da17ec5a583df03460f0c0c788988eeb005403c46a98ad24152246c18f10dd0e8625083a109191a9e0948179036e41ea2d4c0ad0162017c5948bd1176a01041f280c707663daa1cec5fb07be068c2d482fb073916a65e88783168d0f362fd850900be17dc2fc8fe7166e1dd4599439d8bee17e44dc89b1074626b2188c1771e763f4c1ce8bed17722fdc76b833d06222dec06f83cd0ad22f2c1af902f174e00ec00686090e0218ac05c80a6879b172c5dc8f3b17ee14a42e9854114690c465dc8f3b17ee14a42e585d30a8217ec2fb81271d6e1284188856917960d7c81f818f0346227a1cec5cb02ee3cec2e98541015e17e41e6839d1e76172c2e985410bf61aa42d4903f0346017c3d987b9164e148c3538bc48f7314a43d9c5f70bf226dc50d817510f51aa62e585d30a82017c2fd85f70bf22cec5e386a7182e149c4db8a1b208e05d481f81a310f50e762e581771e76174c2a080af0bf20e741e6cc091f7226dc51a8a3905f60c342c18bcf139a1ee451b439d9e760e741e6903f0d5216a62fc85a905f62c62354c5cb0ba615047e985f9170e303c82380df018e26dc097836b13550f362e585d30a823f4c2fd83df03460f343548bbf168a1e0e1e1818f10e91aa62fd83df0a521e0a1e6c5f9181e2d5c1e683c305f626b21cec1771e763f4c0d887b30d520e7481783310f0a12845d78c0b207e225c5a9439d873a2f521e6cc0f079a416444bc3c3017a00ec7d1479b8f063ef42c58581147d1bbe2e985cb0ddd1e0e2fb8a1b146a0e8c4f841778bf205dc0418271003a40bc81f826d04e61e6c4428fd300be2cc43da8782910b034405948818bf21f3e440886f061a21c23dac0d501651ece2e585d30a82017c2fb8b2716763f9c5c18b368f371e6c0bb47b188c22b0a3cdc5f9010609c400e8a530b3d1e0e02f8b33164a2c7401d83c3017a023e7d0808e8767085403c41778f063cec2e585d30a8205dc5f68bb917ee14a42b48a3482ef172c79d85d30a821e0c7ef85f905f605dc6048fb9136d05de3c18f3b1fbe0bec0bb83b30f36034402a85f70b9617e42ea84f109ea11c42498077008601047cd8b5b10dd1e6e02f85f916322cea1d9c6a907651e0e79d85a9179d1bbe03c82510a7116a65ec85d30b9615043cd856314690ebe1d78b948767017c2fb85f9165a3f9c54c417782ee3cec1d98fde891b30542fd848c8767172c2e985410b5203442fc86ef17da2ee45fb83b30a5215a43d846ef8b96174c2a080d100ae17e417d86ef177a3024294878301651bbe17d85cb0ba615042fd85f70bf21aa427884f508ce143435386ef0ad229cc294852317891bbe2e585d30a8217e45e38c11182e0e242938a588d530bec2fc86a90ad229ec2ff86ee8d53172c2e985410bf6305425086a90d4e1236284848d181d1ec653981751e522282246c5f70bf212323bac4fb14cd) (ReplayFast.packedGroup 6 0x1616818805f0bee17e45948b2b127e0bec2d48329149a291c49e859f074616d45218b3907aa29041bf8b2e838705dc02c805f0ba6172c0e18585165a0914354858517da05dc8188bcb03862fdc2b4805f165a034412280591e4e1e0a2c2c1c302ee016402f85d30b96161459882450d6a1aa635485bb0a6e083c00a8e7e8d6b161402f8b3102ee070c35a46d788e213b22c2c1770386161436b80d1048a1c1c2dd86a88e0f01642e985cb0a6e1dd410746d782ee070c2c286b58d5216f4068824500b20844478801504191aa6068824506620b1a2c2c05f1676017c8188b29066209b20e1c1c30b46147c2cf85b70b4a1d542fb86a91802161460383e7070a029c314862d0dfe1bec35c86ad08223bc41bb46a982ee168c28f859f0b6e1d541e680d109c70914235c0590eea08321e6c05f077a2ccc59c83e5067a0e147cb41c382ee40c402c805f03862cb45f68bcb17e6091406883ef09420f345fb8ae10d6a1c0431580a701723c9c5a543cd97e60fbc02f8b2d01a2091402c875517de139427d833d014e18ac31787010dda1ad436b83a909c60f04230845917d62dec5f8804702c201d20e1c177206217e40e18c05179e0bec1e68c090bfe0cc41938a50879b017c59880d1048a301402c85fb0bee172c2fc85d50eaa1424600909909f6299c26f8a6308d611d40b08075008601047cd8b5b1115070e0bb903103860cc41e686a917a90f3625083cd0d530bec193839c879b17dc5ec85ff064e2a32145cf3504cd070e0bb90310b961d540e180d1048a0cc416385b70bdd070e02f8b2905f60f320bbc1c317162e540bb8b91171e0b242fc8333065203141458fdf173e020c1f880a70c521bfc34087070d523bec7b182730b02424c1374707973e2e3c2e08b970b5a2742145cb9105920a2c34fc3a50ef90a2e14580c5014e18bc376869f065217e47b282731e1e0b2412f830e8e07147c84846a980be2c8c069821704462e247be8b9c8d13011c73d41c383862ee40bb8bdb17da17dc06286a917ee3ffc05386290dfe195c34086890656087c15485a50b5a2fbc74184f70e42056c0e2468997b603145dc8fff014e18a437f868117ee0ccc5f6805f165a17dc5f984a10e06034c3838f7d0d122e9c0e4832b210e0aa42c08a888e0f2fdc5ed85d30b9616fc29c8bf50b561aca381cbf317ee2f6c2fd85f70b822fbc28484fb0b5a2bba354cbdb018a2ee4195821f10de031431486ff0d020a2c154468980be2cb402a8215042e01e40228ba6851716942cf426d8bf20bec35442618b022bf20e1c1c302ee17e41998261015e09b45ef8c09065203144b389a913a60bec2c78583179e420c7b2426d84c202b405781770666070c2fc870304da09c4246828b04e61e143448329018a259c1d28563178e2ecc10b8efa8d1317e45f4888f1d4215bc38389ad137a026c2c1858b13761a243d947078f0a05d41868881013627da381c33307721e1419480c512ce0e94053862f0dda1a7c2b1907b17b10e762fb85f9148e293425082838ad23052130c1770666070c02f85f704c22cc45ef8c0906520314141839d180a1c1c246439d80be2cc402a8c090bf617dc2fc83f30bfe029c5468a510c5205d437f88930cae3e6c0d181bf01963e1a141c05f16620154199839d062109860bb81c304c21c0c14188830919223e2b189669107017c2fb8329018a220c5e38b270e0f0fd42788f2d0e0d220e44180c507e2029c31686fb0d5a2e02441c0c50652017c2fb8b3b09e21c1c32e86ed0c5e21be1f680a68e0f13dc065804100aa3e1c0e2428382ee0ccc0e1870710de032c0208883018a0fc405386290dfe1a0432b889f06520154141807700f204f410a81c51ec613dc1d9c5a508450a0e1f88055181616b41d982829107227c60a486f80be17dc59d8fe7166e0ca42ff8a8c8e0f0ccc2fd81a306521c1c44f8b530e7b063c2b188908e0f17dc60a8b570942063c447470380be17ec2fb8b2b176e2fa444f8be5091a010406584f109ea1c1c28687030a523e2c7c8820a8e07020c2fc81c7039209bc1458ba4891b020c2fc8f3d04d909860bb833303860ee42d4805504c20e7603f848c84c309840bb83330bee0e7427884f509ee1cf22d4c05f0bf22cec594856905f63fea130c17703860ccc44188a11132225c13083a117850ee62fc83b9206641520e1c1770386020c2fc827103a2071c00e80150b5202b42d1859f0d121c0c478825500f11c0e02f8b27018a3f3419490808d13007400a805f0ba6172c59588f10a7916a604185f904da09c40e88297003a09cc12e83bb0b52123402f8b27018a3f341948efa8b53017c595848d819602ca0e1c177038612345de8bcf039a2f7c02f8b310b3e168c05680b106660ca4062831121021c0c1118c06891b070c2cf85a50b46147c05680b102ee17e4199891903621e1424685a905f621bc020807700f204f410a897d018a0ca47b18a4d0d120e94782497d976e2de47c689499e36408a437c05f0bf221bc5954703808223c22d4c5a30a3e167c2d485b50e0512360bb83330b46167c3c2851f0bf617e414981a3073a16d438182fb091a25247b38b449293073410581cd0ce619bc36c86fb0c6219ec13383a5018a029a246c5f9091a2d22381cbc9176a2f5c19480c504461c0a49fc29300be2ca44a48b2a923305dc19988971132))) (q (q (ReplayFast.packedGroup 6 0xc84057808f063617dc2e985cb062205dc101c2b904a2167c10141778bf601ec0d183110bf20c8405781af011e06cc18d8ee70bee05dc2b48f490eaa167c28482b3062a222412f8864862b172c2ea8b5b073a251c18a816308dd0e760c78b52862b17dc4a1825f12d2259426d895c862301ec2fc8321036617ec1d184a104da2d4c3aa818f07be21d2130c5f704c20c440ba88a7214a2292188c5f914e9098658086b30b0e2be2101c5390c16070e359858304c1065e0228ea68313010c18a41778bee2ed45a3818f10b6089c10c8bd71efa2e8a0acc05f16463f9c5928b1d01be00ec0c780b9011605ec30f813f8dfe192a047c05f164e2ca42b48177167501ee02f85f900f605bc0ac832f0592023c5988bed17be015419289a9031240c45e7825f027e0a4c148804101963d3a0c4c08f02b22f7c7f58bbd065e01ec5f6832513a617e44d4816f059203140c48bcf040609cc473858f077630220c4ceff04be3d5209fc5f9124624841868938811f01ec0ac832f031208540478bdb065605bc16485f70bf2271c4d483a511ce09cc12f82031795023e0c4821500f605640e1816f05920cbc3c283a5074604fc818824105220c441ce816f05920cbc0478197075d0e762fc839d179104fe03d81590312070c09f824f1db90ebe2fc80c506523bec05389a90c5a097c37d8b610c8606121afc21f117d062603d8159038601ec1d78055031202b403c42838bf639fc1ef418980f60ebc02a80810bf617dc2fc8f250312039476981a683870cbc040805f165a2cac1418325038622fc35b821f164d04fe1998283042a05bc2708785074a0e8c18883cd015a3bf4047819706be031419480a71df618a413986ff04063e7c32b818b027d023e387848d011e0ca47df8efa811f2d245d28bc904f600ec04743cd862217dc2fc808103120394792818b1dfa0d7c0628329014e3bec31482730dfe080c32b813f837e04fc7ea827516c10d7e5db8b63174a072478e818486233bf45bc8b73018a0ca477d827304ea080c5bb4283842a05bc270805f165a2cac19980c503860ca410182730d3e3bea0e1cefd00be2cac0628b210652070c58f80db027e0a0c0d68b3707de029c314862d0dfe1bec32b8643038a04ac26987848507017c77e8b210bee3c940c581bf0cb6197437d86ed0c8618bc09580a708ae0fbc27a8b368387017c5948b2b032e2c7414982770ace25020c2c0db2005056603d816f02b2061410a8695048a070a0c2c1592062016403d816f066206141648ee1041a0a540e18015019a01e20e1c1592062017c5988b29038615a459d426d85062f520e1c7550386417c1e6425d8052004c1b1415980f605bc164805f04da2cb45f68bb9062208541258251174e2fd40e484e504ba080c1af82af017205645fb8fff0a4a421a272cbb917963bfc2b4867317ee1b643aa863117de1394842431180be2cb41d780d100aa172c04085fb0bee17e403a8311207e09c40138187034e124e0b185f08623017c59683af00aa034403a813d02de1fdc5dc82c9179615a45fb875517de13941f280a70c5a1bec321866f062204a2136c07b0b9609b424982510bdd124e03d826d075e0ef606883b980aa01e21d7c043010217ec2fb85f91ee90e7619389a904be248a1b2c0451d190c46003905f041509b60b782c90102017c2fb85f9164e2cc40bb8b3b07e215a45948203205e40fc1388273164a2c7401380b90076023c76883a3035a28842ff8b3682ef017c2fc875516660ef41f280a70c5a1bec337905f0416071c0e68271165101ee0bb903100f60eba117c02b06c9070e298905080f705dc818805900be070c03d8b2d17da2f6c5e5822f17ee15a413680d3062201e4021804500823e6c1488fbf16b621a2188cbf720622f2c5ed805f165a092412085bf17ea2e9c14885ab04ea25ea136c07b17da05dc8188bcb038608bc5fb856917b60ccc2e08bef0b5a0cac54b422f97b6031402f8b2d20620fb419e80a70c5a1bec356893d0b3e168c2d285b50a3e2fd41b9837f17d6011c73f82150482425203dc1c3066605dc818805900be17e403d8b3117be2f3c188832905f601040658a51149a166c1178c090b06162c5278a4b11e216fa117c0412062016449e859f0dae39f4120829080f7070c1998177206201642fc8585045e01ec069839d05f61ad403c824105220ee41368bb304ea24ea1d0c1cf03f90e760698333206201645e48bd907e20314194839d008201e410a824904822f5c2d59094873b17ec0d1873d168d01ee0bb81c30666161403d85cb049217ba03dc17703860ccc2c29031045e0e8417d86b5073a016403c85fb0bee02b427a84f10a1a124c03d43a18b822f245ec8bd1065216b42b18a96873b1ee41d082fb17ca0ca41ce422f82ee070c1998585206201642d480d30b3e16942da86a9045e0bec35a8e7d042a090414883ed0dae1c1c387c0c501722d2236bc0d300ee034c2fd85f70b96175403f8f9f01420684794841302c61b5a383c0a70c521bfc30f8707174a2d240c7803b04f6022a383cfbf1f691ad62fd85f70bf2010c0208f9b008e2d6c1f08889111a0e8c443422f979229dc5eb80c5014e18a437f86811ec608541178f7b17451aa62cf85a501a60ccc81880591132021c03f80b3036a1e1438783ed065203147b282731f5516a60bb81c31279) (ReplayFast.packedGroup 6 0x191635186e88c871a8c35f463f8db21b9a31dc6d90cd118c637686928c5f1bb432e400d8e020032304c7010cc5172637c85c8801b182400646058c0a00321ffc0bf07fd053e060814f044200cc0c683fe8c5b032c0208f3e8c57179c765462980a63a2a313c0d30845028e03f80a2814301fc050420d80b208321dbc085076d084e02c8212841f0164107421180b20842138c08304e109ae041826a84d3020c134426f810609ba183c5f9060d12ce2fb84b2896b17dc25a44b78bee12da258c5f7096104ce02b81328273015c09c413b80ae04ea03ec05500f9027e03f809e813b01fc04e413780ae04da09ac05702690c162fc830481e7020407941838102060a0c0c0810301061e0408186897317dc25c4079873601e22f6c5e50bd9185e0698f7c8bff016473645bf80be2cea2d4c05f166d166e02f8b348b2b017c599458f80be2cc22c2c05f165d159e02f8b2a8ac7017c593454980be2c8229cc05f163d123602f8b1c862b017c591428380be2cb205dc05f167101de02080cb1ea101d603a80bb1bb6384c70081cd018a01dc6888277043e0cac27040779c26031470081cd00fe01dc64b8221091a35140248315027a057c71d832b09c209cc1d38e39019e0a0c04e861703161bec32d81be89c325b4131431581c6012411080c5039a015c09980ad036238f427082731dd6062c0ab80c5062a184c272c6ff0c52412a270c1cd04c619e4380862b2095123606281cd029e123203bc07f1c2603146c28e01039a032c0208077027a05746a2832b031a06fc32e86ed0cfa098c1398f9f0142124e26681a080ef01040658076891b3eec30986ff0cee235a1ffd02d00c905666168191184502ee05d83ff1b0637440ac8dfe88df03740c6817887ff0ca419689ce874f13f41cb83a6879b0f5420f43bb8cd61bfc34682f486db05dc0df40bb8176360c6e88dff0503073411ac2fb04ce19e4380869b064e41ea05dc075017608d46c080c506520db4685818f05020cb443883bb02ba067a1ddc05700ee200405681510266038c6a04281805e01146d5821705023de21b6c329018a36040658041065a087c45f8077027a05746a089bf031a3cc40df81c90cb619746d586fb0dda093c33786871c1e08242a482a880ef015c03b4235839a0db411a43a3831e063466b439d85f6099c33f86d90c4e097c000808a86db073402b80cb00820314194821f1dfe19bc37d8f87074909b67ab867a84cb0314136425f85f6070e12f8178817737246be82fb018a02ec67f8277031e099433f86d90c4e194c1ce40bb8652031417d80570196010405d82731f3e062c0bb8f87037d05de32e86590dda1c0433e864d0b2902ee17d832904ca029e33c87010d3641ea03ac1c300ea376c7098d851c0235940e680c5014e34440c781471e61029e6c280c5039a037c065821f028e3cc41d181cd04c63ea433d86790df61c04321862b02560dbc053407580ea360c6e88dff1ac20bec06f81cd04ce19ec33c867f0df61c0436c86430d36194c353407580ea05dc1b68d811aba342c05d8329031e051c1d7d023203606fa1cec08b000205e21b6c1cd046b0e74677827706da098a0bbcdc91afa355467f82fb01be09dc132867f0db2194c0c7817880eb01d411a8d811aba051c811863f0dfe1a340bb821f05e908d61ce8d51028e03140e68329046a0e96065865b0cf606fc13183a3831609cc7cf439d839a0bec133836d8cf608d637d866f043e3bfa03acd7d018a355406f8dc905f608d409e807503160c9481c4075808201540658075042a3e7c18882730cf21c04341826d864a0a8a11acd551b920bec065826d03160c4411a867a84db416c6aa42358df608d20e1c26d03850c56060806b0506098c33c87010c56196434180a703820a9427b83ff0b4a108c71c42838182019401b8e2f00d601fc13980a107aa0e1c71c426d84da37446e48c751afa0a0c6aa431180fe099c13281cb04e63eb46cf4283828a030417d90230c7e191432186ff0dda1bec30982830cfa1a74132829b20f50a0e7bf86d90cfe0db4133426d84da313c6c1900f1aa109b6136815985f60734133867b0cf21bec380866f0d363bfc0ac907a84db37fc6ae900f1905097e12f826684c313c42798433096d097e80c865084071b643504171a0f605c477f408f843e023a0e1cddb1c26325c8078d6482ef0c946ff41718cde1bec34e4159864a023e1128c8c80f301ec7f8807b0bf617e41908ee71dd20c6c05781af036601e4817903f1e223fdc0d18273056600542cf860b02b21bbc04782610591023e03d8ee71dd217e4190831b00f23c44159859f015e3fdc00a81af036640bc81f827302b21bbc30585f7011e070a0acc05f02b22c82047c07b0bf20c8418d80791e220acc2cf860b015e3fdc00a82ab207e06cc7748ee700be3f9c14186ef0f3501e62fb8079143a01e4164807b0bf20c840d781b300be17ec2e58fe702e2051c40989b902ea21f424981a080f301ec2fc8321036602bc18d8ee91dce023c0bb80410406097c7ef859f057201e2101c07b0bf20c84057808f063617dc2e985cb040601ec2fc8321015e023c0bb80411db1097e1d284a117862f5413681cd0eaa40ec2d18c0b1826147c31d417780f617e419081b3053205dc5c58b9b1fbe2d041f990890b4602e4113870282ef17ec03d81a30bf2)) (q (ReplayFast.packedGroup 6 0x1a6a081c0230e66043c0ff40a78172063c35f407580e635f46e480751bb62ef40208103014e031c6f486e10df30f5c2fe46e1977a193c6cf804101a234fc01f86b70cc91ad60d987b4814f2ef432780a71b3d193e02080d108df3fe422dc28d062339dc05040a7814e01fc068805504fa34fc0ae81631aaa37ac06f87b30d6909f601f827d0cc9029e03f80d100aa062c0c68fd91ff234fc1398d9f02ba058c0e58d551bd6037c131867b1ede04ac22d86b4811f047409280e705bd01d617d832700ea33fc0c780b906d901d619382fb01a2040c05380751a7e05746aa80df207101d602082fb01ba11bc047825f0c9e367c0e380030c72092c03a40a7864e0bec0c580a706211b660688f508d5b0ce41b8434d80720d3234dc3651b3d07e6125900c820703441e6408f8396037401f825f0d5a199203ac101051a0b540fc40738206360c039807502ae323203ac13d1ba201d411382191c463a946d64075827a01d405a81510d22350a03ac13d1ba237fc0e68ff51a1e05440ad8147031e350c70f8d610d7e038c8248dad1c423a947118527209d01ce0818d831bfe374403a8073191a023c3538d61035e02fc34d8d0f0062063c032886507fd1a6e05f81af0e06033c70e885b10d2350c70f80e302be04ca13cc0e3027501ce0818dd11b0601cc10a82270432388c6d680450c2e38741dc8edf0196343c0c783e7018e19a430686571ede070481184fd1ac2058470f4073820601546e88dff1b0601d43538d61035e01cc05a80b906ae343a039cdd11b061a9c6b0869b02ba350c0c686d91a1e067c35f8dad00e609e4370407382c2387c06980731c3a0e0c42a46e182c2387c0d780550772093c71183890e6e02ca36cc1af0dc11a6e6e88d83039a01dc687818f04f21afc6d68f5101a6387476f824f0df2388a31bc04507710d3613d866484f3010c0228d431b5a064435f4277807e0b6c080410380ea09e413b81028683055c64142a386820d8a13bc13d02a2051c6a086ef1ab9053e0098f50820709dc13c821f1b020cac0818c83029e342c142c031031e0ffa0a7c21f018a0cac78c8d5d029e35041518e09001a0a12151c0e3074e382c0af90491c1a0fa48344285818a033c142818b037e0ffc32f80370c1e381415183d50ee90a16067809d013e09cc1ea82a31c0a1a1401b86d8820736040818d81018a087c195818f037e197c30782850545040e685821f0656040c8118d5d018a01dc0ae8d41031a06fc32f860f0d35040e06286471ec2183c32b82a3037e09cc0c5818f1fb2342a026c08d0afa022a006c02f0092012c02680651a8236ac702861501ba072416d86370c120034081834d03d9223678d82089117099c444c2f9064113860ae8f5084f309dc10f832b018a073413c84e0910f012404e8883833a17f2440c39709fa01ac7e481c08ddb1bb477f46bf84f61afa1b7c14500ca184c7b08f4b0cd22db41b78f8c84ef35f413b8dc890fb00ac0ff486f89fa070242dc0330dae0c8c061885b00c90f5e067819d07ae027a434c3a7072e0c8c42d806a90cb0c8c42dc73d0c251fde01583608e9b19a4319861320821d323dcc1d303f91d363a680688f6713e422d81c1203604aa3cdc6691de51e1626c84d50256415c0bd478388ae13ba3beccfb0c2e34823bac27301411cf60e68fcb0e43099c387c2f906311c1e22583628e0701fc380c1af00ae02ca37fc1af02651bf601382008df704f41e646f98a4e0f9c84346f784c619ec379cfcf04091b9e0ae86e68de31a9c6b646ef835e1b9e071813282b3308c0ac86e718591bb6338863105dd1ba63538ce48dcf00e404546e59eee098a370c0cb0dbf01541ab46dd8d4e1b265bf85fc8d4f252477f43cd80823d4213bc3cd0d4e085411c822b1bde367c0228277027a3a9213bc32b018a137467f818f037e19643108fa704ee1aa6045800304c5137606583b8879b031426e8c750d92031419581570d52367c02586dd04e61b7c01b8de3079a062c04e80cf1bd20e1c03586130c32186c334862f0c1e071420082a8879b055c19580c5037e196c32f860f055216941e68fc700d50f361c383cc8dbf031403283ff0c26186430d818b0cd218bc307809d038a0aa406784011bd11b7615184e10d0a000c36ccfc700c91b5e0c6803307fd0f366f480cf07991b4e0e5803504c6425c03244dd818a01d426e86c999fe063c19582771ef2000c27046bf8076072c045901104c51376062807f019601dc09e832b0d7e05746aa80df0d9209cc7ec818b037e19647a084dd02f51b2606f80c506560a8c3428f6f02511afe19580410196031469f818d037e197c30782a30d6f09cc249cfd90926028226ec0c5065606fc32d8f6f00aa04ac79784dd0d6b37b4359c1b301651ab6139818b1fb11aa613a81cb09c11a9e11b8c7486830d0c1a085de8d4b019478b90228d470f5c2fe466583960b6c13181e90cca19ea1cec27f07391a8632e84fe8d3f01147a8469b855215dc151469781ba097a34ac67d20e20c3a349c0b91f451a460218f5088e70444239468387d23f0233fc3e720d519e602f8fe68cef017c740418980ae0622339c6fd0ded19be37d86e48cd71bec34846658df6199231cc6fb0c7119a637f909a8c0b1bfc30246638d4a1a5a32ec6df0db9194e36f86d28ca31b7c364464d8de61b82325c6a30de1) (q (ReplayFast.packedGroup 6 0x1920bec1cd05f6099c0bdc67b1f4e3f1c7e7903700d60da47c6417784e60a343698db0810f017c443403980ea01cc0bb8039189e05ec043817d1aa106160d7831e82fb03440d78055039a05f439e866101660044010807f19de0d346bc824b031206121a6c34d04f600ec35f8d3703d2062c0ae82d5023505f60d780d100aa05f40c480b3030b34dc03f8cef033e064c399417d81a206bc02a824b055635e4059807f19de09ec1a6871702ba34da043c08702f708641b28d78810f034402a81cd010e05ec77f866d0ce23c2c7d38e9f0c5e2584131812d038209cc26c82bf1b22092c0d98d79016609ec03f8cee82f70c8c0df8f570cb5021e06881cd0316021c677817d032634dc0218eff074a19b46bc8fa7049605ea0bec3230775021e0e68fd904e61bda01cc039015a034406680d5184632b40c7808706460f9c0c2408791120db201cc1cd010e188c61f8057035e00e410a822719620d5c611818f02fa06fc19182bf058e09cc2db85bb04c632cc6568fa707d640da0bec6590cae3e9c0be86688073021c3118c3f035e015c1ab8c23031e1afc0598c610022164433e824d1962187c191873d0072057c2fa461f837e196c7e781598a4e3e32080c4c70bf900e600880230c6a187c61186bf18c230b40ac80dd007209cc08082d50401188e0e690230d4e089c3208e9f042a32c47d3906d02fb098c13982c30b6e16ec65983eb195905ee0be82be810f05ec04386290d521afc333821503121afc1b282151a7a089c06e80391b7a188c045827305860afc2db85bb064636fc6db81bf07d63cb2333c6670dff092c0c486e1833e217a333c1af00aa02cc2c8815d02c2067c6dc873304a2199c6de46a9835e021c37383a28d27004c79f4629831e1afc35486e103661bfc6a98d6f044e35c431486171ad235b401e83c707d21a4a37fc36501be36ec8118f210f0a3d8479946e1831e1afc35482150dbf0154364c0b30d6f00441dc46a986ca116a33ec7330206067a22dc6a71aa50c4e0088f508387408c696417b82f60c4c0e18313035e015422d80b30b2205740b0819f1a3e1ccc1288d210ccf0e2439b459180421bfa26ac323063d116e1d1839d80861382189c1af0dbd05ee0bd86e9038708641b28cfa82f7070c0bd839d16fe193c189439d80fe015405981b31e8e301410c864f1b7505ee0e6818b02f63fe413982630cf63dbc81183138432354a0e1c07f00aa07340e186a701660c4c4b0906d20a618bc13381bf05f23d4a189c1b31ade0fdc1f48d730de216e4313841f098a1b220e1c041039a062c0bd809f0dbe09cc0d982631f4e40dc3538b7f1ade0fa435186f0830b07344b090530e4105f6139826282ef01d40e6807302fa034406680d5189e325c6118cad05f6063c0bb81c304ce1c3c0e080011f4e187c81b83fd011905f603a81cd00e605f46c28c4f073a33bc0c28d5108b60c9c0df865b0cbe18bc7e782031dfe082c18982270a3e16446c990511b29116e0e6818b032634dc02180e30312057410a824b023635e416a8327007609ec0f483db85de18c43334185873a33bc1ed8d370326061432086211f4e09fc35443db873a33bc02183a51af2065c0b18d8f064e0eec1138d930c2e363427e83e71e550eee1dd8efe874b073413d82630cf63f3c34a8efe873b0734020839d064e0e947e7845b1dfe35e4113828d1b2602843148617099a0f6a1cec1cd1ff23f646bc827304321bda0bec075039a01cc0be818f09aa0e7464b44d58d7e1c0c1b28db087f716dc161417d80ea07341fd86b7192e308c17d905b00fe05dc1338c3f038219f47d380571d1240dc0be84d5195e06c405946b78d6e1c0c68846b780ea01cc02086e109c21c0c02081cd1a8a03743aa86b704c51d5633d867d0c7218bc13b81bf1b620c8c0fc46e18e0601046b286a70d2b08541dc43fb80e601d40e683fb192e308c17d807f04ce19ec7d38f6f206e408c61f8057016606c465783e907ee32b43aa8cb287f707341fd818b1fb209cc02083b9039a098c33d8fcf042a3bfa22dc2191dfd0fee68883a305f6010c133867b1ede408c2708ce482f7062c7ec809d0092063461640a78d2a099a03ac0731afa01d463a80a719fe063c05b803102f603546f4838700ce184c30a86190cd21884317808d07fa07020bdc0731afa01d463a80a719fe063c05b803102f6184c30a86190cd21884317808d03820efc27b83fd083a37a20bdc3fb031e02dc018806502f608546f882bf04e6022c30f83f50cd10fee0c780b700620c8c1ff81bf0cb61964317823d1f8e18846f78067011a41b41df83fb1bd203542dd841e82f701940338215058e16dc2dc8def073237a209fc13f0dc1029e03a8c75177a01cc06680a70462367c7fc804b08b505e62dd8422814f01cc066807f00ea31d46be8bbd1b9202fc05387751bb605e401a80331b3e34fc4418ff882f302fc1ff80650646184c30c8f61027e18bc0e087011aaa037c5b6817902f6134c17c8ded03660c6242ac4c90bf91dd6387861300ca0004001825e8e1f0bec09f8fcb2056001c13340a7817e03340c5818d1ff234fc6cf8049013a09cc369407580e6372403a8cff014e35f2311c6230c4a18e4317810105ce06fa381c2fb064e0db2370c70f02f101d603a821500e61a6e0688041077101d66be8dc900ea33fc03980a7814e) (ReplayFast.packedGroup 6 0x602043c0f10596060203ac0d1008e021a039c1330276119c0b6404d83f607f416682e0801b09d40e586e4800701cc001800d009a0d0202fc0510e0d013609e80d102a21a446a0400d80ea02fc03a80b5000604f40068c4f01720f34677400d80ea0034001813d00be013403a80b5000604f4348405f811a02d409e8f51008202e402f40758006055c03a40a787e60f9c72e4075801a000c09e8075189e0234026c0a70099037626585fc814f051c3778c3e811b0544616407580e60344001813d0d2201d40a88d3680eb04f40cb80d10df60e8c02f86bf02a234f202fc15119ad01360e68c97009a0bec17680a6801b000c006815718e900360398003027a0344348800c807f0bec145400d8006054469f40038006003401f80bf190500fe006800300ea01cc01f80c71c1202e46858041179e1be201fcd811a820d940c68dab038218d47a58039843229f2006c003017e0032019c2251dfd00360018073001a313c0198b95008200e406386f91b1900e6020813f172a193c6bc8d37007e02d43328273011900ce05c8cee801b000c03a8073001a00cc02f80390206010c05a84e101b9050626581a280bf00cc02f858f0092031c37c8cac80bf012405a813f09c2017a09fc0b50d29017e02480c70de20f5c36e4033806600e405a83a300be040c06e86ff017209f467d4103820602e410c82270ef9040e05c80c71a39037605c86e8806702d403f8033018e32b406e86a70e0230fa06ec2150432089c630906f196100ce05a80410d2a02d403f87010065023602084928067010405a836508b600cc1dc82510d4e34b46b881c10c6a3d2c0ac40338d4e00ca043c251077100360018075001a0a0404340398172308a006c00d00ea07340018039046a325a01cc049016a0a0434a86a709c23592006c075039a000c05a8073001a00e404682811a8a03740638e3906ca36c410c8041039a00fc332827704e618d4050860507aa0ce4717408d80be037412f80878172344202fc0b919ad00e664b8697185900360c5800d07463fe40c682191a7900360e68039001901360e68c9700730bec136826680670634696400d831a3512001c07500e600e402f8003044a021c0068d0b0062019430a8621009900360198d41179e220c00640879b02062c006818f1a1500360198d41044a36045e780cd001a3fe404e809f1b5609cc0e4803520ce184c30a8f610c12408c0f48d5d05aa038c42a812280673604112803300ca184c7b090231aba06bc26a86d68007017c01c8d8100ea01cc70082250006342c01880650c2a18840c7804c800708940438dab1ff2062c19383ff037e000c379865a810f07248338f150409017e01c807500e6320c0bb81f91906034402a8d81010e342c046813f057e063c14a8045032e05040c481630206357470580df20461ecc7b08e0d0cae1ad402f41419b02342c0c786e0827f3604685808d01a20c8c0c781bf0cb618e47b790231aba062437f8d41038236aa046c0d1049609446d58e0f027e357413f803b0392037416d8191038218d431e81410c0a18ec312833703da023428d83bf1c0a011c1b0413f849636ac0e482511c1e408c3238f0b0a4e081a043c0870d36320a043cd8104f6320c5e7864f1b56010406882c5035e0c4404380dd04ee04fc31a4311831a1b9c6a042c599062f3c3278dab03923574142cf1d204509ee6418bcf0082034415583111fb105de0398039190601d40bb81f9843209ea0bbc0391c0201cc64180d11b0201d40bb8d0b050a36ac12581f900e600e403a8d811c020a146d58d0b01a20c8c0c783af0dfe3572142c327039208143388e9f2046357431880d105de0b6c13fc39d1a8107e60c78327075e214c6ae8189033d05de6418e0101a23604198817703f236aa0bbc32702ed09ee1b28daa8383037413b41778082072410286711d3e18c481182ef1aba0b6c043c4e11a81017e4378e08807301d40398039010e05dc02f8cef044a07020e1c0d520f9070601881cd00ca184c7e5827f04c5017e112817700be2d34309906700ca35e40198ff9110634da0bbc22502ed05ee1f58d2282ef05dc0e080ad039a05ec44541c1839a05ec131826705f2400413981c30c263d2c7c686190c5e185431086690dd209ec0188285031e116c19181c1011a0b1415f83fd049a1bc42dc86a71ae214946b941c380be019403581c3005e00dc01880331a2a335c1c68d21049a07f40158363089a17f213dc03504f6339406f836e8387419c032803119f505de112807f019a05dc3098701039a3f2c131827304ce0be430c862f1ec2017c18c835703850c660668049013a062c0df83230632220c7754177844a419c066805f00ca00bc237807f0e02116a043c039010e01cc03a8177044a33bc018834c82ef361411280cd039a0c9c77f866d0ce23c2c7d3862f0c36098c0df806504e6062c017809c810f00e403a8073010e033406a81771a2238e4018818f044a1a9c1ab888100ca35946a28e3b0c26038c0af90490cd20fa471e417d80620e441e38067204a02320bbc1cd05f6099c112817a810f00e403a822500e601d401c81cd010e05ec13382fb1a2200c403286130c2a18647a586690c4218bc7c6818f011a07041df84f707fa38e421085b90b7639042928e3e810f01cc03a803902fa05dc1ab80871a890d5e019834d97fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe041c6838b1cad14fe1be8ca880f301e42c743c5995a0f14612453b86fe328a1cbc53f0b9a14ea0bcc7630e7a05e41cb855f08db1db43b54397872e11b438784950ece1d8a387c71b0ebe1a5e176873a88db11b41cb81790e1e123c24c871f0d2e1cbc2ac87488e1f05e438785ef0eb61cb43b1470f88da1c6c2368179072e1c3c394801f001e0d8c0588055092a1d3c2ac87950f4a1f1c20183530f3e16142fe84bf09de0e1c653474f872e12543a7878f0f860dac3d5474f8e1e1d443ca82770af61d3a3a8c397092a1c3c3bd82770ea615ec1b587508ea715ec3a94729872e1ca43c687bf092a15643d4836b0f791c3e0bc870f0ae61eea387c4090e1d1dee3e6836b0f591dde1c3805506f630aa3bac05700aa1d5a236c763072e11b424787678e7a05e43b584090ed21ddc2ac836b0ee111b623687668edb10243bb4767803e003c1b187670eda015c02a876306a61d860a38c3c88db11b40bc4747803e003c1b1473d8e5e1d8a396c0550e591cbe0bc80550bde1d6c396c387070a3302385c5e70bdd1a5e39484090e5d0e5e1cb817900aa1c2c65e846d870e1d8a1cbc0570e5a0e5c3a3870b08da1d1423f8740872f05e438585f100ae11b42f285f50abe16843b486970e7a0e5c3ca87910b0e1e5a396c17900b2015c385846d0ec20e0c3968d588ec3015c23682250d2e0e0c3c4442b8bce015c21584708eb702c42f384f28d2f015c02a8cbd08ba31120bcc69700ae0154385846d02f232f4622845d0ed105e634b81790be11cf602b8e6908ba35da396c45d0f1105e634b870b0bca17d40bc873b0abe1cb43b841798156016411282371bea05e46ea470b81620d0427946978d2e1cf4385475782ae05440a38c268e7b02c439e84f08e4317dc05587208e7b17dc05587210e711c8e22485fc8e171c8c02a85a90d2e02ac3ab805700aa1c2a391c697027a12742f385ef0e4602ac39c84230b76157c19a873d044a015c02a8735828e3112391c05900ae015463d814b1ab11c5e38b8df90a4637ea38bc5270a5239aa385cd75029632da34bc697092a1c6a34bc70b0e6a02c402c805509e61cb42af86971bea31ec2dd8dd5046e1c8a34bc7350e1602c4279872d0abe1d6c34b85bb0a3e1d2424c87168eb7015465b82250e451cb628f80ab00b2108c2d08df50a52399a385c7350e161cb42ac87368e171cd40558499092a1d6c211870a8eb715643b847358e36125475987350ee11b8630186a18d421c3215fc287057d1b7636e86e08eaf215420e4755897a17f23a4c72d0e3e0dac392473f8e361cec17587568e7b1d1c0de873e8e73015c02a8157028e310239bc72f0ae61caa39ac7630e670dac3b447238e8a0dac3a047219d72107238bc01f001e0d8c02a87170e421e8c3e1874906a6087c1128c8a8e430154294836b0e8a087c1128c928e2f01543a08791043e08942948c928e231e54387c5730f1d1c2e02a801f001e1d8c3b487670e160dac3b8855d0e761db41b1822506a6328a385c76300b2015400f800f18ee0e041b18de48d2f02ac34b470784a201f2357c6190d5e0e1c54547038982069a37fc1c9040d1bee265844e8df3011c76f46f7867e0ed2379c1db04191bc6192823905511ba6250817e8dcf039c00a82cd02351b962b7856d15950d1e1a383b68dc31c4439180ff0e311b7636e873501fa1ce236ec0fb01f21d6a36bc059041e008c05946d38bf217f2305c59d0c15128e26b84a28d9707cc14746c5893217c235fc5dd05bd1ad636086cb08c91aa607d843e828301fc04081408d371a6c67383c119c51a6e1e183c51ad51a5e2da84228d2b1574109467d815e19ee19083308ccf12441a046658ca210f21efc4cd07bd193e03f80810c9d198605780850cb30c8403d464f898e068a25bc085010212f425b443f884a11f421f44b7885a12da323c03100c914ae29585de8c831dec18687608c7b18f42b9856d0fa118f63e2856b0f9118960f982948c47188c312463986ca0cd2252c4d7094918d66c3818f1a2518a60c9818d19e11896699819319d5188e0c6818f19a5188601080af02663b0c09d461f89ae1dfa30ac1d7041d0d460e7823f041d077e47f88f906a223b20eec1dd03be177a10dc1cf0486083a0b9c0df02e507a610d81c903d1181608882e48b230a1c2b2c1d104dd14962928c91044a375a292c239043e08dc63e44e187860f0466a413f827e0dc20bdc17b1a520fc468e417b87ca05ea26cc04f0241022e812808a89ab036c06f8cc884c703c476741cb839609d4131449387ea148c1b9446f8b5a0aa222dc1a901d604ea210cf710259028606680a087ab0f5419a43fd893617d21ebc5070a16131420f43d58d6a14321e6c42508f210fa1d7c425075d0eee32e870c875f11e4802843f0d8a1c2a1d2c4c70a0d0e8e08782e0873b1744170436f898617f21b6c4c3089d04960728180823f0494009811e86cf17dc1aec4c10bf90d5e216844e869b0d7400b83668683179c2f843198b9e17c2188c2cb06110b162168454851717dc2fe428185960b8a13fc6c309b609f636d84fe84f70ae419a427785660cd2136c2cb0609097e155832e84971064059423587e219a2101c07f034507e625f84b68383300c74e833f1d250646194830e82ef0ca44b08203061d056626381a6827f159403341038082027a046c1a901d6) (ReplayFast.packedGroup 6 0x10323d6c93f05bd1d76532802d020a0b821f7c3ef07d20fdc73047459126264c17389d289cf0324273437187da0cf41b8435d818201a2091c76b02f22bbc5688acf0bde0d740bc87a70ed61d7457d812315f20bac3a287210abe2c0c3d6412389ba006c007812286bb1dd41ae4acf8ed62b3c0bc4b0388121ce21aec17916022bec58184dd0036003c3d3812389320d740914b039602015c02a816496031dac57c817895fb136c0bc4afb95a217c23d7c3811ca91e9e3b587af09b6135c3d34af98e62136c3924aef8f12136c3cb4ad18bce2b42570c4dd0bf92b463b581790ed22b3e26d8778888303fc2204a7383661b4c19045f38bce17ca378c4d114e50f8604d83e086af12f41ab46af92c2183c378413f828a1abc1c38e9f16da0024000813e959b0abc0f9825a8be712442f94ac983e60b7a55ec2cf05c12aee0f981d49573168c2de4ab784e20a52101c08104052ad62c78ca506fe32fa54fc5cf0ba203d254cc3270656385250eca1d033d2a5e29a85de8fff0c343ff44d9834e068c07284d8952b02ac20e4a93834e068c0848a928c073f942b345c78b8e180a367c5e90d9d2a4e040802c951b020404183088b87168c2e14a75810a29d2545c10f034d2a260d9830685fb0c3417e4a878ace3f9403d44b58bfa407c0d1426184c212d253dc0ad083929e60d480eb026529de0d58ece94eb0cfc0164a7387de029a538c02b004e3c7c537cb6700f50d161a283b494db1154535c5dd05c123ce05684f482e711840b948ed91da0ebc4794a69861a26aa45ec8bd117d299e084802c94cb0b34167802c8f8306c40b547b788c2311a3d7c7c10f6e134c3d74a6382c6067a1efc09b07bd26ee08782e4935f0c344d74865937620e426f8832890321942404841908220de26988369207136c26b890294bf0cac1938e168a4b149411e8239044e31ba474c82d116522ee07380e90bbd0f8626683e0912722ec44988e894bb135c3ca41c183823a6252dcd6b070e30f252cc0ad063d295e2e885f094ab096434f82549493292416f4a53893617c2528c4c70da5293e2f485df0f0b14443c24a4d86b21152525c05306c21b3601581fc88cb1b3423246018d861802524c1ef03ea00b2523c0c90b5a3ed23a8c48f0be5025e04b875092e725cc2b585710ada25d234ac2530d2a096a4ddc4d709b620c2416c9bb05d20b9c3f146b5914e248a245c1a1034601240904489884a1ad2240c48b153e120440d447d89122a9c23e881e8e1303bc09b46018db61c24300448988f61224419448b88fe122c4164a45890a09fc7574a438bde17d42f3849c8f2b0d3c20184851d7a1cea300c5e309b61802252c427094905360a687949483108c1f14a1d88b605924f8c4f909fa3912169ce4309f63922168c2d105a600b24dec08100fe06924ddc80105d622fa4dcc80d05d22722253c16f094d25ee2ae8e968947109c251497392f615dc2b9897292f72c4c2bd897a9363130c36949ad9ca60e0465b49a79456134c50a499f8092033404e46e3897a10b4029804f08a9199633286e29287066c14a46018c02250c27f497d890a0d4c21e496d962a15e45684969898a1b4a4b3c56d0ade2b324b2c63f0d61257626d8600911b0ae4197465d8cba194421284db1119254624a85e70be51f6e07e87da9293104c2de494387f225062bf85bc927f17442f7493d8abe17ba491c923127a15ec2bc8950927b25cc2be8ac8927712ec2fe49238ade15b42b8894e819f033c04f4921855e171248cc5e50a8123fe2f4854091f300a400b812091e3005c0ff48e785560a5a46bcabd0ae62ad2453c4cd0da522962f085870c0122862b689a0913f0aac19a489981aa0b1a44bc31f060d224e17388d49123160c2c58ab8911f1794106854090cb121c432488d887a0dec27f46cf886e177a251c4a30d9e10f2445c56d1315221e3d4816a91070c34532488186a63aba3c7c78f157921be0eb827090d303940914865890a11e440e428b897e0a2a42fc85f133e15ac4d0485f8ae615b44d34073836201ca1d3c0c3074d1abe06186ae90b708947f9446f819211ba3e8c0c51e991f3606986908a770e3429d41e9806a07a20bec0bd02f91a0e06386828f9303147b1433b87ca0cea3bdc1ad0ef51cbe0d6872e8cb317dc2fc818700523c8c74e81ab00f513762fc80b1003e17dc74e86588857123c215404180821372330c5f90cc11f1e02983608f8b14a4549443f81fa10fa3e1c55d1d651efe0e7820e8f7b030454940db8296036c094822511191eee16583068f6708fc77147a9827209e40b647a584ea09923d1c1b309e11b9637287a30aea15cc56447a38dca2c4c2bc8ace8dcb15ac372479582ae310c0a18c3082ab130c228414d82ae05340aa8c268f231e3c52e8aba8f1f161c2c18ab686ab0c241438eaa82070d541a988ea811700c404540cb8196040a3c6c1d103f91e16289802c86770cec1e083a88eff0c24190408b816e022c032477d82ae02fc032477b895e13c23b6c1cf0425076e0ed820e8ecf415c0bf475b808e3d42383c0d10e0d1d4e29482068ea313340d3470f80ae1c3c1c083871ad51d3e26484548e7b0dec65b473b884e10f2397c4af0305141628285fc8e5b064c0c68cf28e531184095470f80ae015461e861186f6310229dc3850a75103e308840e8b9b17742e884748b1f)) (q (ReplayFast.packedGroup 6 0x332a206c05511090ea61c3838b19b2140c66d418185f2062c0c043698a0613ca19dcf7319ad0a9e1f280c706760dec4b28cd519ba011c03a8cd10c1a19a481b8f950cae1a0474283690dee102419582a9054e087c1158273199a139c665433b818e0f9419d8cd1075218321b8ccdb02c2412219dc37119ba01d42708cd501a20944063833d07ca192c1b986ab1f2a3a1435e833b0816103424f84f70b4a0b1c3d183308c970fe41cd807507ba138406882510a3e3df41dc88eb1996005410c820f19990dc603a84e1018e0f9427d840b0d7a3e541b8846108b2331c66d81610e0d0ea61f2833d1f2a0dcc28f80c70752337433486b90d0616942d684ef8b4233821d4c3e5067a3e541b9851f06e2115c0638669206e195c3408e850dfe332c7528f7d0dee02b427b832b0c9613bc666849f043e0ea420382a88dff0f9406386690d020cf47ca83730a3e0cac1158b2305521bfc670436987ca1a047528ccb0f8e0da427b86f900fa3354056837b06760dc424f87828f8f3a9466583e50d721a041b486f919aa13841bd840a86d3085412483690f8d259606383e70cd213ec1bd8cd5070a337c03a8cd1008e031c1f386570d021bdc76f8ea5042a09241b48ccb0f8f333467081c90656421c154879b8a3e1bfe2d285a08def04f4375c32b03891a2e663816119b51856668822d01920f242d68615054a09d4667466f8276331a325c1cf0482083a31fc0070409164e10b852f0a521ac478586fe8aa7030c03443ad8aa60dca1b4c369075a306219bc387066e19fa2a9c9650aa515be23384f288df3b6c66742098446085c1108cdf19963064104861719b1082610f8529065611bc75182088aaf3fbc66f4411a01e331a19bc33d19ae0ce466a8009066e16b406483e70c6641b44b0879b0c86192c7449053077e104427b856f0b26147c2948ccd0aae337437b877b093e33243e3817f19960be40e58ccf04d218541398215148d155e2d68682892708e42d680c909260a9429183e70aae1bac57c45578b5a032424982a50a460e14337857b0aa5139e12083a089270e141f386850d163e54321849309ce0cdc19e83bf076e335a1e4ccd10b5a08540648387075a337c1e486b10c36124c00280688793148c31f8556875b032410a83870f8a33342d683e70486332c01a80690c3618743078643054a15f427343698b5a08540648249049e333466585290dfe3f3c34283ac83f306bc0fc81390266119c0098cdb07060e2c66c8e7b183107e60b781af00ae07e460c816119b60e0c1be838919b2335466f80d30c2e3b5403a8edb199608541248cd1199e09d466680c50fa23e341b4868083f306bc02d838b07020e1c66d8cd519b2119c281807309de004c01480ef06c20f240fc4b8387ce0fd466c8ce10d660d1c20b859e9703337c3b280b28a5f14a419c83f506f114ae297852a96ff2dfc65283871ca12dfe1bd838119692dee027811c96f31fd45bbc57d104d1fc62bc87f096eb272c18689b4936f273418689b68fff1ffc40b4b73817e3f125b8c14502592dbe1f9817296d711740964b6987ce13f41c184108d770fdc33443ab878210342b486bb1d0a0eaa3f0c22500d510361e0840c8fa71f843f480ff0fa52d9630a829496770cfc1b149b39366369c11e8c58936708c41198c7c90a70c240d583048fff1ffc40047e5837a1f923f5c30d136506f63f581bd0372214a3f5c8e1036e21723f2c7eb0fca06ec3e9460181e2060221ec4250c0210f2549c38706f632a24dec49b092a13b2396c01500560d8a312c117099626f225bc07f01061892012c72d1675006625b801900fe009401080110046047409084c1152509862fb80af010a02041304b63862219f23b9c5d10bb614da3b7c33505561ad433e47658a8617bc2f2876f0ee615143b2439d873a17ba189c0a906252d86665851b19a91ade05486b696bf31b42b48c7e8623020c0408310964f0a548058eda896300a421c81f9164e12c25aeca0d0ae6284a5adca2316b315cc5144b578af624725aac2ab00812d4e1448fd896a313ec0e24b4f8ae6262a43ec05310fa0d8a432c21304a52106432884110892c8e0648b22855b0ab414b4b4d8de615020ecc20d03b20b7a3fbc0150fed2d2e16682de951306b4544434588660d123aac3e707ea370a23cc5f70ea9119621285e3200a136c23c846494df29bc19f807a969301442274b47899611525a2c193031a33a2137c27305f209ba3e2c3f50f892d0e063863296832d0411c8233044e36725a0cb41043208ac6eb4b419b5e087c6d34ae98abe17d2441ca8511062ba259fc18d032633b20f1c1e319992cee66d818f1a752ce60c78d3483c7063c69841e183c6262c0f0893083c707940f1891c8f2715a43c94659806a196211dc23b00d52cde01a8066966b051c0ab815b18850da61b486689667009c08d4b3187160e346a74b2f893e060a32cc22d00c90c5632c8314965b18bc0e24b2b8062019a594c0ad083d2c860098b20964f06b40c04b25836204e2591cef908dd2c860148360963f034419a4aed95da04a24f8c0d300f90b4e4f882d2963b075c106494781c6251c09947d785b605440c987d69633010c090414f827204dc056814e96073e641b98afb8016421a57cc5770ae2164a49fc07704a5224e0718136845f06bc09c420180a608bc100440d87ca) (ReplayFast.packedGroup 6 0x33641f380c7000e118466e81ad09aa18347b48fcf027a051460c80c1199a02b434f807d1996085453e40078256336406383e7000e334c0d5839f1991001e0958cd907ce031c09f8c19025a336c0608ccd015a001c2938cdf1efa0384665412d825633641c183e7018e13f409686490c86102c2ba8b688257030466681dd19be089c095412d82922daa095c12d048233440958c19018233341b28a7d199504b63388e9f025e331c0a3828519ba1184096412f83ba337c0608ccd035e334c0b88cdb0a4e04ba0b8c0c1199a06bc66981a9199204ac60c824119a20d9466581c90ce241c4336860903ba337c05681610d123d44193817116c20054017830f199e09bc0f5412f8ce218c433a812b183204bc344813d075904be0958c19048233441b2864503ba04bc66f4241818a077466f80c1199a088c0568241084613dc12a813d04ca334c19481c50cb619ac17a4265827a13dc06281af0356331c26a832b15d9095605680c1199a077466f8223025630643448f510d3e2d8400a802f1996072429382070cda18240f5827304ea09ac66742418b4a0304666812b1832077466f822304ca090414c825484cb03140608ccd015a1a7c09e832b05521a143438f6f1f9e18bc0e2828519ba13e466d8161198e18fc0944241818233340ee8cdf044604ac60c80ad1daa18dc66a8b6106fe23d20eecb3d0482334406281dc848302b42dd84231cea2ca20eec12b1832185c6658241028e331c0d881dd19ba3f3c1324241864a33741f98240864b0c940d88cc6864b06b466490231e360304666812b09c23062120c12b1832185c66589611e1607760608039199904ae0958cd30356332405f81b319ba06bc66381dd16dd04ae0958cdf015a090466381b119ba02fc0ab832519a216ec19384e50cae071427b8422864b055c1208cc7017e06c466e812b19be030466680ad04420ca419281c509ee108c2d285b50f92338435d8680864b090466380bf036233742728656848303042c68ccc825702fc09580c1199a08a4293838d160507760d7851683af0774138412b8182333411480a50256071e1f98cdc8257030466681b11fe6331a060c0c10256071c60c8249048a051c66f8cd1198e03140d781b119a633740eb8cd907d216cc35741d78256071c60c82410492030409e868919aa051c66381af19a6138c66541c782ae030609581c719a2091c1228cdf1832075c28d80c119a6337430c8fc70c5e02fc19381c5040a13dc66c823f0b7233841fb860c847f02b421141c7818a071a0ebc23f1ec20c920e3c32b047e3d8409581c70d0a1a1c7e3862f018230641248cdf038a13dc056832519a60a1466e84fb03ae0ecc66c4285836206b466384d50251075e1f986ae838f075c60c80c11f8e08fc7b0812b064a334c0e3824319be146c66e826587e618320e3cc19047e1a640e38cca83af08fc7b0812b050a09046658269199e075c1928cd304ca09cc1354325835e06ac0d98cc709aa1ca466e423f8256184c32b8681018230641228cd1065603140e284f7047d09a613a87d0847f0a14095824919be0914668832b018a0aa405685a50b661af2097ccd516c204ba060c12b047e337c123824319a2332c0608658847f04ac142826919a208fc66580350ef909a6060823b871a08ea0e3c0c1064a41cc187827304ea333c17c8268825704ac2358c188257055c1b4812b017e06c466e81a9199206bc6698285015a0194309861b1f8e3f2c307820d163a071c0e78ccf19961e94306902119a20fdc1f48273058633842dc8cd8875b0c9c17a4369806a3b8c665412b88d6331c60c8285017e05142908ce1041a073c0eb8ccb199e00d403286130c363d84307812b19a60eb43d283fa825706ac1b484d50255148660c8145017e0fd429080011ed114860ab8285017e3c0a235c0ad08d50a1610a820d002a02b41dc8c19041a073c142451b836206cc1d68cc687f7337c1fd8cd08a2f052c663449388c20dda231ccdf19a216ac0628f8e87f702b42988b6507f50eb660c823d183202fc1d68ccb006a1a940328cc90c2606b47b08cdd08c22dc222fcc1919a60ca405f83ad199641cc1398275199e075c13543ad824e334c3d98cd1065a0594194880080b7331c02d8369839e332c22b8023003a118422e8cdd19b61acc0d986ab06d2035a1c9c1af02750a9e1068027026d0a161188cca840b030c0ab8b50837f14c42d04195848a0924668849319bd03861428cd907ce031c1028ccd01c20854119822b19be334403a80d10772335400a833906f6083c28f837320822d0a070c3e7018e0c9c83680c707ce051c74f862f025a04a481181bf08c2118c22f80d90012038426a818b19ba1cbc0ca8cd70caa0a9c3398cdf0a42145c2d78385075908160e482191e0e0812142c147072633340e48219040a0a143388cc91d3e04b422b846119ba06b41b4439386160e4c66a8ed5048a0924668832d19be08541938147139626fc2a687c905ea18c4343439381a60c9c185839289c70c9c1858cdf04660dfc28d88f514fe0914196439389c63344196822b117e26fc124837f19bd04be1c98554800f18340978fcf000e082a35ec42319b11ae605a86688d57035466c83e701a230640a280d519b202d41c38ef5166d19be22b84610cdd1a0e1c68cde8c970fa45f344e790b63332270c6170072))) (q (q (ReplayFast.packedGroup 6 0x104460c40ef8bfa036620f84c50845029660c80a501de03d400387b501b103d6042836881df016427340d9983233440778ccd039a30640778ccd01ea03643bd836881b3001c26a8cc91112036207acc19028a049c00385031776092c66d81670b4214d42988b3107da117440e8cd7068a11c2077c0a510b5036627987a308ae127c3b38b6c8013001c010801b0052002466481c707e60fb41f38cdd19ae336425783b517761dea031c529041200fe7cc8afb06f1002601f8cc7001233340fc8cd1032a031428f806319ba11841f981730c6604f4820837900160ce48438cd5042a088437c8c1880c704a46698021003606540318ce1001200fc0b78a9f01b20fb41f38cd719b22e0c7f7853c81b304a4669802103f2334400d8007018a02cc01f816f01b200a400990371e820c8417c82d102fe03d424f80ee825307e40948cd083f30024666803f198e00840038325081a07ae42d8c18832b018c2d18ce0825303140048ccd004e04a410e8177199e0be41384129807e331c00d8021000e0f9c0598cd901a6403c60c4063864a0fd401f8cc70c6641044b08f0b0012333429480d91ed23dac10582090016072466883731996018c14740098012009c10940ef886e23ca004c027041a0024668816f064a00fc663812919c203bc0f583f5048630643348ccb0c26052c32c4129832a3364192803f198e036400d8021000e14c466f80b30476034c3098c191ec204a20cac215001233440fc83250a3e00fc66383e7032a25843198ce10c1e41042988cdf070a16cc24982a919ba0c8c7624009864a009c1028cd9041a1ecc0ca8245199633840048c18840b006c01080070f6907e601f8cc70036008400381c707ce02cc66c80d501a633440e6cc19028a117a0e3c03f064a331c06c906d1d3e09aa077ca9f0ee614dc2ec80f481d7088457f8264807f03bc67083f501d63324010801b000e02cc05a906d1d12071c66b803f19a60364014832105f20bd20e3c0ef19c208146668529038d03be01f8cd301de03ac01485a30a3e071c66b83471d3a12a453941c7838e008400d8007016602d401f8cd3040a33340758cc901b20fb40e68cdd12c22c0c78581f8839b41b4744832105f21ba20e3c021000e081466681c719c20824668840d0399071e07680ef00422cf41028ccd038e337c29585a10b6e087c66841cd844a306201fc35d1d12099c19280eb19920c2c1028ccd01de03b40108027167a00fc28f852b19be071c19d80d900520bec847817f07da127c74e8cd6838f001c111822919a2103460c403f84ce0c940758cc9040a333407680ef0042006c00380b3038e2584829830b004e09bc66781cd204215c401f43479d3a0edc25f84b2838f071c0038b3d07ce33641a3836987da335a1a3c5a1082e10641a385df08d213ca1aec32520da0f9c076826701d6081466683250042006c00380b30d0e19c4185802719b21ed40698cd118320ca411082a90b4a168428f8f8d067709bc667432580360084003859684cf006c01080070b2e099a147c3651831099e67080eb19920c2c1028ccd01da0364014802704de333c0e682fb051e099c2b48cd707ea41b474482f582fe0aee24f8e9c851f3e9c1fa903684df0c1c138419587ea08540ca8c1907920e1c12386070a46337a0f5cce107ea08540f5824908c5081659e80ef01da009c109820519c2083400d8021000e02cc1378c19032a034c66c426f8042006c00380b3016a2cf407780ed004e084c1028ce107ea083410a851f04de181c781838d006a337c142c243199509be59e820519c20fd428f8007027a04e42f485df0a5a239466f4129829604a2135c147025108ee66c80d501a6334460c8145047508162998a96801300d410a80c7000e091c66f8765073201a42c486130c320aec15b8f391ec218bc0ab8205198e04a4004826b0b4108160ab80c7000e29646698327040a0e9c0e28cdd19b613dc2b7426b8a3e19fa134c38700cd0996110835c84ab33340e487530ce219d47e78f0b1d3e410412a826519ba1164230868a84cb33340e487531f9e0fd409e812d19b2031c306425587ea14a409e852f06f20ddc66a8009008e095466e812d19b2031c4b04255827a1ca43068cc7016a03140b083b919a2336c128838919bd090606a8251000e1b7a0f5c251048a0e5a0eec0070a3e077466682470dad077628f852909dd074600382510d6e10320b8c0850293001c059412d81a604b466d85030846052430b85bb1996334411585bb19a203142da8ce107ea185c66585a501a601540038edb199e09d47da414981a604c602a8007170104b60698055000e2e040698055000e04b466882510d9104b630b8ccb01a603140968ed5042a0924666832b026233842da842314fa13dc59686708263072402a80070ea63f3c342812f84d211ba096c0d300aa001c19d8cd506fa031414c86171996034c02a8007045604b476d8249199e0a3c13a88aa825b0fb46668f0714f904ae0638f6881830744143826a800f0304666812b19b2031c0968c19070e0f9c575852919c204ac66c8007198e031c0d88cdd025a30641c3879b0c9504b60958cd9000e331c06383e70c1a3e54056812d02c23d44023814f19aa115c1bd86ac825b04ac66c8007198e06c466e84fb19b6142c070838308b2207c0988aa681c3056c66d40078256) (ReplayFast.packedGroup 6 0x38406b41618346069c7eb85fc828b05141ff415b99460f0c65041318d3635a2081c103026223f20a9c80305da26fa01ec031007600f462f413f802a009c08e413183be040c1a788f4825f014415141038206077a096c3e3097e3a741ee412981ca060a067c049019d03d6167813681d713244b684c912cd039e4d789c481c3089c4d940d79366089410c8c68816b172c2fe40a5804e004c0fe409f808a3b7a041ca6505c501ce1ad874e80d700a400b811a80d301a46978153188101a60a1814b185d018e2d385b10b5e38b202ec1570e69016e06a8422807f288c01cc57b125d002e0fb811905c5002616f82e501ce01240ce809f09920472003c4a10f6100160d5819e800300040058cc700720f9c1fa83f319b233840528cdc8003000401f8ccd000e08540058cc7000a02d401c8c19041a3b8c665822d19a2035466c805b027d001e0058cc7007230640a5803f199a001c6688005016a00e460c8f03005e00dc01a800919a900fe0058cc7000a02d401c81ea800f001406a8cd9016a00e460c86690c260e1c03540018016331c00280b5007230640038cd101aa33640a28000800f00e460c8007045a088401f8ccb039e3332003c005016a00e460c800b198e334c3068fcf1ede19a432b861300c6333478c80eb000e01740b040638072306400280b50cd2184c0318cd500d200bc01a80099996073c00280ab007230640048213041a147c53a8cd7048641d466f40698016331c01c8c19000a02d47ad40638072306401b8172807f00e460c82150442083466640078016331c00280b500723064004800719b203546688a9b065205dc664818116e500063348f690c260004134400b807230640ab80050016035466c817f08ae02d401c8c19070e0f9c5c2400b99a201a46668039183208840bf8457007e184c79c8f4b00e6020c031820700160dd2041c03901ae0012039c03f0c2605fc01c8c190716336c2338072807f00e460c8cd100d23334110817f08ae001405a803f19ba119c66d838b02b601aa01fc039183208841f98005016a00e460c803f00c633641c3874c80d300240038133027a334400280b50072306403486130cb2332c0e7820d042a090c341806a80d301a4039ccdd07e61ae400240698072002403940339e9600ca002c009000e03840b7800480c714a407a400581c2015c00283ed02e2335a002c06919b2020c0028ccd0072306411080c5007e018c07ac5270aae3382070c083000a333401c80f480d3020c0028ccd0072306411080c5070e0f9c3068b7d1f9e2bfa006c4ab0305001602c8083007230640038f7319ae08dc0028cd900b2020c00380e119ba3b6c0598ccf0eca155c6708569001a1d942ab8ce119be020c01c8c1908460ea403482850e8500363b28cdf199e03142d2800d1996090c3a540e1800a33640418039183203841c68cdf0aae338419e83ed018a0024003860d1f2a04a433783788253031401c8c19046a184c28f821b1996055c32c40e187da016404180c5007230640708cdf0c0e2df428f80350436332a002c059000e2e04041829900723064094851f0a6233841e485ad025a08dc0628039183205840178005006a19fc66586b1039e183c0fe8273054904b601c8c190c263ce419b412981060a6410d8ccb00723064116803502c2186c307861519c203140df85a5025a17fc667408399a204bc66f8b3d010616ec07740838262001c66c81c719ae04a466780831db616246668039183241fc820861d070e031c3ba87e08253071c66b8039183233641c3812f19be001c0e58ccd048e04a42c4879319c1072e0988039183241fc3588f0b044a3e320e3ccd9000e02142c48ccd02620f9c01c8c19070e031c575419589860d320b9c0390efa30620b0c3870aa504c60988ccd025e337c0b0812f03ba337a0b3c5b7058d05862db852919c1052631d861a8263147c0978cdf048e001c36b412f81c200e460c838d0ec503863b281488073038401c8cdf01a2334411c80d319b2034466880b50072337c1f386690b663bda096c27505490386098803981c2331c0968cd9018e04bc10a82510492093c6688ccd1996051c19580390ce23f3c785862f0d0a072c154840112c104be0708cc7028e04bc0968cd9018e065466883e70c1a3e540b981610fce059c7528ccd042e332a0b0c19519a20384663812d19b2031c1f386690cae04bc2308cdd08ae001c0b04173825a336406383e701c2331c0ca8cd10cd2195c2308cdd08ae001c1bd8cd50df2058637b84f709e504be0708cc7025a336406383e7084104b6096824119a104b606285430aae33840708cc7028e04b466e83f7038e118400a80471f3233542978339199a0de4124851f041d03862a1817f08ae05cc66c86170aae332c67080e119b6058438389f10d1233441248cd50b263332070c17319b205fc06980e119ba185c6658055000e056c27c824119a208ac0e5865f0c1e04ba0e5c0c50dd5071e2a1855719c2185c66580d31ea20ee410a824904a90386096846701c105ce0b981d119a1065635b8007081905fe0048007027505ce19583e702e6031c00480070cd2195c0e2813d026505ce00484fb09fa0dc466e416f88ae04ea0b3c3e70df23b7c66a801506f60ce4107851f06e501a601a80c50f8a01a4666861300b23f2c00381cb08dd04a629886d681eb)) (q (ReplayFast.packedGroup 6 0x7d40f7801e8903099c19881b308e911f616f82e5022a0d7200fc35d003e0b82239c473126215b449a44738ae215ec51741778596075423981771d5511ce16581d51d520c12238c2df05c202945bd4397859a0e5a237c02906e511b61ae846b84ca0b82234c5d70201119e45d811c88c7012c02781a688c302b4161445f8fce04c4475445989d2142221bc4d3161110b628a88ba885715b442644218b46252220cc57b0ada25e2208c02b002e07f2206c16902d6010c73f440b815a13ca1fbc4010059099608c83f6812b004c04a826488032d2422843fb81ca061a1fbc10b00590fd62bb897082b7056c16f43f3886a0dda1f5c5f712750fa64f083e18ada277a134c27b021e0b9413b826902d90f262bc89d4878f077426b84df154d0e962628b288307193c0c183a481c7133407143c5937e29a44f243c388920b821e0c2b7016504c6098814b0037006c1e283c1078e308a1d9c2eb13050ec64c182e910050eb60d78474875317642a043a7835606821cfc1210fb50e5e09f82e283a3277c2b989e2801f003c0e84183801e060a041c00f01050de6007878486ef003c5274373801e1d721b4c00f14e90d760078a6485b7003c76d41a5801e1aca0bcc00f1d61056e00784728167003c059402d801e00b20a1c00f1ce5048e2bc8818824303fc07d87fc81df08dc63940e381360f840d2839b094d02c604d82948157396472784a11b1501660078a4880af0d64766405581a201f200fc00f022a299a00ec0e30269006e0ad8c20801f003c00e82e5003e05cc24b836906b9003e00f8667003e137400d800f06d2016402a84970156140c09087470766040436e4055803e0da438d805700aa2cd202cc01f0162003c00d836900b20e9408d805700aa05342f2874880b3007c1b4801d00b201542f582570e7d02c600f8369003a016402a801b001e17c424b81210eea1c6439280b101de1c541d68c3305b6319a077c01f06d21f0c3a440b1803e0da426e873109be24ec39340ab803e0da41bb401f82f2134400e801f05be0ea41d8401f95a217bc055801f0036003c058855f0846048c2158ec302420d8c3b183b30e1e050c38d40b1872e048a00ec0b1003a199c3b4401d81de02c41f5801b001e05e42688379073e1d1c1d383a905c204741e1870f003a0f240a383730e550f2607783eb003602c41bc839f001e05e42688747074e0ea4170811d09ba39da1adceef0ac100761f580b106f20e7c007835b0e8e0e9c2f3801d127a09dc0fe43c389ba39dc54a43a782f2015424e81cf0e421e9a1cfc42b07860f24392437982f213443b580b100ae1e242f3847508661e2c26b879681df1d8c1f580b10ed2199c215800f003604843a380ab073e108c38783b302861cda058c05701de015459a80ef0162115c24b876b02f20f0c1e48aee81df115c1f58b01016213741b740b1959e03bc1ad83eb01620fa419882cb064103be22b83eb02460fcc07784dd020103be3a3800f07d6006c09084dd01561b741d983a706f203ba1f9c45706ef048c38f875905d61d041bb871087e30e046f243eb86d205e43b58ec30f4e0fac26d87cb0af20a2c3d043eb9d860da40bc87a70f5615e4145879887d30b8457084c306b9051601a814487ab055c62343c980ae015459a87750896051c38743c389ba215454a437386e615e43cf43b380aa1ddc6a38381185d0ec61ad80b10246075433d43ad846208946d243a980ae17321d3c00f003a07fa1cfcad1024624f41cbcec30e7d0de613d835a86d3126c1b4437786b602ac02c8ae90572157c24d8a5486eb17740aa42c5897a0b121b9c5730aea1e721b8c11714d62d1a1adc77906b60dc424a849b0ed22bf43b5437186b60da602b805502d50d6e3b1835b0ebe1c6c34b855f0aba0da43b886670e650da638d87630156108c236873886bb137400d800f020204721adc7630bde17942f387330ee10d1610f8c5c867b055c3b0433b92ea15f4565420b84161ebc65c433780a60132194c36502c90c966e682251911044e08985d10d890c762b8894a8603063c0c680008113022400042fd87d60fdc1f88e5c85eb02bc188831c85a30c9c1958d5e82631a6c0988ce5078e35b2154c2310ef90a963db8cc0853307cc172428f83560c043004285870e1ef213ac9dd144a0dac505424b8a1e0794125426f89ae134c555426b9cb6381c2b48e4e84d301140264267835e0cc481441a98352067a132c19f034e130453b41a98e0606a212ac02916cd092e2a3851c849315cc4ff42458daa194c331870d048902de05b8646848b171c17e424380ee1be44f883e28483104c2e2423b946208d62b68a3a845b209c2b9882a84532dd451940ed81da0e4a0ebc5d10bae17740eb40f181e2061a111cac50af22b9210ec21d158e100c578421d89b6100c561421b88f6197210bc5e312b9082e1c28a9284130ec425840b5898a02d2103c1630d2108162648a4c83f301fc74341eb816e2caa0efc2b3052105760ae8946835306a478041dd954a2abc26d8aac83a3013c76341ad898a1432006c1ad01ca066400641cf96fe0e2c1c1837d1945073626d86e08397179c3a841c7856e0cd20dfc1750949060e26383d5066106062fb842d0dc61ee20bfc48108fa2a84417848315a505de0d5831e82e7295c16f4171892e17d20b7c30d2009038682181fa81af) (q (ReplayFast.packedGroup 6 0x17a2074c1f70bd61584771833101d20d8c1a184e481d303cc0fb80e905963afc08e80e50b1904964248579105103a6079803d0ac23b8c0fb84fd066a3fe40748757102503a6079812509fa00f424e811d005203a4190859f036624641a385d31cea1414409813113e503ce07982e501ee00f4094849b02b70cc4185854c82530cc4185803d093603dc23b83cd0ae609f458241058d9a0d8a079c03d11ae04141a680f3007a126c2f7828b1dc626f42e585d10bfa0b841e980f702be0cc418583cd0ae6149c57185510b4e0a92079c1050b6600f42b0834d06c600ac01481fd01e60a2c09485d705ba09c4194829282530d8c19f849b0bca0a8c16489bd0cee29842d44105820a00f424d85ef0ba20b8407b8331066a0c2c094820b0a9904164b9856109f203ce2f281f70bf23afc18882cb020a0cc40ad83790bbe0cd418b843901e60d5227ccee3093615542fb85fb0662243427c8ff900f216b61f18c028aab158477181f70aa916ae2508a6086530cc41c983288aab17942aa82e10bb613922aac10506620cd4190859f0aaa02bc1bc458f9cea0d322b4c08f05c913e611f832088b3142c25d88f284cf12ac133832c87b7342468a85691a350f1e172804304df2c7c1dc426782d6099c443403d89f207b401e826f066a17d42f785cb0ba20b7c52182e1009e047407285051d6616741aa85ef0ba20b7c2c88eb305c2013c08e802914861efc0f68331064202d422c8363076a082c4608325864a0f6a137c32309f207b401e85ef0ba20b7c170804f01ee3acc3df859d027a12bc198833506163fe4094826f078e082c59d80c10b1e0e142d543db8b1e089c30343c78b3a16243078cc5044e31fa137c30b009e03dc2ce82d504de0f6c75483c68b4f08f411283871bed0f6e16a8287078f082c1b1833f0b4e0c9401885c6864b08f411283251bfa15a46f7426f8b3a1624307823d044a37f2094c41b047e0c84094835483db164c0e4c6390b6100f627c826f0ac100ee11b8231044a3672019c033007a0cfc30383c70392086417b868f0d1a18247b081ed007616b21e3cc6118d615a462d403d8c26052c01e8035039208641ed81ec806b318c1bd8c5e806716bc19f83c70b8e0bdc01880350d1a33dc0198cf48b5f18542e38031006a16ba0a5c63318ed019630a810302960192321c61502ae171a137c59f04dd0e861c38da084df0e8427c826e878f08c41128da91b3615a46cf426f85be17442ed85dd0bae2d320eec3c703ba09bc559463f85c218ee2eb85fc8297052c52d461b80f217f21d0c4f90c360e842cf863a8c7b15b4413463b9dc617942f8849d1232174c73a86e48c5f15e442543a186620cd430e8111020a186c27c862f01520ac41bc83a10b3e2462319c37b18e518be2cf833509f21874082861b058607dc77189190c7a0de230ec2e101da0592149c34d0bfa0f64149461b89f2158230ac22507e30e1c1f8461398420dec612460d983e31dc05e860c8c1f23dc47688ee8c1b30dc6258b6f18f516263c885888c0f2d7c63a4129851604a2300c2e50086023a2f4c5050415071605f81c48a77163c1bf85e8841714ec10545e9990232ac2b48ca08bb3052c1c08a5a8b9b051c52d4007995a31440038c4080cb0bdc318861900ca02dc06183811a2d171e17b86310c321df22d9c05100a60b922d8c17302c60b922d7c03719f116b660d9023183916ae65d8cad0ad232122d3c38d070e349a2c7ccb1191215a466244f989f225ca29fc58f0a7d165e2ca837b0b0914ae34f8f5102320b92132c44b06b214aa02cc26500b1164e7ed809f05c914f63d9820d05be1b9c172446b86220b2c75f853d0bb61444235458d86aa0cd22c4c891158112be19a849b02e60d94257456f87a617f22abc0f71d7d15562a08b4d0f661afa2a9c2df05c2013c74a454d95522a8c55f83af1561151e44f8972879b2c2c5738adb075e2c6a13ecec3081215cc3728ad515c60a2c1e68af50d86134c13e434988360f2c1a4405f80a2017c014811c8a7b110c2ef45038a060b9229bc78f157d14d619a833108c20c82299c0b50bdd070620981c0882b027420a850c8a6315ec49440e39d761cec07b80e28a5f010403a8296810707c4041452b84ca0b82293c9130ae6246a1aec35d05bd148e14d8962853b0a744a2451b8af220121cfc2af0a350486090839f10d914862b68a348a370a4414b85ff127d09962ee826488b312ec22c43e588263a4a154c0350551082625f820885ff0bfc0eb4205885e08121d5c3e50755145e11d85158ae615ac5174513822e0b842eb80dc8a07014404744fd91262af409b425395760aac12943a98b9e0ea227ccac9157607cc15581d705210ab62b98a328127024c15644f39cb20e0466044ef993e0e0471b44e98bd2176c2a0409983e60a6456482cd0162023c04c8ab6816309c4058425383e60a444378ac903e6094c03b81d70d95139e2ed85d109cb167c2a044e386a6279a235c51308d5138606c850689bb108c1ee4265859a0994039835c89ab0d7426a43df885e01621a5c3f907bd038e1a580e289ab0dcc013805889a306cc190446388c6028614680a08963215437244af866212ae44381af02d512a60fa8604894f160c588415b8596056c75f44a5936e28e20f1cb4503c5096615c825b0eda0962092c28f03560494170449388fa) (ReplayFast.packedGroup 6 0x5cc0118e8f06b501861a98a448047008c00185b31d6a01841a68363066a39dc015833f042601e2030c061022e18fa030c4cb099a0d32011c0c30046000c05e8eb506e2127413d8335066208440308a730a11030e0118003017a0dc40c1817f0b3617f2011c003017a132c263849d004502f60878104804717d4574805302e6000c13484c7099a130408a8331066a09dc15e85bb03fa008c27681cf03ba0094380805c8173208c40c8407103d001e1bd8c988007000c08980070a56071c2c9406581b6210c202882480a7295c17040078006001c26180530c760b7a029c00700060494029888d0572037a029c065024a000c00380b901e2014c2618a4b082a02f205cc125000e019400180b901860cbc06fc60306dd030e20883e5018611e41da40c39dc601e41b740bd88f2070205ccff90669001e00382df0bae000c42a80651245029616f82e50bae1c8a026c5cd028e1842003c1251d6a001c00dc55f04b1001e0928eb50b4a01940018113000e17d42f885cb0ba213f43df841110aa0b8408c836101461e341ab8e9b076a04a40e781dd0036117a003c00301be04940328129000603c42f58181000e13b40ee85a9009a10442d48855076a3ad42d281fd0232012c3df8ebf0aca230400dc01b0b6e0cd200dc0a518f6006c6618529153902961128de71bea37b46fd8dcb0672030c1d5400781e217ac2cb8007009b00540e984430099001e2f58181082203c42cb8855076a029475a811306460b540fe8119009613f43df8ebf14da15940c380b90b4a001c07540b981d2176405c400789da00bc309801b0de2001c05e840f09ae0872094c5bb06690496032897281e3014c225804c80cb000c03282df059a075455b80f105220bfc19640f185be175c08982b1001217f2032c27700ca000c08982530ac203c42fa41238b1214da078c00301bf3b742f785fd0ba20f0a032c00300ca037c0fb81f1010a11b419f8143092e0db206fc065000607c40fb808508da0cfc19a82b31ff20ac406f84791805037e2648a4081b7100c204882a80cb0cd400185e50be2019422584470c7d01967fc800305660ac408982530bca17c424b842308f2147c0f8820d00f217f4235844905c203c4001811309fa13b43ab884100ca036c06f8225022323442b687ec81bf0f7400d8c55186606343ee40db83c631ec6f3817d1a0901966fa8d4d196e036c6ba403d8a0a17d201bccc1044a37e201ac8210ae6208a019c14903d100be39e8ca6801f138c4f74003807a09ec00185930006003c1cb803d005e0ae412d855b10c900be00787ad001e000c01e832305aa13f419a833105be0b9428185b70b7614f42eb828f011e17f400b802f009205cc24e850109ee131425d83b50066009409889d4806703a4321801b006a00cc10c81030b99003e001803d001e09ec04f402582462082007c00f05c217442f7800f05c200f475f8331051e0cd47fc800309fa1d5c13b85bb004a00dc268850a806f0b842eb83350bfa39d427b85bb0b6e177419882ff04f63b8c3ab827706460b54280804d066e049400b863d068e006c0328037044a1f9a012c49d02fe00943ef85710fa9003e01e827b00060b7413b8470800700f406f800f0f5a00f4007839d04f6000a082c61d0661000e00780030be9018620985050bee300c03c4003895e057c01e833106160cd415e82771d5203dc00785ef1d66172c1a880030c1e153455c85fd0b720c941e5841c800700f419a82bd0662000c0d580810165000e01e8335001e3acc1a885ef0b963fe419882771d520b74027813d1d561dfc00181050415000e19885a309a20c8c16a85fd14f612fc1e583d300c2044429d800311a204a42a7854b161904a627985ab18ad044611288d107020e3413540618252018429d8c7b0b5631d2030c06105ee18c430c80b7071a341a030c23d00c213cc5b78d5a801f00f400780df8c720b94021827b04dd003e01e855f001d019e1e9834c806f02fc0e2865b1f8e07ac033803719f900ce019887502f60bf41f7818f1b3100ce0198c1d1836037c61240b9844a1bb417786310c3202dc68483911a1900ce05c8f2a801f04f401e832305aa12bc2ac800f05be075417281730bba175c2e882cf059a19f407b81110662057c0ed802d04ee0cd418582ff051e0af42db85bb013a00cc2a6814b02b608641128c49186a318c3aa80df81be04aa0adc90706d624520a5c4d111a2183411883a080670f842b68032801f003c19a41299af60e04625400f807a0acc0528329007a0acc257812901ee013c082815b0566013c0fe802b004602942dd81cf0bd6052c5b385fd001e12b421d414b85663fe41ee8922825300f4094827704cd04b6096821f044a323a096cc79046e374a094c335025204b40528328825b00f40948ee3009e057c0fe81050f1a0cd401585b70b763fe419182d5025a0edc032856d06390196032856d029501960328031006e0f6a0a5c01b13dd04a613b803d807a052c0e481290bde17440e3869f05bd07260a5803d0252093c300414b839200f2094c03d078e18e401e40f3828e0f52074c3f1029500f62a3803d1d2217d201ec03d05be17442f78561007a0b7c2e880e8807b03cc01e81290bde1744238412981e600f42f584710ac203a62ed85d70bba167c5a6403d807a235c079849d01d217bc2e580b5069a))))) (q (q (q (ReplayFast.packedGroup 6 0x659f8b390001019603280b8822f2c1c2bb896a821715cc2bd8936820b28ac3f589c881e7130413140e794f2225c0d78306801b2a240068896817b0c14429831e8163126457440af82a2055c61440a38af615cc4b7407f82a2051c695406f80de0df4097406f992a0e2c719404d8f82221a003c04d000e01bc03f8e74800f001c5648972800f01342348006809b001c02682cb15921ad2026c007009a124c10184cd0282028c372404d800e013405740a395d224f40518148815f001c372802b12e607cc05840a38ba20e8a049ce7700ff172c49e404d95d224f42e883a305c2045c0a4402181ce285200ccadd0aee256a003c0071576028a003c47303e605cc2398ac90ba224f4057859d003212a403784b709aa0a6416681f300be00841fd80930bae000c18d849502c6057c4de81b50bfa01fc026807f0bb6177418d800707b22c9a003c349000d02be00c84a908e601bc14c8ac9059a07cc02f802107f6000c18d855d12f6075c0b1815f137a0a4414a8257036a07e2052cc9f070e391a03fc229078a12942b9836b110501be2398ac90ba224f4372405f893605ca02ec251052d01661958e18809b07740918e4a806b084c12b4021820a08240108372804b15ec5bb4019803202f403780250ad207cc00c80bd00de00942b4824f01a603443e185c312e5009600c80bd01a6000c03b805d14b2008c1b7401980ba000c00c82cb03aa3afc0fa802515d226c408e80e5112e02b454483d6804b017400c82cb1d7e07540fa8ac9092e04740728eaa80330174001831b004a004401080af00fe006408e84c3092e199c27a8506804b009401a81f302e500d6012805d15d217c42e5805e804b0164012829903e6140c56485d702b6000c02e86671126013401a409d845a02662ba862e804b017401282e10ba224f42eb805f9cea037a012c05900be01743e1802512e6157c210402580ba1f0c333889300060c6c06f855f01320f140b0802481330c6c07984ef02c20264423836b106902662a2842a806b0c6c01a40818af215cc4fa405980ba020402c837505c10166040805d0986000c18d810b02320264227805906c20cfc03d85fc813317741ef405986b20162040c49700b90136282804c80bb000c04c80a906220bd405e807f0032188405784f10e3a058402e86410f02187c3c3407f8c4201fc04087570ffe188c3894099813a07cc0528ac9059605640ad80990dc9029604e8ac90ba217c404e8299089218ec564409d813a2ba44b9409d813a05244b9409d813a028e0018176813b25cc57480a503de07d4236809d040a248a04ec0a503de07d4236802912e6000c22581431fb2028c04e8eeb082e04cc02681788287112400181430f9a17f418d8283062a12340c787ce82871124225817a81e71ffc0a180f282f70f8c491417986360f140b08802806b0f1401a816182ae051c61d415b83e60e7c2ad8acc82b302f403b814b81a20a5a0a4c49d0bce24f20a1c4a50a8a08a2026c31b000e01343ff413f94f21bbc183412f8702326a092c0090fdd041610484bf04c200b2075c581094d037e06f85770aea15cc4a740df867615e42bd8952801315dc2bd884a8007002400140bd8d3e3d44042c04305c900262eb80090c720b7a001c009000607b400480850c7226ea042cb630926005c05e8008803f38a410f8df68007002431c800900060b9416f80430ba2176c761862b08cd002600180090bae1c2c16f801f15923b8c04282770ac102162e9907711fd007e00486610b96175400f893d0006037c19a401f800600242eb870b05be17e419a824d0a690026042827716c6002400180850e16007c0758029002e10d42b083770596179c19a83310cf60ac40d283ac803f11f40f881f7003d03ae004849303e60aac015869481d32054047c573101d02160048e77124500260018667001101362ec804c804717ec2fb807b14de16b2004c0031d8600242eb82e105be013c00183350f6601e431582550239002607480030046179c2f78ec3011e15844b985fd03e6239c04980088047000c2f3862b1d86023c082828b024a0b8416f812f027e07dc04280230a223a740758334826320fc2b9883a8257287c2b98a18825315cc51141258006179c3e185dd0de6167c27441058f8618ac7618471059614d2042c07f010a02a426e40eb9ff2016c1ee408f81d2023c0758105066904562b988cc820b000c3158ec3020a0b2c75f804f023a03941aa41059dc6000c2f385ef0c563b0c2b085fd099e10cc082847509d619ea082c4e70aa503ae04780030bce3bbc2f7408f8006179c2f780e9011e158416f85db1d8618ac1cb859f111d023e3158ec305ca023c00b801105be17741cb8695056e179c76180b3076e17f426784eb08ea29e425c40e98006179c49e862b1d860cd4159847116c6177406fc2b3090205e206dc263033d03362508cb081872ad41c4853e800f030c1c08006818738c41c38c9480471b3c1f9802c8007000c011863905c9000e0118003021e04547ed80bd838e3d42011c0030046030c06d80bd01d2127406f833501d60a3406682c3049a03c62f785cb020103ae00180db099a058419840e98c4a09941b840db8006036c0748335098e0b94231815881d3000c08a80db06620cd426380df0142058206fc46905bd036e00180bd0186144c24e40c38bea) (ReplayFast.packedGroup 6 0x78a0eac7bf0bfe077a0e5c4470699023636186d10119064646589c905ce262204cc82d013226020b8c583041902de0f088b31152079c466409985da23a202bc05707ed02067598025057209642e280d3016e107201ec025007a020404c89b9139226241768007119502660128081013209dc5ad4099804a00fc040c03d010205c404c89cb000e0bb4466418f91a6001c4c841718bde172c01e8081004a15e40b88855148504ce2b989d08217270c17688c48103000c01e818f032217bc2f385cb0ae6042c13b80811425042e2bd803d004a038c08581190572171420b80b6810315cc13b8081132221540998a04836f0ecc46041918bde179c2e58a0d0006262c09989ff01ba06e443c418f946617bc2e58025148615e442a89f6831315ec49c4133890e136c2f18147026506164e982e905da264c00388d482e3270417482ed130a001c4614133891210fa078c987000e231a072c36b138902664c582e9139500f601e8803039620242f785e501130dac408403d948600960448533004a02240b880990a662064413834d0ae600f441540c98ae620d204cc0c9077e02240b8834d013200f42bc8820807b00f42e2820b055e015201ec5ef0b9600f204cc08901310326044857d0af21fd2044c5f301e23acc044887310f60dac43b40898192039413d808916b904b62b98a0c8113032475980e504f60224088ca370ae628b2044c0c91d6605c41b5808881cb05c406480031d6602240728109931a03e61b5898681cb0bac463836b119d038e45482eb123902260788003023e074407c83b304ee230449282b904b2090403b808913a9032607885ef0bca038c00380e502120bb4064410990a206dc45f40e582a62302071c0e3076226fa071c0c905d206dc43540c9938a0dac4e640c180ee0392052c0a5070a0e3464c40b79d6a24f4574855f04b2173c0a48f510d2201ca046c42701c500ce060808d03da044405b8c9b02ae00ca05bc0c1011a07b4088813300671f8c0878111043a030404681ed1bba00cc64d815d0192359c45f88510376232c05b83eb07f502de6c386350d4e2d4c7014033822202340c4808d018207b408882d5043a37740198d13016e186431882f280673fe44cf8db304e600cc15440c982220622063c5730451023610e8111018e06140c880c1011a043c08487ff166a0d0409b408d825a1f3c0648c790462055c6d187ff1ff205ac681808d031e35fa064c219044a26a46328591190e0bec629808d166a05ac40040c780860ef40c8821d02ba010c16a8e7f018e374c6f98d5701920752063c2d5043e358c71280c703ab0f9c0a38f128323044454c90150222087419381859bba089464d40c1822209b40ea80c10222062408881911c2a087475f82f905aa04b40ae8a991ac6051c0c2830e83233afc17c82d50222087454c821b117e04b410f815d1aae06440a38185830a1a7210dc21d02222a641af8ddc83132a6445f41858cd60bc2088c18506363afc52c8111031206bc1a087a88223061418d811103aa296431b816a8223296418d818503aa02f475f804f043a3cfc3778b35025a044205ec2bf0179061652c818506820ee403e801300860e4c0b44185830a05ac10d421d9d1e084210dcb35042f20b43fd4123818a1662090c12304bd03e6090881b112a03e44ca420f90ae22dc07c87e8817b0b2c05e420d89b61a8410b41f3802a2cca06ac2510be902ee19881b30ede0f02014c49f09d9008e00b802b00460fa406a820d005201e454340298ac6174c2e585f9002e00a401583690b0a165c1bf80bb0b7616d430185bf0a820a0c294833309490356015820d002e008c1f485d30b9600a401585630b3e16fc107807906d215042c285970a520df406a84230b36126c248813703e62042107c0170046158c2cf8567043e16fc2b185d30b9615042948916804717e402083b901a63b940114209898e1362102c4c50a0d080e113823d18e104ce09e81331fb601fa072c1a70346039458c413380fa3b7c0568013026504e609c8137015a1a4a0fec2db052907e66ec8225192907d618d807a83e7051c2a441ef815a0b1a0f6c8bd11a907760ee88af11be0a7c48441dd83ba0a7454241eb801a142a0f4c5f90636047414141e38c5a01f415a829681b7001c7ed862d00fa078c14082e3015a130406d418d831a238a0f1c62d034d0776150852283b7093c14b41d79222075c4ce400180020dec18086291a7100be4d68387005d075e1738a8e83a7136c0e0c409038105be10d870d02dd07362bb897682fb086c0be41c989b607020e2c57712bd070627f83bb114905f6386817c837f161c58a41b5843e38aa0bac30d09ae06fc0ba8244834b0c9c1d7417b86a605ea0c6c8dd06a623620c3c4d7121500ee0c3803b068a31620c3c22b043208c463741818d821c140bec327200905ee36386510c9a147416b85c882f3100c522410d8bae39da04bc10d012d05de01588f082b715cc51f41598ada263a08dc04f0dfa046a0a8c0070b250506110814080af10bc02b4143844a3daa0a0c3e7050902862f181cc81070284041402596f200943f8412f8afa15d44bf41238556243208ec021078a0dac25241198af215ec49340a18af215ec4564083916215f447e402d810600b2025c04b0141045e003820f0f7e2d2a05cc9ff0ae62812051c0a3022d)) (q (ReplayFast.packedGroup 6 0x7a40c485050bfa163c26f8501005d003e1a7800e80c7000c00f8021042a017c24b803d0bd6045c75a852d043a018c06880890bba0b7c027810108cd03460fa802316cd022610a802100be00f42f586f280c7199c1538757011d017e001801f0cce008409482150be2173c2f2805f02aa00cc241808880bf007c2f885d10006199c0108129042a018c0854021803e199c001821514a6126c08985e500be00845078a0108f600cc0b64021842a007c02f8a530b96044c24d866700060dac068831b0b1e0082068c21500be126c33384ab14a6174424d8667060e116c0b5405f87fa017c30b849b0cce05cc31b845903c500ee00f82150076000c0c288170cce294c24d8113142a1744503806388f600cc170403b806e264a00fc0370076264c01d8003030a205c00f8a3f1d6a28e4761836b142900ee00f80ff01f203fc01d801f00c603944e8406380c603fc068801f0476044c75a8ec302b628b45078a0102f30604440415b9d86044c0ad89ff02fa28320adc28b0af20dac4f440ff81a200ec07f82ed101e0a2c28d40d1807603440ad816f939615b44e7415b85da04ce407856d102504a640482ed1389034600f80d101f328a475a8ec304e903460318113031200ec00f84d701a227445028485084e29744fa8a3106a625f425186c307361b6c2bd81bb09fe24dc1a5887e81a30624031803b1d6a044c76180d1141a15b450840ef9cee06ec43b40d188520dac51689cd140206044be4063806e007c04c87fb13223ad44c68ec301f100ee01b801f000602d404c87fb1322125475a8108803f007c0018037169d007e2a88037003e0884047401f9d86007c2f286c50b4a00ec0948b4f055a15cc4e58a0d13fe05bc0d28557136900ee001885e803f0854108801f000626244c9803b130d007e2d282150ac203442928b410c6e16840698063003d03462d28215058207bc44c85a701de01041b280d103f903be65c840904e900ee0e9898c806f0b54099803b006e03bc4ef857905162752077c03b1d86056c75a80ef03722832077c13300763b0c0ad8eb504ee10642bd82448077056c75a813305d60b5410a8803101e05e440383530af61fbc15981d503be03bc43e803a82f30bac75a88110c5609020adc2eb01d2056c07e82d5026600dc0468ec303a206d45188a0d13fe10240bc8a450516003a0dac13301fa0b5401b808d1d8607442b98a13140a05e414589f482670b9c4e5813305ce085441689bf01cb3ad44e68ec301c903fe4e585790516270207ec2e701fa0b5410a81910cce27144168a530bca27341b589be81fb0bac16a80ff006e203405a82eb0936203c2b988150af603f207fc2eb01fe203417581b5051609dc04e41b585d617dc3f7857d1cea201207fc0b509360a2c107408d893202d201bc0b5031211dc01b8ec30932126c046820b144502362a181b503a22d7426981b713fe28c420487950aee13fc4f789310db61b0c04680ff1d7506de2b98234836b3ad40da822b036e277c2bd8277124906de75a81b5036e0dac50041b79d6a06d40db81b986d628b20dbc35311021b1c2bd864d049609dc49941b593b22834507898713f207941a9850f084e199428e403783123b0c24d8eb3137a06d410a8211006d06d64d384d709be282a01bc1b5044e086401b8dc6836b37e4119823d0472369463d83651ba906260958189031f3ad450d89db000602640c7880a831304ac75a8a1b0312202c4ed818f9d860dac504418985da271a01bc0371bf20d940da4045808201120bdc497016904f6171847d010d04b60038098822b02643fd41118006026604c813d007a04542af855d0221045612a8099119e3ad408a88d28133063c0db8667013209540c4812d06d6231a096c13d05d206e4333803d0abe04b409e803d0a86143c2b98a3f142628142f086a9084a05ea0dcc03d092e02d4416855f043d06de09e803d013206dc2af81b882b7056c51941b983722d6a0dbc09904aa06e44654189827a00f40db855f03a100e64e480391445026609e803d0132157c0c782e9043e00f42af854681c70624519409984aa02644288257119a15ec13b80e284af026412a88d50a3e234c2c383310c1639dc2ba88c2843f087c4e8418f84aa22cc09e803d0abe2d3c0c7425585d6222c4c74099827a02620fac5f903e9052e03b814b1ea1094e5928506808b0a5c02280e0846f2d5c4c540b5846e02d47478341044b08944f1424186d6202211bc241046e0d0413b857b124a09161b5892a8483277c1a08237025b0dac50640b5855a16940e8812d0be208dc0e98573144615d405a89ee825b0d0409642379d1e1484516405580aa0cd2118c99b0ae62662116c89b0ae62272115c98d06d6260a114c3c913bd03fe4c580ff10f1089651b836b14250886176821f8ae6272a10ec81505da274210dc8ad053e236a085c10b100d03be0778c8b044a373a077c21f01dd085e2af8920841f27b42bc8a22841715b4513403996b209dc01c41718ae6277c204847f02e228ba0e9c47f03a5080e00387e281fb1fbc16a803d0abe09dc10b40fb8abe0abc12040818abe0202037c20f01f603f44274021804201bc4ec41e780061fea0bcc34f02f1050e5388b9903fd02fe05f814283c7199c24d850d0a0e013473f840d002606c409d41838936060a0f0c203193e08946f041df813e) (ReplayFast.packedGroup 6 0x30e4007816080430004001800705aa235445f80f11196069446240158016224c38484508017002c2fa401189ae20ca005c0150992044c01080430abe17c42e7800b00220d8422681770a5e05b2021ce91004217c42e78011089a132c264816d019601d40ed40218352130c31580b5008601140148021139202d431589c50352130c26484d30372011c2f68175151d011e05a841b008e398a010c62b0352130c01480b50992014c010841b058201240bc80511cc6389c0dc81dc80a3135c097402180a618ac0d484c30052044c26481fb00a202dc6e2810b03a6319c0108dc080a3135c02840538986044c05a8190809327d405a82c1009204ac10d404980c215dc71281b91299011e0bc8061150501162648118808713240ad401783762a6200ac4c9002a056c02185f10b9e114c31588931fb6005a021c44d002a17c42e882e101d6132406f401580861134029801480870c640084015899218ac222844d0fee002c0fb801503fe093c2af814d013900562648445001618ac0fb844d0296053405e80a480230db437d8ecd002200542fa81530196093c02e401595d2106a008cecd08a61bec0058011019e18ac05a85f51cfe070c14b80e10226224c00b4011889e0db422986fb002a004200bcb35013d00563158015022605444498b35022d00562f885d10c5606a401485f5016a054c7be8fdb015a29640838b2f060e0792009c12905a500460b9800b02a60ef4022400b8802130c00a80110026015c005845300860122005c401008e113400a80110026015c00b800b0be101462698222801718ac05a85d1001605b409b814d0ff620b4574809c80930144027804902a60a5c20d85bb018507de2648b21026d06ce0d981b483eb01ec73b41ed8bf200047f081ed050507c650784df086d07ae00181df03f507a66cb8e650942397a0f2c12903c9079e65684a1196d0796169819083bf001c04c81df113e04920f0cd4b03ae35320efc55f0049048e24d80b480df000c000806e819b33040668c56811b023409141d994b2108a0ebc37b07d107561c283e883a70e0c1f441d187020fa20e7c38f07d107061bf83e8837f0e541f441bb86fa0fa20dcc47f07d106de24283e8836b127c27a40fb896603ea0d4c4bd01f5065625d80fa831f17dc07d4033800e00ca007c007001d062600086a680af132402b407d81322052030c40907d100862398277031200844a881de8043062403e89f11d6a084406986370042010414b85b907f217e428281631d7e0184145841c80c3126407d89bd00021d140c8890300c21c5c507406187d2134c38b80010e8a075c030890080fb06242fa40218312034c1fc83e913e20ee44a88011002e17d424d802100f906262dd861700820a5a03ec0010e8a06440f6807d118d0616000808281d7157c05240e5927a0292062c0e501d5018e06280628187030c1f44181858a03ea0a1c36701f5029e1a783e881370fb4053407b866a050c2fb80fb0302026c0c2818900f6300c33c418982862d540c041858bf2060e7fe8330830317ec2fc8ab714e2068a0a1c5fb0bae060444f83a3066a0a340a181a283030cd4155812282fb227c0be407b8bee17e460184d100f505f60c18122805b11ec1f4400b801600b20bcc40307d105d61b583e882b7157c06f4155989a1284650406f80de1f4a0a9c1cf07d104f61958e10826b06b40ca850c803b007409a843108a904ce25f80fa82632a3433e412b85360a844a94129800207b2091c0030149045e003809e821b10141f440fb943215ec49685790ae604340008a1f119203ec4f5410d822e2864510810d0256000450b8ec311920fa450480b102f227ea086c9c7016a043424d81178252202a086c12307d2043408b8ec315be2bdc75a836b15e5048e0868a17022e3b0c510817115bd045e2b9818f143d04360868099016a045c24780010fc605240984117822e048c5104117821a045a091c12309b60fa405a8477025200043f187c3107a070441f8277107615ec3f94129821a0262091c10d013220e208bc0991061043600380011191042e1c583e882130e441f441018002234a07fc38707d103f61cc83e881f30e341f440f386a60fa2072c0e50b16160458b40eb961a03ac58740e5837e2c4a06dc4ab0f7503461fe8024818f25642bd8ad6817b157c04e40bb81760cd2052c00101321f8a04fc0010fc5022605281e1118101f623f80a080c73cb4091405f9dc6076201dc1eb03c500de05683a31d8203cc545402f9d86079a010c02106ba07c41b9402183ee181200fc3030351003e18d8a590179000600f8001001e044c4eb802103a200bc43989e5000626fc75a8ec313b20a2c0c480371cea27740d2817501ee3afc4d540378006172c2eb81e90be2058c170402f821a0e8a010c0010451007e00780010006054a007c001006e260a000c01f09ee000404c866701fa1fec52985e502110006001801f005e00041b7858e800300840998001001e008475f8003003e199c094821505da120c019849702163afc165813f0006272c1a9833c800300840018215008201f418986f91dbe3f6c04f89f1015a005c06d813d00021f641768870801f000c007802f842a0342007c0030042017c017821d00c6085400f849702160c6c2c78e75001e031c0fc402f8006008400f84970076199c0948eb507d6))) (q (q (ReplayFast.packedGroup 6 0x2ec01a83d1006617f40f8860b0a52158a01ac0b5099a0cc401783a702c6186c19a402f914e19ea00dc4cd03ea0cd400284610586024425a4005800e001426680931cee02941988097003500160038099000e00140178081014900be761827b00470004463400584ee0012008c04114c50016002855f0309001622b801104ee09ec75a8211000e07ec00280d70105001619a82bd066209ec2f785d1026202d40208163000a02ca008c2771d6a001c00180b5093a077c26381eb04221f8c06080d680130044003802304f608c40038009004609ec3e1802f02ea265a017c00700461f0c2ba81751349008e0008009000e22d42bc88b88043077c00ec00701490026003898f0ad60024003898f04f62282004c009003a025c19884cd1cee006e0118ed90069002600d800700123ad44d085a500121f0c00d8011000e268c021802113110026024802f0036004405a8477000e26644ce89a300522624091889f00110126017801b000e09dc4d0404382460022017c01b000e247c0038571131d00a603081c8804f048c0ef4021933205c44d0401d800e0452004c4c50011006e00381588013001c001811f0bfa090c0044011800e02640174009800601bc29c4003801209dc25880b50006126409080a4801302d40088003093200243448099014a006c0924009816a000c24c80a50012008405a8499025a00743fc40218b4a02d424c8111024900260018099001200762af8ec8801302d424c800880371f0c00d4011816a1264008801d0e0e0cd200ec011016a12640bd862b004e02342af8021083608fc264874f003a17543ab80b50932215404e4021804e060405a8003093205ec3158020804f0cc405a8027000612640358449006900860148020806b1b4c2fe84d100a6063c5b3867880230cd404685ef0b9e009c05a8003093205ec31582b7057200d403b86d9032e1a440398181013200a420d80650022078469287d71b8100d604682b90bde173c05a849902f618ac198822f006a06043a787570052106c0328042806b023444f87c3004e02d4001849903e6046c01a404380d20044021404783aa03fc0eb8ca8808b01140238049009e06fc0f38c50809f39342508d88809303f40e78154808f011c07e81cf194d011e65b81bf1ca5011606680ab021207a2010c0210065010e7298e65037e32da013c02701b900de6428c771882062462840338066329c0eb8cb6806703fc0e88e52804f00cc26580b5000612640bd862b0baa063c05284550052071c34880268067132c05a8003093205ec31585fd031e00a405281c70eb6009e2d4802181320042009c061021a23ea007c099000f00040038021001e3b0c3f1400f800600040228007037a001c00180210c56003c18d8043004e004c0f680011cee17f40e5810302ae3252013c3410043012402381130042116c09380030002010c0228007002607b40198037009e057c0288a7b1cee1a8c01340518066004c0218051192a03fc718405180ae01440098043000e022402380210066013c0af82e5000607b4089845b024e000402e8103201a39dc013405d800e017c2b04027808601140038623004e2164430846510ad00ce0238113004200cc12e813a8067015c0038003002607b40288047022600840008043008a02b40d8805d069a01b4044805f02ce17f409983cf0066026c6ef8c9d1cde02fa036c1130ade0d3202fc5a30b81017602b801300a2010c0228007047e1584044405780a2011c089802108b6000c0008043008a001c28f8eb5002600dc0d8823f03de017402f834d00ae00cc6ef8c9d1c2e0504722405f800600040218045000e04f47188e3509f6238202ec021006e06c40238eb500a2044c22d8003008a001c0f78001031a040c52f803300af04cc07d859f075100de01b8020808f00840008043000e1f8c4498046806f04ec13c8abc8043001c00080370fc6044c02280130042059201bc043006d014e0d5867a80a3001c02f404980060122008c011106e2112008c4df002101160218044809f013c0dd81d1193501160098003008a294c24d800f063600042e58113000e39d41a68103009f38cc0858c94808b0114024c00f0635011e03f8139015d01163338117008a0b8407a807e808b045c3338893006f004c0b04033800e00cc0c389048067001c26984df121d004e003801301a600ca009c151000e010400989bb021e18dc01b819e8027001c00980338c6e02141dc40139d86004a013c003001e0c6c00381050c46000442e4013815a001c009840b036a06540f14013808a044c00380030a16009c00989fd000200cc01689048027000c007831b000e004a013c04500da02b405481690276009c2374045815a058c1708163000e0104001800f0636021c0218623000e00044284043801e000c0038128801f003c022895100850116023804502263afc010c0f70041011602280010006001c3f24047801e0342022cec10087003c01e403b94a2229c20d400f8076003c75f82cb027e3b0c75f800702ba0b2c09f845b01b500ee0078043008a05ac00782cb05be3afc0278003000e39fc01d40459d7e010c089800f01ee17c42f380208087003c0008151166a080a007cebf01ee0b2c00185eb0086039c0074043892a294c24c8020801f000c0038001117e0b2c16f81510406055c0a3832b064e) (ReplayFast.packedGroup 5 0x6c10b82368037001c42f80058a2a000400d802911a600144634029803600a40028217141a15ec49540298042006c7618a12803700b421280270042000400d83fd005200ac51f8a290bc6069426d82d909fe1b6c36186f51d5a1464518402b80420ff410b803f005a16f42bf820d01c500a6001802107fa000400388d30e8a06444a0820c803700a44698eb5003500a62af855d02ea28da013c00302dd008600380a5001e007e2af803c801f003c07440198a6227fa004c0011189001600385e71d860392001c0090026009c0018005016a052400380190132212a00cc003002602d40138005029200242bd800f113e1fe2004c573000a15ac0078848800b007c002800901e628c4002800901e60084009889f1d8607340e28011016a11dc01483f480130084009889f1d86000c00c800912b615ec56c40098006002401540198006004c00f889f018d0016009889f003e000c00280c70006004c44f80051d860064015c57712a9006601080050006004c44f801f003200260018011016a11dc014857712ad0016009889f003e3b0c0088005001200ac002802f0aee218a017c011000a05d42bb886680130084009889f003e3b0c0088009016a11dc22086c30db60894030857709fe24ac26d89388057228c0ba822c8043004c44f8013004e028c00fc27b0027001c05280130002004400dc175119d004e0008ec3118d00463e18eb5020215cc3e1800111990016002833500360044025801f0836004419a801b0096007c1b2800500020084761802b11a6004c50e80b5000e057c0fd85950f66001c04c8001031609cc14385fd033200dc0458cf11a02339c0c48d0c80570cd400883650036012c00380990002062c00183230556093410080470056328c0e08cb8805703fc07c8d2700620ffa010c007000602941268a42803f001c00181230411004619a800700560aac052801100560cd403d83311d86007c14485fd033606740b281af01da0c2433d401f816a0cc40158011003e057c002801b02fa0cd4155818b0002000c1a6841b0646008200fc1a7033e059400f894280230cd401582b105560cc405a8055040e01041dc8011034e025418189428043234c0818013004100ae002801b01bd00866518d6b028a36d200dc4cd066a0cc40038003005600840608a430036091c017818f1fe201e40d088f9057500be00d87c30056000c05a8021093a179c4538183099a001c00181a1085a122a015c01b01760cc401781ab099a050c05a83a702c6048c002823f0f860cd40018033048e084c015872d05760112019c0b5099a0cc401783a702c606ac0d1801b0f863b0c0918005047e)) (q (ReplayFast.packedGroup 4 0x2a64001802900560054592820502fd00ae54c8b35019211741684029801a00145748b290f522cd404e401995d21b9406a8003001a00145748029047e221c3d480188053000c2628507009a094c00ccb35011d000e006800515d2001c00c807d000617d43338a13005200b40158a9904a2013444383a50a0d00ae5748003001a0014013803312d2107a014c00715d201f40018a530b9600aa001c00715d201f400c800d000a08fc001862b0c4e221a001c003145228140db805b153100665748018801b0d041fc897b15d2001c04c80450082142c28685f5035a17c400584c7032a17440a980cb16ba094401681b3006e00fc54c800d005200f2022c3f912f62ba409a804180822894021c061146d01060ba8b5c805b00b405c403f806a00da01ece511a92386c68c83e70326018a01bc0371c86075c719403783a606ec718402b801617f2014c02b01e6029c01440038006076201ac00302390036001800c8067000c52c403180062a42017c003138900ae00189c28053000c540402780060c6a00dc003151d006600189d0801327fc2b68a02800b001400d80090492281410b80188037002401080b10a2d00260018021000e001400484990016006c28681908037000c0038027000a002431580230e8a06e419380a0800b000400380051166) (q (ReplayFast.packedGroup 3 0x125423b80090026157c079843d127a172c077400b802200040108495141a05d451640098012000424c8013003e000424c800e800f28cc2b68a3c800b09fc75640038002126c01280030abe000424d800e8007000424d801c80030d040018e8f004605d400088ce8007001400185730ad600c2002cae9000e00cc006800501b21b4c013400786822ba400c8a99002a001c0a782d108ba2d72003c97b0032000c574800700161b4c01a400b8b4201642b980c4800f0054038800d000a25ec00c801715d2001c00585f10ba2019c09e8035060e00ec22d886902d10056006800515d200540268887015a138411f40158032) (ReplayFast.packedGroup 2 0x1004212540058b5d0006001c005800900222d6c0ba8a2d000211dc07980430009002e0048011000e000401084950006004c23b800b005e00e400680f302ea006a006c55f0879002e0008021092a000c008827500020084004800b01e6001c009855f092a11dc21e857913d2001c00580010042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31868 : (runProg 6 (evenMask 217) (s31868,get4 s31868 0) p31868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h5 h15 h16 h23 h27 h28 h35 h46 h54 h64 h80 h87 h91 h94 h100 h103 h114 h117 h124 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u99 := (R u35 Z1765 35)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s31868 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4800 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u114 114),(R (R Z5468 u27 27) u91 91),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2038,Z6656,Z2038,Z2038⟩,⟨(R (R Z3232 u61 61) u64 64),Z7654,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4965 u27 27) u91 91) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z5602 u114 114),Z1088,Z1088⟩,⟨Z2249,Z6821,Z2249,Z2249⟩,Z3545⟩,⟨⟨Z461,Z5152,Z461,Z461⟩,⟨Z1485,(R (R Z5834 u117 117) u127 127),Z1485,Z1485⟩,⟨Z2481,Z6966,Z2481,Z2481⟩,Z3868⟩,⟨⟨Z646,(R (R Z5314 u27 27) u91 91),Z646,Z646⟩,⟨(R u35 Z1822 35),Z6216,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2826,Z7337,Z2826,Z2826⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4843 u100 100) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,(R (R (R Z5487 u27 27) u91 91) u127 127),Z976,Z976⟩,⟨(R Z2080 u103 103),Z6723,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z3373,Z7720,Z3373,Z3373⟩⟩,⟨⟨Z296,(R Z5047 u117 117),Z296,Z296⟩,⟨Z1200,(R Z5665 u100 100),Z1200,Z1200⟩,⟨Z2310,Z6857,Z2310,Z2310⟩,Z3611⟩,⟨⟨Z490,(R (R Z5208 u27 27) u91 91),Z490,Z490⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),Z5964,(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨(R u35 Z2616 35),Z7025,(R u35 Z2616 35),(R u35 Z2616 35)⟩,(R Z4004 u100 100)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5405 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1877,Z6352,Z1877,Z1877⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7496,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R Z4550 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4882 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R Z5509 u100 100),Z999,Z999⟩,⟨(R (R Z2162 u46 46) u58 58),Z6759,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3424,Z7786,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5090 u27 27) u91 91) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1230 u87 87),(R (R Z5706 u100 100) u127 127),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u126 Z2384 126),Z6881,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3707⟩,⟨⟨Z548,(R Z5231 u117 117),Z548,Z548⟩,⟨(R u65 Z1694 65),Z6040,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2665 u99 99),Z7112,(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4142 u100 100)⟩,⟨⟨(R u16 (R Z780 u15 15) 16),(R (R Z5432 u27 27) u91 91),(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨Z1925,Z6436,Z1925,Z1925⟩,⟨(R (R Z2928 u118 118) u128 128),Z7558,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,(R Z4670 u127 127)⟩⟩,⟨⟨⟨Z160,(R Z4920 u127 127),Z160,Z160⟩,⟨(R (R Z1044 u5 5) u23 23),Z5551,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u35 Z2207 35),Z6800,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3488,Z7836,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z401 1),Z5120,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5792 u117 117),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2415,Z6900,Z2415,Z2415⟩,Z3780⟩,⟨⟨Z581,(R Z5281 u117 117),Z581,Z581⟩,⟨(R (R Z1761 u100 100) u114 114),Z6124,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7242,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,(R (R Z4320 u27 27) u91 91)⟩,⟨⟨Z875,(R (R (R (R Z5450 u27 27) u91 91) u100 100) u117 117),Z875,Z875⟩,⟨(R Z1975 u118 118),Z6516,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),Z7603,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4804 u27 27) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z942 u3 3) u23 23) u27 27),(R (R Z5473 u27 27) u91 91),(R (R (R Z942 u3 3) u23 23) u27 27),(R (R (R Z942 u3 3) u23 23) u27 27)⟩,⟨Z2047,Z6672,Z2047,Z2047⟩,⟨Z3319,Z7673,Z3319,Z3319⟩⟩,⟨⟨Z267,Z4971,Z267,Z267⟩,⟨Z1105,(R Z5628 u117 117),Z1105,Z1105⟩,⟨Z2257,Z6827,Z2257,Z2257⟩,Z3550⟩,⟨⟨Z472,Z5162,Z472,Z472⟩,⟨(R Z1498 u94 94),(R Z5846 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6974,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3882⟩,⟨⟨Z651,(R (R Z5320 u27 27) u91 91),Z651,Z651⟩,⟨(R u35 Z1826 35),Z6240,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2833,Z7372,Z2833,Z2833⟩,(R Z4478 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4855 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R (R Z5491 u27 27) u91 91),Z980,Z980⟩,⟨(R u57 Z2095 57),Z6739,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,Z7725,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5058 u27 27) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u23 23),(R (R Z5676 u100 100) u117 117),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2323,Z6861,Z2323,Z2323⟩,Z3642⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R (R Z5212 u27 27) u91 91),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R u16 Z1614 16),Z5984,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u35 Z2632 35),Z7030,(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z4022⟩,⟨⟨(R u71 Z742 71),(R (R Z5418 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1893 u5 5),Z6372,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u54 Z2882 54),Z7500,(R u54 Z2882 54),(R u54 Z2882 54)⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4890 u114 114) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,Z5514,Z1006,Z1006⟩,⟨Z2175,Z6765,Z2175,Z2175⟩,⟨Z3430,Z7791,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5094 u27 27) u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1242 57),(R (R Z5739 u114 114) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2391 126),Z6885,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3713⟩,⟨⟨(R u16 Z553 16),(R Z5246 u127 127),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R Z1706 u99 99),Z6060,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2672,Z7148,Z2672,Z2672⟩,Z4170⟩,⟨⟨(R u1 Z814 1),(R (R Z5436 u27 27) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1951,Z6452,Z1951,Z1951⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7572,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4684 u114 114)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4933 u117 117),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1070 u87 87),Z5561,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2234,Z6804,Z2234,Z2234⟩,⟨Z3495,Z7850,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z422 65),(R Z5126 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1406 28),(R Z5815 u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2431,Z6919,Z2431,Z2431⟩,Z3800⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5291 u127 127),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u35 Z1771 35),Z6148,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨Z2735,Z7266,Z2735,Z2735⟩,(R (R Z4334 u27 27) u91 91)⟩,⟨⟨Z885,(R (R Z5455 u27 27) u91 91),Z885,Z885⟩,⟨(R u7 Z1986 7),Z6532,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3058 121),Z7618,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4808 u27 27) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R (R Z5477 u27 27) u91 91) u117 117),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2055,Z6700,Z2055,Z2055⟩,⟨Z3328,Z7697,Z3328,Z3328⟩⟩,⟨⟨Z288,(R Z4987 u117 117),Z288,Z288⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5639 u114 114) u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u124 Z2274 124),Z6837,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3583⟩,⟨⟨Z480,(R Z5178 u114 114),Z480,Z480⟩,⟨(R (R Z1577 u15 15) u23 23),(R (R Z5856 u114 114) u127 127),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R u121 Z2547 121),Z7003,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3974⟩,⟨⟨Z657,(R (R Z5324 u27 27) u91 91),Z657,Z657⟩,⟨Z1831,Z6260,Z1831,Z1831⟩,⟨Z2842,Z7385,Z2842,Z2842⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z984 28),(R (R (R Z5496 u27 27) u91 91) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2119 121),Z6744,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3388,Z7771,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z327 71),(R Z5067 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,(R (R Z5689 u100 100) u117 117),Z1222,Z1222⟩,⟨Z2342,Z6872,Z2342,Z2342⟩,Z3649⟩,⟨⟨Z526,(R (R (R Z5216 u27 27) u91 91) u114 114),Z526,Z526⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6008,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2646,Z7055,Z2646,Z2646⟩,(R Z4046 u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R Z5423 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,Z6396,Z1902,Z1902⟩,⟨(R u54 Z2894 54),Z7533,(R u54 Z2894 54),(R u54 Z2894 54)⟩,Z4630⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4906 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1015,(R Z5520 u127 127),Z1015,Z1015⟩,⟨(R Z2185 u122 122),Z6774,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3446,Z7808,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5098 u27 27) u91 91) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R (R Z5749 u117 117) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,Z6890,Z2401,Z2401⟩,Z3735⟩,⟨⟨(R u28 (R u16 Z558 16) 28),(R Z5264 u117 117),(R u28 (R u16 Z558 16) 28),(R u28 (R u16 Z558 16) 28)⟩,⟨Z1724,Z6084,Z1724,Z1724⟩,⟨Z2685,Z7182,Z2685,Z2685⟩,Z4218⟩,⟨⟨(R u65 Z843 65),(R (R Z5440 u27 27) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,Z6476,Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z7582,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4712 u117 117)⟩⟩,⟨⟨⟨Z181,(R (R Z4953 u27 27) u91 91),Z181,Z181⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5571 u127 127),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z2239 u99 99),Z6809,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3503⟩,⟨⟨(R u65 Z430 65),(R Z5130 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u60 60),(R Z5822 u127 127),(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R u28 (R Z1417 u27 27) 28) u60 60)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6927,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3825⟩,⟨⟨Z605,(R Z5298 u114 114),Z605,Z605⟩,⟨(R u35 (R Z1787 u3 3) 35),Z6172,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7281,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R (R Z4350 u27 27) u91 91)⟩,⟨⟨Z895,(R (R Z5459 u27 27) u91 91),Z895,Z895⟩,⟨(R u7 Z1993 7),Z6588,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7622,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4838 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z972 28),(R (R (R Z5482 u27 27) u91 91) u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2076,Z6713,Z2076,Z2076⟩,⟨Z3355,Z7704,Z3355,Z3355⟩⟩,⟨⟨Z292,(R Z5008 u117 117),Z292,Z292⟩,⟨Z1182,(R (R Z5649 u117 117) u127 127),Z1182,Z1182⟩,⟨(R u124 Z2284 124),Z6851,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3606⟩,⟨⟨Z486,(R Z5186 u127 127),Z486,Z486⟩,⟨(R (R Z1600 u87 87) u91 91),(R (R Z5865 u117 117) u127 127),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨(R u54 Z2566 54),Z7012,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3986⟩,⟨⟨Z685,(R Z5384 u114 114),Z685,Z685⟩,⟨Z1837,Z6280,Z1837,Z1837⟩,⟨(R Z2851 u23 23),Z7396,(R Z2851 u23 23),(R Z2851 u23 23)⟩,Z4518⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z988 28),(R (R (R Z5502 u27 27) u91 91) u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u121 Z2126 121),Z6753,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,Z7782,Z3415,Z3415⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z5082 u114 114),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1226,(R Z5699 u100 100),Z1226,Z1226⟩,⟨Z2347,Z6876,Z2347,Z2347⟩,Z3689⟩,⟨⟨(R Z544 u91 91),(R (R (R Z5221 u27 27) u91 91) u127 127),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u35 (R u1 Z1663 1) 35),Z6024,(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2661,Z7063,Z2661,Z2661⟩,Z4082⟩,⟨⟨(R u16 Z771 16),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R (R Z1921 u103 103) u117 117),Z6416,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨Z2914,Z7553,Z2914,Z2914⟩,(R Z4648 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4912,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1021 u92 92),(R Z5527 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u35 Z2194 35),Z6793,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨Z3470,Z7815,Z3470,Z3470⟩⟩,⟨⟨Z387,(R Z5115 u100 100),Z387,Z387⟩,⟨(R u28 Z1291 28),(R (R Z5778 u114 114) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2406,Z6896,Z2406,Z2406⟩,Z3756⟩,⟨⟨(R u16 Z564 16),Z5274,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1743,Z6104,Z1743,Z1743⟩,⟨(R u124 Z2697 124),Z7224,(R u124 Z2697 124),(R u124 Z2697 124)⟩,(R Z4266 u100 100)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5445 u27 27) u91 91) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,Z6492,Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z7597,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4736 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z4960 u27 27) u91 91) u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u54 Z1080 54),(R Z5581 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2243,Z6814,Z2243,Z2243⟩,Z3519⟩,⟨⟨Z452,Z5138,Z452,Z452⟩,⟨Z1447,(R Z5828 u117 117),Z1447,Z1447⟩,⟨(R u16 Z2461 16),Z6951,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3840⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5303 u117 117),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R u35 (R Z1791 u3 3) 35),Z6192,(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7314,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R (R Z4366 u27 27) u91 91) u127 127)⟩,⟨⟨Z911,(R (R Z5464 u27 27) u91 91),Z911,Z911⟩,⟨Z2030,Z6612,Z2030,Z2030⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7630,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4801 u27 27) u91 91) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z916 u114 114),(R (R (R Z5469 u27 27) u91 91) u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2041,Z6660,Z2041,Z2041⟩,⟨(R (R Z3234 u61 61) u64 64),Z7656,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4966,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1089 54),Z5605,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2251,Z6823,Z2251,Z2251⟩,Z3546⟩,⟨⟨Z464,Z5157,Z464,Z464⟩,⟨Z1487,(R Z5836 u127 127),Z1487,Z1487⟩,⟨Z2485,Z6967,Z2485,Z2485⟩,Z3875⟩,⟨⟨Z647,(R (R (R Z5315 u27 27) u91 91) u100 100),Z647,Z647⟩,⟨(R u35 Z1823 35),Z6224,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2827,Z7347,Z2827,Z2827⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4846 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z977,(R (R (R Z5488 u27 27) u91 91) u114 114),Z977,Z977⟩,⟨(R (R Z2081 u100 100) u103 103),Z6725,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3375,Z7721,Z3375,Z3375⟩⟩,⟨⟨Z298,Z5048,Z298,Z298⟩,⟨(R Z1203 u23 23),(R (R Z5668 u100 100) u117 117),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6858,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z491,(R (R Z5209 u27 27) u91 91),Z491,Z491⟩,⟨Z1606,Z5968,Z1606,Z1606⟩,⟨(R u35 Z2619 35),Z7026,(R u35 Z2619 35),(R u35 Z2619 35)⟩,Z4010⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5407 u114 114) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1879,Z6356,Z1879,Z1879⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z7497,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,Z5510,Z1000,Z1000⟩,⟨Z2166,Z6760,Z2166,Z2166⟩,⟨Z3425,Z7787,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5091 u27 27) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1231 u87 87),Z5717,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u126 Z2386 126),Z6882,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3708⟩,⟨⟨(R u28 Z549 28),(R Z5234 u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1695 65),Z6048,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2666,Z7122,Z2666,Z2666⟩,(R Z4144 u100 100)⟩,⟨⟨(R u16 (R Z782 u15 15) 16),(R (R Z5433 u27 27) u91 91),(R u16 (R Z782 u15 15) 16),(R u16 (R Z782 u15 15) 16)⟩,⟨Z1928,Z6440,Z1928,Z1928⟩,⟨(R Z2929 u128 128),Z7560,(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4674 u114 114)⟩⟩,⟨⟨⟨Z161,Z4928,Z161,Z161⟩,⟨(R (R Z1046 u5 5) u23 23),Z5552,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u35 Z2209 35),Z6801,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3489,Z7843,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z415 65),(R Z5121 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5803 u114 114) u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2423 u15 15),Z6909,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3782⟩,⟨⟨Z587,Z5282,Z587,Z587⟩,⟨(R (R Z1762 u100 100) u114 114),Z6128,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u54 Z2722 54),Z7244,(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R (R (R Z4322 u27 27) u91 91) u100 100)⟩,⟨⟨Z877,(R (R (R Z5451 u27 27) u91 91) u100 100),Z877,Z877⟩,⟨(R Z1976 u118 118),Z6520,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3030 57),Z7606,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4753 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4805 u27 27) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z943 u3 3) u23 23) u27 27),(R (R Z5474 u27 27) u91 91),(R (R (R Z943 u3 3) u23 23) u27 27),(R (R (R Z943 u3 3) u23 23) u27 27)⟩,⟨Z2052,Z6680,Z2052,Z2052⟩,⟨Z3320,Z7674,Z3320,Z3320⟩⟩,⟨⟨(R Z268 u5 5),Z4972,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1108,Z5629,Z1108,Z1108⟩,⟨Z2260,Z6831,Z2260,Z2260⟩,Z3551⟩,⟨⟨Z476,(R Z5164 u127 127),Z476,Z476⟩,⟨Z1553,(R Z5847 u117 117),Z1553,Z1553⟩,⟨(R (R Z2505 u80 80) u128 128),Z6976,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3883⟩,⟨⟨Z652,(R (R (R Z5321 u27 27) u91 91) u114 114),Z652,Z652⟩,⟨(R u35 Z1827 35),Z6244,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2836,Z7375,Z2836,Z2836⟩,(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4856,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z981 28),(R (R (R Z5493 u27 27) u91 91) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u121 Z2112 121),Z6740,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3384,Z7730,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z319 71),(R Z5061 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1219,(R (R Z5679 u100 100) u127 127),Z1219,Z1219⟩,⟨Z2325,Z6862,Z2325,Z2325⟩,Z3644⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5213 u27 27) u91 91),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u28 (R u16 Z1623 16) 28),Z5988,(R u28 (R u16 Z1623 16) 28),(R u28 (R u16 Z1623 16) 28)⟩,⟨Z2640,Z7044,Z2640,Z2640⟩,(R Z4026 u114 114)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5419 u27 27) u91 91) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1894 u5 5),Z6380,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2885,Z7506,Z2885,Z2885⟩,(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4891 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1008,Z5516,Z1008,Z1008⟩,⟨Z2177,Z6766,Z2177,Z2177⟩,⟨Z3441,Z7795,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5095 u27 27) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),(R Z5740 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2393 126),Z6887,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3716⟩,⟨⟨(R u28 Z554 28),(R (R Z5252 u100 100) u114 114),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨Z2676,Z7149,Z2676,Z2676⟩,(R Z4176 u117 117)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5437 u27 27) u91 91) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1952,Z6460,Z1952,Z1952⟩,⟨(R u121 Z2954 121),Z7575,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4690 u114 114) u127 127)⟩⟩,⟨⟨⟨(R Z166 u3 3),(R (R Z4937 u27 27) u91 91),(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5562 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2236 u99 99),Z6805,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3498,Z7852,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R Z5127 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1408 28),Z5818,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2440,Z6923,Z2440,Z2440⟩,Z3821⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R Z5292 u114 114),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u35 Z1773 35),Z6152,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7267,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,(R (R Z4342 u27 27) u91 91)⟩,⟨⟨Z887,(R (R Z5456 u27 27) u91 91),Z887,Z887⟩,⟨(R u7 Z1987 7),Z6572,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u124 Z3105 124),Z7619,(R u124 Z3105 124),(R u124 Z3105 124)⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4809 u27 27) u91 91) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5478 u27 27) u91 91),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2070,Z6704,Z2070,Z2070⟩,⟨Z3351,Z7699,Z3351,Z3351⟩⟩,⟨⟨Z289,(R Z4990 u127 127),Z289,Z289⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5643 u117 117),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2275,Z6838,Z2275,Z2275⟩,Z3585⟩,⟨⟨Z482,(R (R Z5179 u114 114) u117 117),Z482,Z482⟩,⟨(R (R (R Z1578 u15 15) u23 23) u27 27),(R (R Z5857 u114 114) u117 117),(R (R (R Z1578 u15 15) u23 23) u27 27),(R (R (R Z1578 u15 15) u23 23) u27 27)⟩,⟨(R u121 Z2548 121),Z7005,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3976⟩,⟨⟨(R u16 Z663 16),(R (R (R Z5326 u27 27) u91 91) u127 127),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1832,Z6264,Z1832,Z1832⟩,⟨(R Z2848 u23 23),Z7386,(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R (R Z4500 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4869,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z985 28),(R (R (R (R Z5498 u27 27) u91 91) u114 114) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 Z2121 121),Z6745,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3390,Z7772,Z3390,Z3390⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z5073 u27 27) u91 91),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1223,(R (R Z5692 u100 100) u127 127),Z1223,Z1223⟩,⟨Z2344,Z6873,Z2344,Z2344⟩,Z3651⟩,⟨⟨(R Z540 u91 91),(R (R Z5217 u27 27) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6012,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2652,Z7059,Z2652,Z2652⟩,Z4052⟩,⟨⟨(R u71 Z751 71),(R (R Z5424 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1918 u103 103) u117 117),Z6400,(R (R Z1918 u103 103) u117 117),(R (R Z1918 u103 103) u117 117)⟩,⟨Z2897,Z7535,Z2897,Z2897⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4908,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1017 u92 92),(R Z5524 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2186 u122 122),Z6775,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3447,Z7809,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5099 u27 27) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z5754,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,Z6892,Z2402,Z2402⟩,Z3739⟩,⟨⟨(R u28 Z560 28),Z5265,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1726,Z6092,Z1726,Z1726⟩,⟨Z2689,Z7209,Z2689,Z2689⟩,Z4234⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5442 u27 27) u91 91) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,Z6480,Z1961,Z1961⟩,⟨(R u121 Z2958 121),Z7584,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4733⟩⟩,⟨⟨⟨Z184,(R (R (R Z4954 u27 27) u91 91) u100 100),Z184,Z184⟩,⟨Z1076,(R Z5577 u117 117),Z1076,Z1076⟩,⟨(R Z2240 u99 99),Z6810,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3505⟩,⟨⟨(R u65 Z431 65),(R Z5131 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u28 (R Z1418 u27 27) 28) u60 60),(R Z5823 u114 114),(R (R u28 (R Z1418 u27 27) 28) u60 60),(R (R u28 (R Z1418 u27 27) 28) u60 60)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6928,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3830⟩,⟨⟨Z606,(R (R Z5299 u114 114) u117 117),Z606,Z606⟩,⟨(R u35 (R Z1788 u3 3) 35),Z6180,(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7282,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,(R (R Z4352 u27 27) u91 91)⟩,⟨⟨Z901,(R (R (R Z5460 u27 27) u91 91) u117 117),Z901,Z901⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6592,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7623,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4839 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R (R Z5483 u27 27) u91 91),Z973,Z973⟩,⟨(R (R Z2077 u100 100) u103 103),Z6714,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3357,Z7708,Z3357,Z3357⟩⟩,⟨⟨Z293,(R Z5023 u114 114),Z293,Z293⟩,⟨Z1193,(R Z5651 u127 127),Z1193,Z1193⟩,⟨(R u124 Z2287 124),Z6852,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3608⟩,⟨⟨Z487,(R Z5187 u117 117),Z487,Z487⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R Z5870 u117 117) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨Z2576,Z7015,Z2576,Z2576⟩,(R (R Z3990 u27 27) u91 91)⟩,⟨⟨Z687,Z5387,Z687,Z687⟩,⟨Z1871,Z6284,Z1871,Z1871⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z7489,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4524⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4877 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z989,(R (R (R Z5503 u27 27) u91 91) u117 117),Z989,Z989⟩,⟨Z2131,Z6755,Z2131,Z2131⟩,⟨Z3417,Z7783,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z337 7),(R Z5087 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1227,(R (R Z5701 u100 100) u127 127),Z1227,Z1227⟩,⟨(R u126 Z2377 126),Z6877,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3690⟩,⟨⟨(R Z545 u91 91),Z5222,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u1 Z1666 1),Z6028,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u99 99),Z7064,(R Z2662 u99 99),(R Z2662 u99 99)⟩,(R (R Z4130 u27 27) u91 91)⟩,⟨⟨(R u16 Z774 16),(R (R Z5428 u27 27) u91 91),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1922 u117 117),Z6420,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2923,Z7554,Z2923,Z2923⟩,(R Z4650 u114 114)⟩⟩,⟨⟨⟨Z141,Z4913,Z141,Z141⟩,⟨(R Z1022 u92 92),(R Z5529 u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2196,Z6794,Z2196,Z2196⟩,⟨Z3471,Z7817,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z389 1),Z5116,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1302 28),(R Z5783 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2407,Z6897,Z2407,Z2407⟩,Z3759⟩,⟨⟨(R u28 (R u16 Z565 16) 28),(R Z5276 u127 127),(R u28 (R u16 Z565 16) 28),(R u28 (R u16 Z565 16) 28)⟩,⟨Z1756,Z6108,Z1756,Z1756⟩,⟨Z2699,Z7225,Z2699,Z2699⟩,Z4274⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5446 u27 27) u91 91) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1971 u118 118),Z6500,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2962 121),Z7599,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4961 u27 27) u91 91),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1082,(R (R Z5583 u117 117) u127 127),Z1082,Z1082⟩,⟨Z2244,Z6815,Z2244,Z2244⟩,Z3521⟩,⟨⟨Z453,Z5141,Z453,Z453⟩,⟨Z1461,Z5829,Z1461,Z1461⟩,⟨(R u16 Z2463 16),Z6953,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3854⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5307 u117 117),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u35 Z1819 35),Z6200,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7324,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R (R (R Z4368 u27 27) u91 91) u127 127)⟩,⟨⟨(R Z912 u114 114),(R (R Z5465 u27 27) u91 91),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z2031,Z6616,Z2031,Z2031⟩,⟨(R u126 Z3198 126),Z7631,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4784 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4802 u27 27) u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z938 u3 3) u23 23) u27 27),(R (R Z5470 u27 27) u91 91),(R (R (R Z938 u3 3) u23 23) u27 27),(R (R (R Z938 u3 3) u23 23) u27 27)⟩,⟨Z2042,Z6664,Z2042,Z2042⟩,⟨Z3317,Z7661,Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4967 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u54 Z1092 54),Z5622,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2253,Z6824,Z2253,Z2253⟩,Z3547⟩,⟨⟨Z469,Z5158,Z469,Z469⟩,⟨(R Z1495 u94 94),(R (R Z5839 u114 114) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2491,Z6968,Z2491,Z2491⟩,Z3880⟩,⟨⟨Z649,(R (R Z5316 u27 27) u91 91),Z649,Z649⟩,⟨(R u35 Z1824 35),Z6228,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2828,Z7364,Z2828,Z2828⟩,(R Z4418 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4852,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u28 Z978 28),(R (R Z5489 u27 27) u91 91),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u57 Z2086 57),Z6726,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3376,Z7723,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z306 7),(R Z5051 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u23 23),(R Z5672 u100 100),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6859,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3620⟩,⟨⟨Z492,(R (R (R Z5210 u27 27) u91 91) u100 100),Z492,Z492⟩,⟨(R u28 Z1611 28),Z5976,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2620,Z7028,Z2620,Z2620⟩,Z4014⟩,⟨⟨(R Z703 u94 94),Z5409,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1885,Z6360,Z1885,Z1885⟩,⟨Z2878,Z7498,Z2878,Z2878⟩,Z4578⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4888 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,Z5512,Z1002,Z1002⟩,⟨Z2167,Z6761,Z2167,Z2167⟩,⟨Z3427,Z7788,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z5092 u27 27) u91 91),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1232 u87 87),(R Z5724 u127 127),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u126 Z2388 126),Z6883,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3710⟩,⟨⟨(R u16 Z551 16),Z5238,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u65 Z1703 65),Z6052,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z7139,Z2669,Z2669⟩,Z4154⟩,⟨⟨(R u16 (R Z783 u15 15) 16),(R (R Z5434 u27 27) u91 91),(R u16 (R Z783 u15 15) 16),(R u16 (R Z783 u15 15) 16)⟩,⟨Z1931,Z6444,Z1931,Z1931⟩,⟨(R (R Z2930 u118 118) u128 128),Z7561,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,(R (R Z4680 u114 114) u117 117)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4929,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R Z1047 u5 5) u23 23),Z5556,(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨Z2212,Z6802,Z2212,Z2212⟩,⟨Z3491,Z7846,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z418 65),(R Z5123 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z5806 u114 114) u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2425 u15 15),Z6911,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3795⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5285,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1763 u114 114),Z6136,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u54 Z2723 54),Z7259,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R (R (R Z4324 u27 27) u91 91) u100 100)⟩,⟨⟨Z879,(R (R (R (R Z5453 u27 27) u91 91) u100 100) u127 127),Z879,Z879⟩,⟨(R u7 Z1981 7),Z6524,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7607,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,Z4755⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4806 u27 27) u91 91),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R Z5475 u27 27) u91 91) u114 114),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2053,Z6684,Z2053,Z2053⟩,⟨Z3322,Z7675,Z3322,Z3322⟩⟩,⟨⟨(R Z269 u5 5),(R Z4975 u117 117),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1114,(R Z5631 u127 127),Z1114,Z1114⟩,⟨Z2269,Z6833,Z2269,Z2269⟩,Z3581⟩,⟨⟨Z477,(R Z5168 u117 117),Z477,Z477⟩,⟨Z1557,(R (R Z5853 u114 114) u117 117),Z1557,Z1557⟩,⟨(R (R Z2506 u80 80) u128 128),Z6977,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3885⟩,⟨⟨(R u16 Z653 16),(R (R Z5322 u27 27) u91 91),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u35 Z1828 35),Z6248,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2837,Z7383,Z2837,Z2837⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4859,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R (R (R Z5494 u27 27) u91 91) u114 114),Z982,Z982⟩,⟨(R u121 Z2115 121),Z6742,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,Z7732,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z320 71),Z5062,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1220,(R Z5680 u100 100),Z1220,Z1220⟩,⟨Z2326,Z6869,Z2326,Z2326⟩,Z3645⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),(R (R Z5214 u27 27) u91 91),(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5996,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2643,Z7047,Z2643,Z2643⟩,Z4030⟩,⟨⟨(R u71 Z746 71),(R (R Z5420 u27 27) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1895 u5 5),Z6384,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2888,Z7516,Z2888,Z2888⟩,Z4610⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4894 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,(R Z5517 u117 117),Z1009,Z1009⟩,⟨Z2180,Z6771,Z2180,Z2180⟩,⟨Z3443,Z7803,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5096 u27 27) u91 91) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),(R (R Z5742 u114 114) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2394 126),Z6888,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3722⟩,⟨⟨(R u28 Z556 28),Z5259,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1720,Z6072,Z1720,Z1720⟩,⟨Z2678,Z7164,Z2678,Z2678⟩,Z4200⟩,⟨⟨(R u1 Z823 1),(R (R Z5438 u27 27) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,Z6464,Z1954,Z1954⟩,⟨(R u121 Z2955 121),Z7576,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4698⟩⟩,⟨⟨⟨Z178,(R Z4940 u100 100),Z178,Z178⟩,⟨(R (R Z1073 u87 87) u117 117),Z5563,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z2237 u99 99),Z6806,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3500⟩,⟨⟨(R u65 Z427 65),(R Z5128 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1411 28),(R Z5819 u117 117),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6924,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3823⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z5294 u117 117),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u35 Z1779 35),Z6160,(R u35 Z1779 35),(R u35 Z1779 35)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7278,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R (R (R Z4346 u27 27) u91 91) u114 114)⟩,⟨⟨Z888,(R (R Z5457 u27 27) u91 91),Z888,Z888⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6580,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z7620,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩,(R Z4762 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4810 u27 27) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R (R (R Z5480 u27 27) u91 91) u127 127),Z970,Z970⟩,⟨Z2071,Z6708,Z2071,Z2071⟩,⟨Z3352,Z7701,Z3352,Z3352⟩⟩,⟨⟨Z290,(R Z4992 u100 100),Z290,Z290⟩,⟨(R (R Z1127 u94 94) u118 118),Z5644,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u124 Z2278 124),Z6848,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3589⟩,⟨⟨Z483,(R Z5183 u117 117),Z483,Z483⟩,⟨(R (R (R Z1579 u15 15) u23 23) u27 27),(R (R (R Z5859 u114 114) u117 117) u127 127),(R (R (R Z1579 u15 15) u23 23) u27 27),(R (R (R Z1579 u15 15) u23 23) u27 27)⟩,⟨(R (R Z2556 u114 114) u117 117),Z7010,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3978⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5353 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1834,Z6272,Z1834,Z1834⟩,⟨(R Z2849 u23 23),Z7387,(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4870 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R (R (R Z5499 u27 27) u91 91) u117 117),Z986,Z986⟩,⟨(R u121 Z2123 121),Z6750,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3412,Z7773,Z3412,Z3412⟩⟩,⟨⟨Z334,Z5077,Z334,Z334⟩,⟨Z1224,(R (R (R Z5694 u100 100) u114 114) u117 117),Z1224,Z1224⟩,⟨Z2345,Z6874,Z2345,Z2345⟩,Z3663⟩,⟨⟨Z541,(R (R (R Z5218 u27 27) u91 91) u117 117),Z541,Z541⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6016,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2657,Z7060,Z2657,Z2657⟩,Z4058⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5425 u27 27) u91 91) u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1919 u103 103),Z6404,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2910,Z7541,Z2910,Z2910⟩,Z4640⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4909 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1018 u92 92),(R Z5525 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2187 u122 122),Z6776,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3454,Z7810,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5101 u27 27) u91 91) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,(R (R Z5775 u114 114) u117 117),Z1288,Z1288⟩,⟨Z2403,Z6893,Z2403,Z2403⟩,Z3741⟩,⟨⟨(R u28 Z562 28),Z5268,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1729,Z6096,Z1729,Z1729⟩,⟨(R Z2690 u60 60),Z7221,(R Z2690 u60 60),(R Z2690 u60 60)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5443 u27 27) u91 91) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1963,Z6484,Z1963,Z1963⟩,⟨(R u121 Z2959 121),Z7585,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4734⟩⟩,⟨⟨⟨Z188,(R (R Z4955 u27 27) u91 91),Z188,Z188⟩,⟨Z1077,Z5578,Z1077,Z1077⟩,⟨(R Z2241 u99 99),Z6812,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3506⟩,⟨⟨Z436,(R (R Z5132 u100 100) u114 114),Z436,Z436⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R Z5824 u114 114) u117 117),(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩,⟨(R (R Z2453 u103 103) u127 127),Z6946,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3835⟩,⟨⟨Z609,(R Z5300 u114 114),Z609,Z609⟩,⟨(R u35 (R Z1789 u3 3) 35),Z6184,(R u35 (R Z1789 u3 3) 35),(R u35 (R Z1789 u3 3) 35)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7284,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,(R (R (R Z4354 u27 27) u91 91) u117 117)⟩,⟨⟨Z904,(R (R Z5461 u27 27) u91 91),Z904,Z904⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6596,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z7624,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩,(R Z4778 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4840 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,(R (R (R Z5484 u27 27) u91 91) u117 117),Z974,Z974⟩,⟨(R (R Z2078 u100 100) u103 103),Z6715,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3359,Z7718,Z3359,Z3359⟩⟩,⟨⟨Z294,Z5026,Z294,Z294⟩,⟨Z1195,(R Z5658 u100 100),Z1195,Z1195⟩,⟨(R Z2290 u100 100),Z6853,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3609⟩,⟨⟨Z488,(R (R Z5193 u27 27) u91 91),Z488,Z488⟩,⟨(R (R Z1603 u87 87) u127 127),Z5956,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R Z2584 u58 58),Z7022,(R Z2584 u58 58),(R Z2584 u58 58)⟩,(R (R Z3992 u27 27) u91 91)⟩,⟨⟨Z696,(R Z5403 u114 114),Z696,Z696⟩,⟨Z1874,Z6288,Z1874,Z1874⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7490,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4530 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z990 28),(R (R (R (R Z5505 u27 27) u91 91) u117 117) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6756,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3418,Z7784,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5088 u27 27) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1228,(R (R Z5702 u100 100) u117 117),Z1228,Z1228⟩,⟨(R u126 Z2380 126),Z6878,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3691⟩,⟨⟨Z546,(R Z5223 u100 100),Z546,Z546⟩,⟨(R u35 (R u1 Z1672 1) 35),Z6032,(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨(R Z2663 u99 99),Z7089,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z4134⟩,⟨⟨(R u16 Z777 16),(R (R (R Z5430 u27 27) u91 91) u127 127),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6428,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7555,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,Z4654⟩⟩,⟨⟨⟨Z156,Z4914,Z156,Z156⟩,⟨Z1023,(R (R Z5531 u100 100) u127 127),Z1023,Z1023⟩,⟨(R u35 Z2198 35),Z6795,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3472,Z7834,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z392 1),Z5117,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,(R Z5787 u127 127),Z1322,Z1322⟩,⟨Z2412,Z6898,Z2412,Z2412⟩,Z3762⟩,⟨⟨Z574,Z5277,Z574,Z574⟩,⟨(R (R Z1759 u100 100) u114 114),Z6116,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u124 Z2701 124),Z7232,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z4278⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5447 u27 27) u91 91) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1973 u118 118),Z6504,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2963 121),Z7601,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4740⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R (R Z4962 u27 27) u91 91) u117 117),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u54 Z1083 54),(R Z5585 u127 127),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2246,Z6816,Z2246,Z2246⟩,Z3522⟩,⟨⟨Z456,(R Z5142 u114 114),Z456,Z456⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5831 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u16 Z2472 16),Z6963,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3861⟩,⟨⟨(R (R Z623 u5 5) u15 15),(R (R Z5309 u117 117) u127 127),(R (R Z623 u5 5) u15 15),(R (R Z623 u5 5) u15 15)⟩,⟨(R u35 Z1820 35),Z6204,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7326,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4390⟩,⟨⟨(R Z913 u114 114),(R (R Z5466 u27 27) u91 91),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2032,Z6620,Z2032,Z2032⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z7632,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩,(R Z4787 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4803 u27 27) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z940 u3 3) u23 23),(R (R (R Z5472 u27 27) u91 91) u127 127),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2044,Z6668,Z2044,Z2044⟩,⟨Z3318,Z7665,Z3318,Z3318⟩⟩,⟨⟨Z247,Z4968,Z247,Z247⟩,⟨Z1103,Z5625,Z1103,Z1103⟩,⟨Z2255,Z6825,Z2255,Z2255⟩,Z3548⟩,⟨⟨Z470,(R Z5161 u117 117),Z470,Z470⟩,⟨(R Z1496 u94 94),(R Z5840 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6969,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3881⟩,⟨⟨Z650,(R (R Z5318 u27 27) u91 91),Z650,Z650⟩,⟨(R u35 Z1825 35),Z6232,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2830,Z7366,Z2830,Z2830⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4853 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z979 28),(R (R (R Z5490 u27 27) u91 91) u117 117),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u57 Z2089 57),Z6731,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z7724,Z3378,Z3378⟩⟩,⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23),(R (R Z5053 u117 117) u127 127),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23)⟩,⟨(R Z1206 u23 23),(R Z5673 u100 100),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6860,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3632⟩,⟨⟨Z493,(R (R Z5211 u27 27) u91 91),Z493,Z493⟩,⟨(R u28 (R u16 Z1612 16) 28),Z5980,(R u28 (R u16 Z1612 16) 28),(R u28 (R u16 Z1612 16) 28)⟩,⟨(R u35 Z2623 35),Z7029,(R u35 Z2623 35),(R u35 Z2623 35)⟩,Z4018⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5412 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1888,Z6368,Z1888,Z1888⟩,⟨(R u54 Z2881 54),Z7499,(R u54 Z2881 54),(R u54 Z2881 54)⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4889 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z5513,Z1003,Z1003⟩,⟨Z2173,Z6762,Z2173,Z2173⟩,⟨Z3428,Z7789,Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z5093 u27 27) u91 91),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1233 u87 87),(R Z5731 u127 127),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3712⟩,⟨⟨(R u28 (R u16 Z552 16) 28),(R Z5243 u117 117),(R u28 (R u16 Z552 16) 28),(R u28 (R u16 Z552 16) 28)⟩,⟨(R u65 Z1704 65),Z6056,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2670,Z7147,Z2670,Z2670⟩,Z4162⟩,⟨⟨Z811,(R (R Z5435 u27 27) u91 91),Z811,Z811⟩,⟨Z1937,Z6448,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7564,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4932,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R Z1049 u5 5) u23 23),Z5559,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2222,Z6803,Z2222,Z2222⟩,⟨Z3493,Z7847,Z3493,Z3493⟩⟩,⟨⟨(R u65 Z421 65),Z5124,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1405 28),(R Z5811 u117 117),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2427 u15 15),Z6912,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3799⟩,⟨⟨(R Z594 u80 80),(R Z5288 u117 117),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6140,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u54 Z2729 54),Z7261,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R (R Z4330 u27 27) u91 91)⟩,⟨⟨Z882,(R (R Z5454 u27 27) u91 91),Z882,Z882⟩,⟨(R u35 (R u7 Z1984 7) 35),Z6528,(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7609,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩,(R Z4756 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4807 u27 27) u91 91) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u87 87),(R (R Z5476 u27 27) u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2054,Z6688,Z2054,Z2054⟩,⟨Z3326,Z7676,Z3326,Z3326⟩⟩,⟨⟨(R Z270 u5 5),Z4983,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R Z1123 u94 94),(R Z5638 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u124 Z2271 124),Z6835,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3582⟩,⟨⟨Z478,(R Z5177 u127 127),Z478,Z478⟩,⟨(R (R (R Z1574 u15 15) u23 23) u27 27),(R Z5854 u114 114),(R (R (R Z1574 u15 15) u23 23) u27 27),(R (R (R Z1574 u15 15) u23 23) u27 27)⟩,⟨(R u57 Z2509 57),Z6986,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3886⟩,⟨⟨(R u16 Z654 16),(R (R (R Z5323 u27 27) u91 91) u117 117),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1830,Z6252,Z1830,Z1830⟩,⟨Z2839,Z7384,Z2839,Z2839⟩,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨Z35,Z4861,Z35,Z35⟩,⟨Z983,(R (R (R (R Z5495 u27 27) u91 91) u114 114) u117 117),Z983,Z983⟩,⟨(R u121 Z2117 121),Z6743,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,Z7770,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z324 71),Z5064,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1221,(R (R Z5686 u100 100) u127 127),Z1221,Z1221⟩,⟨Z2336,Z6871,Z2336,Z2336⟩,Z3647⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u27 27),(R (R Z5215 u27 27) u91 91),(R (R (R Z519 u3 3) u15 15) u27 27),(R (R (R Z519 u3 3) u15 15) u27 27)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6000,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2644,Z7048,Z2644,Z2644⟩,Z4038⟩,⟨⟨(R u71 Z748 71),(R (R Z5422 u27 27) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1897 u5 5),Z6392,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u54 Z2890 54),Z7520,(R u54 Z2890 54),(R u54 Z2890 54)⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4905,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1012,Z5518,Z1012,Z1012⟩,⟨(R Z2183 u122 122),Z6773,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3445,Z7806,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5097 u27 27) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1271 121),(R Z5747 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2396,Z6889,Z2396,Z2396⟩,Z3733⟩,⟨⟨(R u16 Z557 16),(R Z5262 u114 114),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1723,Z6080,Z1723,Z1723⟩,⟨Z2682,Z7168,Z2682,Z2682⟩,(R Z4206 u100 100)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5439 u27 27) u91 91) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1955,Z6472,Z1955,Z1955⟩,⟨(R u121 Z2956 121),Z7580,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨Z179,(R (R Z4952 u27 27) u91 91),Z179,Z179⟩,⟨(R Z1074 u117 117),(R Z5565 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2238,Z6807,Z2238,Z2238⟩,Z3501⟩,⟨⟨(R u65 Z428 65),(R Z5129 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R Z1415 u27 27) 28),Z5820,(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨(R Z2449 u103 103),Z6926,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3824⟩,⟨⟨Z599,Z5295,Z599,Z599⟩,⟨(R u35 Z1782 35),Z6168,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7280,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R (R (R Z4348 u27 27) u91 91) u114 114)⟩,⟨⟨Z892,(R (R (R Z5458 u27 27) u91 91) u114 114),Z892,Z892⟩,⟨(R u7 Z1992 7),Z6584,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z7621,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩,(R (R Z4769 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4812 u27 27) u91 91) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R (R Z5481 u27 27) u91 91),Z971,Z971⟩,⟨Z2072,Z6712,Z2072,Z2072⟩,⟨Z3353,Z7702,Z3353,Z3353⟩⟩,⟨⟨Z291,(R Z4994 u100 100),Z291,Z291⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5647 u117 117),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u124 Z2280 124),Z6850,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3596⟩,⟨⟨Z485,Z5184,Z485,Z485⟩,⟨Z1582,(R (R Z5861 u114 114) u127 127),Z1582,Z1582⟩,⟨Z2564,Z7011,Z2564,Z2564⟩,Z3984⟩,⟨⟨Z683,Z5368,Z683,Z683⟩,⟨Z1836,Z6276,Z1836,Z1836⟩,⟨(R Z2850 u23 23),Z7390,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R (R Z4510 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4875 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z987 28),(R (R Z5500 u27 27) u91 91),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2125 121),Z6751,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3413,Z7774,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z335 7),Z5078,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1225,(R (R Z5698 u100 100) u117 117),Z1225,Z1225⟩,⟨Z2346,Z6875,Z2346,Z2346⟩,Z3666⟩,⟨⟨(R Z543 u91 91),(R (R Z5219 u27 27) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1659,Z6020,Z1659,Z1659⟩,⟨(R Z2660 u99 99),Z7062,(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R Z4076 u100 100)⟩,⟨⟨(R u16 Z770 16),(R (R Z5426 u27 27) u91 91),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6408,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨Z2911,Z7552,Z2911,Z2911⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4911,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1020 u92 92),(R (R Z5526 u100 100) u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2189,Z6777,Z2189,Z2189⟩,⟨Z3469,Z7813,Z3469,Z3469⟩⟩,⟨⟨(R Z386 u80 80),Z5102,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 Z1290 28),(R Z5776 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2404,Z6895,Z2404,Z2404⟩,Z3754⟩,⟨⟨(R u28 (R u16 Z563 16) 28),Z5272,(R u28 (R u16 Z563 16) 28),(R u28 (R u16 Z563 16) 28)⟩,⟨Z1735,Z6100,Z1735,Z1735⟩,⟨(R Z2691 u60 60),Z7223,(R Z2691 u60 60),(R Z2691 u60 60)⟩,(R (R Z4254 u27 27) u91 91)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5444 u27 27) u91 91) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,Z6488,Z1965,Z1965⟩,⟨(R u121 Z2960 121),Z7586,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4735⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4957 u27 27) u91 91),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1079,(R Z5580 u127 127),Z1079,Z1079⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,Z3517⟩,⟨⟨Z440,(R (R Z5137 u100 100) u127 127),Z440,Z440⟩,⟨(R (R u28 Z1420 28) u60 60),(R Z5825 u114 114),(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨Z2454,Z6947,Z2454,Z2454⟩,Z3837⟩,⟨⟨Z618,(R (R Z5302 u114 114) u127 127),Z618,Z618⟩,⟨(R u35 (R Z1790 u3 3) 35),Z6188,(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7291,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,(R (R Z4358 u27 27) u91 91)⟩,⟨⟨Z907,(R (R (R Z5463 u27 27) u91 91) u127 127),Z907,Z907⟩,⟨(R u7 Z1997 7),Z6600,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7625,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4780 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4842 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z975 28),(R (R Z5485 u27 27) u91 91),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z2079 u100 100) u103 103),Z6718,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3372,Z7719,Z3372,Z3372⟩⟩,⟨⟨Z295,Z5031,Z295,Z295⟩,⟨Z1197,(R Z5663 u100 100),Z1197,Z1197⟩,⟨Z2295,Z6854,Z2295,Z2295⟩,Z3610⟩,⟨⟨Z489,(R Z5202 u114 114),Z489,Z489⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),Z5960,(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨Z2613,Z7023,Z2613,Z2613⟩,(R Z4002 u100 100)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5404 u114 114) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1876,Z6292,Z1876,Z1876⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z7495,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z997,(R (R (R Z5507 u27 27) u91 91) u127 127),Z997,Z997⟩,⟨(R (R Z2159 u46 46) u58 58),Z6758,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3422,Z7785,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R Z5089 u27 27) u91 91),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1229 u87 87),(R (R (R Z5704 u100 100) u117 117) u127 127),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u126 Z2382 126),Z6879,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3696⟩,⟨⟨(R u16 Z547 16),Z5227,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u65 Z1692 65),Z6036,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u99 99),Z7101,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z4138⟩,⟨⟨(R u16 (R Z779 u15 15) 16),(R (R (R Z5431 u27 27) u91 91) u100 100),(R u16 (R Z779 u15 15) 16),(R u16 (R Z779 u15 15) 16)⟩,⟨Z1924,Z6432,Z1924,Z1924⟩,⟨(R (R Z2926 u118 118) u128 128),Z7556,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,Z4662⟩⟩,⟨⟨⟨Z157,(R Z4917 u117 117),Z157,Z157⟩,⟨Z1032,Z5534,Z1032,Z1032⟩,⟨(R u35 Z2204 35),Z6798,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3473,Z7835,Z3473,Z3473⟩⟩,⟨⟨(R u1 Z398 1),Z5118,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5790 u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2413,Z6899,Z2413,Z2413⟩,Z3763⟩,⟨⟨Z576,(R Z5279 u114 114),Z576,Z576⟩,⟨(R Z1760 u100 100),Z6120,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u124 Z2710 124),Z7239,(R u124 Z2710 124),(R u124 Z2710 124)⟩,(R (R Z4318 u27 27) u91 91)⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5448 u27 27) u91 91) u100 100) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1974 u118 118),Z6512,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7602,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4963 u27 27) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1086 54),(R (R Z5592 u100 100) u114 114),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z2247,Z6817,Z2247,Z2247⟩,Z3524⟩,⟨⟨Z459,(R Z5151 u114 114),Z459,Z459⟩,⟨Z1484,(R Z5832 u117 117),Z1484,Z1484⟩,⟨(R (R Z2475 u46 46) u64 64),Z6965,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3866⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5311 u127 127),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨(R u35 Z1821 35),Z6212,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2825,Z7328,Z2825,Z2825⟩,Z4392⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5467 u27 27) u91 91) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2035,Z6628,Z2035,Z2035⟩,⟨Z3231,Z7637,Z3231,Z3231⟩,(R (R Z4799 u27 27) u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31868 ok31868)
