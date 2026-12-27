import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s37763 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 130856380121096) (lf 90117)) (node (lf 3288653833) (lf 100062672109592) (lf 3288653833) (lf 3288653833)) (node (lf 7449862223) (lf 900825483422728250) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 1103475376589717516) (lf 2056419) (lf 2056419))) (node (node (lf 1269899) (lf 1035913685262712860) (lf 7305649324896429572116) (lf 1269899)) (node (lf 16040452267) (lf 9150359765465805717532) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248573974) (lf 12885770304) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140204310388959) (lf 1130525562596212762) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5704458261) (lf 9329000506) (lf 8191246163922941165590) (lf 5704458261)) (node (lf 34638576115739) (lf 864785690750566444) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305049) (lf 737366) (lf 15101305049) (lf 15101305049)) (node (lf 3522845) (lf 134702926594110) (lf 3522845) (lf 3522845))) (node (node (lf 8117414155484147122316) (lf 123154362794070) (lf 855785096081817648) (lf 8117414155484147122316)) (node (lf 125908377215173) (lf 864791188308705334) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030211084363) (lf 123152416637018) (lf 61030211084363) (lf 61030211084363)) (node (lf 3260747) (lf 118757188075528) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597573) (lf 85770966892568) (lf 8781316788803793485836) (lf 1597573)) (node (lf 95668988559498) (lf 1026926274868150296) (lf 95668988559498) (lf 95668988559498)) (node (lf 1513262256791076880) (lf 1117002666804314170) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8523800663) (lf 1103472078591655956) (lf 8523800663) (lf 8523800663))) (node (node (lf 253963) (lf 94567328858156) (lf 855785094202769428) (lf 253963)) (node (lf 12953460881) (lf 8412580074508629049372) (lf 12953460881) (lf 12953460881)) (node (lf 50033349713947) (lf 9150620994035402981440) (lf 50033349713947) (lf 50033349713947)) (node (lf 3285391) (lf 1103496268921569316) (lf 3285391) (lf 3285391))) (node (node (lf 84023517438318590189256710) (lf 105562176831552) (lf 7305658340891777351716) (lf 84023517438318590189256710)) (node (lf 69823216705591) (lf 8486367059599694495788) (lf 69823216705591) (lf 69823216705591)) (node (lf 1035953273856082082) (lf 139653010145376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375405) (lf 1130512370872401982) (lf 3375405) (lf 3375405))) (node (node (lf 1335331) (lf 139647037456474) (lf 999903583229689918) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8486367065097252634678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676909) (lf 9371981940512506298464) (lf 15906676909) (lf 15906676909)) (node (lf 3359067) (lf 118757590777864) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 9060401176) (lf 7010528436916257636364) (lf 2483134469)) (node (lf 130304007577771) (lf 16643981336) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 125351037157434) (lf 14295916739) (lf 14295916739)) (node (lf 3080313) (lf 1103473178237517846) (lf 3080313) (lf 3080313))) (node (node (lf 1140957193) (lf 954863185621057590) (lf 8191291198819703324692) (lf 1140957193)) (node (lf 34638307680295) (lf 139648446742556) (lf 34638307680295) (lf 34638307680295)) (node (lf 123160135106716) (lf 109957203279944) (lf 123160135106716) (lf 123160135106716)) (node (lf 3260685) (lf 1130514568285077542) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 14227767307) (lf 972886382169604132) (lf 50031738740763)) (node (lf 175926223028272) (lf 125355869110316) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365639) (lf 1117009263874228308) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522871) (lf 134704671539270) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 1144040758250029158) (lf 122060287705182) (lf 1351717)) (node (lf 1477224663142137864) (lf 123157516910646) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 140203773452463) (lf 134700509380616) (lf 140203773452463) (lf 140203773452463)) (node (lf 3457381) (lf 891806189405683720) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 85765799510027) (lf 6124994653782087483412) (lf 581639)) (node (lf 3288719403) (lf 139646433181720) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 1117019159478976570) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 134704671146006) (lf 2056413) (lf 2056413))) (node (node (lf 3422773267) (lf 105557411708939) (lf 8191102048734865047574) (lf 3422773267)) (node (lf 135802505322663) (lf 9150593952646429409308) (lf 135802505322663) (lf 135802505322663)) (node (lf 139653010940110) (lf 8486529204579442917448) (lf 139653010940110) (lf 139653010940110)) (node (lf 3277079) (lf 1130514568553513002) (lf 3277079) (lf 3277079))) (node (node (lf 1279072873654419468) (lf 16644104312) (lf 999900283486847014) (lf 1279072873654419468)) (node (lf 13356277955) (lf 1035922479141044268) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 136347495645270) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 765688905285599240) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 864785690750451736) (lf 1071975471858434118) (lf 1368103)) (node (lf 12175328519692063694858) (lf 1008906378532306998) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1007715) (lf 138001997414408) (lf 1007715) (lf 1007715)) (node (lf 3342703) (lf 118760006991880) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548871) (lf 3506557) (lf 6051198665889813790732) (lf 548871)) (node (lf 162730942431240) (lf 475160) (lf 162730942431240) (lf 162730942431240)) (node (lf 16040730831) (lf 105559156588602) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 134702523580428) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 819749699509993516) (lf 8191093040436098662420) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 819740900128636956) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 954868681233039424) (lf 136904298930377) (lf 136904298930377)) (node (lf 1148555360443678942) (lf 1103475378200330276) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 117108525670533) (lf 139647037456442) (lf 972867689800564762) (lf 117108525670533)) (node (lf 11585104751532957909018) (lf 94564040261676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1859683) (lf 868438) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 134703463465030) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 126450683002891) (lf 118759605272624) (lf 4228112407)) (node (lf 954873085387358340) (lf 100061329965110) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61030076801067) (lf 125351439925338) (lf 61030076801067) (lf 61030076801067)) (node (lf 3211601) (lf 747680004065902600) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1204363) (lf 94567328481304) (lf 7453160222693544607756) (lf 1204363)) (node (lf 24741897609229) (lf 13422362648) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206729) (lf 737338) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 1130500273425743892) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 94565113888779) (lf 936849887495585812) (lf 81605370723245044590002182)) (node (lf 483379) (lf 8412616103305648078876) (lf 483379) (lf 483379)) (node (lf 104576584816600607743361050) (lf 9372062987713613070400) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3449251) (lf 1130525563267301412) (lf 3449251) (lf 3449251))) (node (node (lf 100065692762246) (lf 13422878792) (lf 828759099465662500) (lf 100065692762246)) (node (lf 96114251527134608588390430) (lf 7822320301741961707564) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603340847750594596) (lf 15435907174) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3522861) (lf 138003206357054) (lf 3522861) (lf 3522861))) (node (node (lf 3422871587) (lf 1035951068658057312) (lf 936856486981271620) (lf 3422871587)) (node (lf 927851487757353094) (lf 109963377180726) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076833839) (lf 9371981942711529554020) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539291) (lf 891802890870751240) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630814725) (lf 123151744958475) (lf 8191120057635816423436) (lf 4630814725)) (node (lf 97318390243469) (lf 1026937269984591896) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531274456545771588) (lf 123151745499194) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1121531563521802424) (lf 1103478675795738646) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5435957257) (lf 100064886964278) (lf 6272586621870053474326) (lf 5435957257)) (node (lf 65425170161687) (lf 954848890023739420) (lf 65425170161687) (lf 65425170161687)) (node (lf 69825498701911) (lf 109958277021768) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 138003206160422) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 1138774) (lf 999917875538673700) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 139649520484396) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 9371954912317672259668) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473723) (lf 1130517869235929162) (lf 3473723) (lf 3473723))) (node (node (lf 827429) (lf 136348770959466) (lf 972891881472655422) (lf 827429)) (node (lf 119311039013063) (lf 139650191573046) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040960177) (lf 134701314785288) (lf 16040960177) (lf 16040960177)) (node (lf 3408231) (lf 891809487940616200) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1677795333) (lf 10469212171) (lf 7010438369321756573716) (lf 1677795333)) (node (lf 3154468903) (lf 1035953265466703896) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 1144050653250650170) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 1130493676758532122) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 475147) (lf 8191120063133374562326) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 9372062967922403770396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690051153) (lf 9150620998433449492552) (lf 53332690051153) (lf 53332690051153)) (node (lf 3490073) (lf 1130534359763107882) (lf 3490073) (lf 3490073))) (node (node (lf 14832345243) (lf 17046790270) (lf 972885282792177702) (lf 14832345243)) (node (lf 13624729795) (lf 8486511174787770613804) (lf 13624729795) (lf 13624729795)) (node (lf 1892581) (lf 1117015860944044118) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 909804095508938760) (lf 3342661) (lf 3342661))) (node (node (lf 6912598055) (lf 94563771711512) (lf 6912598055) (lf 6912598055)) (node (lf 13624688778) (lf 1144014369366687798) (lf 13624688778) (lf 13624688778)) (node (lf 811059) (lf 16443441160) (lf 811059) (lf 811059)) (node (lf 3506547) (lf 999906875724562440) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286739) (lf 3408255) (lf 828743704692031500) (lf 286739)) (node (lf 58827831894059) (lf 126450682773528) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 1116998268757737530) (lf 14966972615) (lf 14966972615)) (node (lf 2007269) (lf 1130512367516958732) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 11543085067) (lf 7674593213570546450452) (lf 6346382602072256233604)) (node (lf 4362477585) (lf 85767678803996) (lf 4362477585) (lf 4362477585)) (node (lf 136354006204616) (lf 1116998268757917760) (lf 136354006204616) (lf 136354006204616)) (node (lf 9408965512754617893054) (lf 134702523777060) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 116558232961156) (lf 12885426187) (lf 7453250302382673575962) (lf 116558232961156)) (node (lf 12953559197) (lf 1116987273641410604) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 15301640282) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 138002669437008) (lf 3457321) (lf 3457321))) (node (node (lf 15100780689) (lf 139646433148939) (lf 972885283463266352) (lf 15100780689)) (node (lf 1026937276696404100) (lf 100062672142390) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 109412288176133265261609002) (lf 1117019159478976602) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391829) (lf 891795194289242120) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 9328607256) (lf 7453178237092054122508) (lf 1597587)) (node (lf 59926672416781) (lf 1117002666804314136) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 868410) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 1130512368053829652) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695889) (lf 1144008872681259052) (lf 972881983049285652) (lf 1695889)) (node (lf 12282388643) (lf 116558702215196) (lf 12282388643) (lf 12282388643)) (node (lf 6241869909) (lf 123158724870216) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 1130500274633703462) (lf 3178761) (lf 3178761))) (node (node (lf 1261021641035644936) (lf 109960223211592) (lf 855785095276511268) (lf 1261021641035644936)) (node (lf 140200686117039) (lf 8412616112101741101100) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369789637) (lf 17046683754) (lf 15369789637) (lf 15369789637)) (node (lf 3391797) (lf 1103492972534120516) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 1144037459715145824) (lf 936857586492899398) (lf 12013838499)) (node (lf 1035941177349128326) (lf 8412616117599299239990) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503584176538181550126) (lf 1144040757645885542) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3375457) (lf 101166210138120) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 126452897726488) (lf 936849886958714892) (lf 11074183301)) (node (lf 130303739076749) (lf 6040502296) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531274456545656852) (lf 136347495645242) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1007707) (lf 1103486372377247766) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 1008906381418037302) (lf 6493992586751244533782) (lf 14026940557)) (node (lf 105015777091763) (lf 1116978477548617756) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451407) (lf 1026930672914874440) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326223) (lf 1130534359494672422) (lf 3326223) (lf 3326223))) (node (node (lf 10403070090) (lf 15033491552) (lf 7305703377987562766374) (lf 10403070090)) (node (lf 12953559225) (lf 94564040491052) (lf 12953559225) (lf 12953559225)) (node (lf 16040911075) (lf 9371981933915436531796) (lf 16040911075) (lf 16040911075)) (node (lf 3277119) (lf 134704671621200) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565667) (lf 85765799510040) (lf 8191246189211708604484) (lf 125905692565667)) (node (lf 14027399365) (lf 9371900852629469298742) (lf 14027399365) (lf 14027399365)) (node (lf 1941713) (lf 138000520839176) (lf 1941713) (lf 1941713)) (node (lf 3359083) (lf 107764488110088) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4899151881) (lf 954848892238331932) (lf 6125012668180596998164) (lf 4899151881)) (node (lf 7449468967) (lf 1144040757645852696) (lf 7449468967) (lf 7449468967)) (node (lf 47834326425623) (lf 900825485704495168) (lf 47834326425623) (lf 47834326425623)) (node (lf 1126034063100707004) (lf 134702523695130) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14161207443) (lf 5771837451) (lf 891813891356016662) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 100067101294636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520556802128) (lf 14227783764) (lf 193520556802128) (lf 193520556802128)) (node (lf 3244315) (lf 1130512369932877872) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 116557292978260) (lf 972891879862042662) (lf 121506572230797)) (node (lf 15235375299) (lf 1026915280154820652) (lf 15235375299) (lf 15235375299)) (node (lf 1892553) (lf 1144039658134208598) (lf 1892553) (lf 1892553)) (node (lf 3260743) (lf 738671705165299720) (lf 3260743) (lf 3260743))) (node (node (lf 127005875364007) (lf 94565113888792) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436465223) (lf 9150593966940080570422) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 138004682096648) (lf 2056437) (lf 2056437)) (node (lf 3424633) (lf 118760543928328) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 7453151215494289850380) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 12885426200) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 1008916274136809530) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 1130525561656688652) (lf 8121147495) (lf 8121147495))) (node (node (lf 774704907278172292) (lf 94567060389932) (lf 972870987932844052) (lf 774704907278172292)) (node (lf 12953460911) (lf 1116978477548388380) (lf 12953460911) (lf 12953460911)) (node (lf 52233044189211) (lf 105560230543424) (lf 52233044189211) (lf 52233044189211)) (node (lf 3219847) (lf 1103489671851704356) (lf 3219847) (lf 3219847))) (node (node (lf 47830433718291) (lf 105559156588555) (lf 118759605092378) (lf 47830433718291)) (node (lf 35738356244535) (lf 864785692227010604) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 17046683738) (lf 15369789635) (lf 15369789635)) (node (lf 3244331) (lf 138003608961118) (lf 3244331) (lf 3244331))) (node (node (lf 15033663632) (lf 126452897726554) (lf 999917876343980080) (lf 15033663632)) (node (lf 56630687899719) (lf 105565330604086) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742765) (lf 1144050653250650202) (lf 7315742765) (lf 7315742765)) (node (lf 3539285) (lf 747682203089190920) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 1138712) (lf 828753600296828940) (lf 1409359877)) (node (lf 11068532857727317475340) (lf 15033171992) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839151171) (lf 116555346772026) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 1130534358286712852) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 864791193073483830) (lf 7674737328758622568468) (lf 1695879)) (node (lf 20669939732) (lf 125354795368476) (lf 20669939732) (lf 20669939732)) (node (lf 6241820701) (lf 136352864600136) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 1103489671985922086) (lf 3326217) (lf 3326217))) (node (node (lf 153933305774088) (lf 1035937874518523976) (lf 118759605174308) (lf 153933305774088)) (node (lf 139650863194286) (lf 116559775957036) (lf 139650863194286) (lf 139650863194286)) (node (lf 15906676901) (lf 1117009263874195540) (lf 15906676901) (lf 15906676901)) (node (lf 3522869) (lf 1130534361507938372) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 1117018060974129252) (lf 118760813297738) (lf 15235080355)) (node (lf 44535120453641) (lf 9371846809433940754486) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 137998641561608) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 118758396182536) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 139647037456408) (lf 8191264172823892541452) (lf 1105927)) (node (lf 8707709976289488486540) (lf 139646433148952) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 117112149942421) (lf 1035953265466703930) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007709) (lf 1130512368188047382) (lf 1007709) (lf 1007709))) (node (node (lf 1204243) (lf 100064887128118) (lf 828753600967917590) (lf 1204243)) (node (lf 101717107859607) (lf 85769021243420) (lf 101717107859607) (lf 101717107859607)) (node (lf 105785658223678075989245982) (lf 1144024264971337800) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277077) (lf 138001058709546) (lf 3277077) (lf 3277077))) (node (node (lf 1279038238836817932) (lf 15435874315) (lf 891813892429758502) (lf 1279038238836817932)) (node (lf 1597507) (lf 1116987273641639980) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 123151745499222) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 134706148081774) (lf 3408193) (lf 3408193))) (node (node (lf 1026915284114751620) (lf 1026906483658555416) (lf 1071975471724216388) (lf 1026915284114751620)) (node (lf 1663051) (lf 1035927976699150390) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 138001460477960) (lf 1007735) (lf 1007735)) (node (lf 3162479) (lf 14497021960) (lf 3162479) (lf 3162479)))) (node (node (node (lf 221195) (lf 85771235835932) (lf 6493992585651732906004) (lf 221195)) (node (lf 12819243183) (lf 7379472334386467536924) (lf 12819243183) (lf 12819243183)) (node (lf 65426780905495) (lf 12885606464) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529118) (lf 1130512368456482842) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220629) (lf 9328869434) (lf 972881983183503382) (lf 1220629)) (node (lf 16644513974) (lf 8486322023603420708908) (lf 16644513974) (lf 16644513974)) (node (lf 123710025179345) (lf 126458065109076) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375389) (lf 134704671359024) (lf 3375389) (lf 3375389))) (node (node (lf 12684861581) (lf 1144030862645379156) (lf 118759605223466) (lf 12684861581)) (node (lf 11953868501719538221060) (lf 9371981911925203976236) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16711983305) (lf 136347495776342) (lf 16711983305) (lf 16711983305)) (node (lf 3457353) (lf 855765297221763080) (lf 3457353) (lf 3457353))) (node (node (lf 1035927981531652230) (lf 100061329932312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6375989323) (lf 9371981917422762115126) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 1130488178260787212) (lf 2056439) (lf 2056439)) (node (lf 3539321) (lf 118761215098888) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 1071978764487606280) (lf 155653)) (node (lf 3288637449) (lf 1116992771199516696) (lf 3288637449) (lf 3288637449)) (node (lf 14027448523) (lf 12885426234) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 1130496974353940492) (lf 2056403) (lf 2056403))) (node (node (lf 1400971) (lf 1035913685531148316) (lf 7453223277486374420500) (lf 1400971)) (node (lf 12819226791) (lf 7379517370382741323804) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493385) (lf 136352327729216) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310388927) (lf 1130534358689366042) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5704491029) (lf 136348502523962) (lf 972891878788300822) (lf 5704491029)) (node (lf 34638576050203) (lf 900814488306401324) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305041) (lf 15033172054) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 138001461477438) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 123151745466379) (lf 882806693846089776) (lf 2080595991)) (node (lf 117111478853765) (lf 900819985864540214) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030211084331) (lf 1117015860944044122) (lf 61030211084331) (lf 61030211084331)) (node (lf 3293515) (lf 999880487445102600) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204359) (lf 85763786211339) (lf 6051207673089068548108) (lf 1204359)) (node (lf 1417261) (lf 1035933474257109016) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 1144024264971190330) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 1130493676355878932) (lf 8523800631) (lf 8523800631))) (node (node (lf 385035) (lf 1008900880973791243) (lf 882806691967041556) (lf 385035)) (node (lf 864788446912544912) (lf 8486367050803601473564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825608357357961290) (lf 9371981922920320254016) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293443) (lf 1130517866685792292) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546408279781031942) (lf 1116998269764829248) (lf 972868789983297572) (lf 84023517546408279781031942)) (node (lf 69823216705583) (lf 864785693569187884) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 15301689444) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 1130514569895690302) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 139646433181707) (lf 1071961177267748926) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 864791191127326774) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 1117015860944126048) (lf 1957999) (lf 1957999)) (node (lf 3391835) (lf 765702099425329160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630618117) (lf 9060433944) (lf 7305676342096147333132) (lf 4630618117)) (node (lf 95119232770189) (lf 17046683672) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 7114244154) (lf 14295916691) (lf 14295916691)) (node (lf 16712130777) (lf 747680009770287126) (lf 16712130777) (lf 16712130777))) (node (node (lf 3288473613) (lf 954863185889493046) (lf 999917874464931860) (lf 3288473613)) (node (lf 34638307680279) (lf 954848888949997596) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826911) (lf 1008916274136924232) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 1103496269055787046) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 14228217940) (lf 8191246171619522560036) (lf 85231410240267290920763402)) (node (lf 21475369022) (lf 126455380754476) (lf 21475369022) (lf 21475369022)) (node (lf 56631493189671) (lf 1144030862041104468) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359035) (lf 1130525565549002822) (lf 3359035) (lf 3359035))) (node (node (lf 303139) (lf 1144040757645852683) (lf 130856380727406) (lf 303139)) (node (lf 114912455614661) (lf 125356540198966) (lf 114912455614661) (lf 114912455614661)) (node (lf 1144045712428351662) (lf 137999044263944) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3506533) (lf 118758664650760) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1237127) (lf 85771235573788) (lf 6272568606372032331796) (lf 1237127)) (node (lf 3288719399) (lf 1026943867054456856) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 1144040757645852730) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056381) (lf 1103503964563554326) (lf 2056381) (lf 2056381))) (node (node (lf 5570256915) (lf 109960223064122) (lf 6494019608349008805910) (lf 5570256915)) (node (lf 135802505322647) (lf 1026906484061798428) (lf 135802505322647) (lf 135802505322647)) (node (lf 139653010940110) (lf 1026930673317609544) (lf 139653010940110) (lf 139653010940110)) (node (lf 3326231) (lf 1130517867088445482) (lf 3326231) (lf 3326231))) (node (node (lf 10537361557) (lf 16643981323) (lf 1071957877524906022) (lf 10537361557)) (node (lf 13624713411) (lf 94565114265644) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 139646433181782) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178821) (lf 792710503452475400) (lf 3178821) (lf 3178821))) (node (node (lf 3691307043) (lf 900814488306286616) (lf 999917878491463760) (lf 3691307043)) (node (lf 99740291233317385788735498) (lf 1026920777310224438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007699) (lf 138002265882632) (lf 1007699) (lf 1007699)) (node (lf 3482023) (lf 909834881834975240) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 6124985642184786214924) (lf 155659)) (node (lf 1400875) (lf 116553870163992) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1026926274868150330) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 138001058463756) (lf 1728691) (lf 1728691))) (node (node (lf 9887580933094851559428) (lf 94561892663307) (lf 6494001592850987663380) (lf 9887580933094851559428)) (node (lf 3288719405) (lf 8264961085922410414108) (lf 3288719405) (lf 3288719405)) (node (lf 1117015867454554312) (lf 9371900858127027437632) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1148555360443678910) (lf 1130496975964553252) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 85771907383428) (lf 139646432919563) (lf 828753601236353050) (lf 85771907383428)) (node (lf 11585104751532957843482) (lf 1026915279751823404) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6913040483) (lf 16643981398) (lf 6913040483) (lf 6913040483)) (node (lf 3375401) (lf 138001998348358) (lf 3375401) (lf 3375401))) (node (node (lf 6375596055) (lf 136348502523990) (lf 1071957878195994672) (lf 6375596055)) (node (lf 1026930679425286276) (lf 100061598400566) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076604459) (lf 1117018059967332442) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244369) (lf 792716001010696200) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 100064618266648) (lf 6272586616372495335436) (lf 1335435)) (node (lf 59926403964941) (lf 109957203165208) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027399313) (lf 15033172026) (lf 14027399313) (lf 14027399313)) (node (lf 17114800375) (lf 134702523645972) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187979) (lf 94567328989228) (lf 118759605043220) (lf 1187979)) (node (lf 417827) (lf 8486403079600620503068) (lf 417827) (lf 417827)) (node (lf 104576584825607806998102042) (lf 116561655005256) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 1130534359360454692) (lf 3514795) (lf 3514795))) (node (node (lf 12215050374) (lf 13422911560) (lf 7305703376888051138596) (lf 12215050374)) (node (lf 96114251522628260181950494) (lf 900814489246040108) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603336999258325028) (lf 136354877866086) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211569) (lf 1130525565012131902) (lf 3211569) (lf 3211569))) (node (node (lf 6644097059) (lf 123154362876000) (lf 118760410644548) (lf 6644097059)) (node (lf 8486430125394151096454) (lf 900819986804178998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324303) (lf 1117018059967381604) (lf 69826438324303) (lf 69826438324303)) (node (lf 3277151) (lf 118758261948424) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 125353386082328) (lf 8781415867995595816972) (lf 10000375941)) (node (lf 103915728511117) (lf 1035944469373550616) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531274456545771540) (lf 125351037190202) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2056315) (lf 1130500273559961622) (lf 2056315) (lf 2056315))) (node (node (lf 5436219409) (lf 100064618561590) (lf 828747003898052630) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 9150539909450900865052) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690001951) (lf 1117002666804428872) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244303) (lf 1103503965637296166) (lf 3244303) (lf 3244303))) (node (node (lf 85772310036618) (lf 1106010) (lf 1071975469576732708) (lf 85772310036618)) (node (lf 12953575609) (lf 954857685043019820) (lf 12953575609) (lf 12953575609)) (node (lf 13208400242012121219110) (lf 1026937270387376212) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506491) (lf 138003206455370) (lf 3506491) (lf 3506491))) (node (node (lf 3020201989) (lf 139647037456490) (lf 999917877283504190) (lf 3020201989)) (node (lf 14027399367) (lf 954863182332723254) (lf 14027399367) (lf 14027399367)) (node (lf 1958097) (lf 137999849668616) (lf 1958097) (lf 1958097)) (node (lf 3424615) (lf 936845484885409800) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1677860873) (lf 10470121500) (lf 7453160227091591118868) (lf 1677860873)) (node (lf 4228243499) (lf 1117018059967332376) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 109964048269376) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 1130494776270176282) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 1138746) (lf 828759098526138390) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 819749694074175532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348688) (lf 1117002666804592712) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522841) (lf 138001058758704) (lf 3522841) (lf 3522841))) (node (node (lf 86322065875085) (lf 116557292945492) (lf 7674737338654227218470) (lf 86322065875085)) (node (lf 14161600707) (lf 9150593961442522431532) (lf 14161600707) (lf 14161600707)) (node (lf 16711999717) (lf 1144037459110920278) (lf 16711999717) (lf 16711999717)) (node (lf 3162439) (lf 936825693675814920) (lf 3162439) (lf 3162439))) (node (node (lf 6912663591) (lf 94564040146968) (lf 6912663591) (lf 6912663591)) (node (lf 113263322349706) (lf 8412724203990356328502) (lf 113263322349706) (lf 113263322349706)) (node (lf 679987) (lf 16846094344) (lf 679987) (lf 679987)) (node (lf 3252619) (lf 1071964470836232200) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 7010429357724455305228) (lf 548883)) (node (lf 90067113590792198824411146) (lf 7114014744) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714439) (lf 13422362682) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 1130514566540247052) (lf 2007253) (lf 2007253))) (node (node (lf 702640716170477700) (lf 11543863340) (lf 972868788909555732) (lf 702640716170477700)) (node (lf 11215908654132681342992) (lf 85767947239452) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007624) (lf 1008911876090445888) (lf 136354476007624) (lf 136354476007624)) (node (lf 3162371) (lf 138001058660388) (lf 3162371) (lf 3162371))) (node (node (lf 954848892909928580) (lf 954868683179196480) (lf 882806692369694746) (lf 954848892909928580)) (node (lf 12684992669) (lf 1144008871808286764) (lf 12684992669) (lf 12684992669)) (node (lf 6913024067) (lf 15435874394) (lf 6913024067) (lf 6913024067)) (node (lf 3522857) (lf 16443441336) (lf 3522857) (lf 3522857))) (node (node (lf 15101075613) (lf 123151745499147) (lf 7674737344151785357360) (lf 15101075613)) (node (lf 1630279) (lf 1116992771199549494) (lf 1630279) (lf 1630279)) (node (lf 109412288167125515646877738) (lf 1144040757645852762) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424597) (lf 936831191234035720) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 109960223064088) (lf 8191048000041778364428) (lf 1597603)) (node (lf 59926403915789) (lf 14227767320) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 16643981370) (lf 5839167571) (lf 5839167571)) (node (lf 17114783927) (lf 1130514567077117972) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433739) (lf 100064618299446) (lf 7305793440084505690132) (lf 1433739)) (node (lf 12282388627) (lf 10469687324) (lf 12282388627) (lf 12282388627)) (node (lf 6241869853) (lf 125357748158536) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 134702523793446) (lf 3211529) (lf 3211529))) (node (node (lf 153933305790484) (lf 1008916276754251848) (lf 882806693040783396) (lf 153933305790484)) (node (lf 140200551833775) (lf 900814490588217388) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789605) (lf 139654620758136) (lf 15369789605) (lf 15369789605)) (node (lf 3424565) (lf 1103496271069052996) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 1144037459110920203) (lf 118760544862278) (lf 15235063971)) (node (lf 1646665) (lf 8486403093894271664182) (lf 1646665) (lf 1646665)) (node (lf 110621361574202983892762670) (lf 1144050653250650218) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3408225) (lf 882796790993436680) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 126453166161944) (lf 118759604977676) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 123151745466392) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510599237843) (lf 139646433181754) (lf 121510599237843) (lf 121510599237843)) (node (lf 1007675) (lf 1130507970141470742) (lf 1007675) (lf 1007675))) (node (node (lf 1450129) (lf 1026920779659116598) (lf 828752501456273430) (lf 1450129)) (node (lf 101717107957927) (lf 1008892084881145884) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451359) (lf 1035937872303833160) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178773) (lf 1103478677137915946) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 15033524320) (lf 972874287675736102) (lf 1286173)) (node (lf 12953559217) (lf 1008900880974135340) (lf 12953559217) (lf 12953559217)) (node (lf 15504007367) (lf 1117009263874359380) (lf 15504007367) (lf 15504007367)) (node (lf 3309887) (lf 1130525566220091472) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565637) (lf 10469212184) (lf 972891881875308612) (lf 125905692565637)) (node (lf 14564270277) (lf 100061598629942) (lf 14564270277) (lf 14564270277)) (node (lf 1941681) (lf 16443179016) (lf 1941681) (lf 1941681)) (node (lf 3441003) (lf 108863999754248) (lf 3441003) (lf 3441003)))) (node (node (node (lf 79791760533807327459983364) (lf 85767678558219) (lf 828747003763834900) (lf 79791760533807327459983364)) (node (lf 7449600047) (lf 136347495776280) (lf 7449600047) (lf 7449600047)) (node (lf 65427317907527) (lf 9150485886046581620800) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089087) (lf 138001058578458) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 9328836666) (lf 936849887629803542) (lf 12013756563)) (node (lf 136902151184567) (lf 7822239236948668891180) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025212121) (lf 14227816532) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277083) (lf 1130514568956166192) (lf 3277083) (lf 3277083))) (node (node (lf 10537312397) (lf 116554273030155) (lf 999917875672891430) (lf 10537312397)) (node (lf 1613893) (lf 9150611975841031946284) (lf 1613893) (lf 1613893)) (node (lf 16711999689) (lf 126450951569494) (lf 16711999689) (lf 16711999689)) (node (lf 3293511) (lf 747678904554258440) (lf 3293511) (lf 3293511))) (node (node (lf 819750800901554310) (lf 100059450884120) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 8486529194683838267446) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 1103463281961631756) (lf 2007267) (lf 2007267)) (node (lf 3449251) (lf 999907975236206600) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 9059893259) (lf 7674512144379207122956) (lf 1138821)) (node (lf 783720904639398026) (lf 105558888153112) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750363153) (lf 1026930672914726970) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 1130534357749841932) (lf 8121147479) (lf 8121147479))) (node (node (lf 253969) (lf 94563771711499) (lf 828759098391920660) (lf 253969)) (node (lf 106114751766673) (lf 7379562406379015110684) (lf 106114751766673) (lf 106114751766673)) (node (lf 51133398212635) (lf 1026926275271098432) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 1103490771363348516) (lf 3227907) (lf 3227907))) (node (node (lf 47830836387863) (lf 1008911876090232843) (lf 999900282681540634) (lf 47830836387863)) (node (lf 69823350956091) (lf 864785692495446060) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 125359358771296) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 134706147819630) (lf 3260715) (lf 3260715))) (node (node (lf 15033958556) (lf 9329000538) (lf 891817192172601406) (lf 15033958556)) (node (lf 56630687883331) (lf 7822284278442500816950) (lf 56630687883331) (lf 56630687883331)) (node (lf 7315693613) (lf 8486529217773582450784) (lf 7315693613) (lf 7315693613)) (node (lf 3359063) (lf 101165404733448) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 116557292929048) (lf 7453232280287582666764) (lf 2483101701)) (node (lf 97318390292645) (lf 15301640216) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 1117009263874179130) (lf 5839151123) (lf 5839151123)) (node (lf 25233924214) (lf 1130488178931875862) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695919) (lf 900819990092513334) (lf 972886381095862292) (lf 1695919)) (node (lf 169328146415636) (lf 126454307012636) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101305045) (lf 139651399532616) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 1103490771497566246) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 109960223342664) (lf 999900283352629284) (lf 1269787)) (node (lf 1144019871287656622) (lf 11543429164) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15369543845) (lf 1008922871206723668) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 1130514570432561222) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 1117018059967332363) (lf 1071967774337515594) (lf 12013887651)) (node (lf 44535120437257) (lf 116560447045686) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718415) (lf 134700240912392) (lf 17114718415) (lf 17114718415)) (node (lf 3375461) (lf 792726996127137800) (lf 3375461) (lf 3375461)))) (node (node (node (lf 73735) (lf 139647305891864) (lf 8781559983183671934988) (lf 73735)) (node (lf 8707709974640019669132) (lf 123151745499160) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510599237829) (lf 125351439925306) (lf 121510599237829) (lf 121510599237829)) (node (lf 893021) (lf 1130514567211335702) (lf 893021) (lf 893021))) (node (node (lf 1543675923) (lf 1116992772206690358) (lf 7305658333195195957270) (lf 1543675923)) (node (lf 135802102669479) (lf 1116978477548650524) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862863) (lf 8412724213885960978504) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 1130507971483648042) (lf 3162391) (lf 3162391))) (node (node (lf 1279072873654468628) (lf 868363) (lf 909828290939273254) (lf 1279072873654468628)) (node (lf 4765294659) (lf 1144008871808516140) (lf 4765294659) (lf 4765294659)) (node (lf 16040911015) (lf 125351037190230) (lf 16040911015) (lf 16040911015)) (node (lf 3440961) (lf 1130534363252768862) (lf 3440961) (lf 3440961))) (node (node (lf 125355399856260) (lf 1035913683047514136) (lf 972891882009526342) (lf 125355399856260)) (node (lf 58829979607107) (lf 100062672371766) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 134703328296968) (lf 974947) (lf 974947)) (node (lf 3244399) (lf 122058139484168) (lf 3244399) (lf 3244399)))) (node (node (node (lf 352267) (lf 1008892084880637963) (lf 828752501322055700) (lf 352267)) (node (lf 16040468655) (lf 94568469331996) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248672326) (lf 12885639232) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14093884496544902529086) (lf 1130514567479771162) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1946329107) (lf 125351036928011) (lf 7305793441184017317910) (lf 1946329107)) (node (lf 136352328261814) (lf 819749697295401004) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321433) (lf 14227947604) (lf 15101321433) (lf 15101321433)) (node (lf 3391773) (lf 1103503966308384816) (lf 3391773) (lf 3391773))) (node (node (lf 14832345229) (lf 1144030862041055243) (lf 972888581595545642) (lf 14832345229)) (node (lf 11953940559313576148996) (lf 1116987273641803820) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2040009) (lf 139646433312854) (lf 2040009) (lf 2040009)) (node (lf 3490121) (lf 882786895388639240) (lf 3490121) (lf 3490121))) (node (node (lf 8486322024707295297670) (lf 100061598367768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 1116992771199942710) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1103472078054785036) (lf 2023651) (lf 2023651)) (node (lf 3187075) (lf 999913472794427400) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 5534689831825006821388) (lf 286725)) (node (lf 162730942447652) (lf 1144014369366392856) (lf 162730942447652) (lf 162730942447652)) (node (lf 14027448519) (lf 954868679756480570) (lf 14027448519) (lf 14027448519)) (node (lf 2056371) (lf 1103478675124649996) (lf 2056371) (lf 2056371))) (node (node (lf 1663115) (lf 85771235967004) (lf 7674584206371291693076) (lf 1663115)) (node (lf 16040452263) (lf 100066027552796) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 139650862661696) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310257855) (lf 1103473179177041956) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 83418980732527781374738436) (lf 136347495383051) (lf 999917874599149590) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 11543199788) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272273) (lf 15301640278) (lf 15101272273) (lf 15101272273)) (node (lf 3227943) (lf 134703329247300) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 125351037157387) (lf 891813893100847152) (lf 4228112411)) (node (lf 125908377182341) (lf 12214288438) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930564976683) (lf 1144037459110920282) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342667) (lf 693636807732150280) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335431) (lf 85771235328024) (lf 6272568601973985820684) (lf 1335431)) (node (lf 26941055131685) (lf 105560230330392) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448521) (lf 14227767354) (lf 14027448521) (lf 14027448521)) (node (lf 7986798679) (lf 1130494775867523092) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 1026915282100977708) (lf 891813891221798932) (lf 385055)) (node (lf 1466419) (lf 109961632350236) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1116998268758081600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 134704671260708) (lf 3318163) (lf 3318163))) (node (node (lf 100065692762246) (lf 1116998270033264704) (lf 8191102056431446442020) (lf 100065692762246)) (node (lf 69823216705567) (lf 9150449846254446313516) (lf 69823216705567) (lf 69823216705567)) (node (lf 59930162274341) (lf 136354743648356) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440941) (lf 1130517868430622782) (lf 3440941) (lf 3440941))) (node (node (lf 2885984291) (lf 139647305891930) (lf 891820490707484740) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 9150449851752004452406) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324327) (lf 1144037459111002208) (lf 69826438324327) (lf 69826438324327)) (node (lf 3440987) (lf 792723697592205320) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483200005) (lf 6039994379) (lf 7453250294686092181516) (lf 2483200005)) (node (lf 130303739125901) (lf 116554004594712) (lf 130303739125901) (lf 130303739125901)) (node (lf 116562394103954) (lf 136347495612474) (lf 116562394103954) (lf 116562394103954)) (node (lf 16712130745) (lf 1130494776001740822) (lf 16712130745) (lf 16712130745))) (node (node (lf 5435957261) (lf 100064618528822) (lf 6051225692985136201750) (lf 5435957261)) (node (lf 34638307581975) (lf 8412670146501176623132) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 1026930672914841672) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 1130517866820010022) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 1106006) (lf 972888581192892452) (lf 85232590831888008332066826)) (node (lf 21475369008) (lf 11543593004) (lf 21475369008) (lf 21475369008)) (node (lf 65428391780423) (lf 8412724220483030745172) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391803) (lf 1103512763877933126) (lf 3391803) (lf 3391803))) (node (node (lf 368677) (lf 136348502524010) (lf 972885284402790462) (lf 368677)) (node (lf 119310502125765) (lf 12214681654) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958125) (lf 134701180551176) (lf 1958125) (lf 1958125)) (node (lf 3539301) (lf 101166881308680) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1368199) (lf 900805696441352220) (lf 6493929535256949604372) (lf 1368199)) (node (lf 4228259887) (lf 1035951066443415576) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 136347495776314) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 1130525562327777302) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 109955995090955) (lf 828755799991205910) (lf 10134659219)) (node (lf 135801968320663) (lf 9371972895929856196636) (lf 135801968320663) (lf 135801968320663)) (node (lf 17047478478) (lf 9150611991234194735176) (lf 17047478478) (lf 17047478478)) (node (lf 3408153) (lf 134704671309866) (lf 3408153) (lf 3408153))) (node (node (lf 10537361549) (lf 16644137080) (lf 972881984257245222) (lf 10537361549)) (node (lf 14161584323) (lf 1144008871808548908) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1026943867054456918) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195205) (lf 101164465094664) (lf 3195205) (lf 3195205))) (node (node (lf 6912532515) (lf 11543085080) (lf 6912532515) (lf 6912532515)) (node (lf 113263322349706) (lf 1035927976699183158) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007667) (lf 134704133701640) (lf 1007667) (lf 1007667)) (node (lf 3359091) (lf 936856480001851400) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3359103) (lf 6272559594774731063308) (lf 286731)) (node (lf 58827026571307) (lf 6040272920) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966972619) (lf 1035933474257109050) (lf 14966972619) (lf 14966972619)) (node (lf 9224480056518695862450) (lf 1130507969470382092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887652990688889487364) (lf 864785690750451723) (lf 828753600833699860) (lf 9887652990688889487364)) (node (lf 4362477613) (lf 900805692213379100) (lf 4362477613) (lf 4362477613)) (node (lf 123159866671304) (lf 105559156768832) (lf 123159866671304) (lf 123159866671304)) (node (lf 1148555360443547838) (lf 1103478676735262756) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 954848892909928580) (lf 139647305891898) (lf 972868789312208922) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 1035922479140782124) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7181475939) (lf 17046683734) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 138002266783818) (lf 3408169) (lf 3408169))) (node (node (lf 6375858207) (lf 136347495612427) (lf 972881984928333872) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 1026920777309962294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830516477995) (lf 1144039658134208602) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342673) (lf 101165136265224) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597579) (lf 100064886702104) (lf 828747003226963980) (lf 1597579)) (node (lf 26941055082509) (lf 1026930672914726936) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206673) (lf 15301640250) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 138001058529300) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 1116987274916986924) (lf 999900282278887444) (lf 1187975)) (node (lf 417811) (lf 9150485866255372320796) (lf 417811) (lf 417811)) (node (lf 1810525) (lf 13422477384) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 1130496976098770982) (lf 3547567) (lf 3547567))) (node (node (lf 100065692762246) (lf 954873081225707592) (lf 7674638258362913259556) (lf 100065692762246)) (node (lf 106115691372719) (lf 900814489514475564) (lf 106115691372719) (lf 106115691372719)) (node (lf 13134568224772871192612) (lf 139653412798566) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3309873) (lf 1130534361105285182) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 1117015861950873696) (lf 999906881764573252) (lf 11208532131)) (node (lf 1035937878814244998) (lf 900819987072614454) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438291535) (lf 1144039658134257764) (lf 69826438291535) (lf 69826438291535)) (node (lf 3318163) (lf 999889283538255880) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 125351036649483) (lf 972874285930905612) (lf 11074117765)) (node (lf 130304007577741) (lf 1117009263874179096) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531270608053633044) (lf 126450683035706) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040507) (lf 134702523662358) (lf 1040507) (lf 1040507))) (node (node (lf 1187981) (lf 100064886997046) (lf 6125057705276382412822) (lf 1187981)) (node (lf 11437512784544503578646) (lf 9371900838335818137628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909938767) (lf 1144024264971305032) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260687) (lf 1130525563401519142) (lf 3260687) (lf 3260687))) (node (node (lf 10470252682) (lf 737291) (lf 828755801064947750) (lf 10470252682)) (node (lf 12953575601) (lf 8412670155297269645356) (lf 12953575601) (lf 12953575601)) (node (lf 13208400238163494748198) (lf 9150611997831264501844) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522875) (lf 1130525565817438282) (lf 3522875) (lf 3522875))) (node (node (lf 6778363941) (lf 1144050653854679160) (lf 1071975471321563198) (lf 6778363941)) (node (lf 14564270279) (lf 954863182601158710) (lf 14564270279) (lf 14564270279)) (node (lf 1958065) (lf 138000118136840) (lf 1958065) (lf 1958065)) (node (lf 3457383) (lf 118759067353096) (lf 3457383) (lf 3457383)))) (node (node (node (lf 40133852274697) (lf 954848891969896476) (lf 972859992816402452) (lf 40133852274697)) (node (lf 7449468971) (lf 1144039658134208536) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 900825484362317888) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941693) (lf 1130496975293464602) (lf 1941693) (lf 1941693))) (node (node (lf 10403111059) (lf 116553870163979) (lf 972874286601994262) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 7084369473998944649260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818524) (lf 1144024264971468872) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162395) (lf 1130507971886301232) (lf 3162395) (lf 3162395))) (node (node (lf 121506572230805) (lf 116554004594699) (lf 972886382303821862) (lf 121506572230805)) (node (lf 15235342531) (lf 9371954890327439704108) (lf 15235342531) (lf 15235342531)) (node (lf 15504023753) (lf 1035953265466703958) (lf 15504023753) (lf 15504023753)) (node (lf 3211591) (lf 118756651139080) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952352403462) (lf 1026915279751708696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 8486511180285328752694) (lf 1695823) (lf 1695823)) (node (lf 13651140118577370775602) (lf 134705073340424) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3375481) (lf 909835981346619400) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 7231790286609372577804) (lf 548899)) (node (lf 90068884478223274941366282) (lf 139646432919576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 109956934729786) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 1103496267310956556) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 954857684640038923) (lf 8191102047635353419796) (lf 774698310208405636)) (node (lf 106114751783085) (lf 1026906483658801180) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867454554312) (lf 1026926274868363328) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3187075) (lf 1103486373316771876) (lf 3187075) (lf 3187075))) (node (node (lf 116558702747780) (lf 105562176667712) (lf 891813891624452122) (lf 116558702747780)) (node (lf 105565801250972) (lf 7379562415175108132908) (lf 105565801250972) (lf 105565801250972)) (node (lf 6913024035) (lf 868442) (lf 6913024035) (lf 6913024035)) (node (lf 3162411) (lf 16846094520) (lf 3162411) (lf 3162411))) (node (node (lf 15101075601) (lf 123154631229530) (lf 972886382974910512) (lf 15101075601)) (node (lf 47833655337027) (lf 1144014369366425654) (lf 47833655337027) (lf 47833655337027)) (node (lf 1941613) (lf 136347495776346) (lf 1941613) (lf 1941613)) (node (lf 3473749) (lf 118757322309640) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 1105944) (lf 8781343810401557757964) (lf 7158066364012550996100)) (node (lf 11068262641749675245580) (lf 704536) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6107603027) (lf 17046683706) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 1130517865612050452) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 100059450884107) (lf 7674728321559367811092) (lf 1695883)) (node (lf 100067571941522) (lf 10469720092) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510321749) (lf 126457259802696) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 138001058676774) (lf 3227913) (lf 3227913))) (node (node (lf 1261021641035644936) (lf 1026930675263766600) (lf 891813892295540772) (lf 1261021641035644936)) (node (lf 105565935550638) (lf 9150485875051465343020) (lf 105565935550638) (lf 105565935550638)) (node (lf 125909316706469) (lf 116554273046612) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473717) (lf 134704671522884) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 1144037459983581280) (lf 999907981276201030) (lf 11476983971)) (node (lf 44535120453701) (lf 900819988146356278) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718439) (lf 137998104625160) (lf 17114718439) (lf 17114718439)) (node (lf 3440993) (lf 891803990382395400) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 7113736203) (lf 7453376395475658784780) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 125351037157400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307530437) (lf 1026943867054456890) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089211) (lf 1103489670912180246) (lf 2089211) (lf 2089211))) (node (node (lf 1712273) (lf 1035927978913873974) (lf 7674584207470803320854) (lf 1712273)) (node (lf 105015777091751) (lf 1026906483659063324) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364418639) (lf 109958277054536) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195157) (lf 1130500274902138922) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 15301640203) (lf 855785095410728998) (lf 15944730714125)) (node (lf 12953526449) (lf 1026915279752052780) (lf 12953526449) (lf 12953526449)) (node (lf 15504007335) (lf 1144030862041235540) (lf 15504007335) (lf 15504007335)) (node (lf 3350935) (lf 1130534362313244752) (lf 3350935) (lf 3350935))) (node (node (lf 94569074278532) (lf 85767678558232) (lf 8191291225207982391364) (lf 94569074278532)) (node (lf 14564335817) (lf 1008906378532274230) (lf 14564335817) (lf 14564335817)) (node (lf 1712305) (lf 16845832200) (lf 1712305) (lf 1712305)) (node (lf 3457387) (lf 111063023042568) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1138699) (lf 85771235803164) (lf 6125057704176870785044) (lf 1138699)) (node (lf 11879702699) (lf 139646433312792) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 9371846814931498893376) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826975096895) (lf 1130507970409906202) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14161240211) (lf 9060433978) (lf 118759605059606) (lf 14161240211)) (node (lf 12886417590) (lf 819749695953223724) (lf 12886417590) (lf 12886417590)) (node (lf 123710025212113) (lf 123159530176596) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293467) (lf 1103496269726875696) (lf 3293467) (lf 3293467))) (node (node (lf 12684861589) (lf 116557561413716) (lf 972874287944171562) (lf 12684861589)) (node (lf 55530236715075) (lf 9371972904725949218860) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040037) (lf 1117019159478976598) (lf 2040037) (lf 2040037)) (node (lf 3342663) (lf 792714901499052040) (lf 3342663) (lf 3342663))) (node (node (lf 1035923583015338118) (lf 864791188308672536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 9371972910223507357750) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 666609718919331852) (lf 2007251) (lf 2007251)) (node (lf 3473785) (lf 1071965570347876360) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 9060401163) (lf 972858892767887372) (lf 1204357)) (node (lf 95669055742090) (lf 105559156588568) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396644407632502259728) (lf 1035937872303685690) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147447) (lf 1130485979774369812) (lf 8121147447) (lf 8121147447))) (node (node (lf 385041) (lf 94567328825388) (lf 7305703368091958116372) (lf 385041)) (node (lf 12953460909) (lf 105563585773596) (lf 12953460909) (lf 12953460909)) (node (lf 52232909905947) (lf 9371972915721065496640) (lf 52232909905947) (lf 52232909905947)) (node (lf 3252619) (lf 1130512369127571492) (lf 3252619) (lf 3252619))) (node (node (lf 47832447000599) (lf 1026926277217255488) (lf 972886381498515482) (lf 47832447000599)) (node (lf 69823350956087) (lf 8265006130714777223212) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 15033253984) (lf 15504007363) (lf 15504007363)) (node (lf 3309867) (lf 138004682702958) (lf 3309867) (lf 3309867))) (node (node (lf 123158188490896) (lf 136347495645195) (lf 936853188446388286) (lf 123158188490896)) (node (lf 56630687948871) (lf 864791190053584950) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941733) (lf 9371972933313251541088) (lf 1941733) (lf 1941733)) (node (lf 3424599) (lf 855768595756695560) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 116553869885451) (lf 972868788372684812) (lf 4630585349)) (node (lf 103915728511147) (lf 15435874328) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107586627) (lf 1144030862041055290) (lf 6107586627) (lf 6107586627)) (node (lf 25233924214) (lf 1103472078725873686) (lf 25233924214) (lf 25233924214))) (node (node (lf 927837190414745734) (lf 12214919222) (lf 8191246162823429537812) (lf 927837190414745734)) (node (lf 20669825044) (lf 10469851164) (lf 20669825044) (lf 20669825044)) (node (lf 15101304989) (lf 8486457146985404858440) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 1130512369261789222) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 1117002667811340360) (lf 1071957877390688292) (lf 50029725442067)) (node (lf 139650796011694) (lf 11543461932) (lf 139650796011694) (lf 139650796011694)) (node (lf 9003074083391570215076) (lf 1026937269984641108) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408183) (lf 1103496271203270726) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 1144039658738401380) (lf 118761215950928) (lf 15235113123)) (node (lf 1477220814650114056) (lf 12214517814) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 17114718383) (lf 82471626653704) (lf 17114718383) (lf 17114718383)) (node (lf 3391845) (lf 101166478606344) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 774704907143184412) (lf 5682272796012252938260) (lf 188423)) (node (lf 8707709976289488437388) (lf 125351037190168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510599237781) (lf 1144039658134208570) (lf 121510599237781) (lf 121510599237781)) (node (lf 208915397443676) (lf 1103496267982045206) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1812111379) (lf 1144014369970962486) (lf 7674593214670058078230) (lf 1812111379)) (node (lf 100617327796375) (lf 8412724189696705167388) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034212558) (lf 9150593976835685220424) (lf 15034212558) (lf 15034212558)) (node (lf 3211543) (lf 1103489672254357546) (lf 3211543) (lf 3211543))) (node (node (lf 1279072873654468620) (lf 1138794) (lf 936849888703545382) (lf 1279072873654468620)) (node (lf 5033730115) (lf 1008900880974168108) (lf 5033730115) (lf 5033730115)) (node (lf 16577781959) (lf 126450683035734) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 666609712007053320) (lf 3506497) (lf 3506497))) (node (node (lf 1026915284114751620) (lf 1116978477548142616) (lf 8191291226307494019142) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 1116992771199778870) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974931) (lf 138001863180296) (lf 974931) (lf 974931)) (node (lf 3285391) (lf 130854232637448) (lf 3285391) (lf 3285391)))) (node (node (node (lf 614411) (lf 1008892087766876188) (lf 7010501419716539875348) (lf 614411)) (node (lf 11745452199) (lf 7822194192156302082076) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672278) (lf 125357211287616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14093884496544902398014) (lf 1130517866014703642) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1946361877) (lf 126452897726522) (lf 7674728322658879438870) (lf 1946361877)) (node (lf 16644571321) (lf 9150404810258172526636) (lf 16644571321) (lf 16644571321)) (node (lf 15101321425) (lf 136353669906516) (lf 15101321425) (lf 15101321425)) (node (lf 3440925) (lf 1130525564072607792) (lf 3440925) (lf 3440925))) (node (node (lf 103914386137229) (lf 9060434006) (lf 999917875941326890) (lf 103914386137229)) (node (lf 117111478853827) (lf 1144008871808679980) (lf 117111478853827) (lf 117111478853827)) (node (lf 136354878750920) (lf 1144050653250650198) (lf 136354878750920) (lf 136354878750920)) (node (lf 3162443) (lf 891794094777597960) (lf 3162443) (lf 3162443))) (node (node (lf 3288653861) (lf 1008906378532012056) (lf 3288653861) (lf 3288653861)) (node (lf 6375989319) (lf 1144014369366818870) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 1130493675819008012) (lf 2023635) (lf 2023635)) (node (lf 3219847) (lf 1071971067906097160) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 5682263784414951669772) (lf 548869)) (node (lf 162730271342600) (lf 105557411708952) (lf 162730271342600) (lf 162730271342600)) (node (lf 14966989007) (lf 105558888153146) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 1130500272888872972) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 1144000075715018763) (lf 972867689397911572) (lf 1155085)) (node (lf 16040583343) (lf 819740899860201500) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026697) (lf 8412670166292385923136) (lf 136903762026697) (lf 136903762026697)) (node (lf 140203773386943) (lf 1130494776941264932) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117108525670547) (lf 136348770959418) (lf 8781650060673777647638) (lf 117108525670547)) (node (lf 11585104751532957909034) (lf 94563771826220) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1013431976714764496) (lf 15435874390) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260711) (lf 138001864130628) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 126452897726550) (lf 936849889374634032) (lf 6375596059)) (node (lf 1026937276696404162) (lf 954863182198292534) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61030076801099) (lf 1035953265466703962) (lf 61030076801099) (lf 61030076801099)) (node (lf 3178833) (lf 738672804676943880) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597575) (lf 94560952975371) (lf 6493929530858903093260) (lf 1597575)) (node (lf 26941055131661) (lf 1144019866924613656) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206735) (lf 704570) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 1130496974890811412) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 1035922481624170540) (lf 909828289731313684) (lf 647199)) (node (lf 450611) (lf 900805693421453340) (lf 450611) (lf 450611)) (node (lf 104576584825608357357895706) (lf 1144019866924957760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 1103503965503078436) (lf 3350935) (lf 3350935))) (node (node (lf 10134634630) (lf 1144019867529101376) (lf 972870989006585892) (lf 10134634630)) (node (lf 96111964126363120197550110) (lf 109962706092076) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603340847750594628) (lf 139653278580836) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3457325) (lf 134704671473726) (lf 3457325) (lf 3457325))) (node (node (lf 2886000675) (lf 1026943869403299936) (lf 909834889216999492) (lf 2886000675)) (node (lf 127007486189767) (lf 9371810780636921724982) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076833871) (lf 9372063005305799114848) (lf 61030076833871) (lf 61030076833871)) (node (lf 3490139) (lf 101166075904008) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630683653) (lf 9328869400) (lf 972870987395973132) (lf 4630683653)) (node (lf 103915728511141) (lf 116554273030168) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 139646433148986) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 1130496975025029142) (lf 16711884985) (lf 16711884985))) (node (node (lf 3288473609) (lf 100061329932299) (lf 6125012669280108625942) (lf 3288473609)) (node (lf 65425170161703) (lf 8486457122796149047324) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701915) (lf 1035937872303800392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 134704671277094) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 704523) (lf 972891879727824932) (lf 85232590957989897477251082)) (node (lf 12953575613) (lf 136350985551916) (lf 12953575613) (lf 12953575613)) (node (lf 61029808136231) (lf 9150593983432754987092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440955) (lf 1130534361642156102) (lf 3440955) (lf 3440955))) (node (node (lf 6778363941) (lf 136347495776267) (lf 972886383914434622) (lf 6778363941)) (node (lf 13490512069) (lf 136351656640566) (lf 13490512069) (lf 13490512069)) (node (lf 16040960209) (lf 137999715434504) (lf 16040960209) (lf 16040960209)) (node (lf 3359079) (lf 882802288551657480) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1630343) (lf 900805696709787676) (lf 828744804740546580) (lf 1630343)) (node (lf 7449485359) (lf 1144037459110920216) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 139646433312826) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 1130534358420930582) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 109960491499578) (lf 972870988067061782) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1116978477548781596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 1035937872572366920) (lf 1843297) (lf 1843297)) (node (lf 3424537) (lf 1130525563669954602) (lf 3424537) (lf 3424537))) (node (node (lf 12684861595) (lf 17046757502) (lf 7305793449980110340134) (lf 12684861595)) (node (lf 15235326147) (lf 8412724198492798189612) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 123152416637014) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227973) (lf 891789696731021320) (lf 3227973) (lf 3227973))) (node (node (lf 3691372583) (lf 954857684640038936) (lf 3691372583) (lf 3691372583)) (node (lf 13826089098) (lf 100062672404534) (lf 13826089098) (lf 13826089098)) (node (lf 811091) (lf 138002668584968) (lf 811091) (lf 811091)) (node (lf 3391859) (lf 118760409694216) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3383707) (lf 6493920523659648335884) (lf 548875)) (node (lf 58827831877675) (lf 125351036928024) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714443) (lf 105560230330426) (lf 16040714443) (lf 16040714443)) (node (lf 2040053) (lf 1103489670241091596) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 900814492534374444) (lf 7305658332095684329492) (lf 95118293082253)) (node (lf 3288702993) (lf 10469457948) (lf 3288702993) (lf 3288702993)) (node (lf 136354476007636) (lf 1026926274868330560) (lf 136354476007636) (lf 136354476007636)) (node (lf 1148555359906676926) (lf 1130500274499485732) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 116558702747794) (lf 900825487650652224) (lf 828755800259641370) (lf 116558702747794)) (node (lf 12953559213) (lf 94565114003500) (lf 12953559213) (lf 12953559213)) (node (lf 6778806339) (lf 15033172058) (lf 6778806339) (lf 6778806339)) (node (lf 3424553) (lf 134704134553680) (lf 3424553) (lf 3424553))) (node (node (lf 12953297041) (lf 139647037456470) (lf 7305793455477668479024) (lf 12953297041)) (node (lf 1026937276495052932) (lf 1035927976698921014) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176133265261609034) (lf 126450951569498) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375445) (lf 882787994900283400) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 3892510731) (lf 7010456379322219577356) (lf 1335443)) (node (lf 59926672416805) (lf 109958276907032) (lf 59926672416805) (lf 59926672416805)) (node (lf 1008921229322158224) (lf 15435874362) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 1130507970007253012) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 1144008871808172043) (lf 1071957876316946452) (lf 1433745)) (node (lf 3959873587) (lf 9371846795140289593372) (lf 3959873587) (lf 3959873587)) (node (lf 6510321755) (lf 13422510152) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 1103478676869480486) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 109960223178824) (lf 972874287541518372) (lf 13745439023113)) (node (lf 140200686117047) (lf 8265042159511796252716) (lf 140200686117047) (lf 140200686117047)) (node (lf 1603340847750348836) (lf 16643981418) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3375413) (lf 1103490773510832196) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 1117015860944044043) (lf 909835988728627270) (lf 11476967587)) (node (lf 1035941177416278150) (lf 8265042165009354391606) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13503516619794991923246) (lf 1117019159479009382) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3342687) (lf 792724797103849480) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221601413) (lf 125353654517784) (lf 891813890684928012) (lf 13221601413)) (node (lf 103915460010125) (lf 1144030862041055256) (lf 103915460010125) (lf 103915460010125)) (node (lf 12544200348022960848916) (lf 7114276922) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007723) (lf 138001058545686) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 1008906378532012043) (lf 6272631657866327261206) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 85767947468828) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 1008916274136957000) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293455) (lf 1103512761730449446) (lf 3293455) (lf 3293455))) (node (node (lf 85772310036618) (lf 1138778) (lf 828759099599880230) (lf 85772310036618)) (node (lf 106115557171377) (lf 9150539918246993887276) (lf 106115557171377) (lf 106115557171377)) (node (lf 13208400242012120989734) (lf 9150621005030519259220) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3211583) (lf 1130534361910591562) (lf 3211583) (lf 3211583))) (node (node (lf 6778298373) (lf 774704900767711256) (lf 972886384317087812) (lf 6778298373)) (node (lf 119311039013061) (lf 9150539923744552026166) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040730801) (lf 134701985955848) (lf 16040730801) (lf 16040730801)) (node (lf 3506535) (lf 104465953177608) (lf 3506535) (lf 3506535)))) (node (node (node (lf 4899086345) (lf 954848888546885643) (lf 6051225691885624573972) (lf 4899086345)) (node (lf 4228243495) (lf 126450951569432) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470487) (lf 8412616123096857378880) (lf 52232641470487) (lf 52232641470487)) (node (lf 1810621) (lf 1130500273828397082) (lf 1810621) (lf 1810621))) (node (node (lf 12013723795) (lf 116557561364538) (lf 8191147084731138834454) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 7379517379178834346028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818512) (lf 9372062992111659581512) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195163) (lf 1103490772168654896) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 116557561380948) (lf 8191246172719034187814) (lf 103914386186381)) (node (lf 14161633475) (lf 8486529189186280128556) (lf 14161633475) (lf 14161633475)) (node (lf 2040039) (lf 125351439925334) (lf 2040039) (lf 2040039)) (node (lf 3227975) (lf 675621309442588680) (lf 3227975) (lf 3227975))) (node (node (lf 127005875298467) (lf 1035922479140667416) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 1008906379203444790) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 138003608223752) (lf 2023669) (lf 2023669)) (node (lf 3408249) (lf 936857579513495560) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 7305577262904345001996) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 900825483422728216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8781650092566125297862) (lf 109957203165242) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523817079) (lf 1130517865075179532) (lf 8523817079) (lf 8523817079))) (node (node (lf 774704907479523466) (lf 954857688331354156) (lf 6494019607249497178132) (lf 774704907479523466)) (node (lf 11879702701) (lf 1035913683047759900) (lf 11879702701) (lf 11879702701)) (node (lf 52233044189259) (lf 1035933474257322048) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195139) (lf 1130507971080994852) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 105558888153099) (lf 936849887898239002) (lf 1237015)) (node (lf 1564735) (lf 105564659515436) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 16643981402) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 134705074077790) (lf 3195179) (lf 3195179))) (node (node (lf 12886179984) (lf 125353654517850) (lf 972891880533131312) (lf 12886179984)) (node (lf 56629748359235) (lf 7379562420672666271798) (lf 56629748359235) (lf 56629748359235)) (node (lf 7315742821) (lf 139646433312858) (lf 7315742821) (lf 7315742821)) (node (lf 3490133) (lf 999881586956746760) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 196619) (lf 972867688861040652) (lf 872488965)) (node (lf 11068532859376786292772) (lf 737304) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107619411) (lf 1026937269984591930) (lf 6107619411) (lf 6107619411)) (node (lf 1144050661371723958) (lf 1130525562193559572) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1433735) (lf 100064886734902) (lf 972885281584218132) (lf 1433735)) (node (lf 20669939748) (lf 123155772080156) (lf 20669939748) (lf 20669939748)) (node (lf 6510321693) (lf 13422641224) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 1130507971215212582) (lf 3260681) (lf 3260681))) (node (node (lf 153933305790472) (lf 1026930675532202056) (lf 936849888569327652) (lf 153933305790472)) (node (lf 139650863194294) (lf 9371846803936382615596) (lf 139650863194294) (lf 139650863194294)) (node (lf 15906676933) (lf 1008922871206690900) (lf 15906676933) (lf 15906676933)) (node (lf 3506485) (lf 1103512763743715396) (lf 3506485) (lf 3506485))) (node (node (lf 12013854883) (lf 1035953267681312868) (lf 936859785516154954) (lf 12013854883)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 134700106678280) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 936839987327189000) (lf 3490145) (lf 3490145)))) (node (node (node (lf 882795696851353733) (lf 136348502523928) (lf 972886380558991372) (lf 882795696851353733)) (node (lf 8707655931444491223180) (lf 7114244120) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311307530389) (lf 1117015860944044090) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007725) (lf 1103490770423824406) (lf 1007725) (lf 1007725))) (node (node (lf 14027202705) (lf 100064618692662) (lf 972867689532129302) (lf 14027202705)) (node (lf 105015777091735) (lf 1035913683048022044) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658228184424664121374) (lf 1117002666804461640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227925) (lf 134702523826218) (lf 3227925) (lf 3227925))) (node (node (lf 51129237069837) (lf 15436144742) (lf 882806693175001126) (lf 51129237069837)) (node (lf 869299194305118384) (lf 1035922479141011500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577847527) (lf 9372062998708729348180) (lf 16577847527) (lf 16577847527)) (node (lf 3375425) (lf 134705074339934) (lf 3375425) (lf 3375425))) (node (node (lf 125355869642914) (lf 85767946993688) (lf 999917877686157380) (lf 125355869642914)) (node (lf 972891882211819716) (lf 1026920777310191670) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 130857723101360) (lf 134702925594632) (lf 130857723101360) (lf 130857723101360)) (node (lf 3539307) (lf 114361557975048) (lf 3539307) (lf 3539307)))) (node (node (node (lf 106507) (lf 85767946993675) (lf 6272631656766815633428) (lf 106507)) (node (lf 11879702695) (lf 1144050653250650136) (lf 11879702695) (lf 11879702695)) (node (lf 65427317907479) (lf 116561118134336) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826438225983) (lf 1130511268944838682) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7748434236364146507923) (lf 6040272907) (lf 999900282413105174) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 8412535047308448284716) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321437) (lf 125358553464916) (lf 15101321437) (lf 15101321437)) (node (lf 3326235) (lf 1130517867491098672) (lf 3326235) (lf 3326235))) (node (node (lf 14832345237) (lf 1117009264881107028) (lf 855785095679164458) (lf 14832345237)) (node (lf 55531042054213) (lf 9150620983040286703660) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876169) (lf 1144040757645852758) (lf 1876169) (lf 1876169)) (node (lf 3408201) (lf 101165002031112) (lf 3408201) (lf 3408201))) (node (node (lf 1035927981061849222) (lf 12214255640) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214727) (lf 9150620988537844842550) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 1130484879725854732) (lf 2007219) (lf 2007219)) (node (lf 3506553) (lf 118760812396552) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 136348502523915) (lf 8191020978444014092300) (lf 1335429)) (node (lf 94569476931722) (lf 1008911876090232856) (lf 94569476931722) (lf 94569476931722)) (node (lf 1513254010252492816) (lf 109958276907066) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523800679) (lf 1130488178797658132) (lf 8523800679) (lf 8523800679))) (node (node (lf 647185) (lf 94564040146955) (lf 972874286467776532) (lf 647185)) (node (lf 11879686289) (lf 864776896133988380) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 1035933474525855808) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 1130514568150859812) (lf 3260675) (lf 3260675))) (node (node (lf 84022336846697872777953286) (lf 1035933476472012864) (lf 828753601907441700) (lf 84022336846697872777953286)) (node (lf 34638576148527) (lf 8412580083304722071596) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 136354475212896) (lf 15504007331) (lf 15504007331)) (node (lf 3326251) (lf 1130511271360757822) (lf 3326251) (lf 3326251))) (node (node (lf 15033958544) (lf 139646433181703) (lf 118760007991358) (lf 15033958544)) (node (lf 98530627489893313900199942) (lf 8412580088802280210486) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941677) (lf 9150621011627589025888) (lf 1941677) (lf 1941677)) (node (lf 3490135) (lf 891797393312530440) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 116557561364504) (lf 828755799320117260) (lf 1409392645)) (node (lf 97318390292621) (lf 868376) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 6040502330) (lf 6107586579) (lf 6107586579)) (node (lf 25233924214) (lf 1130493676490096662) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187857) (lf 12214951990) (lf 972891878654083092) (lf 1187857)) (node (lf 1499191) (lf 136349911810076) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 9150539933640156676168) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 1103492970520854566) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 1144024265575612488) (lf 972881984123027492) (lf 50031738724379)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 116555346821204) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 1130517868967493702) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 1117019160485757030) (lf 999913478834339920) (lf 8338730055520019054755)) (node (lf 1477224663142154248) (lf 12214550582) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 140203773452495) (lf 137998775795720) (lf 140203773452495) (lf 140203773452495)) (node (lf 3424613) (lf 882798990016725000) (lf 3424613) (lf 3424613)))) (node (node (node (lf 319495) (lf 819740903416971292) (lf 6051207677487115059220) (lf 319495)) (node (lf 1433647) (lf 7114276888) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 126450951569466) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 1130517865746268182) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 105562176487482) (lf 972868789043773462) (lf 1812127763)) (node (lf 105015642742935) (lf 8486511165991677591580) (lf 105015642742935) (lf 105015642742935)) (node (lf 17047486687) (lf 9371954905720602493000) (lf 17047486687) (lf 17047486687)) (node (lf 3227927) (lf 1130512369530224682) (lf 3227927) (lf 3227927))) (node (node (lf 10478164980977407000588) (lf 16643981319) (lf 118759605190694) (lf 10478164980977407000588)) (node (lf 5033746499) (lf 1026915279752085548) (lf 5033746499) (lf 5033746499)) (node (lf 15503777959) (lf 7114276950) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 738667307118723080) (lf 3522881) (lf 3522881))) (node (node (lf 125355869642884) (lf 1144000075715018776) (lf 999917877820375110) (lf 125355869642884)) (node (lf 12175328513094792527882) (lf 1144014369366655030) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974899) (lf 134703462531080) (lf 974899) (lf 974899)) (node (lf 3309935) (lf 891817184522125320) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1155211) (lf 1026906486276390940) (lf 7231862348601457147924) (lf 1155211)) (node (lf 12819226795) (lf 8412490002516081475612) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419007622332438) (lf 126456722931776) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544365527102) (lf 138003206062106) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 46731190542357) (lf 9060565050) (lf 7674737329858134196246) (lf 46731190542357)) (node (lf 34638576115755) (lf 9371765739143089799212) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709890961617) (lf 139652204838996) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490077) (lf 1130534360165761072) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 9328869462) (lf 1071975469979385898) (lf 121506572181645)) (node (lf 125908377182403) (lf 9372062976718496792620) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030211084387) (lf 1026943867054456922) (lf 61030211084387) (lf 61030211084387)) (node (lf 3195211) (lf 936830091722391560) (lf 3195211) (lf 3195211))) (node (node (lf 2617548809) (lf 1026920777309929496) (lf 2617548809) (lf 2617548809)) (node (lf 7449731143) (lf 9372062982216054931510) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 1130494775330652172) (lf 2023603) (lf 2023603)) (node (lf 3375485) (lf 122060286967816) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p37763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f41008dc6a6db08b41138e8aa6d70b5c9b446b58fd61ad29b4c06302554d9e6f1923b1bc14d96705865f25a60d2c057819f1d9214142eb53638b163b029b0c3fb07fe3b0491d8ebca6bf0174054931302454d7632a847509ca3b329adc0cb01514d6615b927106114d5e4078742a6ab0354282819ea6a7031c0619305264e36d29a8c08507cd4d3e15b934da52218f2980c07d0caa4c0473680a90d921a643778145093e1394773533da5924cf204ac07f01294c7632a8e73263a3c629a5c15302894d261128dfca63b4c7496a53478caa18142fc92d305da0cf29a2cec10a8e3cea9a1c7fd0d794d067358e7b0a8e48ec73c51fd8bda19748fe87e48d5f1abc33e533f9e7e4ce47a952cd8a5217b496687baa67b031c6e647038e064cee3fe8716a673104499153378152022c99ac6c70ff61aea993c403264d4cce1fd83ff1e751a9e3ba80a90d4e1b42998c69d265f1b2c054532d8fd61dba995c05f00c23af2994c1a104414c9e03f83e6a64b0d7c23a83a4a64719542725321805e088298ec19309c14c6e1fd83ff25ef3bcc91d8ef0a5e348ec7a14e0ba5e24b8c96492f71c163b6298cc6df023d4bd606c80df255239b2705d319259e4bc497b92e30506195419c833d05be382c727806525ea060c02e80c3044e0cfc136807b26364c7405e931f87da1cb298ec65f01aa175a98dc0851156162c78652f59ce64aa400e802f03aa4bd298cd2f71dd54c5e04292fb880602f297bc28325a54bc6141806525ee06b497d92f0a6234c4405453158fd61b7a989c6df0fd61b2a988c6cd260748ac08f52f18506033497b81ad00fe4bc403292cf0caa0ce419e80bd067e0b7c974930304464c1c0fa93111ce63bac13383ed0abe393c02e9313018e1cb2989c05d07da37846e693130806101c9088de31bde162c23a8d5ea627099c982872d81521b3c14986a58d4a1cb2988ce4f030639ca987d2030bad4c369858e81031638ea985c183030e3992984c58b1cb54c1e03c807b1cd94c1606580c71bcd4c0e0d6804d03a94c0673681831c8d4af603f817325791b6e3fd86daa57f4afc35852ff88ea048a97ec28300ca4bee16a81f2a5f31f7437952f78506195419e82d525eb3a4c979ceeb04063752978c1b504414bbe32a834905aa0cda976c07f01254bae0c1811ea5d3059496a52e7a5b24b8a972c7fd0ddd4b8e331865f04b20974041827f25bd4b8612e92df835e088296ec40d09c91dae3fd876aa5b71bbc350c7fd0d9100260a286ef0de61a6435086c90f0202a400483dca5b3195496bc279069a0ce2967d2cf1e394b56040814ca56f18142fc806300ca0bb495b52cfa59e4b4e32a834b06714b3e13c8eff05064b3c76852d18dc21f7438352cf840237c236ac7fd0da94b3640787e4a593020c964521b810a486a384c6a50e114b2e38480a90d4a1b3a964c27f0439077e9018f5a83af075c00f81dea58f195416b92c586960cda960c08125814b0e2728f5aa58303b40a852bf8ff61b1a95ec04b01214aee1fe83f925733d1c91d8f4ea56f195405b833ca56b1954959c0af06794ac60d681f2a55f117c08851f3a3e618ea956c06706c20eb2955c02100660752357c80d0d5e1ffe3ff865ca55302040a852a7882213928fac61723e94a962088506a5471954950c28706711d062da868a8d5b1ab43a0528986121d0c3579288a4e349c43a1529f836e06e4306529d83d6437a355c44b0f2e18fc35587f6a53712dc27652998c3218ea94bc13f02b54a5630b9276a5270ae4948c7ef251f200c398528d8f6a1aa635487f10c754a2e3f886a90eb60d02944c7ed0c7d1a5634a8787083d4a1e312839908f54a1620c85d6a50718bc30782f30c914a063db86ab0eba0d0a93fd22100691d5e3578756a4fb06bc02681d8a4f7188c33e52798eae1cee407873aa4ef193433e47338e660d0c93ac6a90eb549ce4069271901e1cba911c2b90cba488c399526f823a0b32936c2a724d707ac16552698dfa1e4e3f987928f431e8440786f8a4cf1954315868a9f7b3f3c7de83031f35499639b81390dd31aac374526380e23e52930c7a70f721d2a92fc80f0f41497606982a2a4b71aa439f82cca4b31e3c3cdc80f0f35493e927860ca4af1bf492ac7f30e65494e1508299017949462e28670a49f00bc0188520a49b18a408e847ca4970c44338524984fa086a923c63b09d713ac922c7f10fe61ed2921c623063a0b2a920c433089148fe00e8031071148f60298390a4770214205836907d548e6085802f03b548de05884dca46b1954919c30f0ce148c60588198a45f019c1d4522d8ee248ae3ee86e0a453154c2ae860ca44f02d405c8034a44b19743df92238fe62012910c1b10366183290fc06708160ea290ec0851bde486e20683eaa43318ac26f52178c8e125290ac4150179484e20384dca42319549019206a41f0394086520d8c1e18ac324520b8caa319a904c5030ce1481e6f1849f1bdd48160cc84f70ce10f96042836307c9480e27e9201880e13821f2c40307c947fe32e83411002200c3ac51fd901e1ffa8fdc281043947e631e852923ef1fbc3dec8030f79134632884d109560fec33c51f58c7a19ec8f9c7ed23e3203c40651ef8c3618fa0a5c0f5029547b630e863ea3d711042218034a3d3177c15b51e7836a09f40fd51e5895e194426284370945) (ReplayFast.packedGroup 6 0xb641aa8bfd9cd608047374bef89ce137a351c71d002e1eb43514a019cca19dc73349cb84ee07ca480c63d11af19743f7880310011d0e39a867d8fc61c422f8ca01120219f42f888d7194e4e74331865f0e86387c96092a925d238740178df7058a38b4712835503e609f47148bef1c4d1d0e2f8867d0642235c653939d13964b0495492e9005e00743a18bfd06aa375409793a097fb198c32a865f17fa36fc7258201040601c47228e3f19da07cc13e81f70ada09640ec4bfd8cc6197c09782c51b6a37446e581f304fa37345f7c259044e4e5a4e5c67d0be21d0c46b812b1396047471d4bdb8caa138490183ed082239f473c80c907722e8e05492bf00e5280650088d917ce19545fe89010cfa17c446b8ca7273a2e8c70f92a9029a00bc0c98e2d17de0d542638e291c6e08042708e25017607ca5d1c67d0be21d0c50088d7194e4e7409793a106aa2e8c0958e3a974723645f3865517fa4b049548e4b029a00bc10081931c8a2fbc0f984c7017613847324a018cfa19545fe88d917ce329c9ce8dc3029a064c5f784c709be37ba480d36d1201272e32a8bdb064235ea46bc65513960c8446b49019ce639fc32382f88e871954500832114e917c63a185f11c7623fc09545f1920205340b18743258219842f88603174611946b982f9274135ce627920b0caa121462184df26f92e8e61c92c10e8638740808a12972309dc9584afba48a13b23a1cb9114260474621467d8cfa1d0c73a8f0305ea0d54331865f1dda35cc9748e9704ba071458747438caa0cf414182790e864a2475a8eeb03fa3a4a3a1c655258919f6325867d0382134a33ec7430caa490c33e8f29067a09fc5d183490cc6192c32f825515f60aa40e293589e531d0c921867d174619549d3833d01764c723a1cf030cfa19545fe864b05520c243a1880f0fda4e145fd86471e514e1630b863ca51339cc6d9d2d925524ba4017801d25c607526b9c0810cc6197c144815125d200bc00e81d504b23764110820104fa3ada6b7c55f03f1355640187a28cfb355431182af0c9636cc18487430e8e1d3440787f30ec21cbc39f8819056e0b2c0e481eb1ade4eac33e4d6f8c9649ec6b7856b1b1e133c6b94d6f9b12133c6b74db38c46192c15792889aab0abc32586551aaa36cc30e92889aab0abc32a864b06121d0c407872f1aaa3c0c19e828304f23ad49d78eea9aab19842f886550c0629d415c80f9020235543238464a487192c32a93a9055e0c243a1874d101e1d8439787ed103247b49d69243056e07242ba8daca487192c15783090e8e1fcc39f8743101e1cbc9c29243275f07f415b53ad8c9619546d9927b275719546d98d95099e35e29d4c655067e0cdc73a8081274628040a880e71c5e04bc6ec53a797ce19545fe84cf17b54a3694684ec8fe31fcc3f853a58d9e02a29d1ce752582394a9d0ce4f273f4b04739479190061e429cac2a90571329e19f8ca7272a482a9cecca7181d4e5e32a9397161d4e6e7358e750c0a17e471d82f1058a329c5c85399869239ca9cbcb7d06422bea653c655272e0c641908ca6a72f19545fe831b17454e169c2875786821d5c3a15395863a2e429c9c621099219f29c8c2a9056d4e3e79183fb1e594e36040821f271700bc954538984160d5497492111c0e08a4747416b810205aa9c3c081006e00e47068e2f02d7039c0b5814ea70b0abc1908308a57b033495e5383901e203494a53819cda162c73d40a185124e0470580a127054e06050938127073ad41008dd4a40f481c6e15381850e195419e80a1256e4b2416f855b0b8607d41f68409082a00bc9549307261a195419e82df06720cfc727805d1db23c4413080cb0e594dfe20480bca5ff09841318eaca5eb01747738edf25ea062c97f40a1851202849a4d34926c94df62678e64a6f7195416b833ca6f3080c743536d81ce4aa298fc655263e170a050c0a126930a1c969530387d6487620185d689a70aa49ac40a18d320284131805f259219549818b63161e2df4100936f0282134c6e68dc3034e4aa410a802f003a00c406c80e70e32076490e8db90fd614ec6f1869b1bba0d740238016a6071a6496792c9258e4b4c05980bb260608046e653038b1608046df8de303060fac6e1803125511a6614486988e0f4c0c3835305823e037c06d8e1e8e0f017c3668707015216b40f6530181521a8438b47158ff61c52908d36d2692380a64cc65f25091a76770923b1dbd1a669b292cf26d6099c969834b015e02cc05d827f032e054c980869d25c64ba41f3869926f2031c9828dcd1b8648442c5829119314de698393788d334c1c73d8e5b1bc6037c0638698a60319541fa83fb08020f9c7a492031e991a7632a834b066e0afc969827f017602cc02f826726020f641f5935300624aa498380a90d961a7438282011b9a4d9c9bbc1a70a8e07b2980d3010402378a99ec7eb0e094c060a9865506960cdc15f92d304fe02ec9b5805f04ce01f49bb92e92602162c99e9379840236fc6e180df0d314cf606393051b8648441478b628d33017c32a80a90d92080434c8dc309ca1bbc9038144a603391c97a933d26014dde03e815300be099c9b880a90d921b2c34c869d0e2e1b7c9bb8e4725ea4c040b19374a6ef01f413381a70b16080410a82271b694dd67238e271b9a4dce097811ea6e3031c0618db4a6df)) (q (ReplayFast.packedGroup 6 0x11d49af53198fd64c62999d3331e8e0fdc7a753c98d8e02a29e3d3271e454f169cc82651db54f0e2ac8ef0a7834f0413882731d6d4f06768826f1e594bc69788f4ca77f175477143e18b160f829dec64b0caa19dc1818c530656319c24f849d093216242c18ec127770b1c16091fca773162c6274f079e0e02a2749ced9101a3a4a9dbc58b1db54ed640187e78fce17b29d9c4e708454ec608e8c46a75f0d8422f8388a75b014408553ab86060c9a9d4c53f0b854e9e774880d1d554e6613582611dd94e2e2b285c2a713162c7a6416b806e00e46ff816b1c494d261398ee8a63b14fc0fa52bb8ab6170a78ac40125753c1e3668e4f8fba1d4270fc33f04460a8a653ceed058a392a387c0df030601ec18182c502861c3c98a86f0951b18142fc807100d601a4546820103fe387c7498eeb101a3b6478a80b3016e02ec13c827b1e060ba478e8f071c9e4e840928303005e007401883eb1e1a07542c58295194e303a783c269034e016c7834f15901a3b6413481a700b618142fc92d901a63c0c174931d1c9e3c1e162812f1c5a3c54783936d1ce53c1e0c4807b01be0c0c5c183d307aa0f347838f111e160d6c1f886a1802e02a43508696a63b01ec08b8063274204940c28303005e00a400e80bd07da075405482230d9e084c979c7ad0e39387e54681ff0402387c12f826f04d23a3c97992d91d2d4bce40692d91db53a3e7478ed525bf020c96f4e1f951a18e470f5275a4ea3a0a406c1af101904a603181289c3f07fc100806900d62df470f527586063ba270fce8f1c3e3bb41a582fc9c3f016c93a8e29025e392c9608e6f01ba0c5c17e82f9067e0afc70f8e071c46284c07e8e8a9c3f061406e8079062e05547458a13010606bc10f822104460a040448eff0d7a4c6c70f4e8b830a01e47455275862e49d23b3c7eb0ecd4b9e0d78258a5b709d47564a8d9d6a2a3496c9348951b2a3475a863924eb49d4963c0e5258b018c09347758eaa1dd293ac6050bf20bc417c4e8780fe08fc10e4b6387a61242546ceb500d201ac038863900b638945b1812f1d92391496092c71cd63adc03c818501fa0bf417c833f06aa0afc758820304ca3a1c5468e231d5a0c0c745c32702861d4c3d686f4951b39ac03c86630cc237fc0c08a8d07aa3a2c7624a8d8caa2abc5469243a70a4a449c84e8b879a3af41f893369cff4cd40544e23809a090c0d781d49c3f1ff4676c6c901512e4618180a925b6050a5bec35505f92d8e06e80db1cd64b047224a139daa0c0c77648a9810635ca406c0830476087a3d1c1ad25f91d5e09f8a5c8e8b18e417c471380b603043894719825e38b2389c08900e61c4635a86be8e1f037c08f45f18606084a21fc4af086e13142524325898a3672191c0651721070e03d8212829b17c439881c3064a05349c592c10102198c30285f90cbe4aa4974802325ce0bac17881e11ae60964144835504ee07d42b782050e261c3c3b087f30ff21d6c9c28ca5064631920a6c43f03863a4c39892c1038610fc71f8081029a058c711812f0e624e3474589f12712284a21fc731087e4e2c0ea44d1851a0d1221fc081003a054221ed2750e1d0c9639892e90caa319c0e192c1010217c41928b7d0552198c30285f90c96197c26982b7062e1cd417887e303c235cc388825905120812192d2a9003a00bc040814d02c64b0432a822303aa38fc711812f14e9070e39880810caa07040e192a925d200bc38c81c516f90c8e18d834083870714398808103824ba4954802f0e3210fc9c287ed101e20343f788030f461d1430b803b00b6192c5b188a9161e070c1548309061a0c941918215087a01ac4f8443f83821cc496080810be2192c32a92a925d200bc26881c50e322df45878b7b087e0bcc59147198cc6197c12e825b04ea0882268c6050bf20bac96c92f2887f0c6c3ab443d8e321c5c3f587fd0d361b2405484d1087a10fc00b47578552134c18482030ead215640187448e63370c73987310caa39fc3238855188635e49ce8d7a97b70aa49494855a58a39bc7398e7f0c8e17c41008e6b05b238ec32a885509be124c74083cd08ea39e242ac85500e24b147378e730e62387c1018e690c8e0bf40288655032613ec08a8e81090633b42678cd490ab4b1473782031cd21cc470f8051040239ac0d68e7303b614ec73b803d0be2490c73a82d91c760624132805b0caa29d442a8a5f099e3a0427d8bdaa58b370c9629399258a17c430285f9263a0d54175539d85520ae439c87610ff24e1298ed2c50be218142fc931d27370d5417452c58be239fc96c92c5263a18142fc82e9272f191c17e531d8be20b6473952c59cfe4b64962806900d64c743988e1f273609dc06982a30446067c0cb84e70a0a13ec0a981731cfa3a046fc83f3084601dc04493598f1a1d54362531d8caa01c4962930584f20ce2962ce751c3b195470e52bf80ce10141b083a8a5631c743d686c2a5130f2c1d7524385aa4b645fe520ba5b239ba794c7f10eb51cc6739873105fa191c73f4a138c96195453a8a13144a0c6c2694e1d94ea284c18d8a248e631cc46e14d73836a09f411047318be239cc17980f90caa35cc53a8a1310aa29cc39888030fde4e12398c2a900b617c415f864b0e621d1415b8309061a070c0e281ff06460c9410a8e6b0e320b643f58e3b0dbe4c126b9c12f1c76) (q (ReplayFast.packedGroup 6 0x22a478a8079030e016c9a480a90d9e1eb43ef8ee90cee16c49f2c53f09330194042849903e94a2604280bf018e030406493ef0442009405e84031dee3a1c70b490da80e0b0c042890d093a4a229ddc03701194a2633b94071e2a01e40c383172782016c05486cf0f5a1f7c9f28ead1adf151c2d8490d810a3ba424ec221093300cc1f442c3893e2434a17849f1ade3b84486825f016e501c7a78499093a3c540c3807900b6192c32a83030cee319c2c18589251209dc77980c701521b343ee875106560afc16193e8a513501c24f8f4f0cee35bc7708303121a097c78a818700f2016c94493bb01514fa609593e8a77719540358a14a513127c76086550cee0c0c63385890b06126424e81870c961b343ee875127760caa6b7d4071e2a01e40c3890d04be016c24f82751de6031c0598d731e9e09fc7918677017602dc6b793bd0a7e4a249a253bd81521b3c3d687df0b6124366b79407093e3d3c24c849d1e2a061c03c805b277a3b841369415121a3c8ca0680a90d921b343fe87dd0e2e1d44a119400a81b031ca06490d9dc219541818677121a242406a80bca82b501c24f8f4f277a3b841368d6f1e2a061c03c805b282a02a406385d51de55056a03849f277a3b846b7865527b63c8c19c941328463b029edc6cd0fba1d442028f3b01723d3c1368187060619dc19593db057e04aaa08cf4f0c0217e432a942ca77b127ca084d6fa80e127c78a818700f2016c7a480c91ade097c05486cd0fba1d44a0a8ee1277a50be791828304f2507a9dec65f277a09dc2eb53bd893e4ef47a7542d8ace4d1463154158cbe09d42eb4d6f893e3d2406494071e9e126424e8f15030e01e402d8d6f28223b8413680a90d921b343fe87dd0e2e1d44a008065282a3c8ca11d2d91c1550567a786550cbe0c0c33b890d017a034c2eb54018caa3b04a008f2328260ce2a00cec1034e09b40c380790c960c0c33b821304320cac2cc8589277535be24f8f490192501c7a78f15030e01e402d86550172105c1c994011dc209b405486cd0fba1d446b793e7067a0ce4a098ec105aa3c32a09c2011e1a0d247794d6f893e3d3c1368187060619dc19582bf1ade4ef60c3826d2779500605a849f2801501ea0185cb280e504c13d82852855504ea038f530caa5054a118ee7282606149858f2b067a4b6416f942b9dfa080476654138caa170c29f94071e9a50b47959413285650961f7805b06be5092a16c6550b8614fc1f780c900f2016c13580a90d921b2c3fe87eb0dde1c5c3b783db285250ae2ac8f42a853016ca12c3b90741508ea0380831d515056a038f4d1ea602d42098f4328463cac7548ee7284a505498554258caa0ce41dc94071e9a032403c805b284a098477e942786923c62a12c3ef0d29504e7a683ef019201e402d876f0fd61b2c05482612825508ea0384131e860ee405a83ef019201e402d81851d523b9c135869581521a543634ea99ae63aa2a10c0c70182381aa03d407050a09ec05d80b3093e0f9ca0fcef3281f080476054078b96507c9a88655283e170ca03849f1e46503c2ad9346a83f501ca0f849f030e01e432a83ed0826103c79d8f23281e3d2419e93e901920afc06f847526be0984a06541f893e507c9a886551e463b8419c80831ae60874760829d04023bcaa0fc0b5081e506ea008ee0a81b4b6477954078b96501aa04c08304420094331865f0106087411080bd035e5032a03d409280e09aca01849f030e01e402d86551e9203241f980a90d8e1b2c3fd87eb0f0e1dbca0d85c30a7e50742ac8f3aa83b0fcc064805b0772108c26283a2a83701e424f8f490192061c02d83f301521b1c3fd878708263cec1dc941aa63b016c0d08015034e0e8498e8ec0a8373d241f98655186a131c20e5411810650066b99400a8135024a0d828728223caaa0dd4111e564b4c78c5419804e02f2a04d4032811505e11280a0a813502424f8f23050e4b4c7865415a6f63c62a09d2d91df950461818ee7010635cc1408ea984423b340d781ff1d51503e791828726f63c32a06c0d104b9502e0418281044200cc20783eaa8130c0ca03c49f2806501677080831ae60a04a005403810a103c1f3540184423b040d793ff83fe3a7a9fec55f075d4fee2378ef10b9e3cfa9fcc505085d4fde7ad84751ccd4fd632a8edb1c8e3b9c77484750cee358a9f9ce19264e3d4a9f8ce1b264e3d529edcf4f1e9a19dc9ed53c79e563c94706849f278d4fbe7738e031dc6127c9938ee0a7db0f8479153eba5de3b629c4c67727111b4636880a8a7d3399424f8e5aa4eb4d2493a447787b611da9f3cf211e5648ec24f8f22a7cb1a7424f8ee6a4eb3b6c1368f2c94034c1c32a927518a6052406f8a00a4eb49d41818e471dce19dc23a84d8a7c70ee40978072a7c304bc09053df8a7e4f760fc82a3057e0cfc1934e1f80b602a436687dd0ea21b2c3f5876f0d921ff438b83b706b60e8429f81f503f2068415f82131c3e0c9a9edc65518a6311c24f93d988ea396a9ebc14d27ab4e0474153d39c26386c24f93d18b160f8a9a4c26b26914f3e15f81f297df2fbc211538ba5de3c622c3c6b50f1511de2c583de88df19549c543db84d60c0c009801502920f6c10c42c9a6a23cea161c2c9058647f2180c67701be127c2c385810292051426b84d9060212dc23b846f23f94f3691d8f4ca797) (ReplayFast.packedGroup 6 0x1dbc36487fd0dde1b1c3fd878727664f7ca1453b380f2004c0a18153276648c2a08d41d0b460e4c74f826b00f2061402d80a90d961fac38286c90ffa1dfc38b86ef060618042fc856708ee3b04a089345034e07b4100831d1de63c341aa8c0c88ef061403c8476a8670a1495d541d9d3e09ac03c818500b602a436387fb0f0e0b0c5f7865509ca4fce20384151ea92fbe32a8bee9d3f0b0c74f93ef8caa4b7274fc2c31ade4fcc9f78273030a0b0c03c805b0caa02a436387fb0f0e3a7c454941d285b22a432a9323080e3b8c5f7c3b917dd3a7e9f78273030a0b0ca03813d1d3e50b2a18d2a71e7550b6161942d285f19549538ebca85b195495394489d3f09cc0c2941f00f2195474f8eb12846509e05d84e4a847020c11081af26f13a7e02d80a90d961fac3b786550a8e509427284071bfb080477b413d810601e402d80a9058609d44068e87043a088411181a1027a4ce436387fb0d7601e49dd8e10827b01e402d80a90d921ff434b86c70ff61aec6fe803b03fe3b046ff835f027937f636487fd0d2e1b1c3fd86bb00f2016c74f8dfd06be00dc09ec13d0111501e1398079030a016c05486cb0fd61dbc32a8ee11d5a501ca0ed2a71dbd501e32a8547284a480c77153ef858635bc9f753f3a6724cca9f7cee9010635cc76893ef274f3ba40418d731da207fc9d353e7a7ca3cec1f785cb1e7d4f961fb83f10b963d229c5c26504de3ac270cc655050215642e14d6f8caa1054272449d81be0b149af42c3a80e0b0c24e8d6f121a3cac70c938a921b4f9403c8185060624329f2c0c101924fca486c085121a3264a288f52921b48ec7ad8f4307fe09b402d80a90d961fac3b7870527ca019436687dd0ea21b243fe871704ee50fc7a9890d285214fc0fa81f903420afc10c85a506552436042890ca7cb3d6c1368f4300b618042fc8ecd0ace069c2a381ed11fa0afc162812b1cc935be161849d1dce02146b98ecd1ade021413a8ea8893b0b0c24e80c71dfa03242ea8f52a78f159c942c54718bd3a1e13a8e86893b501c1618f4d093a3cac942938b9d9a4e2c7055285858638666b7865504f2509c19c449da80e0b0c7ad83fb00f2016c0c2827301521b243fe86ef0e2e1dfc24e88a908ee3b9a24ed40705863d6c1fd8079030a016c13980a90d921ff438b8ecd093a3b9c2c58303034e086224ec2c31d9a501c7ad83fb00f2061402d8273015212746b7c2011df9127604186c70ff61aec161807904ea3a1c10e8e1904464eea09ec13d002d0b0ea0382c3093a35bc94293e501820324a1193c6a7cb1274a0382c31ade4a14796826d010a3c540c3807900b602a436386cb0ff61fac3c3876f27ca382c9f3933128a23c929f2d4071e2a01e40c3849d058635bc9428f2d04da016c05486cb0fd61dbc36387fb0f0e09dca1f93e5247650b4998c08500b64cc29f8c08528394f9679292ef1e214cc61dc8423098a4a22942c18700f20c0c99882772862021499880bb07d600cc13b826b1e2a016c05492850d9a1b3c33b87dd0f5a1d443ef832b0b620afc032853f03ed4cc699880c101924fc433b93e50caa318c037857118454cc6135933128865052a0ec90d28514a1632f9285010a51447aa53319e2a016c05486cf0f5a1f7c36687dd0ea20194998867706560afca0e85b0a66350fc78a805b01521b343ee87510d961fac3b7806524763d1c7aa943b06560afc998941d8a7e07e2998c05b01521b2c3f5876f0d8e1fec3c3941c9adf0b0ca1982c3266235bc06380c101924f1c96c942e9adf1274a0393311e5a09b4161923b010a3c540c3807900b602a436587eb0e0a35bca26944f287a514620183e6a89f3c5403c81871e5a09b402d80a90d961fac3b786c70ff61e1ca2785472839513e75b9365a6ca3ad2a26cebd289308047784d6fa80e3c5403c8187093a4cc4796826d00b602a436587eb0e0a1dbc161923b287e5124a268079030e09b402d80a91ade511aa26d23b0caa50eca25cf2106720d247855449a87a3cfa6b7cd6f2859511e32a94359d6e50d419c4d6f8d9e1eb43ef826d1add511615f833ca87f0214a1f543d84da016c32a8ec51e4a069c2a3833d057e07b2a16d2d91e414cc6a0385f9058648ec3008567093a061c03c8655060609aca1e867718c6510ca1680c9266150b633b8f1500b602a436386cd0ff61f743c38751285a0caaa21c40326a150b604283e70cee19542fc923b0c02159c6318f150806510c2a3942d1d89510e0f58ebca85b19541dc942d084550f6a1e80c101924fc2a1eced104d617e491d86010ace3c5402d80a90d961b343f587dd0ede1d44a1e9400a8830d8c1f4543da4763d1c0428f15287a50ec7aa943f8806035ca0cd41907d550ee02d83b9287550f632a8c6303d60caaa1dc085099e4a261cf890d86b20fa224ed407121a127445494231db512764869289093a09fc13a94399d6e50de1008eec893b4a2424e82c2a86b0d2475a449d810a1272998cec50a8e3cfa796d2cf1e594a2648682c32476501c78a818700f2016c7748ead1db609c4a1b9289266250d2a1bc2c328670214a1954358dbe195419e82bf25ea391c9bd8ed8921b0b0c042890d286702ec1f35431818e0324a17d421264e3bdaa16c4c5188d505632f85d6a8033b449f7c2011dfd2436161940725124fa448644998caa308c2b88498a7d3)))) (q (q (ReplayFast.packedGroup 6 0x1b243fe86ef013a38fc1818149189a036406f8547024e399a71fc079030a016c05486cb0fd61dbc9d394070a8e2034a1293fe8587027403c805b1c7e3a4c1618f2b1d6e3c840c3923b1e4617349e080a90d921ff43bf8e9707b93a4e1f983ef25e10b0e1618e3f013a19542e693c1288e019c7498ecd1da219dc62989a506063ab413a8f1d81a602f2749c079030a016c054923b0d921ff43bf86ef030a027403c86551d26512c1818c53028e054c78e93d128913c76a1d8f1ca897019c36487fd0efe027403c943507ba1a72749c6c90ffa1bbc0c2809d00f2004c0a4814503fe0c0c0a98e932877034ca1d54478caa3d0c7a3867718a626841818edf286b09d4041821d1e3f0a7c05e43e181a60662161ce3f013a01e402d80b501760fb41618f2b1e42061c91d84131e464f0479680a90d8e1b243fd87fd0d761dfc1ee80071e3e0f8476d4f1f9d0e0874a1a8e0c9d2f48ec791835906ba3c7c0ff8e97078e14ec708c05507150b0e1f68e3f013a01e402d81851c224f0405486c90ffa1dfc74e923b288a0b0ca2354498cee3d32a23c655288e19dc68c544787ba3d32161ce3f00b6027470883ed00f206149e080a9288a3a7436487fd0dde1b343ee87ab24760b0ca2383b30d9e1eb43ef86cb0fd61c1405c8359002600540a483ad0a7e07b419085b0a88b1b243fe87170dde061403c92b9274e0f6ca2242c3830a0fb403c864b0caa3b347608ed10cee365c26b84e706020b0c72254478d8e1fec3c383ed083d511636487fd0efe0fb404e807907ba4ae2a1ec67709b150ee1aa81969d3b027432a8f431d7a3d1c33b8c5306063a72708c18507da02ec05a8079081e104c79d8ebd04de02a436386c90ff61ff435d86ef0e2e1dfc1ee800707b63b7c743821d1c2250d6111808ca737061403c83db1d3b3b7c0ff880d1d3938fe04e807900b618042fc865507260fc41dc8e3f0b9a4f042b3939b1e563adc79681870a8e02a46c986c70d961fec3f587870ede108c2649288a73738fc2e693c107720fc404e80790276016c0c280a90d921b2c36687fd0fd61f74377876f0f564a24069939b010a0fac0138031017a09d40938a00a7371b2c3f5876f0d921ff43bf85f9072618042b383f1013a01e49cd9429286a0f749a2543587e202742fc83930c02159c9cd86c90ffa1dfc03c83dd1e9d4e6e32a835f07363d347a786771b254a261c9839f07460d641af8545268a3d3a71fc3b907e20e4c04e807900b618042fc86551c7e3cac75b81870b9a3cb49e085670a8e02a46c986c70d961fec3f587870ede108c26483a29c7f0fc41c9841900f2016c0c285cd2782105c05492891c7e02e405a81271d5300c41f44e3f80f2061402d80a90d9a1f743d586c90ffa1bbc05d80b5013a04ec5008ea9101a11d471f81ff1c894a2636587eb0ede02d41dc83f100b64a22161c0b1017218142fc812b2736067a09ec185013a01e4009835f02920c0ca02409d8586027409e80c701924bbc96c9410a86702a49898120a83b195414385c3278715649e193eb84023af209ec2c30caa04f427252ef8caa480c7924f0d85be0cf2633c65524064b647924545810a0faa0a0d2b7017904f6161865f080e10542eb865501760274161841128960b0c20a84070cbe175c32a80bb013a0b0c203813d1e4a0ce41a48f10827b0b0c20a84070cbe175c04e82c3081a4fac09e8f2325de3c3209ec141013a0b0c20a8f2d027a0ee426186550b16319c60f941d18be15142bd8c6523e64a52a0ec3b90ae2307a0a0c3ed00f2027416184151e5a04f4136805b028202a436387fb0f0e2fba9f5c09d058604f420680bb0caa4faca0e8f2306720d24786541d858610542fc84110c02159c04e8f2d017619542c58c5f0a8e50d29f5c09d05861054796813d04da10341f680bb00f2016c32a814101521b2c3f5876f0e0a511c0d38547284a07b4a228f22827b0b0c20a84070cbe175c04e813d11524fac76d413d813a0b0c20a8f2d082218042fc8567027a19549e3cc31186a38762d28c2e827b027416183ed017601e432a8141027e326409e8e871db60ce41a48ed8827b027416184151e5a10341f68e031bfe09c409e4c99806e022c35e87fd0f122fba04ec2c30caa3264064809d2406130c99f43e7880e104479f409d8586326406080c9283a01fc06394111c3a0c0c05f809d28620f9c9e3543180ca09dc05e409d8586103404e541d8caa480c70b53c78caa17349018f491eaa162c9e354118caa480c77b4e1d8caa480c23bce171d0e3b8a04ecc9901920304063809f013a02fc0c282c300b602e405d8407082a4fcc7a48ef71c2e0d7c7438ee30606162c9e384770ffa1db43a7806f074214fc9ee829d00d6387223bc6ef0e2e1dfc23b53c7872618042fc93c71d893266161865525ba326274fc3bb08393266161865519320fb4272446f850a11ba64cce9f04d60614161807900b6195405486c90ffa1bbc38b877f1932504423b9430a82332641618655263a13929efc65528654ece10093c2893b061403c849ca63b104420a8f4699330b0c32a8c9909c93d2e1dc8f4b09f23d2264cce9f04d601e40c2805b01521b243fe86ef0e2e1dfca0e8477282201942d186cb0fd61dbc18182c30176101c7a483b9263a084c1118c99077202c405d806500f2061402d80a90d9a1f743a886cb0fd6) (q (ReplayFast.packedGroup 6 0x1b243fe877f0d8e1fec3c383b9013a0d7ca1283e30a7e4c7c107842309ce0c02775c0bb00b63bcc1af839f1dd611d49bd8e4aa76f02ec7a180b5025a01e41648221035e4ee49db826326f14ede05d812d276d4efe0938e4aa77302ec05a865506720cfc164821d0446103c02d80a90d961fac3b793b9263e14fc10094251d814ee605d93b79d6207fc7474f43881e04b47a19439269704b404e807900b64e2ca0292db81520d7c9a54f43877204b403c805b1c3f4e6434a42c99daa055e1008eac825b027432a828902ae01944548277025a0fb41648e1f27f63d0c79683fb18ce035c05e89a50b56266a7a1cf15013a3c2c74bd3390e09387e16483ed04ee0e4c1fb8c67287e173c9994c67a6a23d22164c3ed07e20fd41f792b908de0b22096c12d1c3e061496c8c670ce9387e96c8e1f025a055c13b88a900ca0a2404e83e727f64b6c7a18e97276d4b6e7928f2d01ae50fc96d80bc9d2f0c0c9d388f91d2d4ede32a8ee91db63b8c33b80d7134a02f21f3c3e71e063ce49cd93b7274e3c2a9dbcf25080a3c829d3c655060619dc629539b9e063d542028f469e733b8c2028ede9e0710242098f3e9c3f4b64096815704ee22a404e807900b6387c2e6927501521b243fe877f1e723c0c03c805b02ae22a413b812d1c3e173493a80a900ca027432a939b0606314c47c86771d2f02f406b8f549c3f04b40ab88a900f2016c70f938924ea02a474b8f25080e3caa74bc6c90ffa1dfc096938902ae22a404e80791d2e2434203840d27e636047a45389882a10247a94e1f825a055c13b88a9013a01e402d938924ea02a436487fd0efe387c79ccedb1e4a3cb4a1f8d811e45387e03c805b01521b243fe877f0dde130c058812d02ae09dc032809d0caa4e6c1818c531c3e052433b8f3900263d541f283dd27b54e6e36487fd0efe04b40ab82771152027403c8ee3287e3b267648ee0a71301e420784091e923c94771835f04d602a49a5c6c90ffa1dfc1ee532989ca19d296dc2c31e453d0e454809d0caa1394785cf431dce3d6c91d830327723d32781c6c90ffa1dfc0ab88a90caa3a76272890d813a01e47ad8ee7121a36047a6412d825a055c13b8065013a034c4a780bc825b4b640964e5388263c2a6c0c35f27a1358e1cf801306be048c72d4c499b2e36042648d5e860319546298c49099230fa096c12d0602061433a84111e410c0609681571152173493a809d00f2016c05486c90ffa1dfc1808edb1e423cb491d93ec8603055c45485cd24ea01e402d80a90d9a1f743d586c90ffa1bbc09680b1013a1954a2283011ac60c0c6278c530b161694626855f1e86103479d4d639dce104476f43019152019403c864b0caa19dc6298d9709ae0c0c273869d0602391c093819901b24d2a096c1571ac606140c1812d1ca5358e0ab88a90b9a49d404e807900b602a46b186c90ffa1dfc74e8f2b081a3c8c764c35f07b93a760ab88a90b9a49d403c805b01521b343ee87510d961fac3b786c90ffa1c5c3778d63016209dc032809d1d2e0c0c0a48013002250a4109853f04464f7274bc8a91dce1b1c3fd87872859358e1dc85cd02ae027403c805b01521b2c3f5876f1d2e3cb46b1812d825a3c0a6b1c6551ca611d46af83a30b4a358a74bc07908320e4c2618417016202d40ab827700ca027432a8e970606314c70f867728823ce274bc15704ee4fa2096c06505b2272c017812c8ceb06140c38f2a827b1b2c3f5876f0d921ff43779425285204f47914157a5b2055a161c083276e266a0abc2c302ae17547924157813a19540ab83ed09ca19d2382c3ed26a24cca33ac3ed0b9a3c547ad83ff07f64f34a23415782ae0b0c991809d0c0217e432a80b50176101c2088415081a4fcc1f38ec51e92159c2a38d8f189a364c2c5831b280e325c14e821c82af0b0c04e86550e0a17340ab8ecd1d8a3b4433b80d718a626844d280bd06064b6a0abc18500f2016c16187050b9a4f04054809d0caa055c1c9923b0cea3a5c1818c4f2712314a74bc0671d3a3d4c77380d71d2d3a76033809d0caa19dc4d280d3017a09d49df4675830a01e402d80a90d921ff43bf87170dde02749d383db2571055e9e0809d0c0217e432a8567288e055c2a38999189a364c1818677286a3b9a0abc6c90ffa1c5c3778185013a01e432586551eb64e9c18181a7189e314c0a381490426313433a80dd01c6038411185990a8647f471c8157257a386a382c2c3013a19542e693c10e0a3a742028f531d8a3d5433b8c5306063b8c40681ff1d451c160c2807900b602a436687dd0f56027430085f90caa0e4c2b387051d9a3b147688bef8cee50f46c983991d920f5466c4705830a01e402d80a90d961fac38280bb016a027432a8bef0a8e31346c98303064219dc773932903d92fbe0c2807900b602a436487fd0efe1c5c377809d1eb63d549d3840327b60f6e1ed83dc85870b0c5f783ed26452fbe5f78eb705861954272809d00f2104420a840d1e423cb4791854706be50941ee876d25131ff43bf4bef97de0fc41fa83ef0b9a4ae25f7c2c30caa2fbc2724e97810609d405e4e3f80b60ee49444bef830a0b0c03c805b082210549e080a90d8e1fec3c38e3f17de3af271fc079030a016c05486c90ffa1dfc38b86ef0bf2105430084110ace103405c809d1c7e3cec9cd83dc9c7f01e40c2805b0152) (ReplayFast.packedGroup 6 0x4f420485cf01c2031c06482c3025a3bb209ec0e1019203040638ef71e4a11dc096c30301c202740358a0c81c304b409e81df01c24b3c70583e704024d820efc13d013a195418080e11e2a16343828303189e314c2d581de8e0b04f4070938f24761c12070c5cb01c11b3e0a9819681c304f407086cf1e7e48ec7a483f9267d1b3e09e80e107ee0ff47a493ef1ea50c0609e83011e2a163433a83ff07f63a5c97846758caa077a2c6c13d01c23d541fd870524763d221f3d31b1dfd0c0609e830107ce1a741fc8d6f1dcd0f9e1fe93e527de3b9a180c3ed281638649f342c39dee3b541409408827b04b418082c307ce382c09e43e785860c040708655050e0cf41f382611ac6172c15f80791d8a0b7c9ef8e5f1e064e2406f818327950f9e18080e10b963b8c0418d730b190b0e18080e1025a027403c805b0cea1b3c45493c501521b243fe86ef0e2e1dfc47a8a01121a0f9c7928f2d1e4248ec79182c30b164f440098015028a08540a98223044e3834068809687cf0f9c9e2867500f20c0c62788f90292051ca0a801101ba054c1098223044e08949a88a8d274e162c78593391e75243650088f501c219d403c805b060204b436788a9278a02a436487fd0efe02744868f251e5a3604a218f22921b280447a80e10cea01e402d8301025a1b3c45493c501521b243fe877f0e2e1bbc04e8655060623e40a481470026004406e81530426088c1138225282a243454693a71d392a3671c8e1b1d5601446c7490d813a0c0c47c865518a601e40588407080624349e98677012238e40288eaa9403038436788a9013a3b8c76c8a0107ce3b7c52fc06507964ff2500ca5f0d9e22a40708ee31db623d433a807900b60c0409693c501521b343ee87ab0d921ff43778065013a04ec32a8a8d240604ac5004a8d9152195416c84e527e9297e36788a901c23b8c33a807900b60c0409693c501521b243fe877f013a100c76448f581c219d403c805b060204b436788a9278a02a436487fd0e2e1bbc32a828514be2a3447a8f24951b038404e8079060623e40a48147002203740a982130446089c11285cb1c6a385c75193df00a202c40484a5f850a22a432a8ee311eb102495d47e7a6c63b42367c30111ea2a34070867500f2016c52f93c101521b3c3d687df1ac63b4475e942f1d8a019c20287e71d992a3652f830107262fbc54685f90c02159c096809d0caa313c6298c4d0b4a50026c7c0d101212fbe18088f5013a04b40708a5f282a17e430083930ace19d403c805b278202a436687dd0f560c0432a8d631da23ab46c7932317de3b326c7c0bb2845358e10083008ceb0614977867494bf172c18080e10b1b0804762430181c204b404e8ef70602163477f8a131de24bdc2028c3f1daa162c1e58cd500e2297a61fc27f2811284e7058eb11dfe198c30085f90cbe0e4c2a385671b1e31340ff8a130416162c1078ef316c24c9c12c4a139daa09fc747430181c204b477b807900b63bb40c2858d1dfe09cc05486cf0f5a1f7c1808ef1080a019c7768eff04e64c8c77e87e78cee16c41e5853f075d0c060968eed030a1634070809d06023bdc1f1840726450c0645483008b1b04b407085cb1ded0c061808ed481c303841f883f507de3a4c6b792b882af0c0c1628b8a81c31064096865f01c2175a09ec20126c9038609e865501c20a1c19e815727be0b547294157825a038c3f3941c81c73bc4209846f2839038609e812d013a01e402d858d01c222a49ef93c5082a103c20986751e763c8476f80a90d921ff437787170efe0f6a070c13d0b1a19543f39329027a163447a813d0b1a168c096809d00f2016c325865504ca02a436487fd0dde055c1818c4f18a6052407180e127863134288861f0a924ed43e44157825a04f42c687e702ae3864a2647e788264faa2c6c5a3025a027403c805b0c9619547768ef1030a48ec2098e191de611bc76a8a131d624e2c6278c53276602a42c68c4d0d92187c3fe85490dde1f240a4880301c603843f3413d883204b432f813d0bad0f8e1c985f90c02159c32a8eed1d623bfc77e82118cee151c6c9413d84220ee404e864b0caa168c09e8317050e170c2b8856f19b247d466b413d84224f7c32a9329077204b403c805b027a4e6405486c70d921fec3fe86b10dde0c041f18a8d860623d61008eb687c7027403c805b182e052400180730af62a34628430180f2016c096939901521b243fe86ef0416027450988f50292036406f93be827b04b4180813d2716098c75b413d8602084403c805b0caa02a40ab940b05024ea409e4301825a3bb476a940b2695084620c812d0cbe175c1f180bb0caa105410886751e1a4c2a108c40f082a0f8c45480bb077204b404e805b0caa387c19c833d067e0afc16a82df1e860c0413092db1abe084461f4301877204b403c805b01521b2c3f5876f0dbe358c96d8f1906024f6296dcefd08ea392a7a1c3931dce3b84723835f25ea11d43718775073d387e1dc812d00f2016c70f840f07c622a4096809d00f2016c76d8ed51dc2099496d43e3883204b432f83e30bad3bae77693a71dfd0f8e096841507c6061ca1543e3882a04b4a15812d276e082c1f192ff04d23ac21f1d3b70caa02ec7a18339067e103c1dc812d00f2016c05486cb0fd61dbc775830128263b02180c07900b602a436587eb0ede))) (q (ReplayFast.packedGroup 6 0x2ec05a82c302a200bc05c80e10dc3156c0fa469da7324f1476a447387c6016c7138e471dc600e49f140e183be102420b80e1283d105e6fe8ec481c30fb40ef938b00de1054096840907c60382161c06f082a04b420483e308260fb47378e7b1cfa39e413280e083bf01bc0a6805b0b9a077c73a93a31e5a02040a893870062039c717812f058601ec136858b1e4648ec1f58f2107da100c20683e31e4a3cac1dc818b17450b0e0ef82c304ea3b6a0efc5cd03be105c454827707ce4d4417f441783be01bc20b8473010a48ec1f58e7900620542239c4170b9a4f040ef86050bf2195423992c107ce0bc42728275258201bc0a68655025a1264353869d25e23b0472d8677058a2e54107829715fd1a9e040815101ce0364960806f029a016c03e83fb0b163ab47138e47025e0b1408f86e10fba1b3405480c10b134ba4701449980de04b4040815101ce0364960805b1dd23d6c486807b1e2a1b843ee86cd0d4e02a2239c06f1cf20bfc0339434882f077c32a84e50bf2173430083930ace4f040ef806f00b61954096841707b202141f5803106b20d8c9548e771d063a049a083b707fe19dc1d089c30ede1fac36580a901820f8c9938df8882f17e42e686010726159c9e081df00de053430286552666105c2c492c107ce0bc413a847300f628042c593451e9a396c33b8498940302040a880d9258201bc0968e6727ee3b44162935f0d4f03042c645898bf218041c9856700de195473e8e831cd63a0417f80d70cee151c0418275138202f220bc5cd07264ccc037812d2782077c0a6805b0c0a17e4064841701024b040a883e705e20364073827508e6162403d80a90d961fac3b786df1c7e243423a9308882f03241c9933300de3a0c7358e7b0a8e027217fc06f27ad077e2e6806f029a02ec0ef85ab025a0bfc4549349082e4e6c79c858b141a3cec2028f48882f02ec05c85cd11521a9c96080b502a200bc06c85ab07da0e4c4e582bf082e50fc1f18f531cbe3b8c23a807b26bd105e2ea84168d4f01bc0a68e7d1d0650fc9c042ff80de077c2d5812d017602d42e6814d27820bfc9cd86a72582054401780d901ce088479c858b1402283691d943f1e7d280647a83e3080a3cea353ce7d080a39e22d5c0bb016a01bc0a6840727e6103473e8f4902a2162c01782211dc50bfe2fc85cd0c020e4c2b381df017601bc32a82ff287e3d5473e8ec51ea6151c96086771cbe126623a8d7685ff01bc09685cd278202ec05a814d0c0a17e417f92c102a20bc401780d901ce088447a80c108e616342c592e91c2511ce2fc86010726159c773849908e50bfe037814d1d0639ac2d5938083bf0fb405d80b9016a1734037805b01920bfc0ef812d140222a49a486a72582054401780d901ce07d450683d924761a7472c8e3100f604bc05489cb0d960afc98c4a0d8832157c20b4a0180de0bfc0ef812d0b9a4f0450041df817602d4037814d263a4ce420681df0b163cea500c0c907da02ec05a805b0d4e4b040a8802f01b2039c11088f507b248ec34e8ebd1cb238c403d82c5025e4c4247ac3ed00de053402d88f500f602a436587eb0dbe24342c58ec11cb61c14719490d80b6399c71c87051da123d61f680bb016a016ca0d8ead1c8e01f416280a926264dd2353c0c907da02ec05a806f029a016c73c8e8324764e0473d880d1d0e087403e8e691bf2088c054803b266a023217fc0bb017202d42e6806f029a0bfc9608151005e039c110934909d207d429f86a7081a1f9c1dc80c907da02ec05a805b013a506c72d8e3300f600e40978ba28d4f173435382fe89d302ec05a8151005e088407380d9258201bc0a686050bf20bc4353840d09d21f9e0c48e671cb61c1e2c58e4689d34d2406483ed00de053402d84e9093201ec05486cb0fd61b7c3f3805b0a8e399c71c8705858a4dca274c3930bf218042b380c907da02ec05a805b0caa02747a78ec12836396c71981a700f613a2353c393016a0544018841907d2105a2c6d2e91c351626037812d072617e430085672692016c32a8f5b1dce3b347328e3700f6151c0d384e9858a04bc3838bf889333ba42a38eac88e719547748ead1c8e19dc1628bf885ff0ee406483ed017601bc0a6805b0c963a0c139858d11524c1c73693810b12160c206812d1d0202a433b86c70d961b343fd87eb0fba1e1c3b787ab2662126426b943d05fe13a4239846d23f916360378e83029a39ac3539381081a1632353c06f0b5720340ff8e688b1b01bc7418e6b0a8e0e4c2fc86010ace09cc064841907da016c32a812d082e3a0433b89c301521b2c3f5876f27e111de23a93e087cf02040a880231e390f8e03780c10192385c9748e7c86031dac35842c380de39d476d813d810204f20efc06f1cf23b7c09ed32102a104b60c4818d1cca4b0474040e180fa0ee402d8694813b016c03e86a7284901be04e80e1017e031c064812d027a508477b807f264e50340a092cf14263bc42028c3f1daa162c0374141850e10249698140827b4b64096c0e10192031c04e812d027a077ca088eeb1df901be03783cb19a904f604e80e1018e0304064812d027a077ca1094111dda3bfc76a807f1dfa35cc33b83e31de2038404e865500de0f2c66c41df813a038406380c1019204b42ea813d9dee3c947aa847706064e9c6278f530b163d242068c66825b) (q (ReplayFast.packedGroup 6 0x173403c818526664cac0ef82110587035c20380bc842317e4300856700de19546e58df11bc2481c1088dee841b11d468041df80de372c6f38dc71b6a09bc02080c502d739fc04641578cee2fa20a6c6050bf20bc40378dcb1b7e376490381568283038c2e6814127aa1cc20a0c06f0c0217e46e58dd91bc637c4181858b189e481c99c8567250a3782093c77f0e2e1bbc24f806f07b63762071c06f1b99038605e8029024d01be07092d900de050407180e080df03840a088a905fe0ea497492e300de02846d9921080df050407083a91c160bfc040828300ca4b5432a8339067a063c05e841505be01bc725818b1df90506070816b010a077c960815100620fac05d934681471f7436c406f81c201bc05183a901c7500c70540a380de02140ef815100620fac05d82c280df038403782c925b2270a037c0e102d61954141833d05be0ce445483e3082e020496a936d02a60ea470592e9031e4b8c0a0846f00de0a2c050406f81460384037814d1c523b5470380e31dee00e4097820d07721c4a237ce4b04c2391a20bc0e100de39b4130920a87c703840b5865505060ce4032805b05fe020496a815126da03640c780bd07da0f8c054807b00fa506a1f1c0e10caa0a0c19e82d5057e016c36587eb0dbe0f8c38c811e87c7038432a8283067a0b5403793a087534b6407042ff81c205ac32a8283067a0b540378e728593031c070806f241505ae037814d02d603840ef82c304fe0a1c47a92cf0592162ca0742c3a5824d1c07041df87c605ae070806f0c0a17e432a827906720cf41a4939f05d9038603780e11cea02040a8803102d60fa4791416b80de03849d18e75010205440738e2f025e0364011802f03be270c0a6807d02d63adc4548edb0d3a162c796828505fe0b0c0c58f2b082a4f7a161c05b058602a217fc3ed07ee11bc79042c380b61b2c3f586df279e047a0b5c0e103be50da070c1df00de1954070816b00ca22a434e9403058648ec042806f0cbe0bfc73c815100624c0a17fc08507520bfc754815085ff01bc02d86551cde38ec9838e83018e0ffc05486cb0fd61dbc17f854506b20d8c73b83b7073e11d42728e8087530bfc2a28031024d0bfe32f921c85874b74096416b83be038491d83d902d64fac97b416b83be03840b580850c0a17e432a83e325820544178803107d613a4201840d1cbe3b147aa8f53058a19dc23a8bde82d701bc207854500624aa45fe40e180de0534070816b11520bfc96087e701c205ac45482ff0102054407380d9006200bc0ef89c325824d2420b805b0caa0b0c79d8e5b1c663b8401c812f00f60ea405483ed1e2a13947a643a980ca016c36386cb0ff61fac35886df00e6047c1d982bf07510b0e070816b11520bfc040815101ce0364018802f03be270c9609349082e016c32a807d058602a41f683f907f64b0a161c06f029a22a4383806500b61b1c36587fb0fd61ac436f82c30b163b7c7139375007204bc15f807307660ea60f980bb07510b0e36387fb0d62019402d8e391e8e00e409780730766157c1d6416b882e077c037865507c64b040b58189025a4a9c72c416b83be105c0b5940f25ed05ae07093c103be0f8c04092c11386054401780d901ce0b0c239816b07f20fec1f786751ea905ae9c6822300fa02040a880e701b24b540a989c32582016c05486c70d961fec3f586bb0dbe11dc100816b011237fc121937888ef016c7258e290e0a3ac2239c6a72646126220bc0e103be01bc0a6841711520bfc96089c30fce0bfc040815101ce4b049a483932666016c32a847708e63b8472d8e3300f600e409780a90d8e1fec358807307723d2c2d584e088e71954272934900b601f405486c70ff61ac4037814d258202040a880e725aa054c20385ab08e632642c5858c88ef0bfc040815101ce03649608393266601bc0a6805b121a01f405486cb0fd61b7c38384770b164fdc9f08e3888ef016c71384771dcd1c1e3838e66921b016c7708e5b1c663d3403d812f08ea50ca47acef31daa162c77f441781c2077c03783e3082e04b450084e90b55105e0ef80e127820f8c040815101ce036401792c11386195416184e501c24f040ef83e301024b044e18151005e036407382c307264ccc02d88f501521b2c3f586df121a03840ef93c107c64b04040815101b2270c1c993330402105a47ac5f9072618042b3807d1e9e396c7a6934508ea262220bcef3194e392c96d807d26bd0b0e05d822111e9038607093df03be038416183e3010205440118031082e3af42ac83b0882f077c07082c307c602040a88023006208040ef8ef127660ec21f1c06f17f90b0e07093df01c20b0c50081df13860f8c1408417283d2806037865509ca04b24e1d2e92841105e1af83f700fa4e2c040815101ce0364960805b01521b2436587fd0fd61a5c36f82c9082e24367228e2526ba4f8220bc08102a2039c06c805b034e005c01c82011c510f8e0408151004619542e180bd0a7e02fc2e584e5271601bc096941f07ee027420b42c381c201bc73d81df00de39bc32a84e500de0fdc03e8265018e016c09680a90d8e1fec3c385cb1cfa0ee420f40e183be01bc02d80b5017202ec1f68409082a104c1f1812d05864b040a8802f01b2039c110869d01c23bc479d8e591c6201f409780a90d961fac36f8201023e4f3c75e40e183be) (ReplayFast.packedGroup 6 0x17c603d85f08fd7032474f47e980fa360224ec26f09391f9e03093768fcb0fe4992471380ee1c4a3f1c05124711f861f894288fbf01dc9dd44d38ca6134a3eec06f240d1f6602881d48fab19348fa47d18c9a49ea039c05b00e5164e32785928b23193c2c8458f8c9e163a255c6510955129e32884a689471944251414380f2050a046c0770119085603d8214828b01e40a2414980f205221d0c0610741022603b808887bf01f41ef439f80c20e7a1d2c06107490e8e03083a2828f01e40a341ed80be07b2091c05d0245048602e8120823f017408f43dd80fa0f72045c0770115086603d82188cf3193433c43078ca60c1a254c6510951129632884a4861b194c186430b8ca60c2a184c653061119ee326867a8cff193433f47cb8fe61f2a3cec7f30f391cfe3f9873e8dcf1fcc37347bf8fe61efa3a9c8030ea51c8e40187228df7200c37d469b8fd61a6a36bc7eb0dad1ee63fd93c88d271fec349477d8ff61f623b0c7fb0ef91d7e3b0875e8e9b1d843a647398ec21ce2394c7610e511c063b087008dd71d8437547b78f721eda3d3c7b90f4d1e7e3dc879e8f2f1ee43cb477b8f721dea37fc7b90dfd1f363f187d48f8f1f8c3e647798fc61de23e0c7e30f811a7e407869e8f5f203c3e847ad901e1f1a3aac7550fc11eae3aa87ae8f1b1d543c647698eaa1da23c2c7ad0fbd1dfe3ee87aa8d2f1ff434b47658ffa1d9232ec80b0cb91dbe404865c8ea7200432e4751900e19723a0c8050cb917b63f485ec8d3f1f942f640178d3e005a34dc69b002d1a5e34b80168d271a4c00b43278606061413583268e6309fc110472781be0174975471d880a297a21fc651087d1c6e32693928e3319543a047178106492204cc07f013107ce03281f287d302141f441fb80ca07ea0fbc06503ed07d603281f483f301940fc42218106088210dc08304350876041821c843f020c10f46918caa1a42347c6550d1d1a2e32a868a8d131954344468d8caa1a32232c61308c90eae03383aa812301fc048409780fe025a29ec6110a7911ae309846a88cf184c23344638c26118a234c61308d119263078648829702040a5414f8102053a1d6c06707590ebe03383ae8e1f0fc4749412d830a04b2383c06f26cd1c161b4921e8de701948f346ef80de37ba376c06f1bd51b860378de68dbf01bc6f046d980de3772366c06f1b951b2e0378dc68d9301bc6df46c780de36d235ec28726fd1a9e3f187268d3b0c3c12a467589fa484a049c07f019a024a2d5c78708411636282819a899b133c2668f07065513a627d8198893313ec0cd43b180ce0ec223bc647092511be27d84e287cf48c427142ff8f5a1d4a0b5c4c916a1055e3aa878482a34b6405440d78ff61bb2054c15101ae01bc6f18dd900fa4b540b1815325d24b0403786551ba236fc9b88db51b72099402e8189007e055c04486bd0ffa1b2417f80a91bce0fe49018dee82af01bc1118227271a37320a8c15704ee22a403280d72582020403786050bf24ba4069814125aa05441f38163005e0fb44e581f505d60d54151855b0baa157c11192751bc2378c6df8de71b6a36e4030807d0312031401f816a87d700c41c7432981020b0a0abc0d7258218142fc82f100de37649608157042f01bc6ea415786aa01bc6e58dbf058a0fac5cc40d783be05042378303042e035c454832902ad11ce0d6847286530ca406b415780de195432f8df1261e055a194c8a90652033403f806f1ba20194331865f050a11cc0d68dc704aa08945849215240d11ce14283a980ca1b82194c06f1ba2198c32f8259075236d210bc0d71152173493a846f060622a4983806f1bc637c40ab93391bc20d7c0378df10b160fec069827706520a8c11182170e3a1eb43c183de88df035c45480e2865301bc1aa8dd4859302c42724213a6020862092c08323f5035e0ef81410426035c32f8655261e0492095c4a1093647f2092c06f1bc604ac10980d700de105c1f181251bde0fec9c58185093e19dc03c806f059203340cb819f02a605cc2738db909ae03743d781450eaa1bda164c655133e0b249b880af0152067c36684e70fba1eac26b415780de373490393a71bdd04ae0378de301ae084c03781251b96105c1f1833f00be04ac711936e82570fec1f1938b030a01e416480b700de37bc9b8867701521b343ee875106520afc0958156882f01bc6f843eb970a195418d8bc88593020c331865f25c20872148c4070bad084e06b812507c60a040418221035e0536037936f1b95049e0378de2824b01bc6f180d70592038c1f183030caa480c06b938b030a01e40378dcb029a481c6f7805f034e0fe409387fd0d921d3c054812505223022092c0630606061403c833f27560afc09280d902921bcc3ee871b051e084a1f1c06f1ba10f6e36680a88593035c16443a9844e2c1217fc3ef26b50b269c5818500f201bc6e58de71b9a374402f80cb07de0c0c0d380a90d921ff437787170426088c11382251b6a371c03f804d257a03346dc809101ba054c0a1421180be1c3a0abc06f0caa372c6df8df1240e37bc162815681af035c0efc06f1b85035e06b814180de376206bc0790b9a050404182750442009410e82231d0e20340c2821101ae01bc0ef8de281af035c20280bc83bf01bc6f883fb1b96017c0ef42118282020c13a8221004a2034743821d0446))))) (q (q (q (ReplayFast.packedGroup 6 0x20441f885f10c6209415782b90e5e1cec43a8f79855e3de2479c879016a121c242886710ea137443e8071023a13147cb483f8052006c08580b3005607cc95c883f11e64bac41848f3907e00a400d810b016600ac0f992b920c623cc08e90611ede08041aa9064a0c741c441fc8b705520ae439b86ff107e12cc466483f82b604fc4664131907e04c445b885f11860aa415c87370f2e12e4438cef3119120fe43880fd020620fa438c825020221c2098d063026212e443550638052006c08592b90106020441f88ef055e0ae4397873b12de3de6314811d20c60b32098c0b3005607cc95c92ef10c60abc15c87370dd22094014801b021602ac041808106960664098807110ce12247bc9068a5df41c415382b90e6e1e5c9774f79a1620b14849413182623de41628f72a5df3bcc47950718052006c08592b9016600ac0f9907125d541a68319068a0e30abc041808105721cbc9779063023a0b144bf813f20e1418e831830320b94bbe157873b26ae0c2409f897f24df18a493752eb855e020442382b9027e1cbc82e907126ae0b1418452e18e6e1e5c22552dd897218a408e80ff08fa496422552db895e1972967c44b259b0ae4961c7390f314aee00d802b03a94ae601481288aa3154430652b18b3e0962942c7510f82149a93dc9a50642233292dc01b0056076a924d25b102548e631f86ad8d5a1fe246cc59911b148b61549222a43f131c2524711806e01cc38887dea43b3b6c224521584fa06d40fa521184ee47f2119d28f0ea608cc15e41bd8b32083c3ff9357060d06ee0dd81bd0c19482e6aa87b309d9481e03d8261274947f60d681f4a3f7034c1aa82a2a3eb151c1d151e781be3c8a896c0c7019244b28ddc0cf047e02528d7c61f0cf546468d583bb2379416e85483bb2145415620983ae9eb709e41a683349eab037c0c1805d19da4cbc9af8697267a0e6c0f64f53a7061fb27a7d1f70c793d36286852c9e97235c8f64f4985ea19227a3c0d5019a406a7a1c03701153cee1138f3a9e7f01440884f3b81124ac40e14f398306037c0a14f2d8b0e107a3b7c7b70edd3cae041827f01793c962cf809481e703cc9544f2380ba50ca790c0551e3f14ec0ed4f1980aa00d278ac51d1e1b18d43064ee988163ba2785c24d019e0252783d2550eb53c0e0bb86709dff47c433c4efd83d6455277bc50b0a513bce219844a8f5b1eb43dd4ef18a164b32776c4bb0ce13bae25d8462821f045400e810e9dd30da41d54ee78f7e1f4a771c2bb0bd214b2770c59d0ce13b7e30783918626167c3384387870e00841c84edb8f2e1dba76cc4c71dab12bc2764ed18b2e39ba766c4cf09550c2e18d830a9d930e0423547218f5e1c82762ceb70e8e49549ca4ec18d521e9275ec5eb05713ade03c807b1ce93ac626384a69d5b01e403e8e5f086a1e943c9844a861b17ac1864eab84fe0ce2754c51b0a3200d2734c4b71cd13a8e14b8f1e9cbf12c472f4e9f8b7a16ec7494e9d8b7a02f274bcf2906853a4e0c880bc9d1f10dc2554e878206057a740c317068539f632e85d90c7d39de14e85d69ceb0aa41864e73835e086a737c07d00f63992734c07900ee0572733c407085a02f2732c50d0b25397e21a84a89cb701fc06680bc9cb300740ea4009893e0022729c361078a48ba725c04f25d90cae181832a9c8f01440ed476da6861db2722c05d08ea1f9491681229c7f18440ed4301807a0edc1d0830100e538ee8ca8e39876e464271bd05b0a8e415271ac0c500860232719c04f012938c61a6819e8ac7172433845618ac2158c3064e2f8ce61392290c5210c1938960698e248497092c3384e29897e19c2713c6330d110db61b6836b0c192e4603d826b1721084e03d826b0606084a712c04b04ad388e1a986709c3f10141d54e1b8b761a22706c27901a6383270cc0d3032d385e1fa83f1237646bc2ac83c7075538361a682a29c0f13f40cf4dff805e042a6fec34f0ce137e615f93689bcf00dc1dd8de69be31ae43c684229bdf174c3384deb80c602f26f3c80300e5378e136932e9bc302ec2174dd1819e01346e84ddd8a0a485a6ecc303030a050a6eac3130b3e096a161c2790585374612480949b9b0d6c1cf4dcba58a00c49174dc788220ec26e1c411075d1b5e36b86be9b7f0d846dcc411245d243601b80c1121936d615483069b674e4493883069b27014c9d74d8f880a48ba6c0c5590761005e090922b002d35de06681969ae710142174d6f8ba219c26b1c17d0ce1093e128824f0ce105fe068817f25d933562ba81d6994f0d849174c9980660e2a633c60f0ce1314e23a812297332e6419a40a3820a028c00b4c3f86c20ec2604c02503a92ff615f833497df1a1c19e4be9809a4bb25e4c41306c20eaa5d1c69f0e5d2e66143868895ff0d6c1d04a8d86960bd212bc17325d9094e12b866d04a5297e02680cd049e284e0bc8090941b1a1c143833a9403033404a49cb876610ba2f6c79f0bd9270e02680d125d9267e068809493130d841c6490d81124ac410a48f58ebe0d0a407c17902f619c21b2c36706ca1832405c04d1015024e02680929017094404a48098596201e39d872e900b035421748038d664d0c04548018e821ff692a93908ff70ecc23b47f38ce214e412881d685df012c0b9809285cf0b9c2ff82ee801301f400446af8c9a1aba04ec3f70139) (ReplayFast.packedGroup 6 0x4bbe96d907125de08041aa9196a5df41c497752f18baa080487652ef9dc60064012857903b6175410081ff225d4bae8f19173040217548cc48518eca0de2415c8511055261e46281eb0ade261a96ec0ad033d4b6e83892b8a59f261c0f588c4a56302e495852b981724704958c6490c56138a091c1ed25a2048a93dc0230032044292cc12f21e5468e05691a1833e0c440cc51779fb643dc09790ac958b12d4562511b820225aa77fceff0f61443e03391b4a1d30c743e8834121cb1d7c40c50cda51e0ae2838c64720e121460f58850a19719c425f838890db08ec151482190da2082864c4dd0d1922960e281c91149431e9619394a0e315ec05c80ad0aea10bc0569071033d4316428883307322102838cfd700ca457400c8025040207fc8c39137053a0762835c0651f62453c101911ea0d308040ff9128a0c722ec0f58938a0bb0e641bb91a4a05b08048c24f9d803200940ed45ed8c4a17b49434f998aea076a79dc06500c60cbc1734ee3817202b42174ac58866276492c924c93b3040477946b78d6e1dc41dc839f000e01ca4dac1110216269625f846293370084013802d006647ac233499588260eaa4bfc55f23f925be058819e8f070d8c2a246f58c661a2a0a1d29f03e500161ef85af0f0a1e0a001c303044e00140a18003002225ba002c6f525f24bcc36085f1000a02224bac49f029125be1308f3a92bb060c06f8122929301740c593a491b30dc430648cd84d207b245fc0610a8e01f42c581a7117e1c7e10a871f0eaa16ba45fc28f10fb21f42d748b1870a014429e48ab9d2e1902453c7af0e5d20ee41d89d902022b1241dc0fd02062922410c821020620ea436c0fd020221b2070c06301c1228603281f5005602f244ec4a50f431e840ae48978b8a499a3cac5b50c621a22296c3770f2a11342f385eb0a5a234415c47958f2a1e643e087391dc522161bb88758a1a149a2eec5dd0bbe4b3a42ec633065e1a32423c4af098e128a1f5c01d07d520fe027809890733ec48ab83b722b120a68a6915b0b16458a412c8c3045723ac09892b9117e20fc0c9822b104a22744148649107222aa414c85d010a00a400d8081090a043444b8829086603fc08e92dd20ba41ac24f88a0907302d4059862d0c56229c2e1833d1162169419091a2904b04c40c992b9107221d4442820f0106209408e90e490734ae4423813f0102020c4ae89491072083c08e90c8908f04c44668847041e266a466c31724f618ac32484fb0d19211e15780b301060c1c3a3879322ee0cf4315864912fe12144ba8847111312e407f8ef2845708ac4b2485b862e1c663188718907f08ac4b289490262418c188885b098622243158689107e192242dd063062204c445f80b510b618ac32484dd0d1220fe21f860f107e12fc928485b82624ae405a80b3067a138c041808122364684190830310b6047487448899112265426489a49113131426789b490f3047487b4871856a1832269c76f09d910fe2bd848c845708ac45f43098c362402115d2b90262222421f84d310d608ac418896f0ca6197439c8871272908ae059807f010600ac04084b3027e0abc329910f205a432c115865d0e9a0c2416281f32215217e32e87391191134e0c98952887f222421f84d310f2217a464c1cd272121e632988c910f212bc8f687ef0ea6166444248c980fe020418884bf1f31217e269885f096a12bc4ba485f8ca647b43f788310ea5134e273885f0622134a21fc8890ca612dc7ce88d90ffe497c466813f087e23227cecf9d1111419626e868e9f3b187425b8653106224027bcc5a3062e1a2a444d2b911123de4444813125723e7425f84bb20c53e76450808110523e7442e813f2196047444e5063815606627cec07f01020c447ccc18101f22f6c8f64f7990520abc014801b0106020444b811102020ae4397873b1ef222727c2d34d05713b262d1868a92df12cc4a748f380fe006c041802b03b6096a477c52911a31f0439a48c3861e01fc041829d256122de15380fd057120b615382b889a7194c46c88d1105a134c9ca87390cba12bc466488387f64ef243ec785274921c607e884690cf4a3c9c848638a1a14a2098c13105f120fe05980850caa0cf405448318b322572098d2b9016600ac0f9813106220d2c0c9883f010a0c441a580a903260d54307807f010220c425f8671030203e42ca82a705721ce44a786510cba12bc4a9483180fe00a400d80830056020408881810cd612b412c81d5106225d442388a10202071482f9075058a41f2418c2a710c620c4477810105724b0c4294863854e218c9ca82b710ce04040e2882890cf071444b486390c620e4080894290c720e439b87970e5e1cec04180811ef225bc429c435089520fe45b882d11a20aa426982b90e6e1ce43cb883f118612d4438483f8ca60214054860f097e19c4466859525b5134e03f808101f204040c084bf118504c6059802b03e64ae4098883f10c6134c07e882c89a702ac07e8831108e04fc42984d3090a0662429c01b005602048638f8503d607fc42990c50ad6076a269c08110ce443416281ff09a5219e0408f99058a0d2c7ce48638052006c08580b3005607cc42f882511e621d408e88630976498c4338ec90ae621fc0ed8883039207ac866486390ea21e405a887d09ba1314882483f8052006c08592b90106)) (q (ReplayFast.packedGroup 6 0x474a991c9ab0f6a3f8c983927b26454d3601180190626042a991c3b3076e4d949a69322a6cb38e479a534d80de35ba991c3b7077201bc1d9802700323d448e99313a62619c2983c9ab0f6a3f8c991806700de0ecc8ed83bb260e473a991c4ef0f6a13f4991534185120804980532380ce477a7f5d27b1add3f8e3da89ab00ce3fac7f88fff1fc60ecc7fc83b5260e3f9a7a9cf5327094c1e23092afa68249ee011801902ea042a7f5c4ef0f6a13f47ff4091815a00640484fe381724c8a7e3c0b7004a088c10d8fc71ebe08947b04fc7844e08b47d14e39804e0064309861107191186013801908c20e223dac4ef13561ed471c84f909fe3f6c3778ded272e17448ec4e398f6a26ac71c8fc71ff60ed44d38fe89f8f13ec27745ab8f7216aa7dfd41701c522fe1f8927b1f7e09a42e293250ba63fac7f188bf1f8d49ee05b80250b3e086a8e8c023003247428eac0b7015a008c00c82a3212247648e8c6130221424605c80270a8a0542429c4b110a538e63da806709de13ec7f947b589de019c3da83bb076e141427d91dc8f6b26ac3da84ee935b4d349ca49a98a0a47524d3c45f24f52606013801907111ed60118019255e019c3da83b909f647423dac50509f64752277d307212226ac27783b926ee38e2277d09109de212c4d680b900c63ffc7ca87b526ca26a44c084e308f24b6c31d806700ca1fbc3de89a70b6a159a9b2c39913011ed61d980b9015a3f9c1da87b49c730edc1dc806523a645a42ea82011c71424698380671fe242441d980b9015a019c8e783bb26c9424684889aaa6ef01940129376a6f7177c15c53398fde4a3c41650918766009c00c838908be3e0c03380251fe24dd499c4f8380ce01948b649ab8766019c0328027003226ac8478f7d1f0642e48488932a183019484783b3004e0064848c38b0a7607fc8404f839356019c7be8065211e1754100909c935726ac1d98f831dc60edc1dc90909f0726ac1dc8f8309fa13ec85f4f83a186141486049ab9f060ecc4d5884b09263e020d5c1ab03521a7a9bcc63b0d3e1fb24d5c4fb1f01269e1b985090a62269c4d585970a4d13be27384eea3b3008c00c86710622042a3dac42f1ff11b9e28685970a5113be8ec9309109613bc3da87f10dce04e432088568ef71dec3fb53738ba619c41a782fca6c3008c00c8d6f02160c4417e51d9a60e4c249b091d8a6db070415e53678a16149a9aec06503fe45c28ecd367076e4d74984884b00ca00949b989bf26da47649bbd36f26eb14ec72351d9a3a6172c8ec537380ca00942b48e4726df4dbc0ff820322e217548a9536fa246451c10085d5225d4db61d980b9015a01942a3842f22e14d9e984806700ca476c8b685d5040246529b2c42f23b54d8e94782bca6bb4c241d980b9015a019c9ae842f21714d7698483b3076e3b8c848d0b526ba42447ce9084a12301940ff9090a6c319043fb87b709dd4d7603290910a7607fc842535ba3624d2e1db91a8a68f41a4835409182fa02429a2c53b1f394d0601380191dc20e2a99fc38b0a764ce60ff9140a66b17ac2ef847a9dc3184477053338c2e19e2998c31b25294ca622a848aa64f019c03280630bfa181c305856705e22352992c0b9004e1512985c35f07b9479e0c191e6a61302e498384dd26114b6e0328fb900c63e5431986810c621a1496d930b1fc14c863f7931fa51e0ada4abc9450732255a98ec1c927212f6e5ed8640a637009c00c93138a6e0e2a983c3b31096124a36bc08b0dae041295bc81d1e45443e9878fd29097212c96e50fb8e664e52831c7910f66261e25a84ec9097418c323881720c6019c00c8025130e121c2b78575218a212c0ed81c9226943c601e807306f61d943594f99877643ea4c3c987102e3e642bd8067004e006441983b9077615d41c691a4930f205c4c38573017201947d88fdb10563cec2714987902e20cc0138019130e4c1c7e849879f32019c1da8fd29267019c49983b9077642ca499c0671efa0ed47bd4817a626018c831864700ca261c17392b7062e3cec7cc860f0172121c27190f1126624bc49f86210e36205c3db929b10ca0c4425f86710b2a24c425786aea1e3443c1dc8fda930f418c3238f992626261c98d83b90776019c03190f1234a04bc22f90a4a637418c98984870c8e02e403188bb125e047426e90f6a63302b40cc4987a0c6191c0328fb120c64c4c243898711764c644974987a0c6191c0338987263215bc46a83991fa54c6608e90630c8e018c7c65313887e418a987c3b907764692985c2c511a94bd603486a0a5730ee48da52b183b641c62d08670a0c715d496e906300ca006401292b903b64bd40ff820106aa44ba831d071015a3ffc958819f250601947dc80631f2a0064012906303b63eac0fe8fcd06923f8416281c911a541c67cc80650032009498492b120e24b749858fb90aea076c7d581fd1f9a0d242e69266a6174a0c0338065077245b4038856f10554c260338fff0772477a983c57507190c061ad8300a607072448e530180ce01947da9151a242080c8a850638ad615e483152ff83fa07fc7e652f791a20ada96dc0672002151c7f850718172138a7ccd2dd25b641c40328019004a3e647dc857503b64bd689183550406454a977c065003200940ed884b0392448a7ccd071003200949778ff90baa3f340fe8f991f55) (q (ReplayFast.packedGroup 6 0x1bb405683e526363fdc77185c909fa48247ff90bf08ea065c0b390bb1f411b3e04886cf102e22fc0978fd8917f205c03190f4902f024436784610766018c40b8f8d0772424492c481781221b3c23083b3015a04bc4a284751fb613ec0cf881709251dee10b86708d9f1dec1d9809100c63e3406d88bf1fc63f5c23083f1076a3f44604818b08ea37747e28db70dba1b546e98217015a009c00c83890716111c22d85370a76388c7d380450d9e04126eec0631f1a01947d8826301964ada604c77b117e3f5c6048fe29b6f1dec23088bf1fae3f8c04880631f1a036c44c8c099fb613ec98448bf8ef60ecc05c80ad085e14147ec477b88c20ee403380650ef64d6c8ae81ff268a44da3bdc461076e019445f877b22ad22fe2ea9345268d22660c5847502411dee2ea8201230511861d980b9015a019c230877b113222fc98793f9236122fe033877b08c201948ac8019004a07fc78f91349133019c8d9877b917e1dec230481d815a009c00c92ed0712054c40e477b91320ecc0138019071614ec3bd48bf88c2024445f8c09025e20d2604c06700c63e6487f48bf8ba222fa4d5c193104122fe969850300ce1b7c4d590bf117d26ae1d986131bba3d0245fc89900ce019445f8e3b040245b245fc50525b922661aa85d5272e0ecc033802700323e0c99f91cf0776476a125c5d30495207622381048ef74d0403393010dd707fc895449d80323022230c06701223f4c23080671fe2018c7c880db076602e4056877b093a10bc7f7449da5ba019c0318f9106963f7c0c480651f6a0d547e48263058a1bac065881d26be127403b8f9f02ca3d9a40ec06707de4c947f647d98ce60cea3bdc0671fe2018c7c8864701b61bac0c982fc8dd701940338fb500c63e4405684e9032e06647f98355069614140c58fc91fbe3fbc13180cb058a0fcc40e935e88c3019c2308ff08d3302b40cb45c9804e006425d838888c3019c34c8fef08c2018c7c88fd31bbe1b7c41a811d0236140427d8ff30c8e1bac338859f07e601940338fb50fb21dec13182711f9217247fa477b917e01940338fb5016e0164012932f267a1dec44c48bf816e019c012807b1133086c7e047d9815a019c00c80c5012a3d9a3bdc1a704d20ecc0f6853f0b3a15f2375c35105f91a6623080670a0a3fc2277c60708d1118603384611fa511de31d877b0779118603383b308ee3fc2048c3b3017202b4048842f0dd61a6403384611fa63f441da8fd688c313bc3fd80918dd61a64277846100ce018c02c84e701221f644d588990dbe3e447be85052182062c7f782ef07e63d9c03b80c50ba63f2413185aa913326ac3ec80630fba22647bd8f8f0316141486088bf1fc92266282835b076a1f741fe89ab0fb2016444c8933031611d486082ef1ed6174c7e58db70eea0e942a385c51ff936de03b826301861b424d5c023003213fc25d84bd021a2262499c0631f1e0ed47c9489992663dfa3eec4c30172018c01380230d92151495484750fba25f23ecc0230032184c0888db681231bac34c84ef08c2019c03280630d9a37247da8fb11f123dcc7d98475076a3edc27f89ab0cda4d343ec809123aa22647e38fae935701946e486cd1add1bae27783b300ce019437590b3077626ac8ac916b1397141423b49ab89de26ac28280b9135602b44e549aba13a42cc1dd86eb0d3213bc03390b913563faa860d27b0ce13fae037927b0ce214047f547d98c8e008c00c802502220bf43ec845d2465427685983bb0dd6019c2e985d1213942d6116808ca1671bac037869909de019c8d290b31e5e1fec93d85010ce2019c03291670ba608048c74f6f8fea19024d3c47510811bae1dc83b700de1a6427784610766018c37591d1134e191c248845d00e2210423a936121f9269e1dc869909de0ecc05c80ad00ce4fe49ad46eba12242d234cc3b3004e00641c589a70d320ecc2b4807121891a6627786990c8e0ecc00c80270712117c4d3846100c63dbc23a86ea849702dc0568dfd04960a8a375c841131604e437587f90c81269e4d3806721823df24d3c9a709dd464e39c82bca177127c4be46998d320ecc27790918a0a3b8a847cf77214a0ee4854469989de1a644d390a88d331a6427783b9134e3dda34cc4ef00ce269c85244ef89de0ecc013802300321a6425e84bb0712044c8474699a5a61a62847c0671f0242ec1db90b68d3313bc84886991fd702b40bb81988d33008c00c84bd09760432277c065004a13bc34c90911fd6423c7e68ff91f720ed47f3937503fa3eaa847c0671fe13fae7f5908ea13b08048c9508f80ce3e0c01291db232a0eec8e7937503fa45027f5c025076e0ee48e9937526ba451a34cd08f076613bc34c806f076e42747f58201213d3fae1d983b726ca01bc7f5509da6ca01947f59092a11f1a64037806700ca42748478ebb1fd54276277869900de0ecc0339307213a4abc71d530784021a6634c8fd8a5a70ecc771469988c23e042778698a3af4b4c0544699898649ec05c8063004e008c2e591d11ade1514954930d01521a641f150bf86a219c2277c4ef0baa42460338f8121760ee485f44efa4f613ba7f1c0671bdf3f648d983b9237913be1d9806709de38e46f485d513560ee41db91d293573cf43dac3bb1e5d13be8488dee88c30ecc4d584ef0f6a3f8c98383b9076e4c8c23091d709ea) (ReplayFast.packedGroup 6 0x13246ad4fe986323fa2922c001127d48b6000893c921f00044875217863a3fa249dc00112753e6601780311f3208828fac031004204428f9c0f90571476615382baa3ab040415c4e658b2e39928d1c2fd1d21464675185d6a31f193c288861926f1460e9388db4a2d7194c9165167a4c2397a8a8d2730cf544ae076814ea23718fc3f78fb7a51e1e447db51038bd6112a3e9d3210c811aa630b86a90fa543fe3a987410fde49549bd863c9acf133c6b34edb9db6113a87ed05b1eed437692a82bca1ab1cbc15b50cb83d60b3a862c11d24c5430626384c91a69277e081810113bd3b069b187ee908f10d442386171d8142ee3158e1a95b3040c56c50b981961a5285ac3451e5218f27f6c4331fd942ce8c88fd8a14300840ed509d881e175a848c29b04b93ff692286409ff739d493893909feb0e642a44fef835e14f27f6c1030c361aaa7f5d33923d93fa674b91ec9fcb074c29e4fe3a14242bc33b90ac90cb00044324fdf88a23f2e96182bc925b00044964fc7815e0884017814e9f8318ac3464fb79d7a112a7d9c64d0c2e240246bc8d70c813ebe26489569f3f1f748ec489d89662272002c3fb0009000e1328002972306145c84213830a084a35bc0c90d6d39160c58e44865709ac195409d81920272718c0d31c61010602090b49f1312d44ec4975830e25d2442c59711093c960688f249eab0ffc8fa4f4d818a022a766c2791e393ac621b8ecc9d5b12bc7584de7818a379a2f8c26b0be11fa61fb87e88fcf09b43f347e580c21f92389c0370e2506de0db8f5494ef015453b493387de24ca741c5971e9939ee18e87d09cf312d47794e6d89623ab23efc0c10fbd39ae03c807d1cf648ec73c807b1cda22a4735940b1d0618042fc8f888fbb019c36f80b90caa1f7427286ee8d931554364417f809605fa7c7c2451f1e025400f802104363e6605d85449f2702ec10e4f8f815e02c410d80330a893e2e20a828101793e262a3856712b13e1e2088e529f07495c15c4e6f839a08e24aac4830a0d22460d681f28e4316744aa859f0b2a01dc03d8891039a256c11c87211cdd3dfe24286489efb0cbc37a4f7b838e166c77b4f6b84ee07e27b3c02f003a076a509c0cd14253d5616981f69e3f06b40fb4ee38c160bb271cc3550d9d389e0688096919b069c4664ddd896212e455a4db789761192604c0f5255129de11d853b035e07624d4c07114ed269e25992969303147c01a49578c2e255a499c35d07b922fe2ac89948e2f06d438b46eba2a20804375481d8672389c19a47fb881a13823ecc59f05451b3e0698197033e0a8c1c8c4bd07211b262fd85f30c02181c94f85c984ee07d2230c07901be060c3504091a466065a000c091000211842e480630772440c03292f121bd17260318f948123018c00086c90d9e11841d98027003217243fd87d91b764244048881d242d1f6603186c9076602e4056802700320edc3ec842f117e02423fdc5c923451f660318e391ca9172628280010fb2018c23080910b924d147c345c980c600043ec83b30d9e1b2423080911c72172432393731f1601940fe8f888fb3118400080910772018c9a290d500c601940ff90dc8123018c49983b7077243f2000c46100021f643fd83b70772024427d89a71351024600084610ff6024409783b31301269e04887fb025e269c23047fb8fb2000436784610ff6141427d8db7076a30247f44db789f63fec604c475128926064c0849297fb12c421a84489303269c425419d896210d40ce4957a3e619e245fc389103b0e2c22d85370ce11f6623083b3004e00641c5856912ad1dbe3b784f08dab13e426e441b83aa14f21f2c6130c1e122a125c5b106921f620cec791089101be222860c80030ecc0ce846100020ee41db824b23a61724032936500de1b3c05b83e5232e174c33891fb048e4dba1f2c065040245c2125c19d08c20004048812f09fa210423a846107720194975419d876602e4056842f08c200041dc80b9033a11d426e91e2833b0244000812f108100061f286cf08c202441d988bf1ff20ed41f88fe71dc606742e4841b0496260406d8059023e4c4436e807700021b5440e8f6c849737a437680c501963db41258fcc9303008c0c192a91f41106e15f86cf0122036c1f288bf1ff211841f88c09016e01947dc82c51fc20cec0ce83b3076a3f9c2e4850725b6283407c8067218a159c4c0860708c906763678461117e024406d83e51ff20fc460480b71bba3f845fe86cf08c222fc7fc809101b60f941f88c09083602b40ce8db71dc60164988818b26113b8e0328fb904c609c47e685cd200137760568c09033a36dc0328fb900b209bc16281892622106e20d89509b6f01dc03c8f6d02ca3e82604c0651f7201641aa834b1f9a3f8413180cb058a062440d9310917f0f9423083b3017202b421784fd134e3ffa1f2c461012203e41d980ad07ca3f9c1da8ff9117e067c28184fd08d63ffc23a911a917f03e4771850308d626aa1f2cde90dda0ecc056802700320f940cc91a321960ecc98d48178bfa182c17843e587661b3c6f486ed004e00642e483e506a24c4a1f2c3b30b92118404886cf07ca3fe40568197102e4c6c6f486ed0ce1205e0a983f100ca3ee406d80b700b200940bc816706263db47d0821b00ee00fc06281831f8609a40d38b911eaa2ff47f043e59bd2)))) (q (q (ReplayFast.packedGroup 6 0xa140fa4c61a54602a233fc6790cfe187c630831b194130469ee8c10a93b51cc860c2fd042d304686084bf0626167430882fd0ef52e9660883211749430602783130b3a18441c4803302f6527412a90c1044251cc13f80a8a93b054433850c1811e067a69bd0c11a6d526e17e9499a2be44e4a4bc1ff1fb152568de91b922be467c8d98fd9238644641388547030a0272a49c2550bae3784110549192ae3d4c18d8e1ca91f10bc2eb4e1d9c3a30c2a46cc650b4a31824d8c20303fa3ec24d0c9b1134213144c7548b886e133c9434d9f897e47ac01a810708c9364633f91af1b22131c6cf5451986a51ec6994d3ba8a243e250ac319142934de69b84cf1a7551460978fe094a7514452d84cf14a5298653084c514b13f168a790691f89522615a8364980b014c0884b9b980a0c845cd5487863a0c6c5c9473f8e7e204aa42c62f28fd520e25e8c66a90303a4075860ca8ff0acc1745183a7220c6c8c147338e664e42a3ec4c71a2d51ee15487d2a8f3018c19c82e6a8ef186c686547585fa5042a39c4bd0ce151c6047825885370c4c047829b04b151be00c802700ce0e3c1eb53d9839a4f62a36c001111d171e28385c70d1151ae89391450b16452aa34c50709b63a4a2c7c50d0b1d519e2079418a8cb12c468a5463a5121e22a30c3771971517e26d868ea7570ddc6574e9f9d3e1a2221ac4352755517625f8464a8b7131c27653d595f647ba9a3c31706ad3a2e06e8e8aa5ef165c9a34981a7aa14a228ec51d13012d4e2678b529edf3dbc2944e83a5ee3a0aa2cc0711f4d218e2cb88628e471c8c3ac54578b36165c5bd441da6b21072a2ac0cb083d47de0e68e7c9edf1f047b748638c7647dc4314f298f361fb26c2c3431e5247ba6a4cd851a91514e7e09441a8821372a0cc0852831475615391d49a8712d42578d42a41712bc90591e4a2071d049118793220549ce09790ec9dff3bfc276416b898e05aa73dce7b24e64ce2a28c4c7099229429f9c4c727e5513e2d28b20a89b14342c850dd839a437411c535b83924d6aa25c6510c9e3622783cf070571512615e9447a51e1b92a22c1eb0a95510693384151f8150fe20684dca87b23bc15b531389863a047e04f498c563d22691d3131a4550ee1b683b0a59b0404966543981760a0483253dba7b647929f4c40d26a11aa69f486a8a86f19443278d14a86b130c18b8fc0a8672804a17c04f0301493621b84c5249950b6017803308894d860809360a8571fd43e3854aa85304044294763a83a3eca349c6930ec60dea9d4c4c30d194e2e9c593a8a8472f14a10c59915e1507e67d8599167128065008180a7ff007c0198388833b0674a0e4f0d8c22145c78653e78c9e4f9a73ece7d0e724ffc15b541d9a2a166459e521f886a487aa0dcd1d0b322cfa58dc4c7163524a600089289a7f19443278d3ea82f0a9c30e82caa82b0a341a04d6999ba369c6d18d691b3e0e642d291e0a82700044195411a58a0b9a20dc0330042146420d540fa6a25036206840f26b950262498462a80f105426e54058156067aa01c181019a067aa00c6510c9e36525f3c6510c9e2f9a73ec7f91cf94ffe2f285df12014ff62578bbea7f709d410d53f9817613729fbd27305713af669885991691129675e84a4a7eb34bc2cc8b46a3e710c42f591f2a7e7132464653f1854a0ada9f7c59d18cd4fb60e282b6a7d7133c99953e9a70a3ecc3f691f1092f125c9cd51f3a3e611a286ed0dd0e494f9e32686511b2d4f960e29338a73319449cc53e38eb20d129e9d3d302c14f86264929aa7bf08b415e53dd86c60fa29edc79d0f494f669c293d7a3f21fbc2f4931ea7ab177c97b53d38dfa1c0492a865d0bca0ae29e8c8d11ded128e21b84a2a4b3131c92c53cf895e34429e6c1cd16914f2e68b84af1a3d4f262bb8492a78b033c2eb53c3899e131c6b44f8380e204e20afc2a701fa3e0c0af53c186c64efe029838a8d531aa499053bb8c2e1864696537b8a224dea9c3c597270d4ee655f84b71a3d4ede68d84b715710dc62ce8370a7534ea467947bf8f7e086a73bc59d26a20fa4201840f1cee0dc29d9c59f1ced4a2e945863ca75f165c7a78874a75710dc69c53a9895e33d29d3c4331ac14e8e2588d10a74307cc2b34fef8202112a3dfc51b1fdd11261bb84488eb71efc3ad539f8c3224029cdc5a50c3e19e29ccc43524394e4e2678d64a71f42749a8538b896212d46874d85896212d46c25389820217729c3c599163d4e0e9668450a703132433c537b873218fc3fa87c70a914dde285861923f14dce15386270d3d3fd628885a51fe94dbe3af84d0a5c310cc970882ca6cb0734938d27123d94d8696689d8a6bb18ac344535b854e4d1e9a38735056d4d1e28687c10a514d1630c8abaa68310642d185d6a67f073499cc2a7056d23661b788d8a64b07343269323a3261972989c59726250dc6019802106e14c8628885a50b1d348e691859b16894c4e2cc8b4086e30dc41b1841aa61b14f42bb8388a613040c2ee511b800222ea2eec5dd22352a8e8658aa2a60f07f41a053018b2e3492978c59715714bae33b8340a13b100c84e52db83923bda969c7370e721e5c32e85e3089d4ade75e844ea0c713248318e78a55f132426952978b2e1d4a93dc435231d4896327850d0b2e48942945271854e4c82931cec10c7d49869488640a4b3) (q (ReplayFast.packedGroup 6 0x2c5e0048b77270a1fe43af8b0516da2c5a3e5d21f0f9502861f180a10d8d2dde5bb938525d74dbc3fc521f990630cc901c31b11eb071447a48018ca620028e6d4a51691460e1bf844108d145d62cc8c30a28b07049c8504da72208946da4b77a70a1fbc6018b25a51e352240cc20b1b69204ea3c819e8f972c445928b7716f60c6c30f85110b4a19ec408881310324a3c3e5875f27224c1c2a550478b3a487a7dfc1bd0bad3e4e8bc9189044e414a381c0850e05396672c9175209a08a48974f4d8b3a175a72cce59044a08b48234e59a06e089c8934e0b87c602a47df86ca9b2312d42784c5785fa26c23b7c0af033d138605580b305450dc63af8344837b02ec0de4307841e0c1a14cd245121e48b400087d5063a22ea0dec0b1054500260c98311067e05f42ce8611001212fc33881bd04460a746d192e304b2074405488a90442502c7cc83d924764274995825f082e4aa41f181410e0e13841ff8e6b26e204b439641bd8c22167418884bf0ce2054c0c786c7037a0a641f180a101524274191c3710a89028696480a1044e038a14cc0770532203496c80a902820f64a33941928864d2438383ed081a1b84030812d018a14ec67686d9268608460218f4c837b1b2ca0e80a9069a3efc1f14009862216743088009239905a60d7821e80130024188817d0b3a063c0b4829d03a2096411080bb05024baa0b4c4ad02d216749f39183037a4fd468f947d09a506f69c287f70f6e06f42d1876f281105a6004816902ee054c1aa834d067e1d8c406849504220afc88c91792156315c8cf4211864604a47ec911922be45e4855919f21ea04bc1084b6b815e02eca474b1d841e3fea3b1c02f1cb10026188859d0c2200248e6470386c600d20dec5d7083213c4a04400982d205dc0c784ad02fa0c440a9859d1b464f9c705859d1b4600242b481bd0b9a4d1ca0a41bd9cee12542b493e7282a0c5c1ab8299043a06f438193f5168e07148a5867709a51c0e9c287f70f6e1d8c27641bda8363ecc5b540098b3a15a41aa82f9057e39dc24a91830e06168c6c881bd27ce1dbc9fa8b47038a44bc8a29109210e134c147826507f203740c280088edf1d8c4ab4703867e175c20c9203085e3e4c9f381bd1b221c0c58e93f50edd50761f4851906c614f2a0ad183037b36449f39415037a2d1aa0acf530ec7131c3b1521f803e00cc9864d91a812347a0dec1bd18a236446ca4daf81b604826d1c29d04b91abe1a58216837b4fd45a384c718661abc2ef861f037a36ba5b5cda316d651aa58ed3e728124e143f78d550c2e09ac480941f283a177458e921e96d707145b55409a8363eca7dfd2c91f7d08562c58214a39b19c424a86ec82fb05f40bd91cca4d70aa493552eb885e4eca8e6c3110b3a184433882171cee0d2c054517f8a8a02a21b7c36f0a89160e96282ec82fb18442ce858302f9304625f9408883747aca04417d8c22304420d859d02fa124c25f846322fb180c338417d883612fc608817d092611aa745d3c31ac213246c14d91855206f26b4c5a51271350e7ec91890402457a2c1c1792939106e20d8c110b3a18442c1853d0c0205e4a394c5784d62c725ffc28303e92c761818e8a9637175c589c2870b851f4e20883aa8e0745fc33b917c8cff31a418c8bfe8837106c2c1c04d0b0615a42ce899f012a033ca27441b8b0615a46a1841b295619fc0e28b128cff071458d8b1c883715a42c1841b1a861c0c2ce8c110ad2160c29e8d4302f61804308867f0bae05e46b7467fa71619fa381c289019e1734151827901760eac270848b0fa635a4a3e87028fa74e14a4887f90ebe4bac3e991cc8cff168c9f3941527ea1ffc8f8867f1b220c6c62b5415a9221f4c3ea4d438b06350c8c1d3e71c173af446b8d3296db0c6c1a148f5a95e505220dc5831822167420d470398660c6c8e54583982215a42ce861104460c4c47a8583097a51cc300853d07d2090c1248b6d024e02a407185d707c6105c19b8e0b04c2387c2c582bf0d9a1b7c0d387e70e0608522c1c5830a66160c28d83130b3a460c12a86c9274f122ca4d5183811e0c4c11f82210502524a2c1c59d182214f447a8569075a160a858d19f238219dc8e14435886a4e9c6a048f586261674308949d0b3a1464608853d038215a485888f48b0707042c190b1a1621904a2887f929561d7ca4887d30685160e9c58582a1630aa461947d38636309c2648c2a8b07122c9f3945129561f4c15b872f0e7247c432e94ad0b4652346b4831b23061c6c2c18d7891eb5144a5590b111ea5234399c31b0e6552be433875891eb4e14a4887f90cee23d2a56cc3327220c6c39791f11b2152ae64193850fde4a3c9c88c02a1631f4c15b872f23e2364418d8c329a7734ec85854878c6a4e7c3064ba5a90e2e92a54c31b1705315e62b84c91889529e0e29458a0d307147fd49b193623e9c834911ea94b0714a2854a3838a08126a4c1c52721350e6a18d48a9430bb4a4fc0f10c1951e60578338a89f463c2eb53dd8fde4a3c9f6539f85624f72630c065016e51e25b6cc610ce12c4e5898b6d273e52445bd85a516ed4e7ea278b2296db255c5a34b1396262db45bf8b791d7a194c6a1939ea31f02bc05885c29f8b0aa48c74c11982203347194b6596da2d942628b5a936326c47e24c118a7630429eec2b300694a8e203842e9943) (ReplayFast.packedGroup 6 0x124c17c896723de1fb43cd91f10fde4a3c30d806700ca018c32684c90e36255c18b85a304e616b417882a508e2151c469910108f60f540c4843b23ba03243a2812f05711d1640d93108a8307a44a28745103d11c6033806500c645bc870854108e21a7a3a2c1e9057e1d1240fc95123de1fb48f880b909c6210440f89669083254405c84e312ce47bc3f691f10002019c032806309921c6c8da9161062e24fc17388d50ae222ea40fc065099224f438d41e983d221644c541e99082207c4a5895100c621e408e800111b6212c26481e9090e25e4080864720cd236e40f8879023a02e4271895100c651ac4c790f690f3210440f894b0172138c02c8951015a0194031885928d625f424988db25ba066425f887912063e5c87090f706aa0804877490380ca018c0978fdb06960bc4305944c90f32734310806700ca018c85e909510f20d2c4cc82f090b3216442548419296254401180190222240ca3584871081240e40f80f90172138c02c895100ce0194031884b139a188443c898f11b6240c9ca872f23e21c6c33c83170b460bc43048567137e4e6c4e2499980ce01943048903272a1cbc8f886790b46151c2b389be931f0afc17c49778c42492438d487980c625dc43c88da92ef2734032806305ce0bb418b82a527ee1c6a40fc95110ae207c425493d927a45824a5c8590172138c7ff80ad00ca47048b9819f06aa08048cc48ffa1ca2db22a1c0cb0689016602c92dc88db194c32788fe80b301644a8846d0a85234e0338ff30a8e400a2a1c543095e252a2a1c615251911b64a8846d0a862162465c2a72121150e3198543118a13144654543928a11fe262811d108511b64a8846d128a13244b3446d80b21854318863308da231415392cf24720b3a236c63112a213144cc80590c2a11b431f87ed0e7611fc15390ca88ff1854319863f0fda1e6c23f83990fde4a3c45d897711a618542a148d380ca018c721869f0a1615dc469454380c6150c34f8dbd03fe0ada4bbc633055222ca236c951098a11b4033806300ca436c31981eb119524fe2a38956927b018c16290f680b3016449e893f0c66236c4c5897700c6008c00c88570222123c08e810120d925f64a8946b0172138c4bb80230032215c088848f0202430a49fc95100b224f44e6946b0172138c4bb84b51316019c0328063127e45cc88291df12fa20443c889d910ad25f630a92770cf20b142a388db0c6a26fa49fc059091e24f6425862b10b325444d084c91279210600081e8903f2164264884080b32544032806300020164425862b0c5e18b4a3381e9090e24fc264881f253a270249fc98f127b131c4be481f80ce01942648475138207ac8b641e9925e132449f405981720194031898b1372016486c946509c618cc46d811d10ad01664dc8857000224f40318019004a01647c6910703fe236c86981eb03b615b44df40599316207c4a880b900ce016408e81190236236c31a8f3b137e138ca3581e503d23f6c97a91b49373000449e898b103e254405c806700b2006401294790ae215dc4df89b903b6072489081eb03ca07a446d863310ae138ca3581190236450c97a8faca24302e40338065224211d489284e30c660be2a3ec4bf24954bd61cd839d00d64bd2a3cc2f9220f254405c806700ca018c31a8633137e138ca3590e11f2e44042a38201220e1734877546b939a13244c55467918a132446e4afb95f64a62a32c06700ca456423a9160a8a3194c154869ea3e74a3c32982a90d3e1d4c25691f2a89f3ec42a38fd2a89b0f4c2345415855e0c6416544ef89de14f2a04c56519411ade1f886b686570614195458f8b2e163a9f1c59728994f7e32a8ee090eb165c43a404181860102095c6510255220e03e8882a62301749884f0386223c0a70bc3ef1c2d4e661dd803d00e5479e03c91e684674e64118c657046208cc9f153998ea61d043ac925527be0d12966c9d905524b329bfc053247e04329b8c62b0d120a1c7e0536f89223c4a2e0c6310b821a2a9a4c10327294d1e0298388a65703549bf49a7934e4c2e92b9394a60f06546cb51c38552424607e8f849d3b16ec74e4f0789b6386a6d2c27b1e39365e19880bc9ad33c1c5b649f3a1563f6409790f4852b097412d829504412436047909087f30fe424f930a8f9735ec6d284c51b2d1dee258894e8007030c001441b89624e6214cd2e50d65067618d89f282fb1fbc0ce941e801315a43e583130012167430882fd02fa085ca39417d82fa00243e583130ef6243417e930703a2074c25f94050532318420d429980120a643e5817d0626243498381d100121deca0281d3097e106a654c3e9015124363e583130ef605f425f837f0b3a184429d825d0ce20fa40a84299853249123bdc56900120bf43e583130b3a18443bd800905fa1f2c189822302fa16740a984bd19520744995823b242235a424a85cd121935a64b7935099530c4c2ce8d68921b45e48dc915f20a63f648e18269034e162c486467f8cfe32a2823d351015135a690f893b8a36411a14cc001053235a449d532b84b2088405780bb0502523a983c59d04b6097429e82970a36088290fc25b04ba0a5c1105151863645449c84237841e08da74bd38506363a5a8e6c4fd0bad2c5ea328cfa8f9715a43e591cc877b01c41de47cb80122c5c3e54b77841e3524453c8a70b21))) (q (ReplayFast.packedGroup 6 0x8542be471184920a747128e4104ae184492d80a5053e0a5c14e82230192183c30987110fbe1b1417e8f3f23ba1e34097841f1c9a0fb46f54e41853a183c17e8f0f26aa3c4a712c60f05fa38223dac35d0f69044e02581128e2b1c5420f47b590f2162c38ac78925120f7a10ac3b3044608ec8908f331dba3cdc1dc826d1e5e441c2af923b0d763ae47988715034e0852180c055071d095e14e811e84930a74124811f8c1e468a052c60f053a0bf40529199003a0a7c08f80c104ae382208fc02300523a8c05291990c223d9c748803b053e0a741118031003a0fb43088613021e38940cf81531c12139c21380891e1e1b143c6842307660eec1c68f04814b008c014829f052e02f408f830123320a7430782fd0c223d9c74885d51e1e032406c8031003a00bc3098297246a0e34052411f81da008c0148ea307da0a7430782fd1ce2466478985d51e1e032402d80d90cce17bc334829f052e047c0cf4301a3320a7430782fd23ba3c4c2ea8f0f0192016c06c80230052199c2f78669053e0a5c0978e4d01da37ac73883ed12de047e0cb84fb02a63a7c0c0823f1dae0ce45c88f00814b0fb4308860f051217342be8e41014a1ac44cc81ff27320ee475c855f1e5d029630786110afa0fb42f786db0ec21df40ff8301014a102c208855f1d7e386c7658eb912660eec65684cf1975029629f85f30bde4e8415f811f014a062c0c485b11ea639541dc87b49cab184430781c919c90c0629f8f371d9e0c042af8f449c8314fc72a855f03fe390291ad19900760fb41d98f2d9e5a01ca8eec60f05fa38aa8ccc29d205545ce20983b0a2df4d6420f5143a42a484412d5125870e3cca4c4c98909223cd2707c3871c1d26260278988a24318443098386a20f1f7c7075101819226649cc8e988027004c1cf4fa58a062012563c9db02022b1a0cec19d13e9322e18e94a8987b2f4461e83191915250e25c8cf890d721ac25c894292a712f47f248f98ca2194c47c494f92a612bc4a74dd580fe020c6ea477b8ef6250a6b4c229044e41e23fec2a91ad11c962cc82370ffa1c927b1c74327213d8694793389ebf3d847d28f5f044a3d8a7d2c22704523e927ddc0b304560cd27d1c02d00360e2a7b0cf611f4608b47dd4ec183923b049c250f7806600c415a50ef8b3e319a872c4bf06224f7a870c59726b5436e32d8e429fcb195433842ad8b420e147f240fb855a03ec15c50cd896e1d4a84ac6112129432e30786130921395e1dc8f409cab432c72b8e5501920c022f4d31f0bd214aa77ac0c9018e3bd2865ce5d0baa39220d4c1a303520ada85ec1c9038a2d9a84ac24903ad42462f482b6a057183c17e8dd2a00716945394ff38b363b526a3c0c92731299e0168a6695c32b840818d4693131844309898895970404565485990b2367242bc31d10ad299e308861300360e3a530c0b509b9294e5298a6114cd3eb60e492429f2f189ca224f918e86528a7a7c08f04b938a630983131c513cee17694a125893b560e688bc9933007c64c4e43839222f26d2c4151b491ab6190861d24d61ab49c24e0b871e120c1c54c5380b6314a155c2ab057136f6331865f04aa382a629c05d00c23e4261fc6170b364f62161d35d0586499a606c4c726652eae30d84c5248d2e8625e814e95bf19ac3378258910b3d3c44249cd80a6118a4e2c4bf08d127066518c0d06422e824dfc281044126f631381eb282926e620283ae936f035428349a18392071457b4999807601ca4c7c20121bd262e0fc81f505b64a7a090c0df02412606a40810a92fb488472349718c364f7431d4783881a1e0a0dac1b50751259e9a18f4292a30e2c018810a92974b540ef43c387864afa4a2c03700e524fe480893d8c3a186c5d54931803a24c229ac07b00f240aa0eec53503b924c6018838a921300cc01894888ed31da43624903951607ac56f48fd836a09f40f9436988160da41d846c98d92484429e48db80ba017c167469d8b3e1a7246ac28503f1234e08090cc917b22f42ed8980917b4f5c31e4881820612e42ee487987de107a0eec05503b919e630c85a50cf1216662a832117d5135626a83da902b1f1c40a48578c4649243e8484b8102035497d484182ca053c0118e5a8adb4a7c0fb454f8abe30fa14cc145053201ca23fc3f706be0e7a238c3470ce110ee0c58c5283d307ac2a74059928a07a402c856d0876212c90684c308e110ee21d8841023a11fc42b4843a2be0b148cf48418ada10ec15f806305f243d22b6c43b03d215b4420811d00b2212c261868d062e2544262862900020a9c166873d0f223e24498848712e121064258951098a210a40fd395258639e22b6c56d106911fe21d895123de1fdc3db847f1daa210a40dc59f24691d1618b93a88adb10ec24792dd023a0afc2b6806500c60be42d6cf8d03fe43622b6c11d263212fc30987dd062219c415f80630032009417c90d30a72076a21dc43b01721372238c0ad08e115062bd890e88e3067c1a5868c887707a445e80ad10ba067a0f4c43b0a8201644a581e9128a207c4a891ef0fee1edc3f691f10fde4a3c30d863900ce0194031848f09260be423884c90e36255c18b85a305e24c9c304856711fa4a6c4d69391110203e40e484bf136e0e042344471921227049c881c90ada26f221dc54100b2252c0f48945103e254431c80b909c6) (q (ReplayFast.packedGroup 6 0x4084142900b04f6318a035c2c1013e03b4803807901e203bc1d48df71be60b1c8078277043201ac1d89229202d0ec6805805f07fe33b48cc8f1880d7086404f82c7201e09dc805805f01da401c13c901304ea403418182c100f20ea476b8ced0762405c2a38f5d00d628421d8c09f017600c41d8421981da401c04f82c7201e09e48098275201a0c0c13b900b034e02ec1d48031267608642c583698a8a4062163c7832016155c80842c1813e02ec0769007004600a40c290131d9a0a0c7ae900f0402402a095d199203644947ae409f813e404c9b59010813f03b480380d9005e027c1b492f9025610542078561203d04ae04f80f101de37dc6f9855100621e040958213a4364062095c031013e1e0428b80ed200e01e41d481850996402c02f80ef01e20f6c9d292f306d2393c97c80d9005e37dc6f982210b8640343398681034e0c0c19585f10c1a084c0a482c7058214242cc812a8f0303b4803803106d24be406c802f203e15142b0d01912ea0c0c26b43db87b6407c1fe9173202d0f6e8b9901724360fdc80c4369813e145c0769007030a132c805805f00f203c407783a91bee37cc1ed878107e20fbc80b90190ac20da23c0c09f01da401c0c280790752132c805805f0a2e0f6c014802307da1dfe7a380bc8a2f008c01480bf233202f4204901a813f03b4803818501b2008c014802f2042145c05f9199017a406c20284070806405c80f90190cee127c04f87810fd2135e110900c813f466480d8407203e100c80c849f013e4be43bf814509ae054c27392308a2f408428b80ed200e01e41d481850996402c02f8ed70da2055c9d287090062408c80f8df90a8e405c1b483ad1b1e40641e3901b093e24cc80a4df98996402c0178221201a37e446650239dae00c46e3901726d2132c805854700be03b48038079075206149d28709057e23340f6900d03461e0c804880d201d3b5e1ff83fb1dad145e28b863526d1145e81080ed200e061418b84cb2016017c07880ef075200c400e802f1bee37cc3068517044240340d38303204617c410c82230b1640640ec90092436071c80f86910cee3172811c07907524cec67683ff07f6405c91d90188997132c8115249805e07d2811c02f03e50ea6924825f005e07cc92483a9204209cc81143a9a492097c01783a8a493402c134900d04be00bc1105239831a4da416b9012a46b00cc903c3ad23bb0f3480e51d38b1640326c7c3cb1b1d468e19d86730b61257613884750a8e2572780c3f504e64cba131d013031240140c2826298c71e0c807455785b24da21d1c3a3031a404c63182791bee37cc36743a3877246641ff806104da01ec1ed86d124561dd48d183a30a8e402c7b582bf1e02401423a801308750e8e03d826d07fe468c0309199274a1c24368877507720e8c8028f010aae402a8d1c06123321b443ba83b91bee14fc1d19005258a4da415980f11ce23c347b39008a33303247ae5143876a3732892c0c71e89441e0dd8220a1a30f244dc5027818e3d72811c7fb20253d462af81f49e8b17548074f37897611a2798c3c90e090e8e23a83a29e33175480d4f17857e07ca784c0d3201d3c0613b921103f239c4804412381a637aa008c53f0022406c13e900d04ee403c142902100ba097c90387850b6202ec3398677203e13f4271401184fa403403d8277201e0a14810805d04be02ec06583f50da21d542d886730cee139480f400d83120174162800b265e4d7c99e801103d9002e005800d024525760f692d112b93b76077949e9daf40641b49016941b0d245064ecf8772406c27c901c9d7f01ec135932e9d733d1c1f883ef07ea405c80c90210ab20da2738c1ff20220b648054e5786ca3c6272ac5cd2041098e9609006836b097c130826304ce403480581b5204139061018f5c98c70d248084bf9825240125d2c78b083d2e3e1aa90108efb0ee47ae400f8f06402c0d680cb0efa1e1c3ed932d0f0a0ffc03083b90846003c29f921523fa403414192072026062480281f709970b64808400f87720ffc3f094250746003c80c84cb0d2a407a38fc26d0e3d1f9e13a82a304761f9c805900903fe3d723fdc2d520211f9e90a856f05fa40423c1c2011eb91a561f886950fb64cb41d0835b0f06405234ac26701960fc42d886730d2a0e84996878b0846139c3fd469586b2486a007c00f04ce032c1f880610d29155e6fc87e68aa3155c2a84291817a3a741488e1a96932d247f383b923a52d261da83b71ff129f62cd8b4893832704631831917f128565fa8c9d063231724f3c9e7173e0c8460549e7863a0c6c5c649cf93820c7418d8b8e8e23067450a8a26833b0674502467f974a19fa2b2c565045208948134565a046089c868425793be293a10ac21501fa040453e421593ce040c4e740a5853a02948154113882650242b2803307610296307829d05fa095c11f807f042a02943078613053a044c8ee8ed7258a39343888e25891e3c4a388c5d5025e3c3c06487111e25266672b8f508e23016c27d8f1707e62664358871093333c5c0c580db00f61b6c3dc8daf113209ac134826d28ca3c247808f1b08263b32089c17302251c46308861313324e641d983871e09095e2cf8669042a183c309829d05fa07fc75991430ae24dba124cf3d076e449210ac6110c1e092412b8e4108321c441d983bb0b9a) (ReplayFast.packedGroup 6 0x1734810826d04ee228404f90171eba0fb48cc83a3203e103480c835f1eba4844804803b04ee07d40d08f6b00b637dc6f98e71200a4044230898b1812401a04fc277002901ae94f81f480d30fc41da8afe802b48d47a84011a3320a0c13e828520264034810818900f63c02006d2c5001700c4163901700160fb40d1400b801a408407a900b0016407c01180291b4a318a006c12b0016407c011809f200e092c807832920360054035900501ea402c00883a9058e405c2a3800d202600a478e834d0efa3d7420681bd1eaa07fc80c877320121e1411d91d30b5d0056005901f203a00548cc8011203602ec36a401580d6401480e80f52016002c80f8023005200540c4901309f63d740348201201e3c741a6896e80d313ec9fc401581ea402c0349013002a09e46314015842601ac80280f52016005480882bf00d2404c005901f00ba0ea4368875503d61e0c8078a0d0692468c810401580d2404c80e800b203e005423c902080d30b1c80b806b200a03d4805805d0752036416281ab01ee33b4988813b073603d4805806b200a017406c81e50d2e01a47ae413b80d640141d480d926220174997933d265a03d480582c70276405a00ac1ab01ea402c005901f013e401c163901700d6401402e83a90046151c109932f265a4cf43c181ed201e005419483a10efa406a109c00b203e00c403e8212835706ac807824b81ea08663c1900a835703d480582c7202e01ac802805d075209ec13a9021201a151c03d92cb119903d607a812b8176002c80f901d09f6137207ac09f200e03d4018801d004600a40178df71be607cc0fa8555290d00460118029017e466405e84072035002e017800b201600441418f170016402c008828300d640140c582c7202e11d41d480d902564d7c03d8326825700bc09540118016402c0179013002206ac813900f04ee04ae095853f03e906ae80982c7202e03640359005002210ec98a800b2016062c23a805d07524d7c75f900d04fa03da008c00b201608648079027057e01ac802818b005e07dc00881f2801701ac802800b058a0b04809400b8f06403c1639017035640842a3824b00d640140c5847507520364095800b26bd0b063c1900f058e405c0d590210a8e092c26182bf20220d2419d935d05f5092e163901700d6401406c827504f2403480982c5058210ea0d5c783201e01ac802818b058e405c23a83a901b209ec28b80f726be0afc12540f7805e01ec26b409f813e03dc8108023005209ec28b8f1d01ee40840359005030601e4163901700ba0ea41f6840f082a10243689019203e406c3ba81aa813f03dc810806b200a060c03c82c7202e01741d4900f204e0f6c3688775013e103c20a84092032407c80d81ab86be11d43be839e813f403c813806b200a060c1d4807900ba0f6c36887ab013e402c17f82c520260afc0d580f720422fbc80f833d058e405c035900508ea060c018867309b2127c1b443db80d6401404f900b05fe0b1480982bf201e06ac07b9021058e405c1fe8bef203d0bfe80781ab058e405c011802907b6403c17f9013204e03dc810806b200a060c03c82c7202e0ea406c935f08ea407c80e8479882a1a1c23742ff8356409c017847905fe135a23cc2c7202e008c01483db87da0fc43bf41aba04e03dc810809f201601ac80282c7202e00c405d82870502404c80682c505fe068e1fb836881ef027c805806b200a03dc0d5900f204e068c7ae82c507b6404a0d5c0f701760b1c80b809f201601ac802827504f2403480981a7058a25740d1901f203a466436a901a81ef0b1c80b809f2016151c035900501ee06ac813812b201e092e1629013099640420d5c09f2016318c0359005013e402c0d19011058a404c163901707fe060c1d4807900ba4e943c280f70a8e092a0d1c2c7202e0ffc035900503060ea403c805d0da21dd49d28709013e402c2a380d9262204ee0f68015074201c47ae40f7858e405c1ff809f2016151c035813b200a060c03c805d075203646fa82bf056603dc218812b274a1b44988935f0e121dd423c878303da00540d181ab07421c2c038820882570b1c80b806b200a03640118029017e466405e901b080e100c80f8e452031027e017812b013e409c2e4900e813f04ac24c802f0aae09f4141900d2026027c17f45578256492224cc2c7202e008c01483ff07e2408480d8285265504ae017812b05061fec0f943a78d0e0b22095c12b0a7e404c2ad9021074e0b1c80b83ff05fe0c9e454900c85ff0b1c80b806b200a01e40c180d907524d7c80e8475203e01749d282ff19da4b946ec832702a60cfc24c43a7858e405c81083ff00d640140c1807900ba0ea406c8031005e0afc10c900f204e07cc47e8ced274a02ec80692e50f0a0c0c2a290190b1625d42d98e2f203d0b1e0359005058e0e9c8059011058a404c7ae82bf07b61e0c80784cb86920cd21edc2790763080480743a78abe00c490342c780d6401402e83a900620b1c1f684110816101480f90192036062c03e91990da21e341d383ad076621e21d3c2c70822407c035900507da062c202901b23320ea4205901900fa407402e93a50e1214fc1d38f5d2022157c323900b0926124446681ff0a02110c8068201201211a453b900e858f00c48ee922e85834b44466421984ee00bc78b409f857e07da035c09f00d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50e24bad1d11f3d25761878da2919b0d841b5846890fb10142b2486d998233642648cce86db033472542e580a249fa090c18302410b76018812905ba0b941b647fb809e0d8c1c547e9850239ca3f3c5fd1dc506360c686772779068e5a481a3239d1f9688791b08fc312ec24285068f6b17ec304860105b51eae08481070a391e8e14181f88f0b3ff494d440b8816097238fc59f1c511a4e18c871e8a2b142c28a86928f07189c9354781879a22fa3bfc5b51ef90abe08e82ae8efb167c14e840b1b451dce398829a855f0c8415789768eb73dec3ad84d08eab10dc94341e98c520e640f4471f855e49ba388c48508c91a8624292c501ca03c46db411982360464350470b8c2241c2384c59f24651bde3c285ae8dab184c77641a38346476a0d5c30f03551b063de87910a52196c77946978b2e166c59146958a2216942a546818c66160a28fc51f044117262478429092116fe22f923c8acb141440243b18762159481245b381a6067a2d8d0f706d915860f5811d059d0ba608e82e88aaf0af446886e68aab0fd485c42ed85d60bb4141806a8a9f0a0c0fd43db87b61a3228bd27905951366386820689af072423c44cb8ca60abc9da44798ea219743e0873908f112662cd81cd0f7a4a3c23cd0910a5104de02e805b026d11863af8b6c88a304045a6443b86361c6a205c1d703b6167c97343dd8c62136c2df868887b70d5c6d2868a8763021c2b290cf045a438a1d4c36d245d0e8e0578196873f2b1c08180fd14950e6e0668096872718c4346436f97321a321b4c28306690ca618c832118e90c9e028804d03010bfe3a085e10a4d0ba607e8133288e20b216dc36d07590b4e2b78492858f131c77f42c19d16369a11dc1c904760af213ec1c904d30aa49a742638b2e3452125c61b0c32357412585691ab5092e30d8e430b2e357a11dc8d10a55086601880210215084e08080fd15850836262920a83db19b41ab41e588d2123a0dac5fd0c160baa0d5c29d06ad069e7ff90010cee3f820d1cb4907763fc2053c065014d067625c8103218e11420abc5a10a7904ee249846482570a9c46987ef23dd03d630485fb05d1027e1f9818d0f71027692582a280d30674388831d0642281a003c3f3018a127c0a286f725f2055c36083dd000e022a007c49f0419002e005800f01a606d4807400b801e3ae404e900b0016404416a8a8c8017003c784800b1eba080c1008069201206b48054069801e02bc7ae820103e6402a005d013013a002c805400d89f650fa005c00b00fa406403d900d001e02c46fb8df3242a40442aa863505a60dbc306400b801a40140c4800f017e02bc7ae805b265e4cb407a809f0016403c80a8203201225fc8fe90170a7e01a207acf47001d002e00780ad0156002c6fb8df3013e403c80882d305b6029c7209008814f06b472b409f81a6003a04ec00f1eba034c1d8401587661c12008c55920a9003e04f8219013e3d7400a825f050a09f41419021201a404c04e901b07ea029c80b83b90406402400780110a7e16c42d786770b16407c34a90188023027c00a8285013a0a240089011203a191c7a6857c814f004404e901b002a09f48068285204202ec04f90271eba153c2af90151dd203d480c4011813e477480b80a7202a3d7404f9011002a0a1481082830766080c804809d20360fd405d805b07260d6c1eb812b1e3e0b6416d900500224cb41cf8475203e1a2c237412b9eba016c005853f0fc24b1499680112009027604e83d52039029e7ae8203201206b4790409da022272c80e401580ca027c8138f5d00b637dc6f9801520364c5c80c807d013a405c1fb835f0406172c8049011204247f43d1889105b20b4c16d82670a7e155480990050c1a0624997932d07421f941d983b7203e407480a8ecf0c8e4ca204ec0152036019420280bd005a157c1e58e1e802b027c7ae8015202e0fc4053853f0ab6408413382032012404400787a311220b642d89013200a19dc0c4901f013a406407bc40d2831029e04f8f5d23fa080c804409fa01e03dc04f900b04ee00562af8014813f3d1480d900f01ee019c0d5809f07ea0fbc810901904f6021405e409fa01e3954807809f025640341348f45203646647ae805b014e01ec997933d119a0afc0d580f700ce002c0d19019010a02f413c813b2025068e807809f025640341348f45203646647ae805b0346029e0d5812b201a069c808900f01ee019c04f80a704c609e41a480bd0b9a0a8c0429021044640642c5871e835704ac80682691eba40447a2901b2332403c07b809f00b60fb4208840b0826407c80c9021034648e40c590048347162c03d887c82573d7480881ff2012403c1aa812a81ef175480b809f1eba406c8cc83b907e203dc80c9425265a2e9209dc2c517f103de07b80852862402c80b8f5d03fe402409d829d093a494a09dcf5d0b9a408480d81ff2012174c6fb8df3025640341d1901f027619c412392ab243504ee7ae81ff201204ac80683a3203e4074279819e825709d443640f7a02e027c7ae80f70b9a1754810901b02564064206901f07461f9c806412b9eba0ee48cc9425265a1e2c43c40f7853a2e3c0de409f9e322e3c6fb8df3013e09d4367409fa3321734810809f2016151c80b853f23ba3ba480c8f5d201a03d4956901481eb0fec1dd87b4813f3c6429f9215201a) (ReplayFast.packedGroup 6 0x388a2e2c01900462474085802503aa10a407687dd017202b428a8577114a2304410861312aa0d4427292050b8a3df248ec19301d9237e076830f0fba00640128e3f2561230603290751ee2080483c48b3a1163dd40ff9078908712ec7f240ff81fe418234cc0ed0032018c4f9802305451a062449282812b0e4404a446d925a000449780ed015a019c03180230032044402c89f30202064c27486808547064c08540ed81da4e5c151846c893b49cc84f446d81da1f7405b846d20563eac4598e391f9911b624e80ed0fba02dc10081ff08da047c71c449d8fba02dc0328ec722461b3c459915285470094151801903b603b42bc82fc854701643ee80b70546127405286ce893b127481582a30fba0e4434c449d8546230407687dd0046009424e812f11be11b484f93ad1c8e210c17e48df85461f740328023116608048918ec72126167c9a69473275912760328063131e43b2151c49d054511b6032912f03fe454a151c46d28da0a3405680b70546000400c802503b224d40e3912e893b02b40cb946d016e0a8c00c8025093a237c509821b1cb1237e25e80ed0fba4fbc17e48dd8af6504a460d4130af62302462c5a11c51230617e80ec91770a9c9b048b380ca080c0fe8fb890870c4c2d094828137026c03948358aee51ba2d6c4751fa503b641a88bb00c6008c00c85ad088e04444f992dd26aa03b2340d067214a11d485640ed80c600640118447022227cc27d8065020203b484645ad88da019403188dd0d0225ac8f787f90ebe0d0c18b82e7118249c408e85ac8d03237442188bb08da018c46f89f301f23fac03189f301f2019401188c5272a0ae445982a50d01231603280630e724a3c3fc875923de0d0c462831705cd237e241805891bb237c4b0484391be2584236891d117602dc056806500c6067c24188dd057e0cec42190f491bb02b403188bb033e120c4f980f908da318446e87fd11652476032806312f2185c31f92170ff223043af8e8105cd22ee46f922d000211b448e88bb23da1fe43af9271068a07041448514923b018c03282e7062e00046c2892e922b117c60248df80ca000446f8067003200942b785751272076c49a85150392173448a4913922644d246fc8df18c2483424492dc91bf11b405b857b11be0cec48e856f123e0c74922491f8002019477e8938923b15ec88d490f8c5a192246fc0590c56483427d836e8a83122402c451580ca26c2236c90f08da15c448f446d8a82019c032846d0a2a237c48ad135223e244e2a3913c91bf243c2bb9302917310a42eb451580320094767890e88db1454031854100ca11b418b82e71172168c30c890f0aee24740f592990a1650aa236c5a30a2a18642a0806500c6248c45c82e7124e1a1c46f892108da0aa4288891500b2243c28a842912aa244c219937892ab12ec4aa4f458976141a493c5150faa249a491c90f0a8207ac2bb85cd1f3a41aa28ac90f0af6248a289c5130a293ca61018fb88e9f1d3c87c45418a820bf278cc053285d3c5e6cb83da9e1309fc3024f01a252191c8974edba5a60ae42f285eb1db53bfe32d8fde9de712fc2354ee78c26520422c82e4900f201c167458f9dce163a776c08101793ba639482369dc71a2419e4ed780ee01f48184ecf8aee076a75fc4bb08d51d3e8e58475238d0cae0c2832b06061d3c97281469d731a2c2724e8795622afc5598ddd061139c603d807d22f51af634686bd0a0d013602681da9cdf10b42eb4789903a1a3a3b6c64d0ca631a21fcc3690eda38d2138c0831f1503b685680ed079a42aa076d0a9214a3ddc85580ed0402426a076c0c907e60ecc20f805f0f161e243c3932d251239bc23a9067258a00a4076907300f2061c3dc825f04e2048c857840f07f2429a737c3b31b9a0f4c851452b8a1607242954e57a7263672666c4c7098a333272ad2c505e135a66b4800a9c9f1a2c6d2868c9c8b01ec130932e9c8301ec03b90428e871d0c1044daba8ae2dcc2cc8daa9c5f072470bd3d1263937e61898abe9bef02c40cb4df58752159a2f6c437098a17b228bc517068537ce9478cec9bb303f49ca8da3a88e3e0a6cccc8b18452a6e34687b709864a6a50bca9b01fa285a676c7b30eb20d0c3a284ec998301fc1294acd8cde101495249df83ea485413b825284af277c12b80fd159931d6014810a8fcf06d414187e698c7084c0818a46894b12cc0ad86fd0df2495492f84a4959712cc09f80fd2616056a4dbc9b7032d2936863885293bb277407e8aca93bb293408189dc97f347c48d74bef8c120bb25d2c2a91733072497b4b8f85524bda0cec37703392d364408a8e942b0c3c17e426f8442094a135c26f04d645324c0cfc704a50ab618986690cc60ab44c042bba5860aea4f3c9e7142918162ff85f70c0a182c8834b49886e133c23d471b86421c6a57fc61b086e131431d8f2908f52b1e7458d988d7b035435e46958c3e1a52224c4b508912a363109380846f166411b4a7787ea5152486c311121921f625c8e868007061400147b5879221f2388c4bb0e2117ce2f987b486d30fc48a142df85be0da2121c24324f9028697180a083bb06cc0ee49458182251234ec29d0d3925762cf895c8a6b01dc29a4a1181a2392a506c2b329410a561878294940f167498649cb87da385a2e3c66b0b8d262e2cd8e6e92ff166c86e49778662)) (q (ReplayFast.packedGroup 6 0x112a44bc9210c19216e7338aa48d571aac65547a188da32e23add2b3033111b61948c131f5a32ca1fcc86d098e133c6614329822232ea0e3c1c7172e071c1948c00838f366418c8c8b177104461fc8111038e1d6c236832f288221723adc4bb090a126e9068351241a1954633834b112d11b624d846d0d6e38fa2a0c1bb043d126e1fc8cb30caa1c7c5938ba927ca0a9c39a872f0f821cec7bd90e110b511b65d88a2d15520ba466241c78222126c3d0856f08da071c581875b183911b660081c9171e31c20e3c8e7038e0a342368ce705521502473cba516651e8624d8c6f18362cc41468345164a1d6224dc111093615bc60982a90a822e6467345418d6e129628581c92879126e32a83f90e3e04443158c6f1d02306c554849b19b628b407e87a0893719541fc871f1552306c49b8111097612146e48cd1098604fc51680fd0949044665c8cb30d6e126c2a088e7127a333c25b8111175924f62a08cb307f2195449e8ba926ca2c9a49ec71f154d15062a0849b927e126a2a0c8e70a8212bc65841118c3a0442473ccb3093628bc473893f07f226ac49e81cd04d126ae49e86130976206c53c91c313c5239e1fc8613093612ec4738cb2927f0cbc4d548e791ce206c49f8d9e945f064c24d485b945e3324673885b24dd24fe5098f7c9193184ca3e449b893628a23d0cdf32729126e65c849b18261a7e07e8bda89e31e84254449b89e2126c72d849b09e20fe4659869f1971208610793e28d3f195438f869f104223243ac87ef23de4a646638719062e0d0c63648c9a51e2322410cc19095e305a34fcb2f095e2cb224dc4f109362ab486d8aa8893732cc1fc86130caa0e4434f8b35174230846758cd72722083c39a8ffb0f9a126c732469f87f2184c32a839110421a7a42fc5a30dea0c5c6da48218cb63b5234fc06316562ccc581861b23de143415487ed0d3e10dc59644f190be066c1fc86550e3e13c4410893f0b362c5459a8fe9160524fe6378ce51fd2306a410c4f10caa0fe438f8063104219743a987390fde47b499f8b349043018c7a58ce489e319541fc871f104213c4598859919c520861fc8bb70caa1c7c03187530fde24fc319882118e637f466e4821a3de20825dbc06318de2ec466d86331be9217e55283f90c2619541c88cb309e232cc1fc86130caa0e4460a885f1042332a42fc06310be018c1848b34927f018c49f8bb6982b018c610830918293a7646e82529d271eec3d793e29d032aa42598cd08d7b1af43444e67896632ba72dcaa5096e32c2727d3f90669391e1a6896a9c7f32cc5d4935b196d148687590d304063e3215ac909056a148271cc32f1f7624e20c0d2a90301369625f846508d6110c22092a91b49389e34694070d1538862498ef29bfb018c6fac75319d9372631586bd26b9369678c838a9b3f2e0c9b28b02975712bc5d54d97a582500a6c2d0f707513186303860b1be92e860e68b3494270654496498f8542263a4d5c7190af9263e447892d28bd25e60ca80bc91a32344295400180023b9a138c00104e125d60008eec8d7b000435e42e580020b924b5c0011c9d1eae00087aa87b700041ed451d80021472148c00105212586000948692ab000475442c380020b0a49cc0011b2d24d60009306925f0004995484b8002212a496c0011d3924a60008da48e07000438149278002367a491c0011d3d2486000939e923f000478e491d80023caa471c0011d99237e0008ea291bb000472d48c180023a4a452c0011ccd223e0009252817b000405e4035800200d2432c00123d520d67e589d8906713149ea482b800251a2410d1f716551f7671393c5012d1ade2cb8cb68d5712e45524699800218cc74f45c581fa43ea2a0c063127d14560e4850b054e4dcc86a427f844226fc13f868a89e3166c2cb8b3288db11b437343f9995e304c6558cb3196e165c25883f888db3ba43e243f980c61d0492a931c86f300047838e6723210a8e000818f1e2d0446031890081db32fca308ce480cb32ac0818aa480c7194c6094059a50213c2012c163032d008e1a686ce803311d41fc400f9dba4b12000c0ed001e00041798019282615cc41583790af24bba00cc05901da006401182a30fba003c30780ed00b2009425d800106f20d44338846b263615ec0074025803203b4011811106f20164012806300c90de60008647001d0006000800f11ba1a6402c40018002016400784850a820de2012c00f004a00640ed857912510de62368832816f0d6c1bc406381da018c1aa89f2815b17642f186aa801f003c91680ad0002003c07687dd016e24bc8f787ef251e016447184bb272235240e4888f126a0766187870a817304044d640b7925a0004076892f23de1fbc3c8888910ca064c02c40ad801e504a04ec1fd1b91019e2e98dfc804f48ac35b400f80b203b43ee800f061e0a742cf86d5004e237c4ba806593560192013c0ed0aee0c3c0568019097a4bb43be400f8aee008c04e8429097620d427984bd17420064013802503b2008c08680b90a8a019c0318821114a417c840908320de003c844409d8fba02dc0568019004a171417c81d50a2a15dc48f85d3114a3a4404e406580ca230448e8f7303fa3dd248ec1ff0406422a2e2c91d0b8a247e00c8023021600940ea80ed0fba15dc2e988a5123e20847108dfd20f5247e07687dd0c26) (q (ReplayFast.packedGroup 6 0x3a02743d15907724572740c3f92381399e73392ff1f5608048974e67a2a63ca48914e659f56451c1dc9140893b3994100849c9ccb424c09790de9cb70e1c0d14e559caa3ee272bd135077244da72ad169077645c271fc331052137566ea8fb89c773ee48b683b922e115762ae83a89c0f38ec1008dd5a2d20edc8b64cdf815e066200ccf9321ea470482991b3237a00648d5486da45e068a1fcc3f910da333466f458f8b1e1b9a643c039006e002a2c5cfc32002162c7fb46df8dc21b641da86de8fcb1f94643934b1fad37266e1905526b92c8659091aa991301c409a4c87a61e0ed47e84b9f81760cf25a4d2b9237d2c867ec83b723652c6689b8fd703fe45723a8c70d0411179e3a887c106ee149c2f3921c961f110c9544b0d984e13146154b0798f231ac7fa8c7e960729ec2598b3c95f330a42598a8e95eb186c12584b315652bce2598ab68a3b3c5428e896095db186c9bd4aeb850a1a2a553d3fd17810bfe31e87ef0fe21ef417f444f8bce113a551c08300fe096a54fc59911ad2a5e28885a51f2d23ce2cf88f29523375446f8f4f0179196632d865889df19bc33684ee94371f1c2a64a178c9e2a7a4f7c64f252d15862cc89e4825704ac5e2812b147e15840958b488ac3285c4f7861d0c761fb439d87ef251e04ac2b093e5161d285e30e863b0fde4a3c095863923aa285c71f8cfa942f187431d87ef251e27bc8ea812b142e0bec6a54a178c3a18ec3f7928f0fda1cec6fa856105f60c746d649ef8c3a18ec3f7928f025627bc9f28b2293df04ac30e863b0fde4a3c31c89ef193638fc8ea8c8893df187431d87ef137b4a3c17dc1c9267104ae09582fb13ed232e07e88cb05790bee17d812b284226f24edd2eb0c8126f64ed89bd0c821fe43af84d115e6381c57549bd937a276c32087f90ebe1fbc94789ef2722134457549ef8c821fb43f781c50aee15a457c8aeb15de1864288807123e62bd41b9839908ed276e57686410fde4a3c6a48b80937b26f432087ef0ff21ef43af89a10dce134457b49bd8d262e7a17dc12b05f62a146e48bdb1709232e101813885f7232c095863905f6395c71f8c8b27122eea465c12b17861a4e286859703923dba2b0c61d26724a2c0fe9416825715840958e550d26187431d87ed0e761fbc2b4928f13de276c50489bd1195276e4ed89bd13a127be153861d116e27bc08e8fe9152127be16682cf063207ac54b46938c3a18ec3f687f50f8e1fbc94785690e7620b450d8a170d26321c51185e703d60e642a64693854e22dc08e8aa28ac318e409582fb154e395c2bb85690c3a18ec3f6873b0fea1f1c3f7928f0ac24f9458189ef161a1a4c5ab4b038a2207ac4de854d16060e6458349e19ed623542eb45618c3a18ec3f6873b0fde4a3c15393e5163227842b08b209caf184466ec21707212a9e66e8aa692ab04240838954954f04ac2bb86390ad2167417d8aa72272525c8af8b6b9ed607e446a8b6a954f04ac2bb8aa69cab15dc0954e3f862632c625f8cb099bb07049384cb18aee3062550c201230104ae0958cb10c3a18ec15387ed0e76337416683191859288625b88d68257187431d87ef251e04ac6588aa1144132c630e8e548257187431d87ef0f7a4a3c0958e3f196104ae30e863b0fda1cec72a8c8f144204ac08e82a71bea279c1664e558c761fbc3de8e3f83921b9a095c12b191d381e0808bda954322dc550444d86ee11326fec4b913a5321e3278dfd144504ae0958c869bfb14449b94a9f8b32433250dca1b116e2a7a1cec5110b4e0e742a44df58caa1c7a465c8cb14792aee55d8ab49693232c55e436b86d6118a310c62116912cce22c8b329be703547034ddd80f23b5a08cc05d02310b1e25782c68aab099c2aa48cb8c3a232a003c187000d0dd61ba850f0a4d2c3e18c8b0e9b9303f44fb4da18bfa31826cfc59f0da936661bb8d99177502b646b80ad1a7d3666519811d19e1359e9e78d1a9a8b50dc9c588d69a0b0ddc5194ce58c1a0d9422c934699c7253c46b4cdd9786341408e8a3a99b74f9c46b4cd1957a12cc68a46599bba19642598cf2957712bc55b494392862aea32cc6591d0d333e20384091dc5332e30d861d17ad2aa692c8aa897e7187430c8bf2964b312c2628c40939f0c3c2cf8b250d3927064e789c099934e8c67b4cc7889633da662c3db1e0e24d2636c61918d9330e2ce8611249532c69f28b1e99172f0425a8bba98e70be41ab4c71950a12dc5e0418d8802063234bc697270e326a637cbbb09722a12636c61b0c3a2f62624cb2504a9306e25c8103270530669ef8008982b033412c4c05964e166465b4c0181a209625dbc1c524e12e86329864f161d2e66189870a972f45cc6e38688965f48545974b8f8c6639525bcc3330b7a1bd2599c0eb18090bb62fd86090c02181c30892c705d92cc60578e4a965f07d413b8254965b18645bc40a1814202a2595c0af25d92c965f482588e8b13146d04343a5361d141a1493f927e351258ac1b500d52aa672b8d7e8efb0c3c3be4aa78c72124a050c151014129e66b38c48945f109421580bc945b0ccc05e404d84aa013412c46b78d6e32ca4e6c9cd08c9278e69187529357185c25784c7248d101620283a8927f298c05c8c54927b133c998493790ba10547be4833895e20ca473c4b91fd9112e25c84b115a90aee21981030576) (ReplayFast.packedGroup 6 0x11de9dd863b0fea1f1c3f7928f06e634c461a8d0d1a5a32ec9c88511073215340ff8476877b4eec31d87f90ebe1fb48f887f50f8e15dc02b893d12d21804056859d00ae07a431c83bd0daa0bb617e82ec92d316741de853c927b24f458389f116da30ac9e38a8c927b32045b68c30877b4eec1b9863b0ff21d7c3f6879b23e21fd43e387790aee015c1de896913e224f42d28ff527d632ba49ecc2f127a344a4f8cb6d184d25a665b8d291a2a522c68447179d162aea32cc2fd0e2d02b60568cf1184a33cc21b8cfb1f8a33e2056c6390cb202b42d08b4d0c821fbc3f6879112d2186c219924106e614f4284945092d34c245594955886651424a9ce97184902b631c8659015a196ca0f93892612274a056c0ad11ae19443278ad91a7d21ae05d83388e471bac3918fa8907f181c4aa89c48e2f181c3008bee80af15dc02b434f9cee054202bc1e9069e1c5c02b434f869e158631c8008869f015c14e805703d21c5c02b859d0c220d3c2b084ad1ee5158666d8ebd0c2e15821a7c59d0c220d241a78e7727ce02a433884ad107e185c4f8483f9202158693082950ac11c5e2e68f7c8a834ffc75440578ad2015a28cc8f919c5055e31a8717043a04942a080bb18c1015e31c805712a6015c0f485190b420c3c12a825d02ae3df449b87dd850223720abc1570b4220fa0abc5a1061e09743088e9f0c020db40ab451983d2146442e893709ba217449b819509f62de44508e668a334eec31d87dd0fde4a3c28c42ed9dd20bb427747dd8fba185c596483f99be48c44028acc8fbb4f9c58189010ac329ec7af91c30ac1146614a93bb27ce24046a48af8852b35247af41c3a83a02a202bc057038607a431c84951276146400441c380ae070c2d0830f052a0952395d47f28210a5649d821f99be08820e1c59d0c72015c0f484951276087c28c833f0fba043c72c82150016421c84c909f034a098406182930e564cec5ed81c280af18e441f859d052a184429e86010a36015c1878255246626fc28185d680af0a5429e851b043e043c02b801d01322a3a28ccb7903ea399a02bc29503d214f4304851b00ae2de419781f5171d015e087853d0a32146c3ee8057006a21ac4188fb312d10a5631c8295107f0c442ee42958b3a4ffc41f830f052a095241fc83f26fe4ffc10f8a8f8c7212445474af186a23b82547ce59042a427c7c08203210d18de54780fd14110f6e197863307b507a631c81e9167e18da4a9c311196118de31b81e9025618e449d8af112a62f9c31b8c8b2846235a4bbc977043931be31c8c6a92a707a431c8953167f15dc00490e50255254e0f486391276254c18985dd02562bc634e8c6b12ee08824a9c56912a60a9c5db8af1168649ec59e4953976e2d1231bc1e90c721774188812a8bbb1674308895318d507a60f485dd177607a449d8b3f0ad204ac14e81f70c7218da59fc1e90bba2bc65db8b388bbb07a45788c6f0bba040c5424af18c3a0a9c31e87ef251e3e14081856903d224ec0fb812b0c724f9453d829d0c6d07a62bb81e90256288631c869d053a23f431bc2f9136115fe31e87ef251e4f949f68c710bca24020f4c1e90afe18dc53d8ba1144118de31b8b3e8aff07a431b864125223dd20f4cc050c821fbc9478f8b0fea1f1c2b48b4315e218640f58b3b03d20e642a6857f16893e2e9f28d4917093dd60e293e518e239f25d1c511174518de31b812b0b3a184425d863905f23dce10b8e228c6f15a431c82f90c6e2d8e89c8fd90406462231bc12b0c720be410b859d0c222d8c4d8856d0c6e07e446a83310bae13e43474e8ba86e3a2c3a941c79dfa071c1cc89c09edf466c8ce83b91f9d2cc6337825c852b0a54598822098d715dc00447dd812e463c3ee49f19d7a235a2b0c56113e10ef663f8c7918d628641cc83bc8f0b131c3c24f5fa2ea2c122a8c6550aa13d762e98e589eab172c0d14f518c1a06fc4324f4f93862b7a436c86d02212d8e303853d08aa2d8a749c409080e1a3a391c6eb1f6a07f47e442358e4608d2342ce930dcd0de62cf86850d0e0de2500c1eb13f90c9e1938a009523167c5484f4d8b6a15c4a4741bb8caa06ec13f45c1866217027a5cabf0966345a6bac331145e4eca5fbcd7517ba18945fb4d758c4e18a46ba4e0b80aa382a7a3c4bb230503fe0f5811d01fd360e95494329a9f065c069836d04a5222693488889a73358473c8d828a530e642944cbf9a72353c1cc8cbe9e570b247a240ed970e03b2575c633258a0baa2a7c485241907ee0fd854f15d53ca609292c90d152c365868c289e3b04bc0054f199ad241da037c36500dd29f653e8d2685930b240cb454b8a16152a78bc0d7029135368c78e6e987b4c046974b9b817607ea1d8c3b1025e3d7a566c5c30bad2b1e56683ae94df2b1c8e247ad90ea4d9c5374549a91a31a2294c50b0a921eb42944b879e2e3c646a64893987a2e6c18d831d170d20c641888929e330ddc6924f1786ee33f278ac59b14753bf66868bbd063a31e2776d1c91fc20ee48e34e8b8966363625b8d0e958f3f841db91c6864b0c946c642c19d160b0456384c51af93ba62ce853c9dcf01c451b4edd86ee33d276bc53b0af93b564fb81eb14793b3e7b881fd1ee53b3609790c29b1f12fc1c345679b1e159a754c59d0a3614f2743ce871f613a8e91888049d3f12ec9194e8189be)))) (q (q (ReplayFast.packedGroup 6 0x3aac982825892d326e41d790551f7d256e243928292a32ffc65092669057131c415451b8b42146c0e8853c8fcf305462441b58fce06d244bc6330caa18442988896929f06f4272434f8b3a18441a78e22927f18bc7bf493d838a0aea49ac1f5285a01aa44bc38508aa0dfc44b485fa6ae217a495d25702c1051625b84af0289248e5a78103150124362cd932487b70c3c1ed48e78c5e183c58a82e691b7002c6b4822d212d22f610c88cc90ff00bc1588aea87d323641f447db926e137442e45e3a90a5042294c1cd0a5116be303860b1e7515fe1c584668a4f237412c44ef8a4e178c27787c28a5f04fc610450f957615fc6c644ef8f2e112216fc37718ed06d619c81b4859b020c660417d82fa3d020f3c0332141078e34986390a46078c05c884f24b60a740df833103ce18c43418d750af9079e2cf829d05220a6c0d7827e83c71a4c31c887f053a02e40df81c1062e0b7c30b93850faa3d4c3f787ed08021ef4947873b0dce2f1427782a7282e47649bb91f90a5e236c16681e703c6011c06d850f0b5e1f6c4ad869a90ff148c427c1d70171210e17c81aa907f165c86648358ae2230c66f9231145e170c9d9482b89922b3a34fc37717f91a4e2ed81c1117a165c9388bc48bb7015c0a68ab9185a1a7c51d427da8ee09f20a6c5db0d2650dc46b8af915ea0532349c597157a30c451f8acb04c5176e3498abd19f6239c684452582060af429292b6829b334431e93af0a1a05322ecca8502062eea17fc2ff0bb6176494247859c960f5a3abcdfd14651c5e6828a288cb3247474e4637a1fe17642f28f848c0b1a3c0f691cc8bdb11944e6895108c5177e0808834873b18941ce4023a5b2008a2c2c655119115fe2578af285470c3c151456186263692278c4b309e1142632885ec831b09cc0c642318cb608c21dec29d139d0d0e1978b8e857712e415d402384f2008a176c15318c505f61db8f34817302e40be8311068624dc5bc8a9100ae0bb414a943700ae348c68d93cf11ad0d0e02b80b902fa18e41a1859f053a230c48681bf066224b41488d750c6215f21a1c057052a015c17694371a46332c68d93cf12010bb60c9817d82fa02e44ae82ed126e2de446e42ed944205f602b817d052b348c721417d8172015c1a1817d0efe4edc691944b120219742ef86190e724fb45b7417d8686015c665805702fa4edc480857f05d905f6616863d05521fbc94793ed052a05f21a1c05701720d0c6168b79126e25e44278997159621fa1a1c0b904560d0c1ee89350e310d0e02b8bf306860ef40e28268877b29fc8e189ec86872c2c5db8b8c85db194c585414d8fde1fb41b991f2817302e40a682df986a0724a3d414d8172015c69340b981724e143f787bd077902e616f8343029a0b7c1a1859f03260a749c287ed23e2015c28482ed0c2e312c52e80b91a7914666f48ef904063a92284c617127d0d0e1a182df00ae1a7410585091f5a18dc7604509a70a1fdc3db850915ba3b6456a4509a70a1fbc42a928f0a124e5473a80fd0ead142662a8785189513be2cb82fb17890ef67d681c90dce30c21a1d3850fde4a3c16f83bd0686185c27785090202072493145099f5a3092277c9d314124d2451943bd85be015c1a18cc710764e7454a9309186d053614e869d029a1c7a1a1c30f0b3e0a7434e86d5029b22a40a683e285db30349a089aa85bf015c16f82ed14fa390a176c2df187e3eb458242df80ae349c02b8b41270a1fbc94780571a9230b2156c5d311910a5653f88b715ed06fe1888c7283773b7468d41a59076073410a417d9e2a2792056cd110b362cf2051d22f0fca24aa02bc5690aee0ab40dd80ad00ae18e405186550e3e24ec189859d165e4e9a051c59d037602b431c817d196250dc051853d09de20fc07c894f106243fa051c59d03d20ab40be941d16f2087431c805705fa0e141bf82ad255a111c0dd80ad03d218cc32a81530c220a5449084931ce244e47ec91b922f246cc493853100b600ec0d2835f005e06fc3068ce515d60b7c58790ab13e6446406e80a2852b20c428c417d837616740be853d0a120a520bec37302f90a563208295286e3514a0d8c051ebe16641548b3b168617b459e417d8c8205f46a242ad8ac202b20ddc577015a06ec0f4863900ae0d0c2ee82ed16f212f432a8b9905fa0ab401584e1074f07d44d842ad86fe0e143198b790caa1844156892108aa1c5a1a1c1e9037618cc05680570c2218e45bc8f0709220ab400d802d0156281c0708658855b12f449188a510550a563f7928f286e2d1414a87ef162e1d4a0ddcc6f015b06ec23b81e900ae02b41de859d0c2218e442182ed062a0bf415680831a9d0ab61bf83850c663c1c25d8b790b3a02f446f8921127a10b4737844308aa141c1d38aea837719042ca81e9077a18cc32a80570c2218e42bb8b790376124c1a182fd283a46e42c291790c0a088490a851b1e7506ee1de80ad0aee19043f6879b0b2a07a4319865500ae184431c884305da0c5417e82ad08aa06ec6a742ad897618444db84c30a620ab40078db713e610c45148a3d250e28d249ec6330caa184449087178a62183223bd4370c82235c38b87ee86871fe43af87f70f6e3474640834315790ef62bb83bd08ee34346908d2d19760e6457f8d1888ef0ef405685770b3a015c0f4863908ee14f417686010da9) (q (ReplayFast.packedGroup 6 0x40e43ef8fb081d303a484680af0162237481c8fb10aba1fa435a8945025e03bc86c40e9815e02c446e90391f6200dc2ae85ff0c161fa406a915d01563acc75a80e911fe247c0d882e506b2076c0ea85230a76088c8ab8e350ed20dea48fc0d3136123fe0698051136103be07792c4883b107410848a7844608b4113911f229a06c410d455da2be033481c855d22b202c405780ab1f62247c4d880d522ba0fc43f480bf22de02ac05880af123e453c3ef8223044e229a2aec8ff01623acc75a83cd0aba370a47fc8ff22c124ae29d892787a6384247fc0af0162237481c80d3229e23fc05780b101aa457446e90391f620fcc3f480bf22de1f7a47fc223045a089c453911e91b74b1c86c48a79ce645323f4d15f0fd202c44538e5322ad229e06a915d10a70eec7d847e981aa3a1a3eec7e922991f460089162888b4aac3b184448f0b073470b4703841e36ca356c91d04e23ae2325d0470ce1113e25b80fd125622da13fc797089d06be5bc893704fe3ca40d788dd12b914b60808eff0a59188e72d81108b1f45c48cb82011ff1002e28384bd095a3d14005858f0c4632ac9848aa48c47141c00584bd0b1e176c7a2873f00161ab22c7c00b0a0e12f47a2858f0c960194005858f1e8a192c3118caa8c971cfc35646238a0e002c2c78623097a3d1432587030e7f14ec1c347038d5a15d465946ad80223d52325c64b06ee4eac55289a71825192e2918387021e42da311cf450a0e12f44ee8f4519fa345c2c786230f32214a311c1c12325163e2c786231a4a3d14005858f0c4603b41c38507097a3d1408789dd039241fa311c00b0b9a141c311856f097a04448c78197250623547334623801600447a28e5a8b1f3d1449d8569194217347334301838a2d1a005cf450a0e12f418086230cde19ac00585cd04ba1f743f3400b8a0e3d1425e83010b1e0f5c91d85cd073615dc08785db09ce15ec4ee8305001641ec83c908521123dc4841907f00ee257c5a382fd0696031c1fe828b20fa027c3c346238aee043c2ed85a30162104c6fb857b0f0a25744ee85cd00160c146928b471a5e41e411386848b1f141c25e836d1e8a043c18085db0cde19ac2e6857704ba15ec4ee8305210d0c067a2857703ce15c4180917307ad14be1d888db1e31128600f8dfe882f01ec6f14257821e42c412b90aa877b063c05e4305839207145b9413f8066195409f83050152054419b92b50e6236f40f392ab0cc619842ba8c1907790c160108031006648ec38194430dbd077e9c780a8827f04fc3258655006200cc29787a10ade07dc36686230d5a2ec45da8bb91766165c2d2861f082e17344df83e32552038c0fe81df060a3bc42c784a117591ab601981f70d9a07ac67090e119cd188e5c181eb183914be33186610aea335c60c8aad0a5e252a09fc6630cc218e42368c19129611b432a813f1846188c0e08056827f18e423686630cc2306432a873f027e2a0c55786ad0ad22aaa39fc46d0caa2eb466c86ad0ad2334a311d38524861fbc7b08b828597188c165873f0fa1201e15381eb100e4f92436d3e5051a3e42433c4b5020233b415cd28f0f220ae23d5c8ff0875149625c85248efb16645bb4725838202e215cc2b90bd63fba31ac599041e229c9ca45c7851a16da2dcc7ef0382219a2dbc1c50e49159e2b28fa5217e2c8228ec2fd0fc911a65508fce85ff1f9465c42a59bde32e201ac1d303a200d214ac2f50c5e0bf2039cc8700e507c618787e683df33a467785a519d506d60e481c5163d04268c6916504023f82047caeb0c6a023a083c055009e487a070c4bf28ba3bcc2218d82811f148c04780e1017201540f3857107150386051863905fa03843098cdc81c3028c04783731bea19043f787bd10ea1fdc3db90db05fe098c68e945b1a61023e05183130b3e023c25f861322fa11a2051c5230529023e0ba80a30c262bac31c8523011e0bf410b810908be12fc2b88d6f07160d846f786b71c85023e08485670b7216dc04740a395d612fc29186390146118c30180e101721c7c0eb40e1897e118c2208603020e042430982fd0b5e07bc0f88927244e02aca0280e128e606d42e38df30ae221b2051caeb0a4618e43be856705fa0a9401680b3016a501405184fb0f290a960848aeb0efa18e429184570ace0bf410b81070c26147415280f9252619022b3c1090172496c0eb81e703b61eac9d981ef0acd1df657581090a4618e42dc85b7011e0bf42da85b70b72115c051802d0b6e16e446085711821028e22b877d280a120c28280a28efb042430987ab12c20ce48bf408f8172496c0eb877d011e02f2575c1e302552aa67ea8fdb093e3e6a192c325155235c2468c8d126392b766c2922e95b30ff4a318932959b3264790476b8aea04421fec3ef0fd5004e36d876b08ea0ff40098898957750b49104327849e0c9a192caa906492ae684c8fc3025e439a1d4c3a903450b0e2e782c2951f25bc4024a8da46e4a8a542cdf7075d236647e8f6b04a5151646c8544950302bc6f042db8346191416d4a7fa0ae4504116919494fb09e49334a7b8f46235493340ff97522a946558cb501fe32b251ac8bd075928ce7cd911707724452517d04f1eca0ee482843ff88020ffc8da4a219b86415434449f196923f6a4e9c2b3249d273e319832f0e5516be2fe85ae939b45641fe916092f3) (ReplayFast.packedGroup 6 0x2561e28704802b45740038fb11bce455c06283b31d0e00541b089cb1e861b143c6842109ce0b4c9564089804a423488581551f62001c8ab8de722ba457c025c40307aa159201bc3cd0e09009e6a3858707f900968af80250096009c6c99156804f009c06f804b004a3ec401b83ef011100967d89159012a457474383f1006e455c0648025004e139c00380e91c9640e46f88944812b1414013404b804e0094241810e806f009c2738007006d009675a8eb3004e009481c80e900960252012c0e722ae054c01381630326442c46d80251f62030402d807722ba043407883f107de45648ad83c70e0904367d880c10d763d0a078c183000e1b6c06b87b90e4e3ce412f831f057e0cd48aa40eb81823ec2073d15f004e054c0038fb11bce037e282915c816f25140608802804f03ac0a9802701be0ecc00380e7207217547d8914f016e1c4a073c0eb004e012c792817f1d663ad46b14027804e457a01bcd470d721e343f54027a2ba037c1d98037000e03a4073915700a60f147d8915901e213a4086920f22c2036486c8475004e2262078d15d1f620324003815302e640e44a289670d65039e7d88037021e001c0a9817301cd03ae01b810e81cf379c81c40dfa2be123401bc03722bd0226382915a806f117c8ab803722ba111c003808907660f348ac835b1f6200f406f8d468113117c8ab803722ba111c003808922b21c147d8915b077600f46a3835d01bd022622f9157006e45741da808881bf21443594089800e28a201bc0e9006e02246b9842f254610248b0915f10720fe49ae849281130f548af4041800e137c5299160806f117c8af4007a2be001c8ae80e90a0a06640a9804120723ec401b80c1000e45742e585d522c6453c13380b701121b0c3528293067e4d5205bc223044e08b48a68169223d026671084948117043c08580eb08c50106020817902f6001c8ae8eb31d6a35ba020c00722ba03a40cc80258a0a457a003c007004a03a40cc850122bd001e01280071f62010495e8099211a0074097826a80833ad475980e9000e00941278091049a26c2012c02522b20fc4030800701d23acc75a815302e605940bd908d221603747d8812f21b2457c020819f011602dc9b485af0bc6079205bc17b02f238c43f989b081173ec40648eb31d6a022c2388e2322aa2e448a689b10a76090a045c04f01d2022a020c00702f205ec0748eb31d6a19c40209157009e022e4058f0b13610106003816522163ec48af84fb22c2139c020915b093e2b62020ceb5000e05ec75981790ce23ec40648173211a059488580dd02a600948ac83f100c23e3c193914d13622e440119154804b001c01282ef211900967d8812f21b2457c012915701de4b1401883cd2582442c75993691d6a16bc1dd87051b960eb4656915b08223c348b08111093e33642648ad8804b001c7598eb505de423409790d922be03bc1e293690b5e48a49564007a2be022c00390d900ba40e406280e91d663ad47d8812f211a008c8aa8041032e16cc012815302ea05dc27d910b0ce2458406f80e6808301048ab800721b23ec4097908d08be014c05b8193022902de045800721b23acc074804122ae3ec4097908d004645540c4805d2072031475a819902a6058c781910b01be02dc8b080e787e62e448a682750482087205bc0c500ee03a47c3915907e22e448a6827122c609cc73f8f42800f022c02091572072031420c80e91d663ad49639369258a4b0484682bf005e00a406c910b007e07540aa80e722b2018474380f1195a457c08d849309f64584003818722b602dc10882e322aa051c13a81b0842351fc34492d682374b14018801d26d2190c2f18a0d1c6214c4350838c81e301048ab83d322bd039e963908d20724b048858155258a0364020915701ce0f148af40e79b7e1c148b0800722b502de13d840f1bd5022e8af804122ae10647598eb5016e436404583b31d0e0d8407783ad01cb4da42d79228811726c402091570116456c1b1892a8117022c0a990391f6200dc1f78080816f01048ab8fb1025e423422f83d3070e14ec4d8408ba2be03a402091571d663ad44d8853b0332065c280870903ad0206062916f0115010642990391d66010405b8023010102de0ea80c5016e054c8b78210816f3acc011915503aa3ec402d80c51c32107c3c383e106a60754062807708323acc75a80b722c609cc3dc8189030a4364895910a816f24a42b18501001502068aa80810106442c8a6830311d501067d89039229e01043b38fb1229e40e405b80418d7e1e2c3ef804114ee088c113911f0fba458a05bd14f1f62016c0218077265a26c410180f1211a014407280b722b24b1c02d90d922be0f3407385550fa1039e08d8cac816f42341ad83f1074202dc1b4837b0c4a111c285810d258e1b040b190d90f92442c0c185550a950396846805b0062036407280e721b2457c88581830aaa458c3c0915906b60fc41d080b706d20dec31285130a961b043e440f19d663ad4097915f21b20b948ac83cd01de4b1401880f124520eb2172c35b06f6148c7b392c484d74b1486c421b8dca04e20eac3f507e6458c4949160828f45341358146836301dc10d89bf0446458c04482731cfd051e1818079099a0c0c03c814706564be426a40e98aba02c405788dd01a640e48a788a701d21afc05780b111ba))) (q (ReplayFast.packedGroup 6 0x3ecc65d40eb9cee0282059c5750ad234ac00b8577069e1674006853b255602cc28285d70b4622fc07387e50dbe2bc2059c00d0aee005c95585750ad234ac1a7859d0a7602cc28385d70fa6168c7aa80e7984233ac59a80d98a221df2059c017032618442ce8577001a15d49fa92ab032a2fa429d85690382109c0738e1f0142159c42d88011841005e308859d002e036405980e7014248242e585d509fa14142ba831518d60bf43c4868f0506350a073c427064502ce00b80d9288602ca06cc575001a270c52f85dc816718440508391002e10b40cb40178aea167400b85d705fa15dc0088575001a14ec0e087e500bf32b465c80239826186c1344017801a14ec2b485750b3a139c40685cd0d92374400b8ee1048e3834011868f18d63862011c00d09ce14ec2bb880d0b9a16742b486c91ba2005c7708247037a38342ba80230d161bd49558295245e04ac17f4023801a139c29d880d0b9a16742b486c91ba2005c7708247129d005e0a892d924ea1b840a080e30d8e1b349f4870f025a01ec062805f0b5500362ba800c802b0c04489400d801a2df400a85d50019005600a800d01a6005c0118196812f28bc5198155211d008e00685770c22008c00a85690bba31ac18981670d1e1bd40de84fb1b863dac9a89494802f173400640158aee005400683530326167430882170ce21b54280801726fe27748554015801a0d341a986110b3a064c06985690a7a1b2430085fb0b9a03d436a92050d2207a408789dd1fc634ca006c015012e015c00640978b3a0d2c1a880970bae03640e18ee0812f18442ce84270a06192a006c577002a064c2b48d2b0b3a1844074800d0bae140c10b847125aa26c490a80970a9207bc7de89a900e2400a04bd18b227a080c7ee400d801a0a144d8400d802a15a407480b3125e15dc06c85c3082a064c2098195042e076404b8125136207d400f802f02164b14073800d14620ec459a40b3816602d42e140e9832a03a450985bd0b76209445089ce81d319542ce86110bae18142818470802b15dc2ce80150bae13f4074800905fa1a3c3c48283136103a62ce80151cde065a00ac0570ad203a42dd85bd0caa005425e88c11732241c45689c90b8e249200ac56901d216f417e80151d520e9a00ac56901d215dc5e48197085a0bf406c80ab0b7a005427d82a4802b0bf42bb89b70caa18442488455112e00544d840e98aee16740048d4d032d039e12989f1211e29041d880710a4216b45ac40e58a76147206fc50309ee002c2eb40d98a0213dc00540c9a736205434a40c1a79a07145ba40258392009205bc2e100d5026e0e08684812b193495740898a863642042c8ab0c820c5c54d87f6810307ac00340739fba08048c54041a89e3f7201bc29d0b3e0c3c49b863316f206bc2934027878e4ab2012c1c513d9005e25e85da802b07e43188142802745cc87b943a801b41ec84d82031eed001e8af801507663ec400b800d22b6001c1e483c522ba004c8ab4015802a457400b87b522bd0056006915b002a455c1ae8025211a3ec401c800701920eec6a3802721e21ac435984e70a461d8401b8111126633348b04015802e0d8491788bf255a3acc75a8015008203bc0724041802e10448b08fb107864574064916307da14fc02d800d22b601f400390d9031601cc020914f04ce0634441931122aa19cc15f8b9e80e73ec40649163001a456c03e914d105209b437b89488083458c00b841122c23ec4064853f00b600348ad807d01d201040c69154808302ec1a68e0d0fb208f411f879512f1005e8af8041002e00348ad8025211a001c07492c109d2066488591610a0a127c7438a2b13ae120c1764041802e00348ad8025211a001c0a98fb10072457c00a92c126d2442c02084fb0a0a45848ae8e87030e127c0648298808303a40cf89cf0081013e20a86871625005e86c9159001a456c012908d000e3ec401c8073002e013c23f401780e600948468fb10072436406d800d22b645641af83f700c201f400383b31d0e172c8b1808122c2062c44c80170dba1b8c0d092890eea0f7c1d288290b523c8c06380c1229e40e411f93fa810303a402540739f6243648ac847522c2457c03986751d0d01ce012908d007200348ad915907ee001c039915d01923cb2009cd470192004a039c0e907aa012a027c7710eea48ac35c809b1b5d012e27e92a2806f1d941bd85230222137a009c6b90f1a21e2006d15f0096457c8ae8037000e004c8ab8fb11a8e1ad4064805b001a40e48af80e9009e436496292c126d20074885807900e6061c0c2916122aa103407b833308dd01ce1f8808501d24cbc12f80bd081e458c20b8267229a46ec8a7404fa2be0054003801322ae3ec46a386b10db6226405b4015804a423406c80db04d50036009808900ee457c012908d000e4b0486c80db001a45840c580151096097c0279159139a11d40758f22809f3cc48af4015a2be4b0486c800d22c2009484680db0026455c003915d002a00de01b9158802b0ed41f8889908ea1b8c3ba8dcc8027457c012908d000e013c81c809522b202048ae8015018a05548858fb11d0e01cc35892c121b2004c05bc00d22c102068af8403079e1592027d15f07a6013c07492ed1c660d8c75a8389118a1fea00ac01522bd00fe1f883b501010056012908d007e001c7d88015016d) (q (ReplayFast.packedGroup 6 0x26d2137c26f0c92243c9068d9b1ada36a4264921923810c0648783010aea075c1838b6f039244e2183c3010aea075c0e29138860315d418083038af60e1a180c30104de243c906857b0b3e06ac14e880516350c0613786490bf21c7c918426f8c9217f413784bb032615ec2ba85ec8567183c384859f053a037a137c193021e243c941936904dd03de15980f7121e33e40808a3c856703dc32480f90bfa243c94184670af615d4498812904df27cc51e42478f463dac1ab40f781ee0866487928303d6001c78f8f6b16c503de2ba857b01f219242fe928301ee119c498812913e627da07bd283177615d42bd83870aea15ec9418ba917860ddc8d540e5a50615bc14e81d51ccd02ae78f83ad053a381c053cf951ffe11d47f840979ae2310418d8c8e812322f4917405f91c625aa01ac035061e19b43318e290336029c242808b090614146fb8091245e025c18781c101ca017a04bc30f033637dc50a922f0afa13ec28282470cda0c3c2eb855b1ece504418140918cda022c18786631c52066c10c8f4703cd00d6187866d0cc638a40cd80a7090a022c24184fb0a0a297c1d18df70cde184c18b8339103a1a0c048833525aa02ac07b8035043211047a388cd1e6e04441b282d1063e025c4558a9c806b48bc01a40f78c26110c00682b30aa2274a01ac03505fa044470587e4814f022c33686631c520c3c1d1819b0cde184c07b8ebf1b6e17f43058441088609bc28381971e564b1405580a7006a0c041bc8816860336dc22192c5061e19b43318e2902560bd419189f314e629ac8708a0284df0c3c0cd866f065503de045866d0cc638a4187819b001a1f8a045c66d0cc638a4187819b060e0c0407b85db0116120c2428cb91c32066c24284831bee0e8c1298221006648bc28e408b86020c1c33686631c520c3c1d1866f032e022c069801f04dd03de18083070cda198c714830f0746066c33785050116007c07b43018cda198c714830f033619bc1808505065713f44db43278baa094a180c3070cda198c714830f0602065c0698253115215ec62b4301861e19b43318e29060e37dc1d183010336176c653831f142a12140cb80d304a622a4733431f8cda198c714830f06460c7c65c4323890a153c795431f9bde121422f80971bf10c1e33686631c520c3c6bb430382561e847b7867f072615f2180c9751082034c4c042ff838a2d520b5c50f05fe4e143f7816b06023ecc2cc8a7886032d4c5ae42ffa7ce2d9454f87ca82d720ac26484c702d6285c6af4279925a02f434582790bad0bee876812f1f990b964598ecf0406080483a427b84f629f2171cdc90fc90a5e2cf80af26e20a5c2de85d709ea15ec95141fd854e39ec18e90e903fa0b2a170c3770a590b6e0808eda85a7167c0eb42a5a72230aa14cc28d00e2082421e84d0852b0a9c404882c8527166c29442858a160bec0e488ee8117022c235427f85e6085a12fc25f13c909c6323913481bf140406f425f8c1e148c12f84bb090a09c41c885610c06118c9df81e703921b2a138c4bb0a4612142b7860f145217b451a85fd0c06182c324870905ea072413685d504e23afc3f1808b258e0bbc00f825313be1cc417842718a4632645668a1104a60e8c110426d8c1e399456682da84bf183c12f83910a4628a468283870db109ae0f383ac84bf28a429183871a0a043c12f90a30c8e42da12fc56f145234141cf88d1141627441bb84b90206095e0e482bd047609fc39b424da3fe200432e828903821d3440c825484871ef40e485e884831c5c07e8ab080a7014c10c810b277e14c4a40423fa59a30aa10ec5f5043908f678f88d8846f186c442404b81aa012a117cc6d17ed08763018da084230c4c54840438176333a01fc043007d07be25b822d045e4f4a0f4c0fd096e056a0e1c5cb151a1a2209fc13f195102662ba856901322fc469581eb05f2070a0f2c269185507669c5930919e9026631c829d061e0be40d585690aee1e8c0e182170e1607645f68a650c3a26c431d8d430a761fbc24a845d01324a3c45b890283b328042bb8639136207ac29d8baf00e2350c24a845d01323ddc07e8a8a83ab3c7c379869c838706ac3d18006830b0bcc1ed40c39cae3e9a023c1cd0a1a1664154820f27223fec74187350e5e011c35387cd26ae262c11b85910b2636d4061815504e60fec0c293368363083c9ca863510be1cba0d7c8211ef20c1a0bfc743272105ee0e2874327d905e60e085da82ef072414684990ea105a667a938b0bbd049639791f10e6a1f043d68a6313fe049452a40c5818a10720b3c9dd0d2620ea0a8c1c91b15051e9ed924c82871f6c4124125941e1c6c536411b92124efa08ad20d06963f02070c31101c10436230865c81ef175413740f58aea31aa078c5cd0d1d03be9c88c2481d715a4239893b194103a630689210ad902ce1cc8e071fe1005e5bc88a4801b005c2ce800d0a06140427b800b0bae12f470c4017801a140c2ce850109ee002c2eb84bd09760d341aa868f04ad00360068569002e064c0ca8be9069e03ac770835101d2167400b8577069e00340ca819317d203ac0ec92ab0c2205a477083510a7615a405980f10756064c07785050ace301442d8fb31f262cda078c017001a15dc0ca819317d203ac0ec80b30b3a0d3c9558ee106a214ec21385d7117e03be3f28c0510b6) (ReplayFast.packedGroup 6 0x3e547dc80ab058a2ee2028c1d725060074514804b015501169418065000615ec54081f90baa399a01fc05103ce0a52001d28326d215ec00086ed2506183c0018f1f1ece075c0f380f71e7e046c2c781a314520d4c24e815304a23db47f8803f1fcd000e0288645003a019400086ed2506183c0728003034616c41d64003a71628a465981c921ae3eac08e8329025e0c7a000c01d250601149b4800100aa269477986030aea1c7c2bd82fb0005015602280550a6e1bb44644055a506014402a81e10c8a0dcc0008045003a4da4032860f00ce15cc1c183c706fa29ec0fb81f90f461bb409881b90176232407484e30b2a2ccc9f3874f012607241928859279e134a049d08701260344121870d05a6081a068c3252291019e9418055193205ca02ac001008a1bb41568e668003011425f800100aa14ec23140558002011430185391191000602281d700022694301871e8003014492d81e703ae3d9c0228311097e183c02a81db036619143768001049e0602022c067008a033e02a853b03ce15ec1c54093941204949c8404580a219142ba806500ce033c2bd80450c1e1f8c23584670cc2182c08a809307f2430c07e8aa4819f15ec028806700ca183c51485750fc611ac23386610c8a182c049d231100a0ea2033c05106aa399c2b7928300ca0c02022c60f00a2019c335866100ca48dc022406780a2183c049860300ce01949fc84df2506033c44881f301a2128423540cf8126110c3018e67060e033a07fc32b1b7103469418e6714f615ac2b985c1193207ca067c1d7275a14ec235409388ca118c032860f2432137c32a857b00a5019602880650976183c04985070dda0d446b7409380a2019425d857b25060d2c1aa8351027e319c049856b019e038473340cf94f6509c0fc409380ca12ec941857b00a20d5430780930936075c2728e67017615bc0fc4093869604fc384406583264a0c9b4856f0af60074941806504de4ab44dc809314523b5472a4093821e03fc19190c50bb10196087857b003a4a0c032839f128628f41918cbd11762eca032c0510af6007494186ed00ca28a4067839927fe27dc0fb81eb1f6a1cfc1aa86ea80cb014403286ed0c1e0d4490480e100a2043c032835501260074941829511fa08f42978215210e003417240cf80a215ec941860f145219144fb81eb1baa1e8c53d856d14de28242188653064214540068a6c8127014494189c301a24bb400f81f705290196028810f0af64a0c19980cf034601941aa809302520e6a067d3ff1c9607dc067873f1ccd0cce2bd928306664ffc0fb80510e7e0a52199c051021e15ec00e928306660d7c0d1829506aa1aac47e823d0a5e0d621afc051021e4a0c78f81a306aa0d4a1accb2911762bba199c57b034628a2172c33305c90d4e5148065093a3e02199c1c503921144012432b8ae6371a17dc025038a26848628b2682e715bc0fb400380a24a0c0a9834b06aa05cc0b1913f1cce44bc81b910911fa000c893425184a2203a172c1d720da421c08e89a0803b15bc00e42d3825e435a14ac3551ccd00762bd801c82ab07240e28b408297072451d412985ca07dc0fc823d003e2caa07bc29d03ad038629c82d2808b0d44902401da50632b4683804513f2189c0f5801d052a04a407092ad01ed0386941804513f2341c31381eb003a0a540948cad01c23752094c9f914f6052a070c04501c24a0c4fc801d105a1cd43e38d0703d604a453d8a59152e295a094c0510d9a04a20a5c14b14b104a6307832b212500766839283008a27e40f580e113aa32b407c8103148a0ccc17d812914220d4c81e8155003a44321a9c6f31e3e3dac11e8e5913d10cce1d692ad13350bee94189f9195a38ec53d87a314b23bb40a5c321141104a66ea8ebf150207e200ec14f0296007401885750afd01166568d0701c24a0c038833306a607ac07c8cad00a24a0c1a58fb90de607dc78f8f6b04de00bc0d0814f025234ec6298ff11f2a0bec55c8fab1f420e5c06d807b044a011435185f086a703f45434333995a03840289283064612840fb8f830dca0d54947936d1ccd0cae3228052864701c47c0430199be07e2070c0e10ade341a17fc1c905fd03862bd80e0823722fc70f93b281c314fc19580e106564a0c29f803303ee32b495689b91caa07ac5de40e180a24a0c1808cad0622183c1998cc31dbe0c8c1c380e10c8a046a199d283006607dc25f8333069f15d41c34333834615d42ea81e71ccd0cae2ba80510a7e32b418083ad065612fc25e92830c1e363c0d186450baa2a049b489351baa381c0f58fe71f2a36645eb432b8622183c6618edf06460e1c9df80e0864735bc0d1430180a24a0c1a5813e84330d2c02840f793723952028c051039215d42bd830101ee19242fc85fd121e483410c81931dd60acc08781d7210d08667408b21137242ca028c5750af632cc180805101ee19242fc85fd121e08640c98eeb0566043c19189b921f908662ba857b19660144487920d250608645eb8bf517d60e6426491b31b86470210cc21900a10c062ba83010af632cc48792ad2506483402886490bf20c8c15981ab060e363c3ad432383ae0c8c52a94a716a90c8e1cc91b2863f24345774307861e43ba180c0510a160dcc07b823a84df0eb41d78033173501462ba826f039244e47b380f72156014418086490bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x91c0d5862b00f201ec00381eb178101ee31586330c6234ac03d8bed10662f9203dc6310c5634ac153807b12e22da203dc833176e2d8203cc24700f201ec6958b57176e2f6203dc00700f607ac5ea84af15f501ee0408bdc80f335740408bd2808f011c03ac07d00ea03a43f7863d0c3601e403d88f10212261203ec07d01ee01d2084c1c91ff503de2b4929912b103a642a812481c70034260407d91d204543f7407783920af203ac0e910d201d403b89931cd21be49ab812880ef038c03a807900ee01f448d8917098a10dc44e407d81ee01d44b1807900fa01dc08d81091305046e259807900fa39a437c86ff24be1d7498984a680eb03a408d8075024e21dc258886e824f12cc25c897280eb01d44b180f70c56046c25684850d7a130c074812710c212cc47b412792c603a403c807d1d6e3b143a580f90f4e1c4421884ab027a21da08dc96301ee18ac074807500f201f408d84bb090a1af426181270f52129c43b88f71d8a04f607e8844824f03a4380874d1d6e01e403b815d10c1046e03c807d024e1be492f9357023604a675b88f6824f03a403c8077024e21dc43e8972824f03a403c807702ba21bc41181011cd9046e72f84a9086e25b207bc0f701d2221c4d1807900fa01dc4c88109886e13c207bc0f7021201e403d811b1cd21be49ab830b11d1046e07488688213038c48888e900f201ec18d830b0e8e495407488690b8a0424006884882134c7442640f781c62442074c96301c603dc07440f3820233d2074c0e9021203cc03c807b0236049c18588550eb22db2093c07900f641a4457411b81e6222c03b807b051a071411a84d081d303cc44680e911c1045642a8eb6821303cc3158109281a045408d93711e52237429a411b8212503426e41158c5603cc7948109022a50fca06862b0caa183c03b807b1f824dc419a903f05a21512084c0f30c5601e403e807b02123ca4888410981e6042408ac6550c1e05bc0b887210ce10426315807d00ee01ec794904481e701f403b807b0212046c07990451bba04549b8813c822b042403b807d01e637749609029023641646ee807700fa384c18990ef02da294c78e8f6881e703cc05d940d081e0ce4094812681e7046c084860f00ee01ec09f8e030a6a049c08a862b01e6151208ac07700f64a84820807b00ee14d49609025209248ec72084750229049e084853500ee01ec701811b0c1e4d74093833701e618bc1f4412780ee042403d904b02364d748248127208104fe08d940b26ba3aac094c14702364d74084807900ee40cc81a902f024f19dc08a89b3098a268a08dc109287e4864307807d00ee384c6ee92a901e63024017860d09ba01dc03e807b208a02ec20a84110a3e256471b81f52075045648b8991063623c2084c115021239ac03c807d00f6046c7148245281e444208dc94102362532092ceb711d104560848e6b0e3e01e403e81151216268c4bd8e5f0f521d3475b4115821239ac38f938b024a04543d8894d00f201f475687a90e9a049c75b88e0824f01e403e8ead0f521d34263807b0616261c476412580f201f403d891b132630ac67a91670615045603c807b26ae045448c89a3061623da08ad35724be01e403e807b1d5a12a4186890a821305c408440f7897a03dc084cedf00fa01dc03d8e6b0212380c0a38e1282134ba473540f780ee01ec07b8e6b271a162207bc57b022a049407b84bd0212049c03a807900fa226c4458eb71d8a1d2c07c87a71b6e227c2fe8e8f1d62130c35e88ae824f03a42b788e511e201e403b8959158e0e6482b816f22390456242810901ef04540808ec51116003407b411580ee01ec413882f1d6e1d24353898b001a2132084c07900f6225483488ec81ef01dc03d810112fe3b1447d40e381ee04240948311022a01f403d813f1cd6038c09381479f324aa209fc4bd1dbd04a6094807900ee21a441b8947111221f2094c0f702120004242883d10de03f476288ec822b0454092c7212905045603d8e6b271a038a084c0f7022a271c76881090fad045600689ba82131d3475b890481ef03dc084899d00fa08344c64109929a20dc08d872100020494084848702290426257807d00f2049425384c323ca3ab40008077091a26442c2885d021221ca092c0790f4a1ea43ce87010e9a07a475b812512b204a44788437098a4a1c47241298002121c4764125825215cc0928cac82530ecc4788125800201f40a3848d116a218413f88c8823701f403c8e5f0f4a1e4ca148836822b01e403e8e5f23ca25b207bc9af1326260c03a807900fa01ec07b8c2b1d6e3fec3a581c50f4e228c7588185136503de4248993022a0c4407b84b310f504564c989831092233c08e81151306264c32a8e6b1366137c960937c822b04543908c66822b260c21b807900fa12b425487a90e9a3adc6154109889e231a07bc07900ee233c0af887a81d33adc154874724aa4fb2002c3950009039e00d8c7481cb0cb405e40d1853a167c71f40ab8b3e0a743f34093a5ce0972033c2f700cb34ac0408bc680ab335c5148c2115962ab2028c1f523fa3aa2022c2d51bdd00fe0738d2a803b1974911873905520af40e28b10800738ac7168670800315bc2ba800106060004032801d2506000c9b4857b150207e401f80451ece075c92d8f3f053a014410c849d009624bc0849267034e) (ReplayFast.packedGroup 6 0x2cc6854053862e003402380990ad2168407180570382074402980ab2765038e30880e31035042e14e8f4f0d3903ae39892df0a8102ae20c8639045e18f43f6873b0fde4a3c9c880ab1756341c9368b8881572e2c9368c4c80a7230c3b9892c80a337d400c404f9ec6081a023c037004101160e680aa807f011c0d840298c52047439d879b24de50d423e40218aea014c5bc86330b3a15a401f802900ce00848fe8763068602c4027402196f200642b4803f005218cc32a8611008a00841978f7d00a214c400780eb05e1008601f8b790ad200a42ce802100cd01460288e66808b167403380b1111e0082014c02b00524aec0fa834309c2399a01fc6330c1216740858067016200fc447804e807f15dc3198569144204ec29d86110c16070432a8b7900d6350c16886f5008a00fa09dc59d0c16182432a86110ad218cc5bc806b0216019c01082a11ccd042e00c801b005a4aec503406796f218cc05e8291126e06f2029c00d0032123a027c59d001a15dc027842f04f1013e00c8577001a15d4245802103821d8c022804e807f168c7aa803e809f290479f92c505fa27ca022c019001a4e2c32087ef251e47a412e40238cae39f2010c0af003215dc00685750ad224ec0fa93a6803315dc0108575002a004c2ce800d0ad225a4022804f0382070c2eb801909263d5200cccad0032008c9e5404f8b3a004c0228575001a14f43038c1103350116009859d0ad225a42ba8021002a00341c28ed700ae34ac0278067133e38cc02985d7279648dc46a8019008a1a32033c5690b3a25a476b8057197234ac5a38d0b073229fa029c0571972014c5ac8c91038a0a34897405387321c8a027c575001a124a010c015002600342e681bd09ba1a2200cccad00c630141848cb8802b004c31886330c5616742bb896905ee04ac00a8f1f00cd00566958d0b19720e6489a8fd303fe080c0038f6b2309004e0098381070a003432a86110ad215d42988ed700ae00542fe860b047a25dc4b28f510fb607e200ac575002614c41c085691dae015c520801506fe0e1400686550c22006422d80210c6618340a1892080430be49b489f28033004c0068575070204ec00ac013070215a42ba8ed70b3a161400686550c22117c11e84a100a607d431982f92931004e00a85cb001a08f400a85bb0b3a1efc0a1810b0aee223c32a80210ad218441978013009e16142ba839b06964da424980188217003471380218b3a161400680150b4615a42fd86150c5615dc77490550382143c12e803f001a4f247aa4015801a16741278ee91efa08ac2ba8015004217f42c287630216091a010c23d0041093e7be822b001a08f42ce85fb00431a2c3449237069a0a4200ac24f0bf61a2434580211efa08ac2ba800d047a15a4028859d172e48dc14883490a66015c6958015000d093e7be85750b3a003411e8577116209441a685d7151a093c771425da86e0912128c00d0b3a22c42ba868b049f17f4123d3c908cd09161348f5f11ad08f605d83310b7a419211ac057038251ec7af422d8c361202113cb4d184906369f8860c82df05bc2f3407580ea063208cc0750231027e03a809e843301d4368421580ea1ee2107c0750d35083603a872c83e734bc5a3820f186507a6006857c83b7136c35641b9806e210a0d9c1c51639060628d873082e70a7448e859f0fcd02ae2cd8478802f148c00b81d70ade07240b986730156005c27082c30236060406182c30c8e39920c0c67302360ecc6e441738ce6046c1d9856f002e07240b981811b92148c0eb80ab1e0206e40d991408373005c291867303ae0724780811b076615bc0b981811b9202ac323913503670e641468c8c8303005c0c089eb0c8e19cc00b81c90a46075ca2c811a830319cc00b81c90a46075c08d89eb00e23eaa0b9c56f0156005c2918c9716c207340eb828d1e0104fe31282928157000400b80ab032a13ec09f40ab8c5615bc00b852303ae1f6c53d8173104a391c4d8408b8c8e1f9200bc0170ce602ac0d981810236148c2b786550766372432381a30c462b340458d9e836702ac32a82b2815702aca29801703020bd4168856f0ce6046c1d986550a4637240e4864704d9020e883942d0441005e00b80ab0301005e339811b0a4605cc17a83b3002e01fe2e5935c802f2a3400b808300fe496c1934181830219cc08d83b30a460e1c2b78dc91a0233cc82e8d12830348342428df5033502ae2cf862b0caa183c000829d10360c3c4618297052202c40b98cc5054602ac2608453220d05ce323800082e3191c7f840f785e60cbc07b416f86ee178432b84ee82db1214000415f80e20f04121877682bb00047a44129857a196c39a87c125b5046e68c811b025204440a3c57b1a2d04fe85d8e391f8104a62bb8128827b34ac56d8d6118a2350421a8625020651443c78d38825315d466b41278172049601b81d6823732bc08d81250aee312a092c11b28f6070402b8d108237098c72141158c7a1fbc9479391185104266808bbf146e22ec67940f78c5621fc4a8872a81e307ac4de81c909b101f608082b880f701ec114822d1da501ee74482271d1901e63198357104a263c03c8357098603c203cc6310c6618ac1238007035601e403d81eb0c5601f4074c633178d01f63188633048e06ac315807900f6001c0f5807d154e4f5203ec6310c66)) (q (ReplayFast.packedGroup 6 0x12446f44003814a00f400180570c22183c3098b39168e2d045a28237167500f6308822303ae031201dc03d00763a62062c0c50baa03446e2861104460552068c00300ae184430980d11c2a0eec70740d180061844307857d01a23a8408f855f03fe3b0a08fc00300ae1844309824881a3000c02b860f0c260ee41dd80d109223d02068c0030c1e184c4c440c581a2088c062827523f63c4a068c00321950316001860f0c26031411484911d490316001860f0c26124477240038cce18442f785f70cd2183c3098665018a043c70c8355069a034400182eb13ba04ec96240c58262054c069860f05fa40ac0cf85cd1e3603147049095023e07fc0038277014a4972062c60f05fa3c4c27383b3079a0f541e984fb07fe3c3c0628f048263183c30983550261059e30782f901a104c60c98e24824f184430782c115d60c92092c7750431034633386110cd2183c3098665021e059c00140638c8e085a02bc0570ade32d402b85751966034403186b709ad044636588c881a3034465d876b00ad034632d80570aea32cc06892db0f7647c43d7865b183e305c24b932081a3015c2ba8cb30552196c25240b38c8e44ca02bccb908da32e432087ef251e015c8a28c1280f310fc000402380f24e2c32087ef251e1e4406880b30046040c2928636804701e4068938b02220724011411180f201bc06886410fde4e2c3a98597157902ce06886410fde01bc03c938b016627bc56440d181a203a602580090041034632087ef00de01e49c580d08167004c03c8047016633d2068c0d115c6193c978875281a3004c03c804703b22204059c08518ed02c654a8179272101be025806f001202ca037c0b3062623cc009859f16f2011c0378211016206c41488317051219043fc875f01d2072406840e9868231f2068c6410fde4a3c9c886410ff21d7c1a08c0280df02cc18988f300f22de432087f70f6e1fbc947938b008e070496f82a501a2237c0378e1a81a3167c1899471052102ce03c938b0c821fbc01089e317423fcca25407980f2012c32087ef01662de40238f07001a0c4c47988c0816702cc3bd88f910621d4a059cb79008e3c1c46080798bb6070432087ef251e02ca023c0470c66012e009812a808f011c025862b0c6234ac3198bcf03d618540048d53169e14449f285770e6a32fc50d404b808e18ac3188d2b0c6618540048577009607ac03c8c45195a2d646bc81c5100e16dc0d980d9009e0a2c14785a700e2479a03cc2a7280210cc03c8b1118ca2e8c9f24079886607ac03c8b3516f60e6428884cb0f92153203cc43303d60a9c0e28d4910da0aec39a872f0cfa1ceca28820524da1444144831715ce06fc652404b97ba2e4c5fd80090a222bf4071872f1a91011e023862b1a49011e023862b0c6234ac0258079086633f203cc62b1a15012e28a86570509011e31580e8808715d4021856f000215ec6e1804b0222022c31580010c1e195464c83871262115407b82b4808715bc02185750af63f041a5935d0b960b8c08840439f8200041a3935d0c1e19542ba83d3070e116c92840158ab63df2009c04300a6010c0068043002a004c2b494370a1e015c0e088d7283e091444093448027004c02140158086011c02180570a66010c02b80150a72161200ac04300ae1d8c00a86110caa2aec2228870802b010c0068615008600549c59437046a2402021c84f00f2049409380d1026206341988043031e3d6c49c925b0cb1063674990c8830313ac3204131824e049430a80790832078c392863b0fde4a3c0f293cf248e4e445924079824a0634713818d01a2049c0c7831100f20d5c098818080f30d5403c41b18d1a1054345418d824e03440c7818d104a24e20c6c0d1031e02d40c0c92d276504ee7b380b8824b064c068c0d1024a078c5f981790275050e85e82a4827718ec3f7928f0275049609285da81a31dfc38c88250b6a170431885db109e4b7c187859f053a4ecc60080d082774e449388b8c82174ce49c88b8481d7002400c40e38c4a2552059d391044d002605986410fde4a3c00481c1272200342bb85690c821fb43cd8c1318522c346178755184d02ce2ba85770ad234ac697800d1a3e30cc28882a91972345c2848d0a80df130c27640658022175a02acab710562b02004c5770aea15a4006805700aa01941898cb1001224ec24586550c662de451081c303ea399c2e686f5197218440d18def0a6248fc168806e80cb0034029819a80ab15d402982f70b4200342b4857716d6015c2ba856900c9014e2d0830f053a014c07a80550bae02ac2d0829d00aa175c0298569231d02ae62489bf0133007c976809280ab026428d8055001a15dc54082208133014c07a853b1422257202ac053053a168407a81f080a715a4029829d001a168432a88c90aee15d402380ab0132175c17c849320aa37bc02a40ab8b42195402988c9118615a414e800d0c22206c2ba81b9008e08bc11e85db0382074c0e892df10ca042c31d85330bae1fbc341928f03190266029800d0c22206c2d08655119215d40dc823d02164b7c4ae8a110301014e023829d01c6026431c8053037d0266006823d1186011c14e85a10132175c2ba85770b7606fc49c80eb05350266006823d1186026474983bc8133003411e857701d615a402381d513720a74006869d0aea14ec2458d2b1972) (q (ReplayFast.packedGroup 6 0x16a032c06501222b3c02a83b30ade2a1456b8399236601c40b84091813e031c317806500b6039c25080911a322de4783800d0ade02f43f181f501a6399a048c06500b6031425d92c700aa0ecc33985750fc601c47d58df70392024427280a71ab5031e032805505ea01c47ec40c5821e027e07e8065064501e604e80758aea3252032c05500b6121408782130c8e37dc2c68f770766416c653908e80b72ad451b805b00ea01e468c8065013e015c07e81c928923e0a04fc57b00b5019607e87fd00c901ee2bd805680f3016c2ba8673002e046c56a8a5d1bb2019202dc05b00eb015463d405b9a1e345c03a8ab51a2a148c32087ef142e016a03ac6410fde01d45499437189e20fc625407580f20704a3d807480f3176c03c8075a77201d44008d8b0b2e365203cc5db00ea054202cc31900b101d62b48d2b00ea34646ca851101d604f203ac7ab1ac1015602a8d170026346430b8179022901962ba8c4a80bb01f43d9405580aa019403c405580ca0174179800112b615d42b78015146e015426f805701fa01d4192807103923ddc3f18fa680eb015c856845d08be28d48d68fdb076e46d202ac4df00ae01544eb80711fb5005617989cf002a03da032c05d0d02015c000848505e615d40328a5d1412291c0ce89d680cb043c03882131eed0176032805d1a2d01962ed81c124e22efa02ec00100ca121402e805700ea2f4c5678d35054e15d460d83771ab501d6032805d00ea01ec4eb89fb054e15d415d8a5d039a097a03dc07500ba015c03d857517c602760e482e080f715d403d407580020194242805d00ae2b0c5e68a4705da01d203dc1010866475445d873708961e5c226406580f6019468c8017013a15d452e409d9a32005c04e857517c5027668c801705d215d456a407b80ba015c5e98acf14a222dc07e8da280cb01ec0328a3701fa2ad2032ca3700ba015c04e8a89023a0194416409d85d24f843d9928f272a2e2a03dc05d00ae2b4c5f08a5b01fa01d645b811d00cb1cdc3748c8880bb000424384892716042202dcb3d009b0024688403d9a4e1b9c698403b87de0d7438a4003807a017400184292425000e01e80030cca175c20a805d00760194308860f0c26137427284fb0b7a1a1c1eb8a671182284c0b383eb28e900ee309805d007610a4215803d080e000c2f786690c1e1994026805b00463d340fd86f3003e06b412a899f00f62d1a02dc03b00ba10a4900803c809b017401d8429085600f400186690cca15c490a804d04aa298403392008077019402e83b3007a130c00186110cd2184c33285d70ae211cc2d18ca113c2485412a801f0066068403a8dc51d423a3474d912d1d123a4402d83f104c20b6416a8e3d1d2a0624722932d0d6a0e3c01d8e9922020da41ad811880eb18443078613060a008c03a406580ba0f2c032407592ae0302032c0030cca175c308811f0226079c04e405d80ea37a401e86130c1e01946ef80572242376c1da805d1bc901d601e8075013e01946df8f3480cb00f4001866507ca13e4032409f80ea00f4001860f0c26031404f805d1df1027e03a809f018b000c3328064813f184c308860f00ae2e1c011803d00ea027c20884f909c501d602b803d098618443078613070e05f403a83bb076e2e1c79e84f9271606040dd407580ae1844309838702fa00f430780d100bb13e4245403d8c22184c02e807500ae031401e838702f900f606380c500ba00f404fc71d013d031e06280031df101d601e860f0c26172401e85cb1eae04c47a081171e4e000c77c805d018e016c7ac857100ea151c7639215009a032a08bc5ef026200f421483b3022e017402d80030276172c3448f571df23d047ac8401018e099c0938e6108ea062c0928dcc824f0b5c093413b807a0f4479a4131879600f208bc03d0c1e184c2e48f12818b00f430786130b91017601e860f0c2617246f4403d8006031402e860f007a3be47898e6105f20b6404fc2011d8d00f600180c51dea016c01e83b300ba183c309848f09ce045c7268e491cba398c17e83f30696108c728878704ca027a08bc0030ae219942eb8611258a00bc7b38ca101390316001803d0766017430786131b9e37946f68dbb1bd203141f983cd1bbe018424792c11ba6139c6e0936b0846061c6eb878704ca085201ec0030cca175c3078613002200f402b860f0c2612444cc40d19e5e3ccc1dc8dda80bb000c33285d700ba070423980d1022e183c68541178c22184c01181171ae2490c6204117822e168c309802302621f5468641318c26008c2f785f7062e0bc40f18efc81a3000c33285d70c2201740f3811f08e603446f68efb04023b2a068c47501a1047e2098d8081a3000c7778ddf04023aea02ec0030cca175c2d186110cd2183c309805d013a156c90a811304aa034418280230182255c23a8eef0406377a068cea708ea3a6a02ec0030cca175c02e855b01390176001860f0c2215f402e86650bae19a404e92150226095406583d301a237147508ea71d1a3a2474d8e991dea062c1f98e45265a0da2068c61105fd032e0018518818b000c77a80cb1b9d0276062809d1b8a0804742409d84060272062c0031b9e3a340ff8eae809b000c30886690cca06b4026407b800601ec7028dfb044a3802024c0d5123900ee01d8ddb00923712026c04d03ad02960f3922e807b) (ReplayFast.packedGroup 6 0x19043f787bd00760704373807b004601fa01dc07b0c821fbc3c8803b00ae005c34f8c770046254c67f403b8146176c03d863900764304075403b80460ecc32087ef251e148c00b806f0b2e00ec98e8c348077190403d87f90ebe1fdc3db87ef1f5a30946158c03108e090c044803a810730c47d68d3080ff30c46408e971a6101ee05c86410fde4a3c0e080ef038219043f787bd0dce4d8c0808a3e800b1fb43cd91f10fde35549f584cf000a09cc94a4005886e18849438005094500ee01d89aa80df008c66d90db1991018610b833f06960504054835507b21c1c030822307c609949a9935127d20fb4096820c80bf1224000402d838202e40e48d24805700ac11993d28057196c11881610dfa1bfc92a875d057a07bc1a2400b8b3e13dc037850100164eca00dc05706e610640af81c90d96006c1b982430fde19045208001151e00040e485d504be44bc1468a1880370354282848d08b646840464011a35a469c24f91128007004427d80028023000c2448485069e000c9ae801b0912015c32380110fc9006e016800382ba15d400d92671f8213dc015857b00be064493380010006195418a810880bf3e8c496401ba41a0b5400d80031c1a399a015c57b00ae006c90680010c560bd45bc856f1e0e37240268f550baa10b493380bd00564bf4733401b99aa000e00d935d0cea000a00dc5cb0007006c001805f03ce03fc08f935c80bf15ac2bc8dc88037000c00d80cf009b068c1eb80568037006c016c4f900fd006e244801b1b9215ac0018489003637241ee80a48037121424480570aea0e1c0454003809a0a7c026862b000617542ba856f0af63c1c46f8fa31442068c02b4003809a18ac2448485003612f427984ff0d1a3c1c335866f154609ec3158655145a03dc016800304b500b602b8e4b0115006e00d862b036201ec1a383131bed006e2448057090a017c00d802d245e0e2404584f90b9e4d7202fc62b00bd01ee32a859f00d901361668083022e18ac129804d03b61af4242937102350136216859f015e020c03d811704a6013408c857b00ae2b1c0d140af890a02bc04182530c56046e32a8002823315cc02b83dd0c5619540d185590aa6157c933821d1e120152041c0830912015c242862b0aea0e1c2b78a210a0a022a041c65501d600046bb407b810601ea08bc66b1661020e12983b30106136c27b862b0d5a02bc32a82210006326401a870a8107002c9ae405180a231aa001c0030105045600185b0816f000c05b41138006192a084c00324a103ee001840481ef000c56e406b800601aa078c00302ad003e001800e81d7000c1c840e780060b72069c00312f90346001880e8197000c2b640c780062832062c003290102b600186ce813f000c919409d8006388a046c0031add01be001920880db000c338405580061832026c0031fc9005e026857500aa01b464a806d00aa287404f805700e2005c5ce804d01e215bc64b4055809a000400b8055090a2efc6798d01146e0a9c080811d11a61b94037813480eb1f9402b4055809a005c5df8c291a1e28dc68082af0119005e0268575185234440268055013e005c13f807500ae07249c887350f823bdc2958595015a0ddc7148cf280eb01342b78d1280df027c7738056802f01b404f8057009a287403a801700de015425f806d013e015c50e8071192e013464683990c8e02467f88079875a009c1b5407580f231da00bc06d013e015c50e807100de325c0268017192624fc63b8c8d02020e647bb91f5075a3f4a00bc06d013e015c50e8071009a024468c801700e90246273867327e6137c7ed406f8ade0132036c06f00da134424c875880db3404036809d012219cc06284df00aa031c264809f091a12fc02a804d0dde3b7a036c09d018a356403680c51afe07240628a3702d2013402a84bf018e018c76f409d812219cc06284df146e013403780cb0af6015c038809d1a6e3ffa065c055018e013425f83130dda43ba063c0c501222d745a887ab1611031603680c5146e01345af857b03ae015c03881c9009a02747d58485169503160268055062612f487782170c8e1bb204fc57b00990246026808d9a32005c037cd1100db15d4026c0551a2e01b468c811b00de01446fa808d009a1864048899717c62d7c3208b790fde1fd43f687f1251e1f1c3cd80ad1b12512c3a085111ace1a6426d8a5d1ab6130c05e839915da4a1c1ce8439017e153499a822d0b5206a415b81cb023102460368d1700aa34640378df51fe62cf2026c05500da346468b806f1bea01340478ff316c1013602a806d1a32345c0378df500a2013464a8b5f1b0e190438c87ef0ff20c5c94788550ebe0d048268c4a811b345c02682bf025501b66148d171d2e31ec026cd17009a19043f787bd017207043738d14809b345c009804d18d60152026cd17009a213a032c37700ad015651b8ab500aa19043f7928f01fa05e415e405580aa051c02b405580ca015468b405b80e205da02ac091049601b402a90b50c7e1fbc3fb928f0dd2232a02ac05b00aa003464a406d8496024407e8641135a1fbc3fb87bd0df64a3c24c93630dd203ec15581cf026e04e4099806d013e083c1ba865b02c2056c04681831e2e1aea04fc6bf0de21f7c0ac818302910246048806515b6092c31f87ef251e15a456a931d1525024603283b303d2)))) (q (q (ReplayFast.packedGroup 6 0x15d42bd8017088e015c0dd841a80430064023802102a201840a0813300cf02143c28118808f008c6fa811f026e00240a8806102820214285809300761ffc07181168087010c07f8023001600643198b79004224dc02383bc8087008c2ba8043062623cc03381850031019e01180431bea19542bd8057006e0b7c63b8edf095a019c9208c7880cf1e6439c931d1805010e2bd85750046018401f8019002a010c0338317036a1a5c0458ef70f8a1ce40a181b50d2e3bdc3e287390f861e5c0eb805727220adc2f584491b9231dc25f8a09180e01c41cc82710121022e6058b1f19360aa438140678032005402185750dea168c0338c0b163e036464d4067803215d400a81b500861a5c77b87c50e721bd42d1857b00ae4e44580813f180d010e0308c7e806f03fc2ba8c7c8047006401b80610042008c02180150af9010e0218655019a042401b8314804715ec01b802102a204f4030814100463bdc3e287390115010e01b8021095a019c2bd803500860542045d391057a052407e807a80cf19ac01b863301161a2401f84dd246e02d4033408b806e18cc06f8061004215f45108057007e172c246845b0115037e0308037004200fc2be80d18002066a066c03f1efa066a058c633003100de01b8018815705047178084806f00dc01f819a80ff1a5c5918c9f0f0a303a023c03502a202c4023807e808704f4912401980860064315803f1c4e393c1b740438086006204fc08b0099011e0e693910e6a1cbc3e69357055206ba00cc0610282021408d809f01020bdc005811927ca1cd439787c10e763dec3c18151062e006401a80471d92036204fc061013700fc46a81f90f464fe4347409985f2124c89c4093807e19549c5871f024d01862b4856f00a7054401a8ba5010900fe0298003001a054401a850d002e03a408c8117010a00fc0428437039a143408d862928a21cbc08540538caa03ac001813b019e00340a880350b2e02148b580fd029101262cf840a80170124016800b053a014c2cf80ed070e037c36c809e809300b40058057029212540248131021e0c8a024c30f0b3e00b400584950dda01b40a4805700a6363c07680711fcd00b6005802d009200dc26f813900ae052424980711ffd0126187829d0b3e367c35781de805b0c3c0168d9f0d5e210a016c00b053a014c2cf8843005a175c143857d0b6a0cf2016c00b108600b45cf92b3085d00b60058053151a1e542be400b806a002c01693b308561094187829d0b3e06ac0b982170092034412c402d8ae2002c2cf829d11724ecc212842b05f20c3c461829d0b3e3df4072802d1892337c04c8220805b0504029830f053a167c03080d102262b7c105802d0b4a02ba016c151005a1a12005c0ab0696167c14e85a300a6054418788c3012624b410b806d001620d40688adf12ba082c04d4093861e06540c780cd0fce024c10f40ab8ae206ac055918f006e0be2055c1ab0b3e0a7418780ab017642748eb806d00160664187806d01a22b7c049822081570c3c461829d0b3e02ac03083bd01a2044c1408ade81570c3c0554005800a2b820a8c0051a49053600281f282930014520401d800a00720a3c005124505060028d2a827b0014182413b800a3d2a076c00501d904e600282c0826f0014a004135800a1db2099c0051b5504c600289dc825b00146fc412b800a4f0a093c005277104960028c44823f001467e411b800a2f1a08cc005168d045e0028d0a81ff001464140ef800a347a074c00512bd033e0028abe817b00145a740b9800a2dfa058c005115902be0028d32814b001463440a3800a35f2047c0051b4d02260028d56810b00146194083800a30ea03fc005120d01ee0028a9880a30014574404b800a2d6201ec00515a100ee0028c3c806b00146974023800a00846d540139a4e30b45a0920318f900160118009007a00ec3208013006a15dc02b8ebd2836196c3fb87b702d6005c94d8005156500f600980f5004500ee31c8013006a008c01d8cdb00a24e2a01dc477006b003401140058fda47c43f78d5500760012011c013007a008c01a85da8077133c251858127d500d60e08013270a00d43f74023807630b401181930076004c025406f9b5a2dd462e85c7193900f601d8d26806b1ef401e4023806a004c01d80b90045012e63e803b1d2e349a01ac1c10c821fbc94782a5002600d400b403d807600f49218c2c806b19043fb87b70fde07043de8ed90079008e6938c2d1d2e31f2009c01301d2008c01a8df5007631f44ed8b40806b03a401186550096176c0eb80351b3d012e02586410fde4a3c0bc82a4809703a4011806f0096004c01d8df518fa00ec32087ef251e18cc04280b080df01bc32087ef251e00ec6168d49168101be00c8022807701ec037803b01460534047807f190a31e463f93850fda47c46408017099e19e203fc0610e3d01ee037803b0146004c6fa807f180501be037807b0076028c6138df50c36176c0e08863186101be03d806f186901ee037807f00f609f203fc5db0b72190203dc0a31bea00ea037d3850fda47c43f787bd007601bc03d85970a1a21d437383730382176c047807f184e38747d78c2a80ff185c8f9407b9a12347421d8c3080df19cc04193850fde4a3c3de803b0146165c43a86e706e607042ed80eb011e005c30189c50d5203e49ca8c2e8077) (q (ReplayFast.packedGroup 6 0x77410191368093054c2238045258205944ba90f320a202fc06d86d6808f00147888045008e46a402485750165012600280490c863c4422b804b0ad6157c0698b188097001424280451b86372452991be80933c4403a8047922a16fc00286430a620312022c03d1fad010e15e87350cfa082401ec00d00e1007e0058078802b0004164401180020bd2001c005003e33d42ba8cf7000200142bd8015000601c463b817701fa0042001c0050aea000c5248a4f008a097a008c0050392004412f4035800a4524323913a803f0004273819a802b1d5c002800901fa331c2bd81c9002301c493282bc800300140008647000a0044000801500b610fa00ac0050022007c08780610002003401a8f772152005401390d12146024c854403b80ca095a01ac0050002141406a801f033100c69d88b9480470eac03a401f800a003400880010326123200acf77012a4292008c0050002191c00a803100220db200ac015000a00c418785750b3e0a7400f8048802b00140188001002a085c22d808d000a00540b680d52341005600a8005006200042b7857503ae085c22d84550c86032c4d885d3013900560028001090e00c42b78027002a15d40eb8025019d0056002856f0062000400a862f090e085c22f8455002205b42ba8cdf00d6008c30489310b05008e00283e703ae18bc10b80c7258a008c00b4031800a005c2b780010c8e0044243816d0032137c01a80750e0a0eb4018814f01c900d6002816d0002121c0088ea2804703a48bb80c1098e42f2008c0050002191c10b88c90ba200140008487097e191c2b7802300ea370c1d68017119a001424380750e0a058c00880c28047001425f83110002008c0318c668047001432f800108aa191c2b785d301c207b401189b0805b0eb403a402b820201f410d40218ad6001200ecfcf2262080c8c0400d8af60012005c005097e12ec06840098aea0016002800900a5001604280210232001490180fe800b0064002805b0016003409e81510aae00d2002c01d0ae200f4002802d008e010c0eb813d006a054401d802b003a1b9c3e28729029a08e4043804b0d9603c2025c00509263d74088404782760014016803d015e0542021c03d000a00b409e81d7013100f62b4801c80770014016801d0ad204ca015c005005a046200ec0170056006400e800d09be02d42bb814900e23ffa015c01d001a4f2200ec005005a04cc0a88005005a019c0a04005800a00ec005802b2716007405e8082803b00740808148803b0064015813527160014005803b003900ae0068151000a00d4005813d00b6155a002c03b000a00ac9c5811f05b60522015c11f007600ac39c80850ca619742588016805700340a8931d000a006401d80a5001a19340a88035002e14342589284800b03fc08f80050076011c0a880650ae202aa002c019007604ec03b811f0112001401e802b0086071499140438c9a179403d893d00a100ae00c803b00be1934015403d803202e40a39063009500ae09d802b007a010c028408980ee003409e813b026200ec09b932280f7193405140058032023c326813b0076001488140778276006401d813500ee0224086808280ef006409a813b007601dc3a08793019a01ec73c8124819b00ec09d916b003204d42cf813b007603b203bc019026a167c09d803b00ee0334076c05f02060c6c096824c80ef006409a813b007601ec6158741001a495403b8150807700ec0998047007604cc00680ef023e04c407680848077002401d402b820600aa05ec0bd100103b640f81168187058c061801681d33e9c869812f20f5039606180118022024c55440e39a0e133c3a2409f813e3f4404a91a4813f027c0498fd280bf017c04440df97f21cba06ccdad16e2316c9018c9a80f701ec08180828187030c8db40cd827645aa059c7171475017e081805080b7064c066805f01b2016c0c980cd001a04c400081a503ae20ec09883870166019412040d98326033409880630001017e02f8130817b071405e40cd83260332067d1351f4e025489b40cd82da052407e816d019d030e8df849f222d02de26482a7023a215a05ac12b011e131405140af823202bc022c64d0089015e1df8056813f0ed402b40958772015a049c3bb00ad01c6038805681170e6402b405b8566002a00fc01f020d008e01187a2808f006407a4043896a0252011c283016d008605780198046006401085751a45008e010857b004637d42ba838700c200fc0218dc9091a0132021c0210af6010c19f803f151d006600c80210af6015c2ba80430046018401f8655008e022c67a871f185642f40a182a90e6a1f0402d8b6714c60a34038817a80b73bdc5b4805b14c9022e02380210aea008c32a808b0ca6024c76f8df5095a135c67b4093804215d405a857b00ae018404f92ad019a00842ba80b50af6027c03092ad03ae022c02180570186024a066c025038a0bfc0388b6f073205c47e9409f804215ec02b80611b92027c0108575016a010c04580c38b961bd418b88f5168102d6045865309ae12bc00b40939cca191c061408b804215ec02b80470086022c2ba8a0900e2024c0bb8b0481272c2c0e282988117008c6fa8c24808f00842bd80570aea00fc223938b008e022c0b78c2c8117008401f8575002e1944223938b0e8249543c993912852052a023c03f0042) (ReplayFast.packedGroup 6 0x13946db837301ca180c077881703c200c46238d7b11a2171c04b8b9916b500c6024831b0192310a017c0291a0500b601484c301a2031c681402989ce018406180dd09c60ebc0028017005203bc066804d0046131c0718373188e234400480968053139c074400780c2007c0108006804f01c40458ff0801f00342d28a3f0052003c013402980e200b401481e10116002403885a5005e0c6c02781c9014900be2d28c42805b001401485471f7100a600780050a7e168c0d38dc31fe1009e03880051fc1003e00285a50a7e009c0068029001628246218071001d00a60068a3f0012316c61c850b00ca040411d40278ce6169429f800900520364013807e8053003400485a5000a168c2cf802900f6029403881c9009e4e440bf85470e6a0a243bc85d70832015a014c317147e00242e2873303922b8c3fe80f9020215846a5402783921cca002c0630009008600480208047034406380cc802b021c00a80d08043116400585ed02ea4efc1b393c105de32640308023014200842e9806c8047001405c81b717fe02a402a402199324dd4733401d8a0e4a9c003401180220012007c08b0121001e00280630099001600c8007004e02f4004800501b6003c1c38020801f001c01380bd00c2085c1d783ad0be60074073800e8043009c00380bd0a0a01d200ec007004e02f40308217003a0eba007c00501660394007400780c2001a007c00f05cd007600280bb01ca035a003c00d000e02fc0134007800a009c24680b3042e0384003802f00660ac41d6858300ea1154035400783ea001c00280452589001e04c8005a6d201840108027004602ac9c5801d0052001c024809d005a0a9c5628077000a07ac3398069059500b603392cd0095001e01080230052009c055802d006e001c5258d07016e00c201bc02701562eea016c02100460074014802701564e2c0168d07000e27e402e8986800f00840118029000e00da016c02100460074014802d03fa00da016c021004600a401380ab271600e44fb4029804e02ac9c58cf5008200b401f89fd01e605a40e48009005100fe45d8a38805b341c5ea8007007d00760108027004602ac9c5802d19ea007402080471a0e001c5ea4047a71633d40208047047e27f2023c00711762992020c049047e020a00ec03f008200744fe403f9ad6341c01f8bd48083009c05580f319ea4e2c0b481c901da00a2016c02d006f0084013802301564e2c01b8049013a001400c805a800b001403c8077007f026c0404005854e18a4219811d13b2234c3c7873d000a0b3c0f58052806f0084013802301564e2c01b801d00630084013802301564e2c01880b101da219c67689bd19ed00c60108027004602ac9c580311a0e22ec6a84031854e189c0f580810a2e3dac78f83190062148200ec01914e202043d18f6b1e3e01a400e4037806e00645024037804e02ac01f8039006d00fe00c8bd080733e242ef802b0f32080c1b8403797be2f2c4fc80b110cd00b626480491a0e2ef4003c1eb063a00dc00340238042002401180270072075c0f3859f124e00b401f8075132a175a01fc01900422a0470f85cb011e0102016c0270012249c2ea802c80730084004802301a626c2011c1f903ee02ec54080331932008a01bc7a31ed63c7c00e402997d64b846b24021804e141401c802100c200fc0238027017a4ab401b8fd300523f3a01bc03f008e009c05e8071012a01a48cd4021804e02f401c809f007e011c10b8051016a045407b83ad017600842af80ad000e11a401b806900e23f42020c00708d201040654027804e017c0578092804f009c057805e804f0314013805f0166011c065919e804f009c02f80b31e3e2d8a013c073001a009a039c9b100820024006826a8083001c03980410a8e40b2013c5cb004d024e00685d5004f00e404980f1004e46ca049d1ab01263f62078c0951fb1026604c82e681df47247f08095238d03368f18fff012a477a063c4c5099e348201bc0c700ca0332000c001006d036600080d880ff000403f40138002004a037c00100dd00a600081c6800b00a400240ed8af20012074c001151d0396000886a81c300043b740978002025a06ec0011025036e49f800481af239c00240d3800216ca068c7e10009033e3508004819b00044f340cb80022702034c00100d1031e0008892818b483400240c3800225ba05fc00126a902b600080ac817b122400240b98c8a001205ac643000902ce3178004815f18b400240ab890e0012052c0011935028e0008c9e813b000463b409980020ce2047c001067502260008196810f00040cd408580022862041c001143d01ee0008a2480f3000451340778002288a033c00113e9018e323800480bf1924002405b80022e9a02cc0011939014e0008ca280a31214002404b80022e02024c00118f1011e0008336807300142bd8038808b0014000802f03ea0ce4a424039a37a00142ba8047235200e402280b2808f00141a7803980c2012c03a80050002018402591b1090a111c02390a9008a116c3218fd7007225bc0cd876f02a6014c0458a651446012488b80dd020a1b4c36d80d700a243cc0c187271e72051402c40518002066ca02876f12de3c4402840538002066ca0281530ede25bc8548039088e01147888049222e037408286d30db6048487980518246365c00791870626))) (q (ReplayFast.packedGroup 4 0xe003801b003200240a980030022002c536401b800e054c001810309723edc007861f102219ec18d8a09000e054c001800b807a002a009c0070022004c00c800916ea29b467b8059018204041468042802700240094015802228ea009c0110ce6004a008c0070022027400a800f0c3e07248a88c24802b0044003801919fd004600880190202290c007861f002204040e48a0922a20212008c011001a00ea008c1c90251002e25c802a800f006400680050016001c231802108c9001e00380d50112180c00a80eb0c06004405980070c1603ec00a80cf002e19d40308005001600242e5808d03ae05d4235801d1a0e0bfc8a5800f00350076004801d004a030426791051d9a029a00ec00903ae4524267801b803601ba00ac017000e19d40148087005e031c004871f03ae42f401a4007802e009c00e8011002a12fc0308005000e007c232802308864b1427280e5082a10340778817242a00b40188037063600cc5044037806601da018cc5f0636028a016c08b001e4782013c01d005a004403080291a4201447a28007003e033c2728db701ca1054206881703c248540188db1004e29d2018c051006229c4019c0710b1500c621b8625011614442a687cf0f3e11ea00ec02d0022005425f80610092341c01780511e8a001c00f80cf003a) (q (ReplayFast.packedGroup 2 0xea002c00114d2040400b8a4d18b1000e0038cf880030044000800700220064004800b00064e2c0028cf71b3a00e46b84005800e187c007800519ea0b1c00b4005800e4e2c03e87b31a363b6400b4003800e002400c800300260044002883b15ca003c54a831b01be4e52002c0eb000a1bb2005c0090029) (ReplayFast.packedGroup 0 0x6800900c200040018001147a005c08080050962)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37763 : (runProg 6 (evenMask 217) (s37763,get4 s37763 0) p37763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h64 h68 h76 h79 h80 h84 h90 h93 h102 h107 h109 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37763 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R (R Z6880 u44 44) u68 68),(R u1 Z4 1)⟩,⟨(R u20 Z976 20),(R (R Z4809 u76 76) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1997 7),(R Z5509 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z6054,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4102,Z7088,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z4935,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2214 u44 44),(R (R (R Z5604 u38 38) u102 102) u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3254,Z6284,Z3254,Z3254⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4408 u93 93) u117 117),Z7275,(R u26 Z456 26)⟩,⟨Z1459,(R Z5222 u93 93),Z1459,Z1459⟩,⟨(R u80 Z2493 80),(R (R (R (R Z5717 u38 38) u102 102) u107 107) u109 109),(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3458,(R Z6534 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z703,(R Z4594 u107 107),(R Z7688 u28 28),Z703⟩,⟨Z1752,(R Z5418 u93 93),Z1752,Z1752⟩,⟨Z2722,(R (R Z5819 u109 109) u117 117),Z2722,Z2722⟩,⟨Z3666,(R (R Z6744 u44 44) u68 68),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z3974 u76 76),Z6900,(R u65 Z23 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4832 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5530 u93 93),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3030 57),Z6114,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4224 u109 109),(R Z7128 u28 28),(R u7 Z308 7)⟩,⟨(R u120 Z1228 120),Z4985,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2313,Z5645,Z2313,Z2313⟩,⟨Z3324,Z6382,Z3324,Z3324⟩⟩,⟨⟨Z515,(R Z4454 u117 117),Z7494,Z515⟩,⟨Z1566,Z5242,Z1566,Z1566⟩,⟨(R Z2556 u117 117),(R (R Z5737 u38 38) u102 102),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3527,Z6576,Z3527,Z3527⟩⟩,⟨⟨Z811,(R Z4646 u109 109),(R Z7738 u28 28),Z811⟩,⟨Z1788,Z5438,Z1788,Z1788⟩,⟨(R u126 Z2816 126),Z5846,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3733,(R (R Z6775 u44 44) u68 68),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4014 u76 76) u107 107),Z6973,(R u1 Z41 1)⟩,⟨Z1106,(R (R (R Z4857 u38 38) u76 76) u102 102),Z1106,Z1106⟩,⟨(R u121 Z2117 121),(R (R Z5553 u93 93) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6182,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4330,Z7164,(R u7 Z335 7)⟩,⟨Z1352,(R (R Z5011 u38 38) u102 102),Z1352,Z1352⟩,⟨(R (R Z2396 u102 102) u109 109),(R (R Z5672 u107 107) u109 109),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3376,Z6428,Z3376,Z3376⟩⟩,⟨⟨Z615,(R (R Z4515 u38 38) u102 102),(R Z7548 u44 44),Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5262 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2625,(R Z5766 u109 109),Z2625,Z2625⟩,⟨Z3579,(R Z6638 u44 44),Z3579,Z3579⟩⟩,⟨⟨Z864,Z4706,(R (R Z7763 u28 28) u44 44),Z864⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5457 u38 38) u102 102),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2869,(R Z5966 u68 68),Z2869,Z2869⟩,⟨Z3780,(R Z6822 u68 68),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4067 u93 93),Z7040,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z4882 u76 76) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z5579 u93 93),Z2180,Z2180⟩,⟨(R u126 Z3198 126),(R Z6218 u44 44),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4371 u93 93),Z7224,(R u1 Z404 1)⟩,⟨Z1385,Z5040,Z1385,Z1385⟩,⟨(R (R Z2451 u79 79) u109 109),Z5693,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3427,Z6472,Z3427,Z3427⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4546 u38 38) u102 102),(R Z7594 u28 28),(R (R Z678 u16 16) u30 30)⟩,⟨(R u65 Z1689 65),(R Z5287 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R (R Z5794 u107 107) u109 109),Z2651,Z2651⟩,⟨Z3620,(R Z6719 u68 68),Z3620,Z3620⟩⟩,⟨⟨Z917,(R Z4771 u76 76),(R Z7829 u44 44),Z917⟩,⟨(R Z1895 u38 38),(R Z5481 u109 109),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2942 57),(R Z6004 u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3825,(R (R Z6852 u44 44) u68 68),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3878,Z6887,(R u1 Z11 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R (R Z4815 u38 38) u76 76) u93 93) u102 102),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R (R Z5513 u93 93) u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),(R Z6062 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,Z4196,Z7092,Z268⟩,⟨Z1182,(R Z4958 u109 109),Z1182,Z1182⟩,⟨Z2285,(R Z5613 u117 117),Z2285,Z2285⟩,⟨(R Z3258 u128 128),Z6354,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z484,(R Z4418 u93 93),(R Z7316 u44 44),Z484⟩,⟨(R Z1470 u30 30),(R (R Z5227 u93 93) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2507,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z2507,Z2507⟩,⟨Z3505,(R Z6542 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R Z4603 u107 107),(R (R Z7693 u28 28) u44 44),(R u7 Z722 7)⟩,⟨(R Z1760 u102 102),(R (R Z5422 u93 93) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2732,(R (R Z5824 u109 109) u117 117),Z2732,Z2732⟩,⟨Z3690,(R Z6751 u68 68),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3984 u76 76),Z6911,(R u65 Z28 65)⟩,⟨Z1082,(R (R (R Z4838 u38 38) u76 76) u102 102),Z1082,Z1082⟩,⟨(R u120 Z2073 120),(R (R (R (R Z5534 u38 38) u93 93) u102 102) u109 109),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3034 57),Z6128,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4239 u117 117),(R Z7132 u28 28),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4996,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2320,Z5652,Z2320,Z2320⟩,⟨Z3333,Z6392,Z3333,Z3333⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4470 u38 38) u102 102),(R Z7512 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1578,Z5248,Z1578,Z1578⟩,⟨(R (R Z2582 u52 52) u58 58),(R (R (R Z5743 u38 38) u102 102) u117 117),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3534,(R Z6588 u44 44),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z825 1),Z4654,(R Z7743 u28 28),(R u1 Z825 1)⟩,⟨(R Z1813 u107 107),(R (R Z5443 u38 38) u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2838,Z5856,Z2838,Z2838⟩,⟨Z3741,(R Z6799 u68 68),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4023 u76 76),Z6979,(R u1 Z45 1)⟩,⟨Z1114,(R Z4862 u76 76),Z1114,Z1114⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z5559 u93 93) u109 109),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R Z3120 u128 128),Z6190,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4336 u107 107),Z7176,(R u7 Z341 7)⟩,⟨Z1360,(R Z5017 u117 117),Z1360,Z1360⟩,⟨Z2407,(R (R Z5676 u107 107) u117 117),Z2407,Z2407⟩,⟨Z3384,(R Z6436 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z625,(R (R (R Z4520 u38 38) u102 102) u107 107),(R Z7561 u44 44),Z625⟩,⟨Z1637,(R (R Z5267 u38 38) u102 102),Z1637,Z1637⟩,⟨(R Z2634 u52 52),Z5773,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3594,Z6656,Z3594,Z3594⟩⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z4716 u117 117),(R Z7787 u44 44),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1849,(R (R Z5463 u38 38) u102 102),Z1849,Z1849⟩,⟨(R u120 Z2908 120),(R Z5978 u68 68),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3786,(R Z6832 u68 68),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4079 u38 38) u102 102),Z7044,(R u20 Z155 20)⟩,⟨(R u7 Z1141 7),(R Z4889 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,(R Z5586 u93 93),Z2187,Z2187⟩,⟨(R u126 Z3206 126),Z6240,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4379 u38 38) u93 93) u102 102),Z7235,(R u65 Z421 65)⟩,⟨Z1389,Z5056,Z1389,Z1389⟩,⟨Z2456,Z5700,Z2456,Z2456⟩,⟨Z3437,Z6492,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4552 u38 38) u102 102),(R Z7608 u44 44),(R u80 Z682 80)⟩,⟨(R u65 Z1698 65),Z5293,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z5800 u107 107),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3641,(R Z6725 u68 68),Z3641,Z3641⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z4775 u76 76) u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5487 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2946 57),(R (R Z6014 u44 44) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3840,(R Z6860 u68 68),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3882,(R Z6891 u28 28),(R u1 Z15 1)⟩,⟨Z1038,(R (R Z4821 u76 76) u93 93),Z1038,Z1038⟩,⟨(R u71 Z2021 71),(R Z5519 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6076,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,(R (R Z4211 u38 38) u102 102),Z7102,Z294⟩,⟨(R u20 Z1199 20),(R (R Z4970 u93 93) u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5623 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3263,(R Z6362 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4427 u38 38) u102 102),Z7337,(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1542 126),(R Z5233 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),(R (R (R Z5726 u38 38) u102 102) u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,(R Z6552 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u80 Z799 80),(R Z4619 u107 107),(R Z7708 u44 44),(R u80 Z799 80)⟩,⟨(R Z1764 u102 102),(R (R Z5427 u93 93) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2741,(R Z5830 u109 109),Z2741,Z2741⟩,⟨Z3708,(R Z6757 u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3996 u76 76) u93 93),Z6926,(R u65 Z32 65)⟩,⟨Z1092,(R Z4847 u76 76),Z1092,Z1092⟩,⟨Z2083,(R (R (R (R Z5538 u38 38) u93 93) u102 102) u117 117),Z2083,Z2083⟩,⟨(R u121 Z3055 121),Z6144,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4252,(R Z7141 u44 44),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R (R Z5002 u38 38) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2354 62),(R (R Z5656 u38 38) u102 102),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,Z6408,Z3351,Z3351⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R Z4482 u109 109),(R Z7522 u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z1588,Z5252,Z1588,Z1588⟩,⟨(R u116 Z2589 116),(R (R (R Z5749 u38 38) u102 102) u117 117),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3564,Z6606,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),Z4670,(R Z7749 u28 28),(R u65 Z845 65)⟩,⟨(R Z1817 u107 107),Z5448,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2850 u56 56),(R Z5865 u117 117),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3758,(R (R Z6808 u28 28) u68 68),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4030 u76 76),(R Z6996 u28 28),(R u65 Z69 65)⟩,⟨Z1121,(R (R (R Z4868 u76 76) u107 107) u109 109),Z1121,Z1121⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R Z5564 u93 93) u109 109),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6198,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),Z4344,Z7204,(R u71 Z364 71)⟩,⟨Z1368,(R Z5027 u107 107),Z1368,Z1368⟩,⟨Z2415,(R Z5681 u109 109),Z2415,Z2415⟩,⟨Z3390,Z6448,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z4526 u38 38) u102 102),Z7581,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u80 Z1644 80),(R (R Z5277 u107 107) u109 109),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2640 116),Z5782,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3610,(R Z6674 u44 44),Z3610,Z3610⟩⟩,⟨⟨Z897,(R (R Z4737 u76 76) u93 93),Z7800,Z897⟩,⟨(R u116 Z1856 116),Z5472,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z5988 u68 68),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3801,(R (R Z6840 u28 28) u68 68),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4084,Z7055,(R u20 Z161 20)⟩,⟨(R u7 Z1148 7),(R Z4897 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2204,(R Z5594 u117 117),Z2204,Z2204⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6254 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4387 u93 93) u107 107),(R Z7250 u28 28),(R u65 Z428 65)⟩,⟨Z1393,(R (R Z5211 u38 38) u102 102),Z1393,Z1393⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z5708 u38 38) u102 102) u107 107),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3445,Z6508,Z3445,Z3445⟩⟩,⟨⟨Z687,(R Z4558 u109 109),(R Z7623 u44 44),Z687⟩,⟨(R u65 Z1704 65),(R Z5299 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z5806 u107 107),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3647,(R Z6734 u68 68),Z3647,Z3647⟩⟩,⟨⟨Z961,(R (R Z4780 u76 76) u117 117),Z961,Z961⟩,⟨(R u7 Z1984 7),Z5492,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),(R Z6028 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3860,(R (R Z6865 u44 44) u68 68),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,Z6895,(R u65 Z19 65)⟩,⟨Z1049,(R (R (R Z4827 u38 38) u76 76) u102 102),Z1049,Z1049⟩,⟨Z2030,(R Z5525 u93 93),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6092,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4218 u107 107),(R Z7114 u44 44),(R Z298 u102 102)⟩,⟨(R u120 Z1217 120),(R Z4977 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2299,(R (R Z5628 u109 109) u117 117),Z2299,Z2299⟩,⟨Z3320,Z6370,Z3320,Z3320⟩⟩,⟨⟨Z497,(R Z4439 u109 109),(R (R Z7358 u28 28) u44 44),Z497⟩,⟨Z1554,(R Z5238 u107 107),Z1554,Z1554⟩,⟨(R u121 Z2541 121),(R (R (R Z5731 u38 38) u102 102) u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3521,(R Z6560 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R Z4630 u109 109),(R Z7727 u44 44),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1773,(R (R Z5432 u38 38) u102 102),Z1773,Z1773⟩,⟨(R u62 Z2781 62),(R Z5837 u109 109),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3715,(R Z6766 u68 68),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4008 u38 38) u76 76) u102 102),(R Z6961 u28 28),(R u1 Z37 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z4852 u38 38) u76 76) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2097 57),(R (R Z5547 u93 93) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,Z6168,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),Z4318,Z7153,(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5006 u38 38) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2367 62),(R (R Z5661 u38 38) u102 102),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,Z6418,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4494,(R (R Z7527 u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1603 u79 79) u93 93),(R (R Z5258 u38 38) u102 102),(R (R Z1603 u79 79) u93 93),(R (R Z1603 u79 79) u93 93)⟩,⟨(R u116 Z2599 116),(R Z5759 u107 107),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3570,Z6628,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z853 65),Z4686,(R (R Z7755 u28 28) u44 44),(R u65 Z853 65)⟩,⟨Z1825,Z5453,Z1825,Z1825⟩,⟨(R u120 Z2858 120),(R Z5960 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3763,(R (R Z6814 u44 44) u68 68),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R Z4046 u76 76),Z7024,Z88⟩,⟨Z1126,(R (R Z4875 u76 76) u107 107),Z1126,Z1126⟩,⟨Z2171,(R Z5572 u93 93),Z2171,Z2171⟩,⟨(R u62 Z3182 62),Z6208,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z387,(R Z4356 u117 117),(R Z7217 u28 28),Z387⟩,⟨Z1375,(R (R Z5032 u109 109) u117 117),Z1375,Z1375⟩,⟨Z2427,(R Z5686 u109 109),Z2427,Z2427⟩,⟨Z3417,(R Z6456 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4535 u38 38) u102 102),(R Z7590 u28 28),(R (R Z673 u16 16) u30 30)⟩,⟨Z1659,(R Z5283 u107 107),Z1659,Z1659⟩,⟨(R u116 Z2645 116),(R (R Z5789 u107 107) u109 109),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3615,(R Z6698 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R Z913 u84 84),(R Z4745 u76 76),(R Z7814 u44 44),(R Z913 u84 84)⟩,⟨Z1871,(R Z5476 u107 107),Z1871,Z1871⟩,⟨(R u57 Z2938 57),(R Z5996 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3818,(R (R (R Z6844 u28 28) u44 44) u68 68),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4092 u109 109),Z7084,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z4925,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2209,(R (R (R Z5599 u38 38) u102 102) u107 107),Z2209,Z2209⟩,⟨(R Z3232 u64 64),Z6268,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z440,(R (R Z4392 u93 93) u109 109),(R Z7261 u44 44),Z440⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5217,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2485,(R (R Z5712 u38 38) u102 102),Z2485,Z2485⟩,⟨Z3451,(R Z6518 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z692 80),Z4586,(R (R Z7648 u28 28) u44 44),(R u80 Z692 80)⟩,⟨(R Z1734 u38 38),Z5306,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2706 116),(R (R Z5812 u107 107) u117 117),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3656,(R Z6739 u68 68),Z3656,Z3656⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z4804 u76 76) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1992 7),Z5502,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),Z6040,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3864,(R (R Z6874 u44 44) u68 68),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R Z6882 u68 68),(R u1 Z5 1)⟩,⟨(R u20 Z982 20),(R Z4811 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u71 Z2007 71),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),Z6056,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4104,Z7089,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z4954,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2279,(R (R Z5606 u38 38) u102 102),Z2279,Z2279⟩,⟨Z3255,Z6292,Z3255,Z3255⟩⟩,⟨⟨(R u26 Z459 26),(R Z4414 u93 93),(R Z7283 u44 44),(R u26 Z459 26)⟩,⟨Z1461,(R Z5223 u93 93),Z1461,Z1461⟩,⟨(R u80 Z2495 80),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3500,(R Z6536 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R Z4595 u107 107),(R Z7689 u28 28),(R u7 Z716 7)⟩,⟨Z1753,(R Z5419 u93 93),Z1753,Z1753⟩,⟨Z2723,(R Z5821 u109 109),Z2723,Z2723⟩,⟨Z3668,(R Z6745 u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3975 u76 76),Z6903,(R u65 Z25 65)⟩,⟨Z1076,(R Z4833 u76 76),Z1076,Z1076⟩,⟨(R Z2055 u56 56),(R Z5531 u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3031 57),Z6116,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4227,(R Z7129 u28 28),(R u7 Z309 7)⟩,⟨(R Z1229 u84 84),Z4986,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2316,Z5646,Z2316,Z2316⟩,⟨Z3325,Z6384,Z3325,Z3325⟩⟩,⟨⟨Z519,Z4462,(R Z7497 u44 44),Z519⟩,⟨Z1568,(R Z5243 u117 117),Z1568,Z1568⟩,⟨Z2560,(R (R (R Z5739 u38 38) u102 102) u117 117),Z2560,Z2560⟩,⟨Z3528,Z6580,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),(R Z4647 u109 109),(R Z7740 u28 28),(R u1 Z814 1)⟩,⟨Z1790,(R Z5439 u117 117),Z1790,Z1790⟩,⟨Z2825,(R Z5848 u117 117),Z2825,Z2825⟩,⟨Z3735,(R Z6794 u68 68),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4018 u76 76) u109 109),Z6975,(R u1 Z42 1)⟩,⟨Z1108,(R (R (R Z4858 u38 38) u76 76) u102 102),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3105 116),Z6183,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4332,(R Z7167 u44 44),(R u7 Z337 7)⟩,⟨Z1353,(R Z5013 u109 109),Z1353,Z1353⟩,⟨Z2401,(R Z5673 u107 107),Z2401,Z2401⟩,⟨Z3378,Z6430,Z3378,Z3378⟩⟩,⟨⟨Z620,(R (R Z4516 u38 38) u102 102),Z7549,Z620⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5263 u38 38) u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2629,(R Z5767 u109 109),Z2629,Z2629⟩,⟨Z3589,Z6644,Z3589,Z3589⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z4707,(R (R Z7765 u28 28) u44 44),(R u26 (R u20 Z866 20) 26)⟩,⟨Z1845,(R (R Z5458 u38 38) u102 102),Z1845,Z1845⟩,⟨(R Z2877 u117 117),(R Z5968 u68 68),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3782,(R (R Z6825 u44 44) u68 68),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4068 u93 93),Z7041,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4883 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,(R Z5580 u93 93),Z2183,Z2183⟩,⟨(R u126 Z3199 126),Z6222,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4374 u93 93),Z7227,(R u1 Z405 1)⟩,⟨Z1386,(R Z5043 u117 117),Z1386,Z1386⟩,⟨(R (R Z2452 u79 79) u107 107),(R Z5694 u117 117),(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3430,Z6476,Z3430,Z3430⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4547 u38 38) u102 102),(R Z7596 u28 28),(R u80 Z679 80)⟩,⟨(R u65 Z1692 65),(R (R Z5288 u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,(R (R Z5795 u107 107) u109 109),Z2656,Z2656⟩,⟨Z3632,(R Z6720 u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u20 Z919 20),(R Z4772 u76 76),(R Z7843 u44 44),(R u20 Z919 20)⟩,⟨Z1897,(R Z5482 u109 109),Z1897,Z1897⟩,⟨(R u57 Z2943 57),(R Z6008 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3830,(R Z6857 u68 68),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,Z6888,(R u1 Z12 1)⟩,⟨Z1023,(R (R Z4816 u76 76) u93 93),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z5515 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),(R Z6064 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4199 u93 93),Z7096,(R Z269 u38 38)⟩,⟨(R u20 Z1183 20),Z4959,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2289 u107 107),Z5616,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R Z3259 u128 128),Z6356,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4419 u93 93),(R Z7322 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),(R Z5229 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2509 57),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3508,(R Z6544 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z723 7),(R Z4614 u107 107),(R Z7696 u28 28),(R u7 Z723 7)⟩,⟨(R Z1761 u102 102),(R (R Z5423 u93 93) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2735,(R Z5826 u109 109),Z2735,Z2735⟩,⟨Z3691,(R Z6753 u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3990 u76 76),Z6920,(R u65 Z29 65)⟩,⟨Z1086,(R (R Z4841 u76 76) u109 109),Z1086,Z1086⟩,⟨(R u120 Z2075 120),(R (R (R Z5535 u38 38) u93 93) u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3045 121),(R Z6130 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4240 u117 117),(R (R Z7133 u28 28) u44 44),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4997,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2321,(R (R Z5653 u38 38) u102 102),Z2321,Z2321⟩,⟨Z3337,Z6400,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R Z4472 u38 38) u102 102),Z7515,(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1579,(R Z5249 u107 107),Z1579,Z1579⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z5745 u38 38) u102 102),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3546,Z6592,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z827 1),(R Z4658 u117 117),(R (R Z7744 u28 28) u44 44),(R u1 Z827 1)⟩,⟨Z1814,(R Z5445 u107 107),Z1814,Z1814⟩,⟨Z2839,(R Z5858 u117 117),Z2839,Z2839⟩,⟨Z3754,(R (R Z6802 u44 44) u68 68),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4026 u76 76),Z6981,(R u65 Z66 65)⟩,⟨Z1116,(R Z4863 u76 76),Z1116,Z1116⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z5560 u93 93) u109 109),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨Z3124,Z6192,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z344 7),(R Z4338 u109 109),(R Z7178 u28 28),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5019,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2408,(R Z5678 u107 107),Z2408,Z2408⟩,⟨Z3385,Z6438,Z3385,Z3385⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R (R Z4522 u38 38) u102 102) u109 109),(R Z7563 u44 44),(R (R Z647 u79 79) u109 109)⟩,⟨(R u80 Z1638 80),(R Z5269 u109 109),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2635 u52 52),(R Z5775 u117 117),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3595,(R Z6660 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u26 Z881 26),(R Z4718 u117 117),(R Z7791 u44 44),(R u26 Z881 26)⟩,⟨(R u116 Z1850 116),(R Z5464 u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z5980 u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3787,(R Z6834 u68 68),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4080 u38 38) u102 102),Z7047,(R u20 Z158 20)⟩,⟨(R u7 Z1143 7),(R Z4892 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,(R (R Z5587 u38 38) u102 102),Z2188,Z2188⟩,⟨(R u126 Z3207 126),Z6244,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4380 u38 38) u93 93) u102 102),(R Z7238 u28 28),(R u65 Z422 65)⟩,⟨Z1390,(R Z5208 u93 93),Z1390,Z1390⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5703 u117 117),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3439,(R Z6496 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z683,(R Z4554 u107 107),Z7613,Z683⟩,⟨(R u65 Z1700 65),Z5296,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2694 116),(R Z5801 u107 107),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3642,(R Z6726 u68 68),Z3642,Z3642⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4776 u76 76) u109 109),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5488,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),(R (R Z6016 u44 44) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3854,(R Z6862 u68 68),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,Z6892,(R u1 Z16 1)⟩,⟨Z1044,(R (R (R Z4822 u76 76) u93 93) u117 117),Z1044,Z1044⟩,⟨(R u71 Z2022 71),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6080,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4212 u38 38) u102 102),(R Z7103 u44 44),(R Z295 u102 102)⟩,⟨(R Z1206 u56 56),(R (R Z4971 u93 93) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5625 u109 109),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3317,(R Z6364 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z491 u90 90),Z4430,(R Z7354 u28 28),(R Z491 u90 90)⟩,⟨(R u126 Z1546 126),(R Z5234 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2521 57),(R (R (R Z5727 u38 38) u102 102) u109 109),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3515,(R (R Z6554 u28 28) u44 44),Z3515,Z3515⟩⟩,⟨⟨(R u80 Z800 80),(R Z4623 u109 109),Z7713,(R u80 Z800 80)⟩,⟨Z1765,(R Z5429 u93 93),Z1765,Z1765⟩,⟨Z2744,(R Z5831 u109 109),Z2744,Z2744⟩,⟨Z3710,(R Z6759 u68 68),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4002 u76 76),Z6929,(R u65 Z33 65)⟩,⟨Z1095,(R (R (R Z4849 u38 38) u76 76) u102 102),Z1095,Z1095⟩,⟨(R u57 Z2086 57),(R (R (R Z5540 u38 38) u93 93) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3057 121),Z6148,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4314 u93 93),Z7145,(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2358 62),(R (R Z5657 u38 38) u102 102),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3352,(R Z6410 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4486,(R Z7523 u28 28),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1597,(R Z5254 u117 117),Z1597,Z1597⟩,⟨(R u116 Z2590 116),(R (R Z5752 u38 38) u102 102),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3566,Z6610,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),Z4671,(R (R Z7750 u28 28) u44 44),(R u65 Z847 65)⟩,⟨Z1818,Z5449,Z1818,Z1818⟩,⟨Z2851,(R Z5871 u117 117),Z2851,Z2851⟩,⟨Z3759,(R Z6810 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u76 76),(R (R Z6997 u28 28) u44 44),(R u65 Z70 65)⟩,⟨Z1123,(R (R Z4869 u76 76) u107 107),Z1123,Z1123⟩,⟨Z2163,(R (R Z5565 u93 93) u109 109),Z2163,Z2163⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6200,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4346,(R Z7205 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1369,(R Z5029 u109 109),Z1369,Z1369⟩,⟨Z2417,(R Z5682 u109 109),Z2417,Z2417⟩,⟨Z3412,Z6450,Z3412,Z3412⟩⟩,⟨⟨Z652,(R (R Z4528 u38 38) u102 102),(R Z7584 u44 44),Z652⟩,⟨(R u80 Z1646 80),(R Z5278 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 Z2642 116),(R Z5784 u117 117),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3611,Z6680,Z3611,Z3611⟩⟩,⟨⟨Z909,(R (R (R Z4740 u38 38) u76 76) u102 102),(R Z7808 u44 44),Z909⟩,⟨(R u116 Z1858 116),(R (R Z5473 u107 107) u109 109),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z5990 u28 28) u68 68),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3805,(R (R Z6841 u28 28) u68 68),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z163,(R Z4087 u107 107),(R Z7058 u28 28),Z163⟩,⟨(R u7 Z1149 7),(R (R Z4899 u76 76) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2206,Z5596,Z2206,Z2206⟩,⟨Z3211,(R Z6256 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4388 u93 93) u107 107),(R Z7252 u28 28),(R u65 Z430 65)⟩,⟨Z1427,Z5212,Z1427,Z1427⟩,⟨Z2481,(R (R (R Z5709 u38 38) u102 102) u109 109),Z2481,Z2481⟩,⟨Z3446,Z6512,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z689 80),(R Z4559 u109 109),(R Z7627 u44 44),(R u80 Z689 80)⟩,⟨Z1712,Z5301,Z1712,Z1712⟩,⟨(R u116 Z2700 116),(R (R Z5807 u107 107) u117 117),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3649,(R Z6735 u68 68),Z3649,Z3649⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4799 u76 76) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1986 7),Z5494,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z6030,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3861,(R Z6866 u68 68),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3895 u76 76),Z6896,(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),(R (R Z4829 u76 76) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2048,(R Z5526 u93 93),Z2048,Z2048⟩,⟨(R u57 Z3021 57),Z6100,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4219 u107 107),(R Z7118 u28 28),(R u7 Z304 7)⟩,⟨Z1222,Z4979,Z1222,Z1222⟩,⟨Z2304,(R Z5639 u117 117),Z2304,Z2304⟩,⟨Z3321,Z6374,Z3321,Z3321⟩⟩,⟨⟨Z500,Z4443,(R Z7359 u28 28),Z500⟩,⟨Z1557,(R Z5239 u109 109),Z1557,Z1557⟩,⟨(R u121 Z2542 121),(R (R Z5732 u38 38) u102 102),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,(R Z6566 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R (R Z4636 u109 109) u117 117),(R Z7734 u28 28),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1779,Z5433,Z1779,Z1779⟩,⟨(R u62 Z2790 62),Z5838,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3716,(R (R Z6769 u28 28) u68 68),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4010 u76 76),Z6965,(R u1 Z38 1)⟩,⟨Z1103,(R (R (R Z4853 u38 38) u76 76) u102 102),Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R Z5549 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6172,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4322,(R Z7154 u44 44),(R u71 Z332 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5007 u38 38) u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2386 126),(R (R Z5662 u38 38) u102 102),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z6422,Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4498 u117 117),(R Z7528 u28 28),Z599⟩,⟨(R Z1604 u79 79),(R (R (R Z5259 u38 38) u102 102) u107 107),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u116 Z2602 116),(R Z5761 u109 109),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3572,Z6632,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),Z4687,(R Z7758 u28 28),(R u65 Z854 65)⟩,⟨Z1831,(R (R Z5454 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u120 Z2859 120),(R Z5962 u68 68),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3775,(R Z6818 u68 68),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4048 u76 76),Z7026,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1127,(R (R Z4876 u76 76) u109 109),Z1127,Z1127⟩,⟨Z2173,(R (R Z5573 u93 93) u117 117),Z2173,Z2173⟩,⟨(R u62 Z3191 62),Z6212,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4362,Z7220,(R u1 Z389 1)⟩,⟨Z1376,(R Z5034 u109 109),Z1376,Z1376⟩,⟨Z2435,Z5687,Z2435,Z2435⟩,⟨Z3422,Z6460,Z3422,Z3422⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4539 u38 38) u102 102) u117 117),(R Z7591 u28 28),(R (R Z675 u16 16) u30 30)⟩,⟨(R u1 Z1663 1),(R Z5284 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2646 116),(R (R Z5790 u107 107) u109 109),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3616,Z6708,Z3616,Z3616⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4746 u76 76),(R Z7823 u44 44),(R (R Z914 u84 84) u90 90)⟩,⟨Z1888,(R (R Z5477 u107 107) u117 117),Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R Z5998 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3821,(R (R Z6845 u28 28) u68 68),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4095,(R Z7085 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z4926 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2210 u44 44),(R (R (R Z5600 u38 38) u102 102) u109 109),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3233 u64 64),Z6272,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4399 u93 93),Z7265,(R u26 Z446 26)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5218 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u80 Z2487 80),(R (R (R Z5713 u38 38) u102 102) u117 117),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3452,Z6522,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z693 80),Z4587,(R Z7674 u44 44),(R u80 Z693 80)⟩,⟨(R Z1735 u38 38),(R Z5308 u117 117),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z5813 u107 107) u117 117),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3658,(R Z6740 u68 68),Z3658,Z3658⟩⟩,⟨⟨Z969,(R (R Z4805 u76 76) u109 109),Z969,Z969⟩,⟨(R u7 Z1993 7),(R Z5504 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z6046,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3866,(R Z6875 u68 68),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,Z6884,(R u1 Z6 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4812 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z5511 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2960 121),Z6058,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4108 u117 117),Z7090,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z4955 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,(R (R Z5607 u38 38) u102 102),Z2280,Z2280⟩,⟨Z3256,Z6350,Z3256,Z3256⟩⟩,⟨⟨Z462,(R Z4415 u93 93),(R Z7287 u44 44),Z462⟩,⟨Z1464,(R (R (R Z5224 u38 38) u93 93) u102 102),Z1464,Z1464⟩,⟨(R u80 Z2498 80),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3501,(R Z6538 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R Z4599 u107 107),(R Z7690 u28 28),(R u7 Z719 7)⟩,⟨Z1758,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1758,Z1758⟩,⟨Z2729,(R Z5822 u109 109),Z2729,Z2729⟩,⟨Z3670,(R Z6748 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3976 u76 76),Z6905,(R u65 Z26 65)⟩,⟨Z1077,(R (R Z4834 u76 76) u117 117),Z1077,Z1077⟩,⟨(R u120 Z2062 120),(R (R (R Z5532 u38 38) u93 93) u102 102),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3032 57),Z6120,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4230,(R Z7130 u28 28),(R u7 Z314 7)⟩,⟨Z1235,(R (R Z4991 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2318,(R Z5648 u117 117),Z2318,Z2318⟩,⟨Z3326,(R Z6386 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4464,Z7498,(R (R Z540 u76 76) u79 79)⟩,⟨Z1569,Z5245,Z1569,Z1569⟩,⟨Z2579,(R (R Z5741 u38 38) u102 102),Z2579,Z2579⟩,⟨Z3530,Z6584,Z3530,Z3530⟩⟩,⟨⟨(R u1 Z817 1),(R Z4648 u109 109),(R Z7741 u28 28),(R u1 Z817 1)⟩,⟨Z1791,Z5441,Z1791,Z1791⟩,⟨Z2836,(R Z5849 u117 117),Z2836,Z2836⟩,⟨Z3737,(R Z6795 u68 68),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4019 u76 76) u109 109),Z6976,(R u1 Z43 1)⟩,⟨Z1112,(R (R Z4859 u76 76) u107 107),Z1112,Z1112⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5557 u93 93) u107 107),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u116 Z3106 116),Z6184,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4334 u107 107),Z7174,(R u7 Z338 7)⟩,⟨Z1358,Z5015,Z1358,Z1358⟩,⟨Z2402,(R Z5674 u107 107),Z2402,Z2402⟩,⟨Z3380,Z6432,Z3380,Z3380⟩⟩,⟨⟨Z621,(R (R (R Z4518 u38 38) u102 102) u107 107),(R Z7553 u44 44),Z621⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5264 u38 38) u102 102) u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2630,Z5768,Z2630,Z2630⟩,⟨Z3591,Z6650,Z3591,Z3591⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z4714 u117 117),(R Z7772 u44 44),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1846,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1846,Z1846⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z5974 u68 68),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3783,(R (R Z6829 u28 28) u68 68),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,Z7042,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4884 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,(R (R Z5582 u93 93) u117 117),Z2185,Z2185⟩,⟨(R u126 Z3204 126),Z6224,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4375 u93 93),(R Z7228 u28 28),(R u65 Z415 65)⟩,⟨Z1387,Z5046,Z1387,Z1387⟩,⟨(R (R (R Z2453 u79 79) u107 107) u109 109),Z5696,(R (R (R Z2453 u79 79) u107 107) u109 109),(R (R (R Z2453 u79 79) u107 107) u109 109)⟩,⟨Z3433,(R Z6478 u44 44),Z3433,Z3433⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4548 u38 38) u102 102),(R Z7601 u44 44),(R u80 Z680 80)⟩,⟨(R u65 Z1694 65),(R Z5291 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R Z5796 u107 107),Z2658,Z2658⟩,⟨Z3633,(R (R Z6721 u28 28) u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u20 Z921 20),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5483 u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u57 Z2944 57),(R Z6010 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3833,(R Z6858 u68 68),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3880,Z6889,(R u1 Z13 1)⟩,⟨Z1027,(R (R (R Z4818 u76 76) u93 93) u109 109),Z1027,Z1027⟩,⟨(R u71 Z2018 71),(R Z5516 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2964 121),Z6068,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4203,(R Z7097 u28 28),(R Z270 u38 38)⟩,⟨(R u20 Z1193 20),(R Z4967 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5617 u107 107) u109 109),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R Z3260 u128 128),Z6358,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4420 u93 93),(R Z7328 u44 44),(R Z488 u76 76)⟩,⟨(R Z1472 u30 30),(R Z5230 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2512 57),(R (R (R Z5724 u38 38) u102 102) u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,(R Z6548 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z725 7),(R Z4615 u107 107),(R Z7701 u44 44),(R u7 Z725 7)⟩,⟨Z1762,(R Z5425 u93 93),Z1762,Z1762⟩,⟨Z2738,(R Z5827 u109 109),Z2738,Z2738⟩,⟨Z3696,(R (R Z6754 u28 28) u68 68),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3992 u76 76),(R Z6922 u28 28),(R u65 Z30 65)⟩,⟨Z1088,(R Z4843 u76 76),Z1088,Z1088⟩,⟨(R u120 Z2076 120),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3046 121),(R Z6132 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4248,(R Z7134 u28 28),(R u71 Z319 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5000,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2348,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2348,Z2348⟩,⟨Z3339,Z6404,Z3339,Z3339⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4474,Z7517,(R (R Z545 u79 79) u107 107)⟩,⟨Z1584,(R Z5250 u109 109),Z1584,Z1584⟩,⟨(R Z2585 u58 58),(R (R Z5746 u38 38) u102 102),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3550,Z6600,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),Z4666,(R Z7745 u28 28),(R u65 Z840 65)⟩,⟨(R Z1815 u107 107),(R Z5446 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2842,(R Z5859 u117 117),Z2842,Z2842⟩,⟨Z3756,(R Z6803 u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4027 u76 76),(R Z6988 u44 44),(R u65 Z67 65)⟩,⟨Z1118,(R Z4866 u76 76),Z1118,Z1118⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5561 u93 93) u109 109),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6194 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4340 u109 109),Z7202,(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1364 u28 28),Z5020,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2412,(R Z5679 u107 107),Z2412,Z2412⟩,⟨Z3386,Z6440,Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z4523 u38 38) u102 102) u109 109),(R Z7568 u28 28),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u80 Z1640 80),Z5271,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2637 u52 52),Z5777,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3596,Z6664,Z3596,Z3596⟩⟩,⟨⟨(R u26 Z882 26),Z4730,(R Z7793 u44 44),(R u26 Z882 26)⟩,⟨(R u116 Z1852 116),(R Z5465 u109 109),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z5984 u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3789,(R (R Z6835 u44 44) u68 68),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z159,Z4082,(R Z7049 u44 44),Z159⟩,⟨(R u7 Z1145 7),(R Z4893 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,(R Z5589 u107 107),Z2200,Z2200⟩,⟨(R u126 Z3208 126),Z6248,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4383 u93 93),(R Z7244 u44 44),(R u65 Z424 65)⟩,⟨Z1391,Z5209,Z1391,Z1391⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R Z5704 u117 117),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3441,Z6500,Z3441,Z3441⟩⟩,⟨⟨Z685,(R Z4555 u107 107),(R Z7614 u44 44),Z685⟩,⟨(R u65 Z1701 65),Z5297,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2695 116),(R Z5802 u107 107),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3644,(R (R Z6727 u44 44) u68 68),Z3644,Z3644⟩⟩,⟨⟨Z943,(R Z4778 u76 76),Z943,Z943⟩,⟨Z1977,Z5489,Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6018 u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3858,(R Z6863 u68 68),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,Z6893,(R u1 Z17 1)⟩,⟨Z1046,(R (R Z4825 u76 76) u93 93),Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R (R Z5523 u93 93) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z6082,Z3018,Z3018⟩⟩,⟨⟨(R Z296 u102 102),Z4215,Z7104,(R Z296 u102 102)⟩,⟨Z1210,(R Z4973 u93 93),Z1210,Z1210⟩,⟨(R Z2294 u76 76),(R Z5626 u109 109),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3318,Z6366,Z3318,Z3318⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4434 u107 107),(R Z7355 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5235,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u57 Z2522 57),(R (R (R (R Z5728 u38 38) u102 102) u109 109) u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3517,(R (R Z6556 u28 28) u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u80 Z804 80),(R Z4624 u109 109),(R Z7714 u44 44),(R u80 Z804 80)⟩,⟨Z1767,(R Z5430 u93 93),Z1767,Z1767⟩,⟨Z2772,(R (R Z5833 u109 109) u117 117),Z2772,Z2772⟩,⟨Z3712,(R (R Z6760 u44 44) u68 68),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4006 u38 38) u76 76) u102 102),Z6931,(R u65 Z34 65)⟩,⟨(R Z1097 u30 30),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2089 57),(R (R (R Z5541 u38 38) u93 93) u102 102),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6152,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4315 u93 93),Z7147,(R u71 Z326 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5004 u38 38) u102 102) u109 109),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u62 Z2360 62),(R (R Z5658 u38 38) u102 102),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,(R Z6412 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4490,(R Z7524 u28 28),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5256,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2596,(R (R Z5753 u107 107) u109 109),Z2596,Z2596⟩,⟨Z3568,(R Z6614 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),Z4672,(R Z7751 u28 28),(R u65 Z849 65)⟩,⟨Z1819,(R Z5450 u117 117),Z1819,Z1819⟩,⟨(R u120 Z2856 120),(R Z5956 u68 68),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3760,(R Z6811 u68 68),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4035 u76 76) u117 117),Z7016,(R u65 Z71 65)⟩,⟨Z1124,(R (R Z4870 u76 76) u107 107),Z1124,Z1124⟩,⟨Z2164,(R Z5566 u93 93),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6202,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4350,Z7210,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1372,(R Z5030 u109 109),Z1372,Z1372⟩,⟨Z2418,(R (R Z5683 u109 109) u117 117),Z2418,Z2418⟩,⟨Z3413,Z6452,Z3413,Z3413⟩⟩,⟨⟨Z657,(R (R Z4531 u38 38) u102 102),(R Z7588 u28 28),Z657⟩,⟨(R u80 Z1649 80),(R Z5279 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2643 116),(R Z5785 u117 117),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3613,Z6688,Z3613,Z3613⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4742 u76 76) u107 107),Z7809,(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1861 116),(R Z5474 u107 107),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z5992 u28 28) u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨Z3806,(R (R Z6842 u28 28) u68 68),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z194,(R Z4088 u107 107),Z7082,Z194⟩,⟨(R u71 Z1158 71),(R (R Z4900 u76 76) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z5597,Z2207,Z2207⟩,⟨Z3230,Z6260,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4390 u93 93) u109 109),(R (R Z7253 u28 28) u44 44),(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5213 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2482,(R (R Z5710 u38 38) u102 102),Z2482,Z2482⟩,⟨Z3447,Z6514,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z690 80),(R Z4560 u109 109),(R Z7639 u44 44),(R u80 Z690 80)⟩,⟨Z1715,Z5302,Z1715,Z1715⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z5809 u107 107),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3651,(R Z6737 u68 68),Z3651,Z3651⟩⟩,⟨⟨(R Z966 u84 84),(R Z4800 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1987 7),Z5498,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2952 121),Z6031,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3862,(R Z6868 u68 68),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3939 u107 107),(R Z6897 u44 44),(R u65 Z21 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z4830 u76 76) u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2052 u38 38),(R Z5527 u93 93),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3022 57),Z6104,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4220 u107 107),Z7121,(R u7 Z305 7)⟩,⟨(R u120 Z1223 120),(R (R Z4980 u38 38) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2308,Z5642,Z2308,Z2308⟩,⟨Z3322,Z6376,Z3322,Z3322⟩⟩,⟨⟨Z503,Z4446,(R Z7379 u44 44),Z503⟩,⟨Z1560,Z5240,Z1560,Z1560⟩,⟨(R u121 Z2547 121),(R (R (R Z5734 u38 38) u102 102) u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3524,(R Z6568 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4643 u109 109),(R Z7736 u28 28),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1782,(R Z5435 u109 109),Z1782,Z1782⟩,⟨(R u126 (R u120 Z2809 120) 126),Z5842,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3719,(R Z6770 u68 68),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4011 u76 76),(R Z6967 u44 44),(R u1 Z39 1)⟩,⟨Z1104,(R (R (R Z4854 u38 38) u76 76) u102 102),Z1104,Z1104⟩,⟨(R u57 Z2100 57),(R Z5550 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6178,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4326 u38 38) u102 102),Z7155,(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5008 u38 38) u102 102) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2390 126),Z5667,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z6424,Z3373,Z3373⟩⟩,⟨⟨Z606,Z4506,(R Z7530 u28 28),Z606⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R (R Z5260 u38 38) u102 102) u109 109),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2611,(R Z5762 u109 109),Z2611,Z2611⟩,⟨Z3574,Z6634,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),Z4690,(R (R Z7759 u28 28) u44 44),(R u65 Z856 65)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R (R Z5455 u38 38) u102 102) u107 107),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u120 Z2860 120),(R Z5963 u68 68),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3776,(R (R Z6819 u28 28) u68 68),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4056,Z7037,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1128,(R (R Z4877 u76 76) u109 109),Z1128,Z1128⟩,⟨Z2175,(R Z5576 u93 93),Z2175,Z2175⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6214,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4366,Z7222,(R u1 Z392 1)⟩,⟨Z1381,Z5036,Z1381,Z1381⟩,⟨(R (R (R Z2449 u79 79) u107 107) u109 109),Z5691,(R (R (R Z2449 u79 79) u107 107) u109 109),(R (R (R Z2449 u79 79) u107 107) u109 109)⟩,⟨Z3424,Z6462,Z3424,Z3424⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R Z4540 u38 38) u102 102) u117 117),(R Z7592 u28 28),(R (R Z676 u16 16) u30 30)⟩,⟨(R u1 Z1666 1),(R Z5285 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2647 116),(R (R Z5791 u107 107) u109 109),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3618,(R Z6713 u68 68),Z3618,Z3618⟩⟩,⟨⟨(R Z915 u90 90),(R Z4749 u76 76),Z7824,(R Z915 u90 90)⟩,⟨(R Z1893 u38 38),(R Z5479 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2940 57),(R Z6000 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3823,(R (R Z6847 u28 28) u68 68),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4096,Z7086,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z4927,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u44 44),(R (R Z5602 u38 38) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3234 u64 64),Z6276,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4402 u93 93),Z7267,(R u26 Z452 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5220,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2489 80),(R (R Z5715 u38 38) u102 102),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3454,Z6524,Z3454,Z3454⟩⟩,⟨⟨Z695,(R (R Z4590 u107 107) u109 109),(R Z7682 u44 44),Z695⟩,⟨Z1740,(R Z5309 u117 117),Z1740,Z1740⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z5816 u107 107),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3661,(R Z6741 u68 68),Z3661,Z3661⟩⟩,⟨⟨(R u20 Z971 20),(R Z4806 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1995 7),(R Z5505 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z6048,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3868,(R Z6877 u68 68),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,Z6885,(R u1 Z7 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4813 u76 76) u93 93),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R (R Z5512 u93 93) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z6060,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,Z4119,(R Z7091 u44 44),Z247⟩,⟨(R u71 Z1175 71),(R Z4957 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2282,Z5611,Z2282,Z2282⟩,⟨Z3257,Z6352,Z3257,Z3257⟩⟩,⟨⟨Z473,(R Z4416 u93 93),Z7291,Z473⟩,⟨(R Z1469 u30 30),(R (R Z5226 u93 93) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2501 u128 128),(R (R (R Z5720 u38 38) u102 102) u107 107),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3503,(R Z6540 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),(R Z4602 u107 107),(R Z7692 u28 28),(R u7 Z720 7)⟩,⟨(R Z1759 u102 102),(R Z5421 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2731,(R Z5823 u109 109),Z2731,Z2731⟩,⟨Z3689,(R Z6750 u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3983 u76 76),Z6906,(R u65 Z27 65)⟩,⟨Z1079,(R Z4837 u76 76),Z1079,Z1079⟩,⟨(R u120 Z2064 120),(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3033 57),Z6124,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4236,(R Z7131 u28 28),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4994 u109 109),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2319,(R Z5649 u117 117),Z2319,Z2319⟩,⟨Z3328,Z6390,Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4466,(R Z7508 u44 44),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1574,(R (R Z5247 u38 38) u102 102),Z1574,Z1574⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z5742 u38 38) u102 102),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3531,(R Z6586 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z823 1),Z4650,(R Z7742 u28 28),(R u1 Z823 1)⟩,⟨Z1797,Z5442,Z1797,Z1797⟩,⟨Z2837,Z5852,Z2837,Z2837⟩,⟨Z3739,(R (R Z6796 u28 28) u68 68),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4020 u76 76) u109 109),(R Z6978 u44 44),(R u1 Z44 1)⟩,⟨Z1113,(R (R Z4860 u76 76) u109 109),Z1113,Z1113⟩,⟨Z2136,(R (R Z5558 u93 93) u107 107),Z2136,Z2136⟩,⟨(R u116 Z3117 116),Z6188,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4335 u107 107),Z7175,(R u7 Z340 7)⟩,⟨Z1359,Z5016,Z1359,Z1359⟩,⟨Z2404,(R Z5675 u107 107),Z2404,Z2404⟩,⟨Z3382,(R Z6434 u44 44),Z3382,Z3382⟩⟩,⟨⟨Z623,(R (R (R Z4519 u38 38) u102 102) u107 107),(R Z7557 u44 44),Z623⟩,⟨(R u80 Z1635 80),(R (R Z5266 u38 38) u102 102),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2632,Z5772,Z2632,Z2632⟩,⟨Z3593,Z6652,Z3593,Z3593⟩⟩,⟨⟨(R u20 Z877 20),(R Z4715 u117 117),(R Z7778 u44 44),(R u20 Z877 20)⟩,⟨(R u116 Z1847 116),(R (R Z5462 u38 38) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2907 120),(R Z5976 u68 68),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3784,(R Z6831 u68 68),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4076,(R Z7043 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4888 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,(R (R Z5583 u93 93) u117 117),Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z6232,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4376 u93 93),(R Z7234 u44 44),(R u65 Z418 65)⟩,⟨Z1388,(R Z5052 u117 117),Z1388,Z1388⟩,⟨Z2454,(R Z5698 u117 117),Z2454,Z2454⟩,⟨Z3434,Z6484,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4550 u38 38) u102 102),Z7605,(R u80 Z681 80)⟩,⟨(R u65 Z1695 65),Z5292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R (R Z5798 u107 107) u117 117),Z2665,Z2665⟩,⟨Z3635,(R Z6724 u68 68),Z3635,Z3635⟩⟩,⟨⟨(R u20 Z922 20),(R Z4774 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5484 u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2945 57),(R Z6012 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3835,(R (R Z6859 u44 44) u68 68),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3881,Z6890,(R u1 Z14 1)⟩,⟨Z1032,(R (R Z4820 u76 76) u93 93),Z1032,Z1032⟩,⟨(R u71 Z2019 71),(R (R Z5517 u93 93) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6070,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,Z4206,Z7100,Z287⟩,⟨(R u20 Z1194 20),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5619 u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R Z3261 u128 128),Z6360,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4422,(R Z7333 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R (R Z5231 u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2515 57),(R (R (R Z5725 u38 38) u102 102) u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3510,(R Z6550 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u80 Z798 80),(R Z4618 u107 107),Z7705,(R u80 Z798 80)⟩,⟨(R Z1763 u102 102),(R Z5426 u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2740,(R (R Z5828 u109 109) u117 117),Z2740,Z2740⟩,⟨Z3707,(R Z6756 u68 68),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3995 u76 76) u93 93),Z6923,(R u65 Z31 65)⟩,⟨Z1089,(R (R Z4845 u76 76) u117 117),Z1089,Z1089⟩,⟨(R Z2078 u102 102),(R (R (R Z5537 u38 38) u93 93) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3048 121),Z6136,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4251,(R Z7136 u28 28),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),Z5001,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2351 62),(R (R (R Z5655 u38 38) u102 102) u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,Z6406,Z3341,Z3341⟩⟩,⟨⟨Z548,(R Z4478 u107 107),(R Z7518 u44 44),Z548⟩,⟨Z1586,Z5251,Z1586,Z1586⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R (R Z5748 u38 38) u102 102) u117 117),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3563,Z6602,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),Z4667,(R Z7748 u28 28),(R u65 Z843 65)⟩,⟨(R Z1816 u107 107),Z5447,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2848 u56 56),(R Z5864 u117 117),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3757,(R Z6807 u68 68),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4028 u76 76),(R Z6994 u28 28),(R u65 Z68 65)⟩,⟨Z1119,(R Z4867 u76 76),Z1119,Z1119⟩,⟨(R Z2161 u58 58),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6196 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4343,Z7203,(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R Z5021 u107 107) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,(R Z5680 u109 109),Z2413,Z2413⟩,⟨Z3388,Z6446,Z3388,Z3388⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z4524 u38 38) u102 102) u109 109),(R Z7578 u28 28),(R (R Z650 u93 93) u109 109)⟩,⟨Z1643,Z5275,Z1643,Z1643⟩,⟨(R Z2638 u52 52),Z5781,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3608,Z6672,Z3608,Z3608⟩⟩,⟨⟨(R u26 Z884 26),(R Z4734 u76 76),(R Z7799 u44 44),(R u26 Z884 26)⟩,⟨Z1855,Z5471,Z1855,Z1855⟩,⟨(R u120 Z2914 120),(R Z5986 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3791,(R (R Z6839 u28 28) u68 68),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4083,Z7054,(R u20 Z160 20)⟩,⟨(R u7 Z1146 7),(R (R Z4894 u76 76) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2202,Z5592,Z2202,Z2202⟩,⟨(R u126 Z3209 126),Z6252,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4384 u93 93),Z7245,(R u65 Z427 65)⟩,⟨Z1392,Z5210,Z1392,Z1392⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z5707,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3443,Z6506,Z3443,Z3443⟩⟩,⟨⟨Z686,(R Z4556 u107 107),Z7615,Z686⟩,⟨(R u65 Z1703 65),Z5298,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z5803 u107 107) u117 117),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3645,(R Z6731 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z958,(R Z4779 u76 76),Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z5490 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),(R Z6020 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3859,(R Z6864 u68 68),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,Z6894,(R u1 Z18 1)⟩,⟨Z1047,(R Z4826 u76 76),Z1047,Z1047⟩,⟨Z2024,(R (R Z5524 u93 93) u109 109),Z2024,Z2024⟩,⟨(R u57 Z3019 57),Z6084,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4216,Z7107,(R Z297 u102 102)⟩,⟨(R u120 Z1212 120),(R Z4974 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2297,(R Z5627 u109 109),Z2297,Z2297⟩,⟨Z3319,Z6368,Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z4435 u107 107),(R Z7357 u28 28),Z493⟩,⟨Z1553,(R (R Z5236 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u121 Z2535 121),(R (R (R Z5730 u38 38) u102 102) u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,(R Z6558 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z4628 u109 109),(R Z7723 u44 44),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1768,Z5431,Z1768,Z1768⟩,⟨(R u62 Z2777 62),(R (R Z5834 u109 109) u117 117),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3713,(R Z6761 u68 68),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4007 u38 38) u76 76) u102 102),(R Z6955 u44 44),(R u1 Z36 1)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z4851 u38 38) u76 76) u102 102) u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2095 57),(R Z5545 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3069 u107 107),Z6160,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4316 u93 93),(R Z7148 u44 44),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5005 u38 38) u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2364 62),(R (R (R Z5659 u38 38) u102 102) u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3355,Z6416,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4492,(R Z7526 u28 28),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1602 u79 79) u93 93),Z5257,(R (R Z1602 u79 79) u93 93),(R (R Z1602 u79 79) u93 93)⟩,⟨(R u116 Z2598 116),(R Z5754 u107 107),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3569,Z6626,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z851 65),Z4674,(R Z7754 u28 28),(R u65 Z851 65)⟩,⟨Z1822,Z5452,Z1822,Z1822⟩,⟨(R u120 Z2857 120),(R Z5958 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3762,(R Z6813 u68 68),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4042 u76 76),(R Z7018 u44 44),(R Z87 u68 68)⟩,⟨Z1125,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1125,Z1125⟩,⟨Z2166,(R Z5570 u93 93),Z2166,Z2166⟩,⟨(R u62 Z3181 62),Z6206,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4354 u117 117),(R Z7211 u44 44),(R u71 Z370 71)⟩,⟨Z1373,(R Z5031 u109 109),Z1373,Z1373⟩,⟨Z2425,(R Z5685 u109 109),Z2425,Z2425⟩,⟨Z3415,(R Z6454 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z661,(R (R Z4534 u38 38) u102 102),(R Z7589 u28 28),Z661⟩,⟨(R Z1654 u128 128),(R Z5280 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2644 116),Z5788,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3614,(R Z6690 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4743 u76 76) u109 109),(R Z7812 u44 44),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1866 u68 68),(R Z5475 u107 107),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z5994 u68 68),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3809,(R (R Z6843 u28 28) u68 68),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4091 u109 109),Z7083,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4903 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2208,(R (R Z5598 u38 38) u102 102),Z2208,Z2208⟩,⟨Z3231,Z6264,Z3231,Z3231⟩⟩,⟨⟨Z436,(R (R Z4391 u93 93) u109 109),(R Z7254 u28 28),Z436⟩,⟨(R (R Z1442 u84 84) u90 90),Z5216,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u80 Z2484 80),(R (R Z5711 u38 38) u102 102),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3449,Z6516,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z691 80),Z4582,(R Z7643 u28 28),(R u80 Z691 80)⟩,⟨Z1726,Z5305,Z1726,Z1726⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z5810 u107 107),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3653,(R (R Z6738 u28 28) u68 68),Z3653,Z3653⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z4802 u38 38) u76 76) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1990 7),Z5501,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),Z6032,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3863,(R (R Z6870 u44 44) u68 68),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,Z6898,(R u65 Z22 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4831 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5528 u93 93) u117 117),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3029 57),Z6108,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4223 u109 109),(R Z7124 u44 44),(R u7 Z306 7)⟩,⟨(R u120 Z1224 120),(R Z4982 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2310,(R Z5643 u117 117),Z2310,Z2310⟩,⟨Z3323,Z6380,Z3323,Z3323⟩⟩,⟨⟨Z514,Z4450,(R Z7491 u28 28),Z514⟩,⟨Z1564,Z5241,Z1564,Z1564⟩,⟨(R u121 Z2548 121),(R (R Z5736 u38 38) u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3525,Z6572,Z3525,Z3525⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R Z4645 u109 109),(R (R Z7737 u28 28) u44 44),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1787,Z5437,Z1787,Z1787⟩,⟨(R u126 (R u120 Z2813 120) 126),Z5845,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3722,(R Z6772 u68 68),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u76 76),(R Z6972 u28 28),(R u1 Z40 1)⟩,⟨Z1105,(R (R (R (R Z4855 u38 38) u76 76) u102 102) u117 117),Z1105,Z1105⟩,⟨(R u57 Z2102 57),(R (R (R Z5551 u93 93) u107 107) u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6180,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4328 u38 38) u102 102),(R Z7163 u44 44),Z334⟩,⟨Z1341,(R (R Z5010 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u126 Z2393 126),Z5670,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3375,Z6426,Z3375,Z3375⟩⟩,⟨⟨Z609,Z4510,(R Z7535 u44 44),Z609⟩,⟨Z1606,(R (R Z5261 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2613,(R (R Z5764 u109 109) u117 117),Z2613,Z2613⟩,⟨Z3575,Z6636,Z3575,Z3575⟩⟩,⟨⟨Z859,Z4702,(R Z7760 u28 28),Z859⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R (R Z5456 u38 38) u102 102) u109 109),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2868,(R Z5964 u68 68),Z2868,Z2868⟩,⟨Z3778,(R Z6821 u68 68),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4064,Z7039,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R (R Z4879 u76 76) u109 109) u117 117),Z1129,Z1129⟩,⟨Z2177,(R (R Z5577 u93 93) u117 117),Z2177,Z2177⟩,⟨(R u126 Z3197 126),Z6216,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4370 u93 93),(R Z7223 u44 44),(R u1 Z398 1)⟩,⟨Z1384,Z5037,Z1384,Z1384⟩,⟨(R (R (R Z2450 u79 79) u107 107) u109 109),Z5692,(R (R (R Z2450 u79 79) u107 107) u109 109),(R (R (R Z2450 u79 79) u107 107) u109 109)⟩,⟨Z3425,Z6468,Z3425,Z3425⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4545 u38 38) u102 102),(R (R Z7593 u28 28) u44 44),(R Z677 u30 30)⟩,⟨(R u1 Z1672 1),(R Z5286 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2649 116),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3619,(R Z6717 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4750 u76 76),(R Z7827 u44 44),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),(R Z5480 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2941 57),(R Z6002 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3824,(R Z6849 u68 68),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4100,Z7087,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),Z4931,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u44 44),(R (R Z5603 u38 38) u102 102),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3235 u64 64),(R Z6280 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z453,(R (R Z4406 u93 93) u117 117),Z7273,Z453⟩,⟨Z1458,Z5221,Z1458,Z1458⟩,⟨Z2491,(R (R Z5716 u38 38) u102 102),Z2491,Z2491⟩,⟨Z3456,Z6532,Z3456,Z3456⟩⟩,⟨⟨Z696,(R (R Z4592 u107 107) u109 109),(R Z7684 u44 44),Z696⟩,⟨Z1746,Z5312,Z1746,Z1746⟩,⟨Z2720,(R Z5817 u109 109),Z2720,Z2720⟩,⟨Z3663,(R Z6743 u68 68),Z3663,Z3663⟩⟩,⟨⟨(R u20 Z973 20),(R Z4807 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1996 7),Z5508,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z6052,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3873,(R (R Z6878 u44 44) u68 68),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37763 ok37763)
