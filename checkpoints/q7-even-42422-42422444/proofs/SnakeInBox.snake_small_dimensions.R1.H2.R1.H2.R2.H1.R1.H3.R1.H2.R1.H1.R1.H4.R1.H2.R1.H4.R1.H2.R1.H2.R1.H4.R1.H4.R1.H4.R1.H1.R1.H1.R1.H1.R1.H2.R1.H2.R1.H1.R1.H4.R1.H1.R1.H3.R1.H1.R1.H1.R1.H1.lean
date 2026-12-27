import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36052 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119856096297014) (lf 882809985267433534) (lf 57349)) (node (lf 15100813469) (lf 123152416636980) (lf 15100813469) (lf 15100813469)) (node (lf 58829979623499) (lf 1130531060154433562) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108541542600) (lf 936825694213242892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 352267) (lf 1117015860944044043) (lf 352267) (lf 352267)) (node (lf 837765199679471754) (lf 1008908577555349562) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523156041) (lf 138003608961118) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147447) (lf 101165136805910) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 9150485866255372320796) (lf 1204243) (lf 1204243)) (node (lf 531458844581576726) (lf 7822338331533634011208) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 52232909840411) (lf 7010510420318724866056) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 909815091565248544) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 8486457131592242069548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 1130488177992351752) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459523) (lf 7674512144379207122956) (lf 7181459523) (lf 7181459523)) (node (lf 3244383) (lf 855780697632653354) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1138823) (lf 1035930178205564986) (lf 8781650082664010203198) (lf 1138823)) (node (lf 11476983971) (lf 109955995140150) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 138000521789476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960551) (lf 6051252713483388846100) (lf 7449960551) (lf 7449960551))) (node (node (lf 112710479093893) (lf 8264916049926136627228) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915728511117) (lf 8265096210403906191418) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322158224) (lf 16845045830) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315284712) (lf 7674566195271317061658) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29139004465171) (lf 8486511165991677591580) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150620029082) (lf 9150611991234194735176) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305051) (lf 855785093397463048) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 855785095276511268) (lf 3277079) (lf 3277079))) (node (node (lf 17594132414484) (lf 4295409716) (lf 17594132414484) (lf 17594132414484)) (node (lf 125907571875973) (lf 1130531058946473992) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474425509) (lf 7674539165976971395084) (lf 128108474425509) (lf 128108474425509)) (node (lf 918820090991050763) (lf 122058140155998) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1409392645) (lf 126453166161984) (lf 1044949469739221062) (lf 1409392645)) (node (lf 125905692565637) (lf 954875276826345526) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301381) (lf 1130517866820010022) (lf 121510062301381) (lf 121510062301381)) (node (lf 901224) (lf 936845489449074708) (lf 901224) (lf 901224))) (node (node (lf 1187975) (lf 918820090991263772) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 1026930672914726976) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 5903588682303826657288) (lf 14698569875) (lf 14698569875)) (node (lf 2007229) (lf 7674701303260138422298) (lf 2007229) (lf 2007229))) (node (node (lf 1237015) (lf 1116987273641361452) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 8265123246295321624660) (lf 4228341807) (lf 4228341807)) (node (lf 15101321423) (lf 7674728314962298044424) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 828755801064947750) (lf 3244331) (lf 3244331))) (node (node (lf 8117414155484147122316) (lf 112155286831156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 1130525561656688652) (lf 1646665) (lf 1646665)) (node (lf 61029808136231) (lf 792724803277864972) (lf 61029808136231) (lf 61029808136231)) (node (lf 954857684640038923) (lf 127555160834118) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 73735) (lf 1026940571136852058) (lf 73735) (lf 73735)) (node (lf 7046750217) (lf 119853881704502) (lf 7046750217) (lf 7046750217)) (node (lf 6376005711) (lf 16845832368) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 8191291198819703324692) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 9150422815860589019164) (lf 2214731789) (lf 2214731789)) (node (lf 11879678096) (lf 1117009263874179136) (lf 11879678096) (lf 11879678096)) (node (lf 16577716375) (lf 7674539163777948139528) (lf 16577716375) (lf 16577716375)) (node (lf 3187075) (lf 1044931881311469600) (lf 3187075) (lf 3187075))) (node (node (lf 12416458889) (lf 1035922479140831276) (lf 12416458889) (lf 12416458889)) (node (lf 5033730115) (lf 1026940568922259546) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 1044909887320686600) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342663) (lf 999900283486847014) (lf 3342663) (lf 3342663))) (node (node (lf 14966595743) (lf 954875276826345524) (lf 14966595743) (lf 14966595743)) (node (lf 57729259970569) (lf 1130514567211335702) (lf 57729259970569) (lf 57729259970569)) (node (lf 860263) (lf 909828289194442764) (lf 860263) (lf 860263)) (node (lf 123154362794036) (lf 107764488126532) (lf 123154362794036) (lf 123154362794036))))) (node (node (node (node (lf 155655) (lf 126452897726518) (lf 104459510792254) (lf 155655)) (node (lf 1335331) (lf 1117019159478976564) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1130496975696117792) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 8781695091172493295628) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1400971) (lf 1117018060974129252) (lf 1400971) (lf 1400971)) (node (lf 3020242956) (lf 1116994970222854202) (lf 3020242956) (lf 3020242956)) (node (lf 5436448785) (lf 1130514569895690302) (lf 5436448785) (lf 5436448785)) (node (lf 16712130791) (lf 882787995034877974) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422773267) (lf 9150503880653881835548) (lf 3422773267) (lf 3422773267)) (node (lf 34638576050203) (lf 9150503904843137646664) (lf 34638576050203) (lf 34638576050203)) (node (lf 51683154018330) (lf 8781397851398063046664) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211535) (lf 8781587015776552484896) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 8486484153190006341676) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926681115941660810297348) (lf 138000521560072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635)) (node (lf 3309923) (lf 855785095679164458) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1204363) (lf 1116994970222804999) (lf 1044942872669372484) (lf 1204363)) (node (lf 15235113123) (lf 123151745286198) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 137999715713060) (lf 42336231399437) (lf 42336231399437)) (node (lf 909359) (lf 7010483405318030360596) (lf 909359) (lf 909359))) (node (node (lf 7526974222789667537028) (lf 85765531271196) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 8265123232001670463546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933443) (lf 1130517869235929162) (lf 5704933443) (lf 5704933443)) (node (lf 2056411) (lf 6272640667264605274138) (lf 2056411) (lf 2056411))) (node (node (lf 10182836931262867980292) (lf 1026906484061798428) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12685107373) (lf 8265096220299510841420) (lf 12685107373) (lf 12685107373)) (node (lf 15101305045) (lf 101164197281800) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 101166076330020) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 119852807667764) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182341) (lf 1130485979237498892) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 6051252709085342334988) (lf 128108474179749) (lf 128108474179749)) (node (lf 85770967531548) (lf 104465416372286) (lf 85770967531548) (lf 85770967531548)))) (node (node (node (lf 4630683653) (lf 136348770959424) (lf 8560226109981379395658) (lf 4630683653)) (node (lf 125355399856260) (lf 1035940071326974006) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306155323533) (lf 1130534359494672422) (lf 130306155323533) (lf 130306155323533)) (node (lf 974947) (lf 936849887495585812) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 1026906483658768412) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 954875276826345536) (lf 11745452199) (lf 11745452199)) (node (lf 48384216547396) (lf 5682263782215928414216) (lf 48384216547396) (lf 48384216547396)) (node (lf 9445858999802391134396) (lf 8560172040397571784730) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10256632915856606773254) (lf 1008900880973873196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819316910) (lf 9150566961834990714964) (lf 12819316910) (lf 12819316910)) (node (lf 1008928926708908190) (lf 936823494653034504) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277119) (lf 101166882275366) (lf 3277119) (lf 3277119))) (node (node (lf 2214846487) (lf 125351036977204) (lf 2214846487) (lf 2214846487)) (node (lf 40136939708425) (lf 138000521658388) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 7010528436916257636364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1008900883859898412) (lf 999913478297469008) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1122439) (lf 1117012562409111559) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 123152416636982) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 138002266718282) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 1044916484390453268) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 981870486714056732) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 119853881704512) (lf 3557187619) (lf 3557187619)) (node (lf 16510501014) (lf 828750301493461000) (lf 16510501014) (lf 16510501014)) (node (lf 3260675) (lf 909828290536620064) (lf 3260675) (lf 3260675))) (node (node (lf 101165808402568) (lf 8043681230626878980140) (lf 101165808402568) (lf 101165808402568)) (node (lf 6644392003) (lf 1117012562409242714) (lf 6644392003) (lf 6644392003)) (node (lf 1153045214564942032) (lf 5534689831825006821388) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260747) (lf 8191210143922015158310) (lf 3260747) (lf 3260747))) (node (node (lf 12819095703) (lf 981901273039798324) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745161) (lf 1130491477735243802) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258185) (lf 855760899712466956) (lf 7047258185) (lf 7047258185)) (node (lf 7113965579) (lf 1071964475802632260) (lf 7113965579) (lf 7113965579))))) (node (node (node (node (lf 548883) (lf 102263641604154) (lf 909831584239665214) (lf 548883)) (node (lf 3422871587) (lf 918836583665713206) (lf 3422871587) (lf 3422871587)) (node (lf 120410416455883) (lf 1130511269347491872) (lf 120410416455883) (lf 120410416455883)) (node (lf 60480320978986) (lf 6125012668180596998164) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 42334217805837) (lf 1117019160485757030) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511147) (lf 8412616119798322495546) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085573325) (lf 1130534361105285182) (lf 123709085573325) (lf 123709085573325)) (node (lf 66528373178456) (lf 8191291199919214952470) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 12013707411) (lf 8486457122796149047324) (lf 12013707411) (lf 12013707411)) (node (lf 34088820228122) (lf 9150539933640156676168) (lf 34088820228122) (lf 34088820228122)) (node (lf 122610245066907) (lf 101166882029576) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 8781397866791225835556) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539944263818) (lf 1008900881645305900) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289283) (lf 1130511267736879112) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 6051225687487578062860) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3219847) (lf 8781505956480817807402) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 116557292929088) (lf 8191291225207982391364) (lf 1597587)) (node (lf 29140078338083) (lf 136347495432246) (lf 29140078338083) (lf 29140078338083)) (node (lf 42336164282380) (lf 1130496976098770982) (lf 42336164282380) (lf 42336164282380)) (node (lf 16040902862) (lf 720657310145576980) (lf 16040902862) (lf 16040902862))) (node (node (lf 139275) (lf 954848888547082268) (lf 139275) (lf 139275)) (node (lf 8707709976289488437388) (lf 8412724206189379584058) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 1130525566220091472) (lf 1745107) (lf 1745107)) (node (lf 2056413) (lf 7453232287984164061210) (lf 2056413) (lf 2056413))) (node (node (lf 10537312403) (lf 1116978477548781596) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 8486484170782192386124) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 855758700689211400) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 8781532974780047196196) (lf 3244321) (lf 3244321))) (node (node (lf 88521223348365) (lf 7113982004) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412670170696942895236) (lf 1130494775330652172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003056068993060733092) (lf 7010483400919983849484) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 1116978478823964700) (lf 1044939578966605886) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 11074084997) (lf 1035940073810214988) (lf 8560289163674697580624) (lf 11074084997)) (node (lf 6912663591) (lf 1008922871206674486) (lf 6912663591) (lf 6912663591)) (node (lf 8117504253868195217548) (lf 1130511270018580522) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811059) (lf 855765298966937620) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 837755296893321244) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1035940071326974016) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 7674512142180183867400) (lf 117112149942421) (lf 117112149942421)) (node (lf 7449862207) (lf 792723705108398112) (lf 7449862207) (lf 7449862207))) (node (node (lf 10134659209) (lf 1116987273641377836) (lf 10134659209) (lf 10134659209)) (node (lf 105015844126878) (lf 9150593983432754987092) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332689952801) (lf 1071931485487415304) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 96768164036646) (lf 3195205) (lf 3195205))) (node (node (lf 4228112411) (lf 918844280247222324) (lf 4228112411) (lf 4228112411)) (node (lf 57730333745223) (lf 1130488178931875862) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846502) (lf 8781415867995595816972) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 94567060553772) (lf 130853695766616) (lf 94567060553772) (lf 94567060553772)))) (node (node (node (lf 4899020805) (lf 1035951068658057312) (lf 4899020805) (lf 4899020805)) (node (lf 90068884532267569981440010) (lf 1117018059967332406) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 138004279984232) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 720658409657204758) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 85769021030428) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 123152416636992) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 8560009900915381501960) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 7674701306558673305632) (lf 3350935) (lf 3350935))) (node (node (lf 50029859676187) (lf 9150485875051465343020) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161633475) (lf 1035951066711900256) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564843680) (lf 6124985642184786214924) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260753) (lf 91265371258918) (lf 3260753) (lf 3260753))) (node (node (lf 1318945) (lf 1117009263874179124) (lf 1318945) (lf 1318945)) (node (lf 128107132035209) (lf 138000521707546) (lf 128107132035209) (lf 128107132035209)) (node (lf 991337) (lf 7674728317161321299980) (lf 991337) (lf 991337)) (node (lf 102263909990454) (lf 130854232637510) (lf 102263909990454) (lf 102263909990454))))) (node (node (node (node (lf 1138821) (lf 981886982408585274) (lf 8781587032269226901566) (lf 1138821)) (node (lf 11208532131) (lf 1026922976333217846) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 1130525562998865952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 7231817312605183361044) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 136348770959466) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 8486421110491804434490) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229322191048) (lf 1130525565414785092) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956300009) (lf 828750302701420570) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013756563) (lf 8486484144393913319452) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1008916274808094792) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 936845488643768328) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326229) (lf 936845490522816548) (lf 3326229) (lf 3326229))) (node (node (lf 18143888236565) (lf 9150611975841031946284) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907840344261) (lf 1130517864806744072) (lf 125907840344261) (lf 125907840344261)) (node (lf 57181383442468) (lf 7010456379322219577356) (lf 57181383442468) (lf 57181383442468)) (node (lf 85771235524636) (lf 107764488994884) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 872488965) (lf 123154362794048) (lf 8560289157077627813956) (lf 872488965)) (node (lf 6778429477) (lf 1026930672914726966) (lf 6778429477) (lf 6778429477)) (node (lf 114912724082829) (lf 1130507971215212582) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 828753600833699860) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647185) (lf 1116978477548339228) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 9150611983537613340730) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 1103512766159634536) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 96767358730266) (lf 2105565) (lf 2105565))) (node (node (lf 14295474325) (lf 954857684640104492) (lf 14295474325) (lf 14295474325)) (node (lf 4362592311) (lf 9150593979034708475980) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 8560145008904202862600) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 8191291207615796346916) (lf 3260711) (lf 3260711))) (node (node (lf 6936696433977169445004) (lf 1008908577555300404) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 1130511268005314572) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 7674566187574735667212) (lf 61029942616135) (lf 61029942616135)) (node (lf 837764092583575563) (lf 1044942877501489220) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 13221601413) (lf 116555346771979) (lf 13221601413) (lf 13221601413)) (node (lf 126455045701766) (lf 1117009263874179126) (lf 126455045701766) (lf 126455045701766)) (node (lf 8707854109071898083468) (lf 138000118513706) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007267) (lf 81369766608916) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 8264979100320919928860) (lf 1695919) (lf 1695919)) (node (lf 11879694508) (lf 1008922871206674496) (lf 11879694508) (lf 11879694508)) (node (lf 1098995421161226388) (lf 675614716802023432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7382745150) (lf 765699903489130528) (lf 7382745150) (lf 7382745150))) (node (node (lf 12416376969) (lf 918828887084367916) (lf 12416376969) (lf 12416376969)) (node (lf 4362584096) (lf 1117009263874359380) (lf 4362584096) (lf 4362584096)) (node (lf 53332622835744) (lf 8191291192222633558024) (lf 53332622835744) (lf 53332622835744)) (node (lf 3211591) (lf 101166210400294) (lf 3211591) (lf 3211591))) (node (node (lf 6375858207) (lf 1026930672914726964) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874309) (lf 1130496975025029142) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273498697) (lf 96766419206156) (lf 57731273498697) (lf 57731273498697)) (node (lf 102263909990452) (lf 909831590682116158) (lf 102263909990452) (lf 102263909990452)))) (node (node (node (lf 900799099506311300) (lf 123152416636939) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 900822184887844922) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 16845832262) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 7674593214670058078230) (lf 2007253) (lf 2007253))) (node (node (lf 11879587985) (lf 8265042150715703230492) (lf 11879587985) (lf 11879587985)) (node (lf 29140413874196) (lf 1117018059967332416) (lf 29140413874196) (lf 29140413874196)) (node (lf 1549304248486494280) (lf 8781388844198808289288) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3260681) (lf 882793493800976416) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707987) (lf 918828889097732140) (lf 50031738707987) (lf 50031738707987)) (node (lf 42336097181763) (lf 9150621013826612281444) (lf 42336097181763) (lf 42336097181763)) (node (lf 7181475939) (lf 7010429357724455305228) (lf 7181475939) (lf 7181475939)) (node (lf 3277145) (lf 8560226090190170095654) (lf 3277145) (lf 3277145))) (node (node (lf 10805829789) (lf 119853881704500) (lf 10805829789) (lf 10805829789)) (node (lf 127557309112456) (lf 137999044624410) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835915977) (lf 1044912086343794700) (lf 136904835915977) (lf 136904835915977)) (node (lf 109960491499574) (lf 1044949475108126800) (lf 109960491499574) (lf 109960491499574)))))) (node (node (node (node (node (lf 90117) (lf 123154362794038) (lf 7674728344649111994430) (lf 90117)) (node (lf 123705863938193) (lf 1117015860944044084) (lf 123705863938193) (lf 123705863938193)) (node (lf 58829979639883) (lf 1130534358689366042) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425608) (lf 8191291194421656813580) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 614411) (lf 1035953267949748324) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1026922976333267002) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 138004682702958) (lf 53331750395977) (lf 53331750395977)) (node (lf 974951) (lf 7674701301061115166742) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 8265060165114212745244) (lf 1543675923) (lf 1543675923)) (node (lf 531454995955236886) (lf 8265060189303468556360) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 50033349713947) (lf 747672309632122888) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 936836689329520672) (lf 3260685) (lf 3260685))) (node (node (lf 102815008792731) (lf 954857686116761644) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042086981) (lf 1130493675550572552) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181459491) (lf 666609716570521612) (lf 7181459491) (lf 7181459491)) (node (lf 3277151) (lf 96768432324650) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204359) (lf 102261695397895) (lf 8781695118660283990078) (lf 1204359)) (node (lf 12013854883) (lf 112155286831158) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 134702523777060) (lf 1679437) (lf 1679437)) (node (lf 909419) (lf 6125039689778361270292) (lf 909419) (lf 909419))) (node (node (lf 112711552835717) (lf 8412490002516081475612) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 8486457139288823463994) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229187940496) (lf 138003608223814) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058410315284664) (lf 720660608680460314) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46732801122323) (lf 1008892085552283676) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227824150619963546) (lf 1035937872572366920) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853205) (lf 882806691161735176) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 882806693040783396) (lf 3326231) (lf 3326231))) (node (node (lf 17594132414476) (lf 109955995058228) (lf 17594132414476) (lf 17594132414476)) (node (lf 125908377247941) (lf 1130534357481406472) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 693631314334793740) (lf 125909316706469) (lf 125909316706469)) (node (lf 981870486713761803) (lf 127555698294888) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 2483134469) (lf 7114063883) (lf 1071971067906097222) (lf 2483134469)) (node (lf 94569074278532) (lf 981896874993221686) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323589) (lf 137999850078246) (lf 130306155323589) (lf 130306155323589)) (node (lf 901200) (lf 96766956077076) (lf 901200) (lf 901200))) (node (node (lf 1302673) (lf 954848888547098652) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 1035937872303685696) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 792710509358055432) (lf 1744981) (lf 1744981)) (node (lf 1941725) (lf 855768597501820954) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 837764092583657516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228309039) (lf 8412697198885266473044) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 882780299661443080) (lf 15101321375) (lf 15101321375)) (node (lf 3260715) (lf 7010528451209908797478) (lf 3260715) (lf 3260715))) (node (node (lf 8117414157133615890572) (lf 116553870213172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453701) (lf 1130534357749841932) (lf 44535120453701) (lf 44535120453701)) (node (lf 4353927054535982596134) (lf 828753600296828940) (lf 4353927054535982596134) (lf 4353927054535982596134)) (node (lf 981879282806915083) (lf 111062486286410) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 188423) (lf 1035947770391609434) (lf 188423) (lf 188423)) (node (lf 7046733833) (lf 1117012562409111606) (lf 7046733833) (lf 7046733833)) (node (lf 7449747535) (lf 138001461411902) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 8560226080294565445652) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 900805692213428252) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 1008926169741606976) (lf 1466419) (lf 1466419)) (node (lf 16510599378) (lf 693629115311538184) (lf 16510599378) (lf 16510599378)) (node (lf 3195139) (lf 1071953479075741728) (lf 3195139) (lf 3195139))) (node (node (lf 87970997764232) (lf 94565114052652) (lf 87970997764232) (lf 87970997764232)) (node (lf 5033746499) (lf 9150612001129799385178) (lf 5033746499) (lf 5033746499)) (node (lf 141302345490593) (lf 8560289124092278980616) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162443) (lf 1044936279760633894) (lf 3162443) (lf 3162443))) (node (node (lf 10671579287) (lf 981896874993221684) (lf 10671579287) (lf 10671579287)) (node (lf 57730333810761) (lf 1130517865746268182) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500755017) (lf 936849886958714892) (lf 66527500755017) (lf 66527500755017)) (node (lf 123154631229492) (lf 909834889216999492) (lf 123154631229492) (lf 123154631229492))))) (node (node (node (node (lf 155659) (lf 126453166161974) (lf 999903577189695550) (lf 155659)) (node (lf 2885984291) (lf 136347495776308) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385855918090) (lf 138000521756704) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 675621312663830548) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 1117018061242564708) (lf 1663115) (lf 1663115)) (node (lf 24741830492172) (lf 7822320309438543102010) (lf 24741830492172) (lf 24741830492172)) (node (lf 6510223433) (lf 1130517868430622782) (lf 6510223433) (lf 6510223433)) (node (lf 2040055) (lf 7674728322658879438870) (lf 2040055) (lf 2040055))) (node (node (lf 5570256915) (lf 8043735265026314502172) (lf 5570256915) (lf 5570256915)) (node (lf 32439015923739) (lf 8043735289215570313288) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033282596890) (lf 792727002032717832) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244303) (lf 8781695102167609573408) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 981879283881033772) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115943860034904068) (lf 138001058430984) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789603) (lf 675616914617319436) (lf 15369789603) (lf 15369789603)) (node (lf 3285391) (lf 936849888971980842) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 1116994971498381370) (lf 7674755369545411149892) (lf 1335435)) (node (lf 8338730055520019054755) (lf 125351036977206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 1130514568150859812) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960551) (lf 7231844334202947633172) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046280383705464964) (lf 837755296490618908) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 8486484160886587736122) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933395) (lf 138002265997386) (lf 5704933395) (lf 5704933395)) (node (lf 2056379) (lf 828753601236353050) (lf 2056379) (lf 2056379))) (node (node (lf 10182981046450943836164) (lf 9150611967044938924060) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 954875278302806092) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 1044936277747367944) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 1044936279626416164) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 123151745204276) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172896167502018) (lf 1130488178260787212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497435301) (lf 6125039685380314759180) (lf 130307497435301) (lf 130307497435301)) (node (lf 85769020735499) (lf 936853187909517374) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 4630814725) (lf 1008916276754251848) (lf 999913472794493008) (lf 4630814725)) (node (lf 1026915284114751620) (lf 112157300195382) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 138000521838634) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 101165002588180) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 1035913683047727132) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 981896874993221696) (lf 12819226795) (lf 12819226795)) (node (lf 48384216547348) (lf 5903624711100845686792) (lf 48384216547348) (lf 48384216547348)) (node (lf 7986864223) (lf 936833390794637338) (lf 7986864223) (lf 7986864223))) (node (node (lf 1237139) (lf 1026915279751790636) (lf 1237139) (lf 1237139)) (node (lf 12819316894) (lf 8412724220483030745172) (lf 12819316894) (lf 12819316894)) (node (lf 1843297) (lf 74772696842248) (lf 1843297) (lf 1843297)) (node (lf 3309887) (lf 855780697364217894) (lf 3309887) (lf 3309887))) (node (node (lf 4228128799) (lf 126450682822708) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852103) (lf 1130507970007253012) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071984270166999206) (lf 7453250294686092181516) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 1026915279751708683) (lf 1044949474571255888) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1237127) (lf 1117012562409111563) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 1117015860944044086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 138002669371472) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 7010456384819777716246) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 1008892084880932892) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 1117012562409111616) (lf 3557187603) (lf 3557187603)) (node (lf 16510599318) (lf 720650711867850760) (lf 16510599318) (lf 16510599318)) (node (lf 3293443) (lf 936849888300892192) (lf 3293443) (lf 3293443))) (node (node (lf 101165808386184) (lf 8412616112101741101100) (lf 101165808386184) (lf 101165808386184)) (node (lf 13624713411) (lf 8486529217773582450784) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 5682263784414951669772) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342667) (lf 7674728331454972461094) (lf 3342667) (lf 3342667))) (node (node (lf 14966579351) (lf 1008922871206674484) (lf 14966579351) (lf 14966579351)) (node (lf 128107132035269) (lf 1130493676758532122) (lf 128107132035269) (lf 128107132035269)) (node (lf 860261) (lf 7453340366678639755276) (lf 860261) (lf 860261)) (node (lf 136348502523956) (lf 114361557975110) (lf 136348502523956) (lf 136348502523956))))) (node (node (node (node (lf 548899) (lf 102258876825611) (lf 936853182003937342) (lf 548899)) (node (lf 6644097059) (lf 954865381221548086) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 137999447277600) (lf 120410282221763) (lf 120410282221763)) (node (lf 60480320782378) (lf 6272586620770541846548) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 80999653353768227677749252) (lf 1117019160754192486) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 8486403096093294919738) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 138001863196740) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121139304) (lf 6051252716781923729434) (lf 8121139304) (lf 8121139304))) (node (node (lf 14161191059) (lf 954848890023739420) (lf 14161191059) (lf 14161191059)) (node (lf 32438948806682) (lf 8265123239698251857992) (lf 32438948806682) (lf 32438948806682)) (node (lf 122610245001371) (lf 855780695350951944) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 101166882258980) (lf 3178773) (lf 3178773))) (node (node (lf 8043618171440365453450) (lf 9150593961442522431532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311491) (lf 134699301781512) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 6125012663782550487052) (lf 1876069) (lf 1876069)) (node (lf 85771235328007) (lf 936842186887659562) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 1597603) (lf 116557561364544) (lf 8560226106682844512324) (lf 1597603)) (node (lf 3557138469) (lf 918844280247222326) (lf 3557138469) (lf 3557138469)) (node (lf 43985633050636) (lf 138000521805862) (lf 43985633050636) (lf 43985633050636)) (node (lf 16040902830) (lf 792723704303091732) (lf 16040902830) (lf 16040902830))) (node (node (lf 139271) (lf 1008892084880834588) (lf 139271) (lf 139271)) (node (lf 1433647) (lf 8486511182484352008250) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1130534362313244752) (lf 14698586323) (lf 14698586323)) (node (lf 2056381) (lf 7674593216869081333786) (lf 2056381) (lf 2056381))) (node (node (lf 14295408787) (lf 94561624293420) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244535) (lf 981896876067078220) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 7453340364479616499720) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 936838887815823396) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638221) (lf 136347495350324) (lf 103914654638221) (lf 103914654638221)) (node (lf 8412670172895966150788) (lf 1130496974353940492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074083391570215076) (lf 7231844329804901122060) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 94561490010123) (lf 107763951255620) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 13221568645) (lf 112157300195339) (lf 8781650092559614853200) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 1026937269984591926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707800064226900869260) (lf 138000118366250) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 679987) (lf 882786895523250196) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 7379535384781250838556) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 112157300195392) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 666607517547266056) (lf 121510330671253) (lf 121510330671253)) (node (lf 7919747166) (lf 792724804620042272) (lf 7919747166) (lf 7919747166))) (node (node (lf 12416376981) (lf 837764092986343468) (lf 12416376981) (lf 12416376981)) (node (lf 532542) (lf 1026937270387376212) (lf 532542) (lf 532542)) (node (lf 53332287299617) (lf 7674755336560062316552) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227973) (lf 1044931881714122790) (lf 3227973) (lf 3227973))) (node (node (lf 6375596059) (lf 954873077803057204) (lf 6375596059) (lf 6375596059)) (node (lf 48933166964745) (lf 1130491477466808342) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 855780695619387404) (lf 1908841) (lf 1908841)) (node (lf 94565113888779) (lf 1071978768916922462) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 4899086345) (lf 1035951068926492768) (lf 4899086345) (lf 4899086345)) (node (lf 102816082665643) (lf 126450951569462) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 138004682637422) (lf 14966989007) (lf 14966989007)) (node (lf 9224480056518695862450) (lf 8191075027137100775446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715081) (lf 1116978477548437532) (lf 10805715081) (lf 10805715081)) (node (lf 102266595197074) (lf 1117015860944044096) (lf 102266595197074) (lf 102266595197074)) (node (lf 66526426865737) (lf 792723703497785352) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 855771896036704288) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442067) (lf 8265060173910305767468) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 9150621011627589025888) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214430625952) (lf 6272559594774731063308) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3342673) (lf 8781559997477323096102) (lf 3342673) (lf 3342673))) (node (node (lf 53330676293661) (lf 1008926169741606964) (lf 53330676293661) (lf 53330676293661)) (node (lf 127557309112516) (lf 138001058578458) (lf 127557309112516) (lf 127557309112516)) (node (lf 860233) (lf 909804095509413900) (lf 860233) (lf 860233)) (node (lf 4295409675) (lf 936859785516154954) (lf 4295409675) (lf 4295409675))))) (node (node (node (node (lf 1204357) (lf 981886982677020730) (lf 999903577189843006) (lf 1204357)) (node (lf 11476967587) (lf 1035930175722176566) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 1130534359092019232) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 693635711173345300) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 774704901304713244) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511141) (lf 918836585679126586) (lf 103915728511141) (lf 103915728511141)) (node (lf 8265082710607389065360) (lf 1130534361507938372) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956299961) (lf 7010483408616565243930) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161240211) (lf 981870487788011548) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 9150593976835685220424) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 96766150770696) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 96768029818916) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 9150620983040286703660) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342661) (lf 134699301928968) (lf 112713432342661) (lf 112713432342661)) (node (lf 55531914428452) (lf 7231817308207136849932) (lf 55531914428452) (lf 55531914428452)) (node (lf 85771235541020) (lf 12349472838) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 1409359877) (lf 123151745286155) (lf 1071967769371164742) (lf 1409359877)) (node (lf 29140078338053) (lf 1035937872303685686) (lf 29140078338053) (lf 29140078338053)) (node (lf 121509793849541) (lf 1130511269750145062) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407076245678) (lf 7674593213570546450452) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 647199) (lf 837755296490635292) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1035930175990972474) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 1130534363923857512) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 855785094605422618) (lf 2105533) (lf 2105533))) (node (node (lf 14295408773) (lf 981879282806980652) (lf 14295408773) (lf 14295408773)) (node (lf 4362592303) (lf 1026932872340865100) (lf 4362592303) (lf 4362592303)) (node (lf 12913153249393756454942) (lf 8781505937789120135176) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 8560226089090658467876) (lf 3309863) (lf 3309863))) (node (node (lf 8117288054694580748428) (lf 1035930175722176564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736542807803314182) (lf 137998105100300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616103) (lf 720652912099065868) (lf 61029942616103) (lf 61029942616103)) (node (lf 94567060209708) (lf 114361021104198) (lf 94567060209708) (lf 94567060209708)))) (node (node (node (lf 11074183301) (lf 1117009264881107028) (lf 11074183301) (lf 11074183301)) (node (lf 126455515504774) (lf 1008926169741606966) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695823) (lf 1130525563669954602) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 999880487445512212) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581133446) (lf 8412553052910864777244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 1026937269984591936) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002017000365523092) (lf 5903651732698609958920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018081) (lf 96767761236000) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805747849) (lf 954857684640202796) (lf 10805747849) (lf 10805747849)) (node (lf 532512) (lf 8412724223781565628506) (lf 532512) (lf 532512)) (node (lf 53332220182560) (lf 8560226073697495678984) (lf 53332220182560) (lf 53332220182560)) (node (lf 3227975) (lf 909828290939273254) (lf 3227975) (lf 3227975))) (node (node (lf 10805829787) (lf 1035937872303685684) (lf 10805829787) (lf 10805829787)) (node (lf 44535120437257) (lf 138000521674774) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274597) (lf 1044931879969292300) (lf 7047274597) (lf 7047274597)) (node (lf 4295393291) (lf 936853188446388286) (lf 4295393291) (lf 4295393291)))) (node (node (node (lf 1138699) (lf 123154631311456) (lf 1138699) (lf 1138699)) (node (lf 783720904639398026) (lf 918836583665762362) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 138002266783818) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 936845489583292438) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 8412616103305648078876) (lf 14027071633) (lf 14027071633)) (node (lf 3557064724) (lf 126450951569472) (lf 3557064724) (lf 3557064724)) (node (lf 1549304248956297288) (lf 6272640657369000624136) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326217) (lf 936836688792567840) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 8043735273822407524396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734143692867) (lf 1117018059967381604) (lf 46734143692867) (lf 46734143692867)) (node (lf 6778806307) (lf 7231790286609372577804) (lf 6778806307) (lf 6778806307)) (node (lf 3342681) (lf 8781587019075087368230) (lf 3342681) (lf 3342681))) (node (node (lf 123705863954589) (lf 1117012562409111604) (lf 123705863954589) (lf 123705863954589)) (node (lf 1044949476249731208) (lf 1130514567479771162) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899593) (lf 7674755338759085572108) (lf 136904835899593) (lf 136904835899593)) (node (lf 116557292929078) (lf 1071971072872398928) (lf 116557292929078) (lf 116557292929078)))))) (node (node (node (node (node (lf 155653) (lf 123154631229494) (lf 882809986475393086) (lf 155653)) (node (lf 15100813457) (lf 1035953265466703924) (lf 15100813457) (lf 15100813457)) (node (lf 58829979607107) (lf 1130493677161185312) (lf 58829979607107) (lf 58829979607107)) (node (lf 136355080093896) (lf 8560226075896518934540) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1155211) (lf 125351439925259) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 1035930175722225722) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448841) (lf 1130511271360757822) (lf 5436448841) (lf 5436448841)) (node (lf 974903) (lf 855766398478565398) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 8486421093999130017820) (lf 1812111379) (lf 1812111379)) (node (lf 2031801) (lf 8486421118188385828936) (lf 2031801) (lf 2031801)) (node (lf 51683154083914) (lf 7453232278088559411208) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326221) (lf 8191291205416773091360) (lf 3326221) (lf 3326221))) (node (node (lf 102814874558611) (lf 9150539918246993887276) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926090784102505085681668) (lf 1130494775062216712) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106993846205060452603936802) (lf 8191020978444014092300) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3318163) (lf 96768432472106) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 102261695397899) (lf 936856480001867844) (lf 1335431)) (node (lf 15235080355) (lf 116553870213174) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 1130507971080994852) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960495) (lf 6272613642368306118676) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552966797) (lf 774704904928591900) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 954865382698156090) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 138004279394374) (lf 1728595) (lf 1728595)) (node (lf 1121531563521933496) (lf 8191075029336124031002) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46732801187861) (lf 9150593952646429409308) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224218816401005428890) (lf 9150620998433449492552) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832853197) (lf 101164197134344) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 101166076182564) (lf 3162395) (lf 3162395))) (node (node (lf 15944663597068) (lf 112155286749236) (lf 15944663597068) (lf 15944663597068)) (node (lf 117111747289221) (lf 1103463281961631756) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307766132933) (lf 8191048000041778364428) (lf 130307766132933) (lf 130307766132933)) (node (lf 1026906486276390940) (lf 130854233178222) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 4630618117) (lf 9329000512) (lf 122052099637318) (lf 4630618117)) (node (lf 125355869642914) (lf 1008918473160097846) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912724033677) (lf 1130525563401519142) (lf 114912724033677) (lf 114912724033677)) (node (lf 7382827088) (lf 1044931880506163220) (lf 7382827088) (lf 7382827088))) (node (node (lf 1433745) (lf 981870486713974812) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 109958276907072) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 630578720528236552) (lf 48933972369429) (lf 48933972369429)) (node (lf 1941693) (lf 8191210137324945391642) (lf 1941693) (lf 1941693))) (node (node (lf 1252017190627065862) (lf 94562295398444) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 96111964126363120197550110) (lf 8486484175180238897236) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070927) (lf 8191237149027105013768) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 7453250308979743342630) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 119852807749684) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 1130488178797658132) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777063) (lf 7453232280287582666764) (lf 131407277777063) (lf 131407277777063)) (node (lf 981879286095626284) (lf 1071967773800644682) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 319495) (lf 119853881704459) (lf 319495) (lf 319495)) (node (lf 6979616776) (lf 1026943867054456886) (lf 6979616776) (lf 6979616776)) (node (lf 5302214727) (lf 138001864065092) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 8781587009179482718228) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 918820090991345692) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 1026940568519524416) (lf 3691421747) (lf 3691421747)) (node (lf 14899888278) (lf 8559982879317617229832) (lf 14899888278) (lf 14899888278)) (node (lf 3227907) (lf 855785095008075808) (lf 3227907) (lf 3227907))) (node (node (lf 101165808402580) (lf 1116987273641459756) (lf 101165808402580) (lf 101165808402580)) (node (lf 5570617411) (lf 1035947768177016922) (lf 5570617411) (lf 5570617411)) (node (lf 123709890896033) (lf 8781650052977196253192) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195211) (lf 1071957877524906022) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 1008918473160097844) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852041) (lf 1130525562327777302) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274569) (lf 101164465717260) (lf 7047274569) (lf 7047274569)) (node (lf 125351036878859) (lf 936856486981271620) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 548875) (lf 136348502523958) (lf 1044939574134489150) (lf 548875)) (node (lf 6644080675) (lf 102258876825654) (lf 6644080675) (lf 6644080675)) (node (lf 99740291233317385788735498) (lf 138001058627616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 675621313871790100) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1155085) (lf 126450951569419) (lf 1155085) (lf 1155085)) (node (lf 3020193804) (lf 8043681238323460374586) (lf 3020193804) (lf 3020193804)) (node (lf 101553310987325458780586000) (lf 138001460691006) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023655) (lf 936831191234428950) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 8265096193911231774748) (lf 10134659219) (lf 10134659219)) (node (lf 34088820293674) (lf 8265096218100487585864) (lf 34088820293674) (lf 34088820293674)) (node (lf 122610379350219) (lf 7010528434717234380808) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 792724804888477732) (lf 3260687) (lf 3260687))) (node (node (lf 6862900449933387776138) (lf 9150566939844758159404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111478853827) (lf 1130507969201946632) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 7674521151578461880332) (lf 15504007363) (lf 15504007363)) (node (lf 3252619) (lf 101166478983210) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 109960223064128) (lf 8560199085085080240196) (lf 1597579)) (node (lf 1351717) (lf 126450682822710) (lf 1351717) (lf 1351717)) (node (lf 43985633099844) (lf 1130525563267301412) (lf 43985633099844) (lf 43985633099844)) (node (lf 7449927759) (lf 720657308937617428) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046286980976582794) (lf 85766202359836) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 981886980462428218) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586627) (lf 1130525565817438282) (lf 6107586627) (lf 6107586627)) (node (lf 2105595) (lf 7010510430214329516058) (lf 2105595) (lf 2105595))) (node (node (lf 10182981059645553156114) (lf 1035913683316555804) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12684992669) (lf 9150539935839179931724) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1071957875511640072) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 7674701308757696561188) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682651) (lf 125351036895284) (lf 121506840682651) (lf 121506840682651)) (node (lf 7822338331541218279556) (lf 1130491476795719692) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041039229124) (lf 6272613637970259607564) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 85771235967004) (lf 104465416519742) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 9463472261) (lf 1008918473160097803) (lf 1044949469739286608) (lf 9463472261)) (node (lf 125355869642884) (lf 1117004865827602486) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886822541) (lf 138001058709546) (lf 130305886822541) (lf 130305886822541)) (node (lf 974899) (lf 855765297758978068) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 85769020948508) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 1008918473160097856) (lf 16040452267) (lf 16040452267)) (node (lf 46734747664404) (lf 792714907404632072) (lf 46734747664404) (lf 46734747664404)) (node (lf 7986864191) (lf 8191291202118238208026) (lf 7986864191) (lf 7986864191))) (node (node (lf 1302679) (lf 1035922479140749356) (lf 1302679) (lf 1302679)) (node (lf 105015844126878) (lf 8486511196778003169364) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690018385) (lf 999873890375745544) (lf 53332690018385) (lf 53332690018385)) (node (lf 3350935) (lf 882802295128490022) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 7114063924) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874311) (lf 1130517865612050452) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108013067185963174) (lf 765688908372852748) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 1026915282369413164) (lf 122057602613336) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1368199) (lf 1026943869403299936) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1035953265466703926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 16845766744) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 8191048005539336503318) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 1026906483658850332) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 1026943867054456896) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104726) (lf 7674566185375712411656) (lf 135254830104726) (lf 135254830104726)) (node (lf 3318163) (lf 101165807894560) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 8486403088396713525292) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1026943867457142880) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564941984) (lf 5903624713299868942348) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178833) (lf 909818389160575014) (lf 3178833) (lf 3178833))) (node (node (lf 14966841503) (lf 1035944469373550644) (lf 14966841503) (lf 14966841503)) (node (lf 114912455598217) (lf 1130494776270176282) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 7674701295563557027852) (lf 66527500738633) (lf 66527500738633)) (node (lf 136348770959412) (lf 12348751942) (lf 136348770959412) (lf 136348770959412))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263910039610) (lf 8191291221909447508030) (lf 77978150488493595035746308)) (node (lf 3422904355) (lf 981886979388424246) (lf 3422904355) (lf 3422904355)) (node (lf 120410416439491) (lf 1130514567882424352) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830449360938) (lf 828747003763834900) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 81000833945388945089052676) (lf 136347495776263) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 9150485882748046737466) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 1130517868833275972) (lf 114912724066449) (lf 114912724066449)) (node (lf 8121139288) (lf 6125039693076896153626) (lf 8121139288) (lf 8121139288))) (node (node (lf 10403111059) (lf 9150539909450900865052) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 981894677043822664) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 882802293115224072) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 855780697230000164) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539877081226) (lf 8486529189186280128556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182403) (lf 137997836664840) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 6272586616372495335436) (lf 57731139018789) (lf 57731139018789)) (node (lf 774704900767711243) (lf 8191291210914331230250) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 7158066364012550996100) (lf 119852807749643) (lf 999906875724726340) (lf 7158066364012550996100)) (node (lf 6778363941) (lf 954873077803057206) (lf 6778363941) (lf 6778363941)) (node (lf 114912724082885) (lf 134702523793446) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407076245678) (lf 7674584206371291693076) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 1026906483658752028) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1008908578226700346) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 138004682096728) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 747682206444732442) (lf 2105589) (lf 2105589))) (node (node (lf 117108525670547) (lf 94562295382060) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244527) (lf 9150566957436944203852) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 7674701293364533772296) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 90165859631140) (lf 3326241) (lf 3326241))) (node (node (lf 103914386137229) (lf 102258876825652) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412670172896167501956) (lf 138000521592844) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 9003074085041038983332) (lf 720652910891106316) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 94561624227851) (lf 936856486444400708) (lf 94561624227851) (lf 94561624227851)))) (node (node (node (lf 10000375941) (lf 1117004867103031372) (lf 8781695128555888640080) (lf 10000375941)) (node (lf 95668720124038) (lf 1035944469373550646) (lf 95668720124038) (lf 95668720124038)) (node (lf 8707854109071898132620) (lf 1130514568553513002) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 64877763379250) (lf 7674728321559367811092) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1433759) (lf 7822257242551085383708) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 1117004865827602496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653364932) (lf 8191020976244990836744) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7919747134) (lf 828753601639006240) (lf 7919747134) (lf 7919747134))) (node (node (lf 10805764233) (lf 8264979109117012951084) (lf 10805764233) (lf 10805764233)) (node (lf 4362584096) (lf 9150611997831264501844) (lf 4362584096) (lf 4362584096)) (node (lf 53332622901328) (lf 8560199052099731406856) (lf 53332622901328) (lf 53332622901328)) (node (lf 3342661) (lf 855785095410728998) (lf 3342661) (lf 3342661))) (node (node (lf 4228112407) (lf 981894675969933364) (lf 4228112407) (lf 4228112407)) (node (lf 57729259986953) (lf 1130493676490096662) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274597) (lf 96766419058700) (lf 7047274597) (lf 7047274597)) (node (lf 1116987274916986924) (lf 1071984266475061352) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 9740205138888510980100) (lf 123152416636935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 1117019159478976566) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 134702926594110) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 828753600967917590) (lf 2040053) (lf 2040053))) (node (node (lf 11879456905) (lf 7822320292945868685340) (lf 11879456905) (lf 11879456905)) (node (lf 3557179428) (lf 1035953265466703936) (lf 3557179428) (lf 3557179428)) (node (lf 66526963769417) (lf 828752500516749320) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 8191210140623480274976) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 8412634126500250615852) (lf 50031738724379) (lf 50031738724379)) (node (lf 1017928978064244931) (lf 1117015860944126048) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1859683) (lf 792714907673067532) (lf 1859683) (lf 1859683)) (node (lf 3178841) (lf 936839987864404006) (lf 3178841) (lf 3178841))) (node (node (lf 10625612834976808796176) (lf 1026940568519524404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 114362699776136) (lf 1130507970409906202) (lf 114362699776136) (lf 114362699776136)) (node (lf 136904835916005) (lf 936825693676290060) (lf 136904835916005) (lf 136904835916005)) (node (lf 9328656438) (lf 114361558040656) (lf 9328656438) (lf 9328656438))))) (node (node (node (node (lf 1335429) (lf 1008908580441292858) (lf 1044939574134636606) (lf 1335429)) (node (lf 12013838499) (lf 102261695397942) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 1130494776941264932) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 130307430383788) (lf 7674539170375017906196) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 112711552868493) (lf 774704901438930972) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390243469) (lf 9150503897146556252218) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 138002265882694) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136905775456441) (lf 7231844337501482516506) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 9150566931048665137180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 8486529204579442917448) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 1044931879700856840) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 1044931881579905060) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 1116987273641803820) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 137997836812296) (lf 125908377215173) (lf 125908377215173)) (node (lf 57181383196708) (lf 693631313126834188) (lf 57181383196708) (lf 57181383196708)) (node (lf 837755296490422283) (lf 114361558761552) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 2483101701) (lf 123154631229504) (lf 114355115524166) (lf 2483101701)) (node (lf 55528894341157) (lf 109958276907062) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871749) (lf 137999849930790) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944145) (lf 7674611227969055965204) (lf 7449944145) (lf 7449944145))) (node (node (lf 81605370723245044590002182) (lf 85766202376220) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 1116994970223198266) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 5460866824533992112136) (lf 1728659) (lf 1728659)) (node (lf 2007277) (lf 936849887898239002) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670533) (lf 1008900880973856812) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592287) (lf 9150611993433217990732) (lf 4362592287) (lf 4362592287)) (node (lf 15101321435) (lf 882780298453483528) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 1044925280483475492) (lf 3162411) (lf 3162411))) (node (node (lf 8117414157133615939732) (lf 1116994970222805044) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736546106405347334) (lf 1130514566540247052) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 57731273252903) (lf 738667310608580620) (lf 57731273252903) (lf 57731273252903)) (node (lf 94562295316491) (lf 11811881030) (lf 94562295316491) (lf 94562295316491)))) (node (node (node (lf 13221666949) (lf 1008926169741606923) (lf 13221666949) (lf 13221666949)) (node (lf 2617548809) (lf 1026940568519524406) (lf 2617548809) (lf 2617548809)) (node (lf 5436465227) (lf 1130534359763107882) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 7674755343157132083220) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 8486340029205837201436) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 1035944469373550656) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098999269653250196) (lf 7231817306008113594376) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249009888) (lf 936845490254381088) (lf 17249009888) (lf 17249009888))) (node (node (lf 12416458901) (lf 981879282807078956) (lf 12416458901) (lf 12416458901)) (node (lf 1597507) (lf 1008926170412744794) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 8781587002582412951560) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260743) (lf 936849888703545382) (lf 3260743) (lf 3260743))) (node (node (lf 10805829783) (lf 109958276907060) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745221) (lf 1130507970141470742) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032807) (lf 855785093665898508) (lf 8121032807) (lf 8121032807)) (node (lf 9328656436) (lf 104465953390654) (lf 9328656436) (lf 9328656436)))) (node (node (node (lf 106507) (lf 1117015860944044039) (lf 106507) (lf 106507)) (node (lf 837765199746654346) (lf 954865381221597242) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1071978771065200842) (lf 138002669437008) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 991351) (lf 96767090294806) (lf 991351) (lf 991351))) (node (node (lf 14027202705) (lf 8486403079600620503068) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 1117019159478976576) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987481672) (lf 792724803009429512) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3178765) (lf 87966836375584) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 8265096202707324796972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412161093) (lf 1117019159479009382) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 666609715362562060) (lf 7181492323) (lf 7181492323)) (node (lf 3162463) (lf 1044926379995103270) (lf 3162463) (lf 3162463))) (node (node (lf 15100813471) (lf 1026943867054456884) (lf 15100813471) (lf 15100813471)) (node (lf 1663051) (lf 1130517866014703642) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 8191264172823892541452) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 116557561364534) (lf 130854232637528) (lf 116557561364534) (lf 116557561364534)))))) (node (node (node (node (node (lf 548869) (lf 125353386082358) (lf 936853181466984510) (lf 548869)) (node (lf 1008894837821505680) (lf 1117018059967332404) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 99739700883462732043010058) (lf 1130494776672829472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080077512) (lf 1044912086343942156) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1269899) (lf 125353654567012) (lf 1269899) (lf 1269899)) (node (lf 3020242980) (lf 102261695447098) (lf 3020242980) (lf 3020242980)) (node (lf 6510223437) (lf 138001460543550) (lf 6510223437) (lf 6510223437)) (node (lf 7986798647) (lf 8191210135125922136086) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 918820093004709916) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 918844282260521032) (lf 1531963) (lf 1531963)) (node (lf 51683154083866) (lf 7674593206973476683784) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162383) (lf 8560226086891635212320) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 8265123224305089069100) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 1130496974085505032) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 8559955859918876213260) (lf 15504023779) (lf 15504023779)) (node (lf 3342687) (lf 1044931881982558250) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597575) (lf 102263910383674) (lf 107758045675588) (lf 1597575)) (node (lf 12013887651) (lf 119852807749686) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 1130511269615927332) (lf 44535388921869) (lf 44535388921869)) (node (lf 909415) (lf 828750302298767380) (lf 909415) (lf 909415))) (node (node (lf 6346382602072256233604) (lf 9150359765465805717532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 9150539925943575281722) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 138004682096710) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410180968632) (lf 738675007189975066) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 46732801122309) (lf 8486529180390187106332) (lf 46732801122309) (lf 46732801122309)) (node (lf 9224227823600260169882) (lf 1117002666804592712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 936849886690279432) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 936849888569327652) (lf 3195163) (lf 3195163))) (node (node (lf 17594132365324) (lf 116553870131252) (lf 17594132365324) (lf 17594132365324)) (node (lf 125907840311429) (lf 1130484879725854732) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132901) (lf 8781343810401557757964) (lf 130307766132901) (lf 130307766132901)) (node (lf 1035913685531148316) (lf 882809992380973118) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 2483200005) (lf 136348502523968) (lf 127550328864838) (lf 2483200005)) (node (lf 1026915284114751620) (lf 1026932871938015286) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301325) (lf 1130531060959739942) (lf 121510062301325) (lf 121510062301325)) (node (lf 852048) (lf 855785094202769428) (lf 852048) (lf 852048))) (node (node (lf 1695889) (lf 1008892084880850972) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1117002666804314176) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 8559919828922833928200) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 7674728324857902694426) (lf 1810621) (lf 1810621))) (node (node (lf 1252030385236402182) (lf 900814488306368556) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 105015844126878) (lf 981901274113589332) (lf 105015844126878) (lf 105015844126878)) (node (lf 14967070879) (lf 8560172030501967134728) (lf 14967070879) (lf 14967070879)) (node (lf 3244351) (lf 8191120071929467584550) (lf 3244351) (lf 3244351))) (node (node (lf 2214846491) (lf 123151745286196) (lf 2214846491) (lf 2214846491)) (node (lf 57729259987013) (lf 1130491477332590612) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365787996386) (lf 747674509863337996) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 1008900880973791243) (lf 114361021169744) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 581639) (lf 119856096428122) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1035951066443415606) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 16845766726) (lf 6375989323) (lf 6375989323)) (node (lf 2056419) (lf 999880487445659668) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 954848888547180572) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 1035947767908483136) (lf 3959857203) (lf 3959857203)) (node (lf 135254830104726) (lf 792721504474497032) (lf 135254830104726) (lf 135254830104726)) (node (lf 3252619) (lf 101165807747104) (lf 3252619) (lf 3252619))) (node (node (lf 101165137297544) (lf 7822320301741961707564) (lf 101165137297544) (lf 101165137297544)) (node (lf 5570650179) (lf 9150621008329054142554) (lf 5570650179) (lf 5570650179)) (node (lf 141302345375905) (lf 8781695088973470040072) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244363) (lf 7674701309857208188966) (lf 3244363) (lf 3244363))) (node (node (lf 14966579355) (lf 1117004865827602484) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874249) (lf 1130534358420930582) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032805) (lf 1071957875780075532) (lf 8121032805) (lf 8121032805)) (node (lf 126453166161972) (lf 107764488273988) (lf 126453166161972) (lf 126453166161972))))) (node (node (node (node (lf 286739) (lf 136348770959414) (lf 7674755366246876266558) (lf 286739)) (node (lf 2886000675) (lf 900822184887795766) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 1130507970812559392) (lf 113813212455107) (lf 113813212455107)) (node (lf 60480320979018) (lf 6051225691885624573972) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 42334217707533) (lf 126453166194790) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292645) (lf 8265042167208377647162) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858317001) (lf 1130525565012131902) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 936831191771381782) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 8412670146501176623132) (lf 10403094675) (lf 10403094675)) (node (lf 34088820293658) (lf 954873079279550536) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610245066955) (lf 765686708141637640) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 828753601907441700) (lf 3293455) (lf 3293455))) (node (node (lf 8043492070650799079562) (lf 8412724198492798189612) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 1103489669972656136) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 675616915825278988) (lf 15504007331) (lf 15504007331)) (node (lf 3187075) (lf 855777393594843178) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 112155286831115) (lf 936856480538820676) (lf 1335443)) (node (lf 3557072931) (lf 7114063926) (lf 3557072931) (lf 3557072931)) (node (lf 43985633099788) (lf 1130534359360454692) (lf 43985633099788) (lf 43985633099788)) (node (lf 7449927727) (lf 7674566191972782178324) (lf 7449927727) (lf 7449927727))) (node (node (lf 7527046286980775231620) (lf 900805692213329948) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 9150566947541339553850) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586579) (lf 1130534361910591562) (lf 6107586579) (lf 6107586579)) (node (lf 2056429) (lf 747682205236772890) (lf 2056429) (lf 2056429))) (node (node (lf 10182981059645083369476) (lf 9150620974244193681436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916332482716) (lf 8412697194487219961932) (lf 103916332482716) (lf 103916332482716)) (node (lf 14832804045) (lf 7231979435594699227144) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 7674728330355460833316) (lf 3211553) (lf 3211553))) (node (node (lf 86322065875085) (lf 126450682740788) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 1130493675819008012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041039229092) (lf 828750301761896460) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1116978478555529244) (lf 999903582692819006) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 10000343173) (lf 1026932874555457612) (lf 1071971067906162768) (lf 10000343173)) (node (lf 1368103) (lf 981901273039798326) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 1130507971483648042) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811091) (lf 7674701299961603538964) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 1116978477548355612) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 1026932871938015296) (lf 12819226791) (lf 12819226791)) (node (lf 48384216432660) (lf 666607516339306504) (lf 48384216432660) (lf 48384216432660)) (node (lf 7986733119) (lf 8560226083593100328986) (lf 7986733119) (lf 7986733119))) (node (node (lf 10805764245) (lf 94565113970732) (lf 10805764245) (lf 10805764245)) (node (lf 12819218590) (lf 1008922871877861460) (lf 12819218590) (lf 12819218590)) (node (lf 53332690018337) (lf 1044909887320539144) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178821) (lf 96768163889190) (lf 3178821) (lf 3178821))) (node (node (lf 2080595991) (lf 136347495432244) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453641) (lf 1130534358286712852) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787996326) (lf 8191120057635816423436) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 1035922481624170540) (lf 127555160834136) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1122313) (lf 1026943869671735392) (lf 1122313) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 125351439925302) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 138003608895582) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 7674566193072293806102) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 1035913683047809052) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1035951066443415616) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 720650713075810312) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 855771894828744736) (lf 3326211) (lf 3326211))) (node (node (lf 32437673631771) (lf 900814490588217388) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 9150612004428334268512) (lf 15235326147) (lf 15235326147)) (node (lf 9445746397716005126304) (lf 6051198665889813790732) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244369) (lf 936839987327451174) (lf 3244369) (lf 3244369))) (node (node (lf 8191210140627843104918) (lf 116555346772020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595131529) (lf 1130496975293464602) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032777) (lf 855760900920426508) (lf 8121032777) (lf 8121032777)) (node (lf 102258474139659) (lf 127555697705030) (lf 102258474139659) (lf 102258474139659))))) (node (node (node (node (lf 1106053) (lf 900822184887795719) (lf 8560226103384309628990) (lf 1106053)) (node (lf 6644129827) (lf 1008908577555300406) (lf 6644129827) (lf 6644129827)) (node (lf 981897982156300482) (lf 1130517866417356832) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906676941) (lf 7010456383720266088468) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 136347495776267) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 8265060181606887161914) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556881) (lf 138001863344196) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121024600) (lf 6272613645666841002010) (lf 8121024600) (lf 8121024600))) (node (node (lf 12013723795) (lf 8265123215508996046876) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 9150566955237920948296) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675210) (lf 96766150623240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 96768029671460) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 1026915280154820652) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 1130514566271811592) (lf 117111747322053) (lf 117111747322053)) (node (lf 57181383442500) (lf 828747003226963980) (lf 57181383442500) (lf 57181383442500)) (node (lf 85770967089180) (lf 104465954111550) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1089541) (lf 119856096297024) (lf 1044942872669519940) (lf 1089541)) (node (lf 3557072901) (lf 1008916274136809526) (lf 3557072901) (lf 3557072901)) (node (lf 121510062301387) (lf 138001058676774) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040706222) (lf 792724803814735892) (lf 16040706222) (lf 16040706222))) (node (node (lf 385041) (lf 1035913683047710748) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 9150593969139103825978) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1130534363252768862) (lf 14295916691) (lf 14295916691)) (node (lf 2105581) (lf 8191102050933888303130) (lf 2105581) (lf 2105581))) (node (node (lf 10537312389) (lf 900814488306352172) (lf 10537312389) (lf 10537312389)) (node (lf 4362592315) (lf 1008918473831350348) (lf 4362592315) (lf 4362592315)) (node (lf 6510338139) (lf 855758701897170952) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 936838888352776228) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 981886979388424244) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027628456416746422278) (lf 1130507969470382092) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892455) (lf 7453205258689818394636) (lf 1892455) (lf 1892455)) (node (lf 837764097751072812) (lf 107763951403076) (lf 837764097751072812) (lf 837764097751072812)))) (node (node (node (lf 11074117765) (lf 1008922873824018516) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 116555346772022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 1130517867088445482) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056437) (lf 936830091722801172) (lf 2056437) (lf 2056437))) (node (node (lf 1695903) (lf 8043618171436002656284) (lf 1695903) (lf 1695903)) (node (lf 97318457409680) (lf 981901273039798336) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098999269653364884) (lf 7453160220494521352200) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7919616062) (lf 8560036935707285307424) (lf 7919616062) (lf 7919616062))) (node (node (lf 12416458903) (lf 900814488306450476) (lf 12416458903) (lf 12416458903)) (node (lf 4362584096) (lf 1035944469642133588) (lf 4362584096) (lf 4362584096)) (node (lf 53332622901280) (lf 936823495189987336) (lf 53332622901280) (lf 53332622901280)) (node (lf 3162439) (lf 882806693175001126) (lf 3162439) (lf 3162439))) (node (node (lf 6375596055) (lf 1008916274136809524) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852101) (lf 1130494776001740822) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755045) (lf 936845488912203788) (lf 66527500755045) (lf 66527500755045)) (node (lf 9060139060) (lf 104465953243198) (lf 9060139060) (lf 9060139060)))) (node (node (node (lf 13490004101) (lf 123154362876000) (lf 13490004101) (lf 13490004101)) (node (lf 102816082649251) (lf 136347495776310) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972619) (lf 138001461477438) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 747680006213517334) (lf 2007269) (lf 2007269))) (node (node (lf 14026940553) (lf 8043681221830785957916) (lf 14026940553) (lf 14026940553)) (node (lf 3557179412) (lf 125351439925312) (lf 3557179412) (lf 3557179412)) (node (lf 1549291054346960968) (lf 7231862342004387381256) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3227913) (lf 8560145022098342395936) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 8486421102795223040044) (lf 50031738740763) (lf 50031738740763)) (node (lf 1613893) (lf 1035953265735155812) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 828743704692031500) (lf 6913040483) (lf 6913040483)) (node (lf 3227993) (lf 8191291208715307974694) (lf 3227993) (lf 3227993))) (node (node (lf 10625756950164884652048) (lf 1035947767908483124) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127556839309448) (lf 1130511268944838682) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108608659657) (lf 76971720097804) (lf 128108608659657) (lf 128108608659657)) (node (lf 109960223064118) (lf 999913478834339920) (lf 109960223064118) (lf 109960223064118))))) (node (node (node (node (lf 1597573) (lf 1026922978950807610) (lf 1071961172301512766) (lf 1597573)) (node (lf 15235063971) (lf 1116994970222805046) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 1130496975964553252) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 693635712381304852) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 8043555121041219354652) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577765) (lf 8043735281518988918842) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322190992) (lf 138002668585030) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956185273) (lf 720660607472500762) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220629) (lf 8412724189696705167388) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1026930673317609544) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 1071953477465128968) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 1071953479344177188) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 102258474139700) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 1130525561388253192) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425541) (lf 7453178237092054122508) (lf 128108474425541) (lf 128108474425541)) (node (lf 85766202163211) (lf 12349472856) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 4630585349) (lf 126452897726528) (lf 999913472794427462) (lf 4630585349)) (node (lf 125905692565667) (lf 1117002666804314166) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 1130514568285077542) (lf 112713566560397) (lf 112713566560397)) (node (lf 7382827088) (lf 96766955929620) (lf 7382827088) (lf 7382827088))) (node (node (lf 1187979) (lf 900805692213346332) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 954873077803057216) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 5682227753418909384712) (lf 14698569923) (lf 14698569923)) (node (lf 2007261) (lf 101165405241370) (lf 2007261) (lf 2007261))) (node (node (lf 954848892909928580) (lf 1035922479140732972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341815) (lf 1117004865827848268) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195727) (lf 7453367386077380771848) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 8781695104366632828964) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615939724) (lf 109955995140148) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736546106338197510) (lf 1130517865075179532) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 56631493189671) (lf 8191093036038052151308) (lf 56631493189671) (lf 56631493189671)) (node (lf 94567328645164) (lf 122057602613318) (lf 94567328645164) (lf 94567328645164)))) (node (node (node (lf 13221798021) (lf 1008926172627337306) (lf 13221798021) (lf 13221798021)) (node (lf 7046750245) (lf 1035947767908483126) (lf 7046750245) (lf 7046750245)) (node (lf 5436465223) (lf 16443179184) (lf 5436465223) (lf 5436465223)) (node (lf 2056439) (lf 936830092259754004) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 837755299711893532) (lf 1140957193) (lf 1140957193)) (node (lf 11879694480) (lf 116555346772032) (lf 11879694480) (lf 11879694480)) (node (lf 14967005335) (lf 693629114103578632) (lf 14967005335) (lf 14967005335)) (node (lf 3162371) (lf 96767761383456) (lf 3162371) (lf 3162371))) (node (node (lf 12416360585) (lf 1026915279751872556) (lf 12416360585) (lf 12416360585)) (node (lf 4765294659) (lf 9150593986731289870426) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 999873890375893000) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293511) (lf 101166210547750) (lf 3293511) (lf 3293511))) (node (node (lf 12819112095) (lf 1117002666804314164) (lf 12819112095) (lf 12819112095)) (node (lf 48933166948361) (lf 137998776188950) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274569) (lf 882806691430170636) (lf 7047274569) (lf 7047274569)) (node (lf 109960223064116) (lf 999903583229689918) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 221195) (lf 1117015861950873696) (lf 221195) (lf 221195)) (node (lf 837764100167843978) (lf 981886979388473402) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1712209) (lf 16845832280) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 936849887629803542) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252833928) (lf 900805694495195164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 531458844581576742) (lf 136347495776320) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 1044923081460072480) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 8412670155297269645356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530505183301) (lf 1130480481410842632) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913024035) (lf 7453151215494289850380) (lf 6913024035) (lf 6913024035)) (node (lf 3211615) (lf 8781695105466144456742) (lf 3211615) (lf 3211615))) (node (node (lf 10805813393) (lf 1035951066443415604) (lf 10805813393) (lf 10805813393)) (node (lf 50032947060803) (lf 1130525562596212762) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080093924) (lf 8781559983183671934988) (lf 136355080093924) (lf 136355080093924)) (node (lf 119855827861558) (lf 1071984267011932264) (lf 119855827861558) (lf 119855827861558)))))))
set_option maxRecDepth 524288 in
private def p36052 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc18751c38cfa43628b5c08501de0a748b551c184420b2414051bfa116159a8dec745002a1e1437551bb853a0b6a12ac2c304a946e60fa91b7a21a1cc28dac65f0cd2138a880c0bd220201d28d7d1af234246928d9c2c7232146c616190f4a35f0d2c8d4814121b546b60f684e6a357197c334853509cd46a65fa908b17b9469e17382f6a3470b9c18751a18d56468c8d051a58d562a1c8d1c33f066e28ba8d0c3391439467e2db8630a33b32242348c90a333021c3559198a33707941a8519984fe09f401780d521c5465e0ed9134a117078c8455195810e1aa4355803900762edc5e5810f035e064a8c9c2ed067e0c3a8c8c4750c6d1c5638a87910de9463e5f7860b17f5463623d8636a31711d406d5185a30a0d428c4c6ab03d20d428b1c0eb22c5461e1698636a1fb08641214bc78186032487e4bc5978e2f145d3819917552f160cf819b17892f1e5e38be9033a2eb28c2c0d70c6d460e17382f4a303071460481c703922fbc8458bd88c5b01943868739017a18b4129473d8f1e1cf28bfc6a9083a45cc211917d807202528bdc7310def1e3437b517980c605128bbc46d187905260318148994b16ec2e08ca4a2eb035c1a851738d52022c20e8bbb0872327a8b8c62715f545be61f85c119391bfe3c886fea2db2fb42e08bf8a2d7015c05351698f221cfa8b3c1c7033602f404a91658e0e1e3c37e5163810a013405351618d56188c55d515f8d661ac40aa915d82a206f284ec4712139456e234846d19391bc63b080bd0de21c42373c6e722b31c2c05e51578f1a1d6a8aac06500ce30f28a9c209050145462e0914ea13b0214354909ca29f0d8c1df514d8b820ee28a5c02f0501440e2368c66a117021c881476980a2422a126c7690499227e045847101b50936896824d059e01b435986b10d561aa4889835104aa032406b81ed03ca00cc10c81bf0842302c5f88bb51842312c6378c6903361404142889e8ed30b3c03690f50ed1451e8a380bca2931e3438f51478e3e1e343854149817a1c2c373871f0291451603f808117dd450e02b8242a2831e3c38d47698ed244ea888c063222144f605e9101a2021bca89dc2cf227301b412a47698d661abc167808522720aa486f86a9003a00cc89e80c301ae07140f680ab014e10842118197189600bc885808122762fc46378c69020e11bc280860b08161da40be513f8f161caa89ec2cf226144ee16786ab06a207a45ed4c27984e2e0c1e48c28a2731aac1108280a26f449c396513583564452899c5f704911b86370871b028944c6355834ca25f1e44393512d8d661abc35582ad056202241659128a2570ac4894c21b050141e621186a9087e10e46538c9b1966019c22f835f0786449465b84770a92152c83c51278f1e1d5a892c45f00ce074c891c0bd0e164486373875b076d447e39387910e1144760ef911b8d564466162834c8ed31cac3c58768a22f1cb40fb51158d561aa40c8c087032143fe87f819b010a2f0a889c6ab03be0d32888c107221f02f4385910d8dce1c7c0a2510b83ca438a884c72f220f1e4438a424d8d560224126509d8872107239dc08b21391bb6376873aa2071aac3549102849b0b2c13e4245848a00741265105810e440e08a8194a2031e3c38350ff832e06640cd8bcf178643f602a80a6a1f711ac65350dfa1be1aac1a881ed03d2159e3348566a1f31aac878c0c321e143de03682cf21eb086412a50f380da0b3c10c8256a1e303141a650ef8d5e199c32b805100a616ca876c67d0da943ae162907aa1d3007c873c033048541c60299070a1cb1a0c36a50e38d561aa4870c0870329437e1628c72a1bb19f434950db8cd2197c274434b8d560d261a580d50691436627a85ef0d21435e33c83970a5e135286ac6790d45434e11182250ce543460ba81a0a19f19f436b50cd89161552865c0fb040d43268508034a18f1a1436b50c58cf212c4298813909ad430e355832106460bbc13d50c18a66026c10181bea17f08a4166827a8dbf0b2413d44a3894e12bc1c280150e9e1e3c36f44998932031c25150bd8cee16b436184d4a177006c01883aca173087410d90b0a16f0c84858808904360b2c13d50b5a16a355c1e68d4a8d4f1b6c35350b5a156356c1e88d48a1671b6c30343258d560ca419250b18d560c92857c0c3018e1522856c68b0d4942ae1f183cb1a9d000600380050002117c1e583b7028a42a63ae90a78f161c82852c1e10a91428e06680d30069428610e821f0ce5427e0458b9f213b11dc210509b8d161a8284cc47b01b5425e2958454a12b198433684e6a1271a24352477d8f1e1df2848c52b08b1423e06080cf040d42364b283291511422e03483f100f1422633a86a6a10f1584842c4730941420e16f908181aa081a83fc06901ea01e283ec06907de01e283dc0f905bd41e61db848d0eae1e3c3b65077858e18e22b3c65f09cd13ae275866309c915962b385650d9141d62af855d0d9141ce23984a101861522836c08b06d641b2838c06901ee0fb403c506f83c215842398548a0db10d42388418a0d7186c334865b20d314cc19686c8a0cf14cc364506588021412831c4010c25418629586c8a0bf1004285505d8226046c0de505b8236063a82cc66d0cc617342e382d104a940863408694896f12d425b8034a017408480585c11ed1415e242848b1671) (ReplayFast.packedGroup 6 0x453219ac34501921aa406b81e908de0714030807f017a1c243c887650616107421187070f1e1db43688c8b190e15441e7848c861701fc23786a90d561b4464485010c162ab4206830b0d960cd21b3c6a90d560d9c6074369868a07740f481ef237e035435486ab01ca037c0738be9181e306460d8c0b175a305c8fe909d18120d9e60a83090c161404556434583de159a19ac36706d219520f7c1ef237e1aac0f681eb17ba2f445eb825d17b62f5413f8bd906122f2c5f3833504a218ac50e433583de07ac5eb8bdb179646fc5e881ed17ba09745ea827f17b20c2419a86670cbe1aac2e88aba866b07ac0f78bcb0c462f9a0f7c3350e0607bc64a82fd057646fc0e280d700c209741a28c8d17e22fac13f920d0fe61c3c5f7434584ba0bf415d81c501ae0354030807f184e302c8dd9215041e0c241a287470e921e343c587370c5a094c8738c1a984f0bf40f0917d184e1ce40ba8537117a07ec5144c278d521aac6138a14a21b182c62741ef83de325619a80c301aa44348898c94a21b030c06a82df18c507be381833503de44348bec0c301aa0b7c6375177841e0c24141826aa21b078406180d5192b0b7c6054c8d97fe07845f441ef85fa0cc40a091bf0a6a07bc90c8337184f1aac29b81fd142d307e19c92188e07035406b870324491ce635486ab144e0cfc53f4703866a301c0f08c4501aa444c370c6d118710cd61a583350dc21ce219ac6e1237e0cd40e280d500c22fb461c91e90e061c7c5d8878d0e8e489c61882b706120d12370c3350dc230e48d28bcb0c4631225e5c0d701aa18da381d1bf17da01fc19a80e5038a035406480610d56066c0fa871b0e660c243c58c310e0609f4141803901251c6e083807f184d1b868df80e5038a018417e8bf5020e1b840cb91b88dc30bf40a086e0866b050435583350692325417e8c1f0dc31c6c3708039007a2edc612916b241d1b868df8bf5020e03940e2806100ea1b84379471b87822f2c645871b190a0f7c6464bcb87ca323238dd1bf17ea041c03f80e5038a035c0618061028a1c6c3c786fd0e5a2f2c0fb854b0936108c222917d176d2f2e06180c90332066c5e58bb700aa11140544c1fa37e1aac1a482fd17ea041c07281c500c2065c60f91b703ed307e35986b103e246fc0df86ab06920bf45fa8107038a01840a2871b0f1e1bcc60f8c8d0782152c06b80c30aa6322c1ef849b088a321260fc6b30d6207c48df81bf032e1aac1a482fd17ea05040f7853501ca018403a803d183e483a64ac6ab066a0d2419c8c38984f05ec8868728866b03948df81c50186035403083350e722fb403f91e90e361c843c7878b0dfa1c3461380bd22ee307401e8c3305ae48041418c95176145de8df8bed00fe039406180d5186645ac16b8bb1050644a601c8c94984f45dc6194739a37e030c06a873905be2fc239cc1c501ca018403f91e90e421e2c38687392426097461350e78b6e18ea64ac19b0125314662e827f185d309e0e280d701aa1d2c10782b5017a094c88185b7080718ec639433583e246fc35986b1037e0cd4613807f0d661ac40f891bf037e01840e28c2723d2097438f878d0e52041c0cb80d5080605f40bd8501183e1d2c637826703da47ca60fc0d523fa47346168c1f03da44a46124c27a37e035412e8c508807071403084030f161c840a3440383e2039437c8c27080531468e78bf0984f1c3435986b103e246fc0df80e5038a035c06a80c900c21aa4355803f184e107484e843f014a324c64a827d08be314415a80bc984f00f406a8c2688071acc35891bf037e06f406a806100de01d412e8403184f30ac8e68c688807015406b80c90d521074210843f184e029487343358d661ac40f891bf037e065c07281c501ae032403086a917da01fc08391e90e361c8438f878f0f161e34379870d0e5205ec0be8335187e107484e843f187a310461d83cf007e01d219ac07f038a140462281ed1872468419a8403017948a615b8c62a44f47f461952258c6e3122911c2bf18b946fe0f391bea1eb035406790f4a4430f241dc521f8b6e095a90ec0d701aa171431d521b88de43ea90cc6a90d560cdc50a52178da2317290acc0904fe30128ddc0c301aa039406f8c0523762eb2909c0c301aa0b7a908c28305ad483e63182fd17b5483606e80df17560a741705129820e073c040830905fa05ec8f48c21a2921ca2543d1a1150d1d163c287448e971aac6108c4b011244a2387c20f0e1e0d1418486d123f6300a387c7470e961e343c287370e1e094c05e85b708de41dc87d5209a412300a13fc21b04fd482e06c84a0a4130c2462e5207884231a23a9c78d0ea5481610d82aca4071d343b05201856647fe07782dea3fb0214355829304f945de22d9177189247ee1638636a2cb459405e51f980ae0a548fbc21b048547d638480bca23f0c2405e911f02f547ce625830918c547c604491c0a3df03bc16b427f8d560224147827ea1fb016c87e51ed80c2037c049807523d71bdc38051e9820e050a8f3c30904d546c603691b0a3cb020413551e38ba643728f0d0e3021e070a8efc33706a547761608280a3831aac8e051db823e058a8ecd1490e61475e3c58742a3ab030c16f51d38ee647463a68704a35b197c3558669058a0d340f491aca39f2fac8e6c0ef2375472e07c91c985860b7a8e3c2e7238b)) (q (ReplayFast.packedGroup 6 0x36406585010d5231a4210835d18d62f6c63340ad8c6e02b4280865f0cd211e48a184ec815b46448c48bab056e46e428081d30e3601fc03090fb1952041c0738461017a1c1c384870b0f1e1e443c6876d0e4e1cfc3ad817b237e32a423080e7019a034c0638c9d079e3014056826a975714043548bab17aa022c23c8027084146e68c8806b0e362f5415b91890a02074c03f80611952039c23080bd0e161e343ad91b9237f18ec2db8c9d237b11848ddc061079e0ef28dcc07f0a0232a407381d300c2118405e870b0f1a1d6c38487910e7e1c9c383878f0eda01ac06680c7193a0f3c602826b015a05ec8d0c011076d301603082090026083c1dc921f187d02b60cb86b10d5e0a0c60280a7015a01642274c05995211845de80910a6e12325eac501175645f46028c5297571aac62a808923822eaa38dc71b17aa0b4c8d08c8e97ab01c435591a1069a323a38dc71b17aa0b1c8dbc2d318c5469601380da97ab462438d850100e21aac64482d306991c6e28086a90d560c245ea80250042009c06880d305021c6a8d0c6ab0612316c04491c1059a0cd614083351889462623c8636a2873224169918897ab1404355830917aa314c04491c1059a0a0410d914322fb1aac04482cd050200cc35484790841450e0e28c3e97ab0c24280817502ee01fc03880610d5211ac8a18bd508fe03ec23a912518aa02dc045841d01be00e406d8423012a0acc8b24bd58a0201c435886a90d5e2f4c0458479083a1084019835d06d611645ea80ed17b6036c1668c56a28711ac280807f00c21aa4602847f08ea449462a8c09016e022c20e80e50072108c8b382b30c6d449623a8c11859a18da602c50100e21ac435486af0d562f4c0458479083a1084019835d06d611640468bd517b602dc166828097b701fc07383cf22492f5635582b301b60a040778c4a97a71aac62a808923820b345d5c281187e086c0e2c25d185501c606a80d7237e071406f80e700e22eac5fe909d0c6e2f6a038cbd500e12f2e5e0909d19610da65e1909d19650d9e6478c8b176e14041b440b798b62ecc62b8501213a3152038c34b038a039406f8bad01ce305c84e8c1500e247c46048bcb1836182c35486ab181e02dc1848361155a30441ff8445153502de0e280e501be2eb40738c17213a305403891f118122f2c60d860b181602dc8df9145181e0d9c1848c1903d62f4c083917d180a086414e9142a2fb018401e820b237a09c28adc309030145366538c130e8e118c0cd9172a253306c64890ff06120a0c0c0800f04d5440e627921718b51c4638880bc8d9b0c2410ac60b0a0609c43668214a1f72f942808be0a1eb329c873c6d1194532563c686e4991b2f2462782b919212f1e2108bc706d63212638c061028930b6086813e838b484c0e24c278186035416b4beb80c202f4385878d0eb61c243c8873f07920d7c1dc85b704ae0824908826a97b701c48f891bf17af46bc8c78c02881b182c2064bc9856e488a5e3c70b0f1a1d6c1ae803300c20f2490f83b88e37108462a42178dee1dba0e2c071237e071406b80d500c22fc410b8c6303d207b41268bdb18de18ec90e81070b6e31c463383d508d6051485483bc842f035c06a8217220618dc63944038336234a10bc40318cd085610b82150ca9101615b83090022004c0c0840504e1100e8df807123e2451462582b7038a018405e870b0f1a1d6c06b80c90d521c6c63883d508060ee41ae8363240d100e06b80d50b6e16e4201471ba37e2fc403891f118960c240e280610d661abc90e8c7317aa302c3688c6f03d62f6c38d81970332066c5e48bb521ea0aa45e34bd58cbe19a40ee81e109d92ee637883bc8e930edc1e48c9a8e8f456c6538465195d1b8638380bc86d34274644407181ae035431b8070868b0c245544071868a07a403881ef83de0af415f8c3883df312415d8c9080e30da41a281dd03d207bc06a80c90d5601c46248c1b192232dc3708c5d0502086c12e8c2e8dc346fc601807f038a018487d80bd0e121e4439f872701ae030c06486a90612083c135828321fe05ec0bf8011000a1404657841d0842329c211836b22ce326c5e183c9213a4494659407186d20d140f481ef237e01c46228c8f17fe1b8462d83090e8e11b465147478dc2316c10791bf17fe01fc0e280d70192018435480bd0e121c2c3c8878d0e7e1d6c138860b195a1084651835d06d617049108c988dc3035406486ab05020cd610d825d185901c61a281e9066a01c437080d508df09743a54071866a46fc0388bf0866b11bc1b491bf038a035c06480610d520cd48d78bed0e8e45148c780bd08421c2c8b68bf906ba0dac3c68bf70eb648823a3d1bf0e0709fc12e8bea866b0d140ee81e9066a1b44607433588de0da40e2806100fe02f403887070f1e1bf41a281e90da201fc06a80c90d56313c13e91fd050644a45db430b8da2313a038c46f06d20714030807f017a1c2c3c6875b0e121e443b287070f1e1bf41a281dd03d2035c06486a906161074210842306ba0cd41b5847f213a1c0c38780711776066c8bf470f80fe30ec5d8803f03360252038c07f00c217041dc80710792459c5dc470380c2301c6098c110c5b170491043358192035c354834503d2077423781c500c201fc05e87090f221d94185842106ba1c2c3c6875b066a301c60b8c13079e) (q (ReplayFast.packedGroup 6 0x312a5e4c6a908ee022c210836b06ba00cc19880610d562f248e0917d050207bc16080bd0e161e343ad8c7318ce01841db83bf0792170461d4bc98d5211dc045842106ba018462992110eb61e3438580bd056646245e4470f815a30643a391bf057e074403f8061017a1c2c3c6875b0e1e47c462a8c53242f47c41b1921180c20edc1e98c5898570f3c1db470fa37e0afc0e891fd06ce319c15f81d10c5b31a403f8061017a1c2c3c6875b06c618b41db83d3188518b61b18061017a1c2c3c6875b0e1d0d9e044807f00c202f435582c104fe446c13e8281050608241b3862d19392ebe07c85728c5b1c243c886e30e0e1e3c37e807f00c230a45dd803d0c590d9e03f8061017a1c243c886e30e0e1e3c37e8baf007a097461f8bb106c60d9a5d7c7090f221b8c383878f0dfa01fc0308c2b175e0d8c01c836786ce024a8fec2bf00fe074403080bd0e161e343ad8c551862314c8a8c06122a146fe0568c19195e1d1c62e808923820cc40f781d100fe018405e870b0f1a1d6c6538363237e472e1e98cb4a37f01841db4c9998ba02248e08c4904ba3142617c2d10c6d306623d86cd1822312a5e5c46508be31548928ca897830aec61946cd88f647ea19ac107016f0bf40a440ad815a02dc3668335002630bc6474013978201fc0e8830900252f0606f80e71795004e6378bc1196e328c23682b900c202f4385878d0eb6306403687090f221cfc03882c3228632c400991bf0b6e095c104862b04e1004e15c80130c4609c260cccb7194611b40308c450b820ef219ac0b70d9a316c19a8c6e97831aa465183c9079e32648368cb0866b022c16083348d9b02b405b8cb7195a1b3407280df183231bc5e0911d191e446c62d860b0612472c8f4cc45196e199c32f86ab194646f62e891a58b822aea88dc2c123f91b3605b8cad0d9a323c05b8c2f98de1b9e038911a8d9b02b405b8cb708d201fc03081d1057e02f438487910e7e1b9c8f886cd18b51b9e05680b7196e11a403f81d100c20afc05e87090f221cfc62286e718b6182c184820f04e11b9e05b80ad196e11a403f81d100c20afc05e86e718dd2f6e30486548e1f17041df46e781121c243c886e30e0e1e3c37e80b700fe018435582c123fa09f41408bc10506082401c862da41a024c1ff836782e6005205bc0ad00e247a405b862d0dce1c3c07280df01ce0d9c1678bd504991c3e05b80ad23d218b4373870f0e930934631470f815a486c03f81d3016e47a431686e719220ae403080bd0e161e343ad87070f1e1db403882c3185d1b9e0e9807f234a0b0c908462da3d202b438787490c5a037c0738367058a2f6a316c0ad23d21c3c3a48c9101161aa406c842106d60d74159921b03a601fc03080bd0e161e343ad862d058a319c3738c858b8230ca316c0ad192201846438c390c5a32123a4c08b0d520364210836b06ba0acc90d81d300fe01843a480bd01be039c36883688e931b44385878d0eb6486c0308749194d1c3e8f48071242e1c3c07280df01ce0d9c5ed8bd5a286447460b470f816e02b490b8c9105721aa48f4808b2436074c03f807100c202f4383870b0f1e1e3437e922518ce46f490e909d20da11c420e84210846009c1ae80db17aa03ec2e0870f180d46f690d807f03a6324415c8061017a1c2c3c6875b186617048de5225815a486c03f81d3016e485c64882b900c202f4385878d0eb61c1c3c7876d23d201c4617d143243a01c43558c2f24470d34643522180e21aac90fc34d1871450e04586a92285487603886ab24330d446455217815a47a405b81d300fe469636891a4a40f0dac0778458a34b469406f80e706d1469615b921b00c202f4383870b0f1e1e343b6875b18e61aa4653808b243601c46178cb3228711c407e91a5084130be03083cf01161aa429b83b7091a0d74211841e816f01c43558c2f016e47c462782cf06a102de6179143016e0b2c1608c62816f450c0568c2f192247a403886ab016e481c90ac34d03dd481e354808b0d560a04019841f0846086c13e82830cbe199c2e8921b03a601fc03080bd0e0e1e3c37e920d240e0294907c6230c4e45840ba892c9923437c6485143985e313c8a18c2f189e0b146254c2f985e483c160921497b72f6c84e8c6aa42b02b4908c6d118e5483e0569216985f47a405680b7185e47c490b40b7811601c435580dd01be039c05b8281004a036c2388c6b23fa2efa617c0ad066207bc8f4921b03a601fc03080bd0e0e1e3c37e86d1185d483601c8096a40f2ec412e8bae985f022c03f80710d521aac62e827d05020a0c019821b083e30bc2119079007a025c5e151e98a0247a49038c89058a31a2903c501015a43ea8f4c0ad0a0247a46575201818e0b7a8f4c0710d561b448e6c34d191143ee3688cae815b02b487d91cd2311473e37b8740a1f702b48e69191015a43ec8e6c2c718dd43ee87d8636a37311740308363237146fe03091b9879e0ee287dc0ad195a32c487d8c8f22871aac0388350a1f702b465183cf06c6033422e80e700fe01840e8833518b60adc602c0bd0e161e343ad83b90e3716dc31943358d56470419a40ad8e3602b416382b301b2032c28081d300fe1aa45d5841d213a10d4210835d17b618c42db8c670dcf018423586e717a92f6e06f8bb497ab01843ad83b9079231925d5c2c718d11c6e05682c70566) (ReplayFast.packedGroup 6 0x1c42a4854b0c5a0b0c1e786371922117c23f807f0d621ab43558363076e1d5c3ad878f0f1a1db4385848d080218a405e8177104e2ebc913470f81de489a316c26f05aa02b403f807100c247ec648846d0c5a46048a8875b0f1a1c2c05e81c70e1e46f460a8c0f058a2f528dec6a920de4474645470f85aa09bc8fd8c9108da01fc038862d2302018405691510eb61e3438580bd02e205dc0e387570f1e1bf40b686b30d621aa435583fd237a41e40468039012a100438788df20de06fa8a8c46d00c245441ae836323ba45bc65583bca3bb1aa48cfc08b0841460635582b3242945462368061076e0efc1e985c1188518b616a826f23f6324423686a9015a01c42a4854b00fe01841e79151082e18b42e0918118720ae488e80bd038e301a316c06104de02b435480710a92152c16a91fb19220f3c8a8841708da197c33385d100fe18b48b051818d521aac8b785c101161084618803323b9105e23686a90e0e1c2c3c7878d0eda1d6c24683b7077a108c1ae841722dd45461e782d504de47ec648846d0cbe199c2e8807f00c20d8c1db875b0f1a1c2c8a8862d82ee02f415982bd244109be03880d90d560b54911807101b21aac16a80ad08e6486416a80ad08f609bc3a4862ca2a3189c8b051218e161e343ad8367879e0184642426f85aa02b423b826f06963222137d1510c5a0b54056847b19220d9c15c83cf08b6031c06c80d300fe01841b1860b04de095c104827122421d02137c5b723721d6416d879105061cfc1375151815a11dc06c82d500e21aac8e6845b00fe0b54056847b19220d9c15c806102ee02f4385878d0eb60f3c642c363076d18b616a80ad06ce11dc06c80710d5618b48e680ad08f6197c33385d105aa324406c80710d56182c55d85c1243d18b616a80ad08f632441b382b908ee116c06c807f00e201843558177017a1c2c3c6875b244217048dc91cc86cf02b423d82d506ce18b48f8824d189d18b6056847b06ce0b54648847708b6199c32f85d10c5a05dc5e4cc8522c118b63168bad857a30ca1b3c2d506ce47c41a58c4e86cf0b54056847b192211dc239845b00fe0184333865f0ba22f248cf8a9b06ce446c6278c31223a0af48a891810de10d9e16a8bb706ce44740e38bac95371ac4357808d084e11543558a9b0c562a625e4c2d508b6036403f80710d5605dc0ba8bc906d20d9c88d9225869a313a1b3c2d5015a11ec648847708b62ecc1b38bb097930b54056847b192211dc22d8c55187e0d9e15e836686d300e41b18427012a1c043c6875b17910b5605686a905aa03940738369193e41bc6094c6588e6327a1b4c0ad05aa039406f80e7244a02148b9907906120374038806f0d52199c32f86ab18ca489c8fd91bd06d2174484e841d188210fc2e08bab07ea2a4a913c06d0586036a632c0ad08ee3192912c6a9177e41bc5d651bd8d52199c32f86ab23f617448bf906f182a306c603860b234945fe6548cb30c161c3a8b9c6a9181641bc63550798d52325c8378c0922362eb264bcbbf2236315a5e1cc5d22362f0a632c2d501ce037c05c80ad00c211cc6158ca918d62efc1b1911b18ae08543c8875900e701cc1db42158e7e0852387c6670cbe1aac8de8c4085ab02b403886a905aa11dc2a48c970e1e4894056847718ca47ec6334c658d5211dc0b686b30d62199c32f8ca70ba2118c8b98c9f011a41bc0df920e8e1f325c05682d50e1e0c2415b846d08be41e4201c08b0d5211dc210836b00e2152420e830923f631ac84e906f09261acc358816d037e1aac6328bb518160f24201507981161aa4056847708420dac0388549083a01fc0b686b30d621aac64d907906d232cc1e4906f0926306c0df8402992f1aa4056807105aa11dc2a4808b08420dac1ae870f056e074403f8061017a1c2c3c6875b192e45fc61e9225a422319a90ec3db0919484604586a908420dac013841d0d5e0b0c8a180db01de42428bfc2d501161aa4056847708420dac0388549083a108c1ae870f056e01fc0e88061017a1c1c3c7876d0e161e343ad8c97192600fc38487910dc61bf42a5820f002a05cc8bf8ca107ca123264bc061076e2eae1e983c9192d0b5616a8bab08b6319c8dfd1fb0e8d2eae232845f0e8e32a45d5919085ab1c3c15b81d100fe018405e87090f221cfc16a91bf042a32728dfc2d5237d47061618636a37f02b46538c67058e46fa19ac1d100fe0cd28dfc3650c6e329a1b2c47b194d0b5638782b700fe074403080bd0e161e343ad87090f221cfc056853505aa08546558365076d32ae1e98caa86cb0d94282421586120adc03f8214a33f45bc8b042d5815a0b548cf8caf08f630ba8cfc70f056e01fc0e88061017a1c2c3c6875b0e121e4439f8727080a484416891be85ab4704634870f056e01fc0e88061017a1c2c3c6875b0e121e4439f872704ce0cc40568405179230ac8c482d5233e0efa908c70f056e01fc0e88061017a1c2c3c6875b0e121e4439f8727015a10145e49188a38302b48e086cd195d470638782b700fe074403080bd0e161e343ad87090f221cfc39380ad080a2f248c482c7237f472c1db518980c230ac1db83bf07a616dc31d8cb4985711cc23d8cb297930184615470f83a202b403f86a90d561c3c0458477084200cc5e48c1922fa0a041608c3b98ce11b46394c1998a611b462e9189058e)))) (q (q (ReplayFast.packedGroup 6 0x1c403086a9079e2f1c6498c8d017a1c243c887651942313c6488c8f081a15249088c8899431c2c3c6875b0e121e443b28727038a47c4056807f00e2018435480130a9248441db8bd30022456a009c0ad00fe32dc62d8013081a32b25e3c8f7038a0b0c8f8806d015a01fc03086a91932323405e87090f221d941a28c4f19221034644808b178d0d1647b81c5058647c403680ad02da01c435486ab068a03e406d881b0da248221a2c5350da20d1264cc8f7192747040e2440d86c61032614c623155930568f88c5b08ee2f4e385878d0eb647c490b8c5497571b4464c436786120adc55680bd0c1a1b3c38487910e4e0d9c0c04a8d83a2074c64748f7818e47240e2c0710d5644640e242d58d521cda0e2c2d5015a07148fd85bf190d1c1e3548089221a219a2dfcc9122ee30e20e2c1c505aa322c61c80ad0d52199c32f8475190e174439b8c9085ab071416a845b0b7e47ec38387618d52116c0388549015a05b435986b10e8e327c045841d213a41b48378493037e324c8a68ca107be23da383c6a908b601c42a480ad02da1aac23687471966022c20e914320da124c1608bab24122a322dfc5bf243632dc23690f48b7f116c8fd42d583a2071403f806105aa16fc8fd81ef017a1c2c3c6875b0ec2454461e82d5038a16fc0e8807f00c201c48fd81ef017a1c2c3c6875b0ec24544383878f0e5a1aa42a4854b193e41bc60981f704ba065c0cd8c2922d62eea3b0c061194e472c3b045bf815a1aa4333865f08e611ec6158c6522de310216ac2d523f62f4c0e8807f00c20b548fd81ef017a02b435486670cbe174487a85bf0e6f170489045bf8e121e4439381d1015a01fc35486ab196e3264184818115561b3c08581090b7e195216ac1c505aa07bc87a86670cbe17445e981d100fe018405e870b0f1a1cdc06c80cd015a1aa43558c150b822aac184833f0da2316c8a98252982b074403f8061017a1c243c88727015a1aa43558cb71966326423890fb06122ab40c0860d0d9e0d9e08581090ca90b5606c81d1038a01fc030847908ea32a46208c9f06c60aec05e870b0f1a1d6c38d83be838b0d9c0e28c3905aa02b460a91fb1922321c8bbc6a90cce197c8b7c5c10ba244863118b64982b02b403f847b08ee321c6488c890b820d8c8dc8c1517931d645dcc7910ec907160e2836788b6117c23191fb194d071616a81c523f607bc1b34bb181120b0406d43678d5201c48fd807f03a2018405e870b0f1a1d6c1b287090f221d9439f87270e0e1e3c3b685490a9630f46538ca107ca12342118367193a102e045841c86cf02b403f8bb1084e10345dd911b18a50d9603083cf0ec107160e882d500fe018423d847703de02f4385878d0eb6071461e8367187d071603f81d100c202f438487910eca1cfc383878f0dfa11dc06c80cd015a1aac0e283cf06ca32745dc840b080e182c0038bc8838b01fc0e88061017a1c243c887650e7e1c9c23d8477015a071464e8bb91762101a0e2c07f03a2018405e870b0f1a1d6c38487910e4e02b40e28309080b46840c041c580fe074403080bd0e161e343ad8c9923fa170413f91b903890b5616a8405190d31162308ca2880b101416a91fb21e9101616a8405190d30562068407189e109c88d8bb6880b0b5403080ad080a43d25e9cc450da23122202c1d108b60364066807f0d5611e464e8c3d057602f438387090f1e1e4437e87270e7e1d945dc8407000e10145e4cc53223609f45dd8283012d2ee615d80c7019a01fc2118425084e324c5dd911b00b2314c8bb80aa9763074403f840518a6097413f8c2885ab01fc030845f079e0b548fd81ef1772323c0e98bb097730b548fd81ef079e117c03f806103a22ec605e870b0f1a1d6c3b04bad9862446c5d8434588fe1ab4358856f015a1aa43558cb7183632642a883448ec30edc1de835d06c647748b78cae85ab0f3c22f807f00c20b546478c3903a61d8464881ef0b822ee23b0c0d908be02b403f806108f232241b187610e3646e23b0c7590eb61e443c687650e16101c05e8427056a1d265db911b189d0b5622f807f00c2074416a81ef017a1c2c3c6875b0e0e1e3c37983cf08be18b60308bac85ab11e40e880d9019a0f3c22f807f00c21aac13780bd056e0aec5e98c3106c6446c13e83b717620a0c3b0842723a24832137c0610e121c2c3c8878d0e4e1d6c1db81d1015a01fc008836303020c245e940ad80e21aac05682d504de03940738bc9223245ca137c34b04dd105e8c38c9084df09bc16a8c8684df09bc16a862d0e92105a5eac0bd0e0e1c2c3c7878d0de61d6c5d6c075000e0eda20bc4170c5a09bc16a80ad00fe01845ea8c9108da45445d6875b0f1a1c2c05e81c722e5303e2e0916097931aa45e44bd584de18b416a8bae9793322c8378c0e882f18b413782d5082e1d266178748882f0f3c22f862d0d5202b4038826f0a92152c16a807f00c22ebc6488bad179205dc05e9121082d2f2632f86670ba22f225d7d1b70c6d18b635480ad00e209bc2a482d500fe0184355862d24220b0c5d791bd238232443a38bd50572460405e8c152399460635581c706a2303a60ac363058601b403880610d621ab4385878d0eb60efc2db82570056489c07e857297ab47c43559224975f18b416180710d5202b4137854924220b5435591cd05aa018413780ad0d52) (ReplayFast.packedGroup 6 0x2f45ef81010e161e3438f814308060bf461e4073802611ec23c865f0cd201cc5fd80ada11613b2039c0b723e2004c23d816f08b6034c06691b3080a0b1c03880610d521aac056908b032a00bc08082570b6e46e4039875d056e1e2c5ec8721028902b605b91f1002611ec0b7845b236610141638bef056e02b205bc01308f605bc23c845b019a46cc20282c700e21aa43558417187e09345fd82bb010202da20bc01308f605bc22d80cd058e01c435486ab082e0654017828108de0adc306c2bb186111be1b18083079e46cc20280612245105e009847b02de116c8d98405058e2fb415d80ac881b021c88a81950046043c1b4c36901b51016009807101ca037c0738c17177e44d45fe4403802601c435486ab17f206540178254816f422c0ca8be1020202da1b4c0ef01f2070a1b2c3cf06d201d216ad1270de5071600980710d521aac5fa8c4f010e0712137c01300e21aa43558bf9038a314a126c01300e21aa43558bfb18aa07168a5819482df07540ec8be521162ffa056c71b00e7018404186f12371004e056801301ca039c039816f181631ac12682d3222505be37380738026039c07281c505aa01fc0568013017209bc0e284031922039c03883650586321c06f816f2286322420687670f1a1d6c1b1806100e5100e137830900e202b400980df01ce07140b780dd06ca1aac354881b244e11cc8da436584de01c4056801301be039c0e2816f06ca2edc648909d1912182c1b3cc3919221aa4333865f0ba2321c2e08b6486cb1aac35480ad04de0c240e286670cbe174455581c50d5202b43558aad0c5631241288a1484df004c07381c501ca09bc16ad17306cd09be00980df01ce071407290790e9209bc8f8910284df004c06f8bad01ca039c83c81c5178602b40e286670cbe174416a90f482df1aa4333865f0d5631ac6458cb3192e0c243688aad1962182c3158ca9155611dc0b785d0838b071423a91fb0026039407391732369071600980e701be037405680710d521aac6358c8b177e325c1638309010a206406d810b88f646d2009c013038a30ec13781c5002630ec0098c6306ca319c0e2810b002611942358c69080631ba1b2c1c5002630ec0e2836518a630645e5436588b630421a2cc1f0e7107160858013015a31ac0e28345049b319c1268c3318e61acc35486670cbe1abc35585c10ba22d94555825d06ca099c305826918d2262484e82ac86cb312c165874a868b0714137c3310216004c635861f08ea105a0e2c01318ce004c63181d100fe01841378c73057e02f4385878d0eb6042c1a291f103890d166398c6b06ce11cc8a8426f8026319c0098c6303a2042c6359125038b312c1a283d318d9042e009810b08be319a085c10b0026319a085c013015a1aa4333865f0216071412690df0ba21cdc61941c58026042c05681c523e209ba0e2c0130216071403f806103de0d9405e81d118c50d96385878d0eb60d921b3cc6318e61b44637410b838a461c00981c5185e042c0e88bae82170f3c085834580fe01840099229017a1c2c3c6875b0e121e443938267015a47cc202410b8026318c625917d0215071600980ad068a47c40e2824d04df1aa435591f3185231ca0e2c0d900e21aac23d81c506a22a320e2c0d900e21aac1a88479002601fc03081c5245202f4385878d0eb60f3c030826f190a32220e2c34523e207121a2c0d900e21aac1a88013068a0d9c13380ad0cbe199c2e886a90d5630cc8f98c730b822aaa1b3c01306cd0d16009847b068a074c637434580e20364355834d06890da6379878f0eae0eda1b3c0d908de30ca1a2c4790026318c085c3cf002601fc0308bc1021507160098c4a821709bc05e401380e20714161801308b6042c1a2863724361d8465143458216116c161846508d605bc8a191be82df1aa46588ca924221522085c45b0d52117c22e8c450a92484464e4013838a0b0c038816f002607448c0911d237a2a32009c1c5058601c4355834d002605bc0e282c323e201b40568071021218dc1b38c99068a042a1b3cc8b192203f48a1870701b50d1635486ab0689042e1858c5c8213319408490e7190d04266538475193d004e0e282c300e21aac1a8816f038a0b0c8f880ad00fe01c403086a9021218dc64680bd0e121c2c3c8878d0eca1d6c08583671942004c2a4921117a632ac1b1840d23110d9e0e282c302de042431b806d015a01c435486ab17560d16184881b0da2036c07e8cb2821305bc0e291f100fe01840848345191a02f41b38c8b08e6323a1b3c7090f221d940b78345038a47c4056807f182a004c239847718561034654434588f611d4658410982de071416191f1015a01fc0388061068a323405e87090f221d94084810b989e322c6489143081a3222084c07f00c202f438487910e4e031c0b781c5058601b405686a90d562eac1848aad17d6060436886cf1936042c0848cb320da43ec3068654868b01fc35486ab08f211d46548c8b06ce315a0b7c1c5058601b4056807f00e21aa435588f7068a07448c0911d01f2036c042808b1036321c5db8c8902de0da21a2c345038a01c4161913090bf154442f434591ee07145e38345185e326464347078e0e322264cd1f1015a01c435486ab19461524653921118a60c245568c938c1632721a2cbc719320d146434bc791ee07148f880ad00fe)) (q (ReplayFast.packedGroup 6 0x42c6018bed17f62fd488d86b10cce197c35785d117f217040ca8bd105fa0da422a86d108e62ffa0cac17700262e040ac8bf282ef02dc13381770e9209fc612804318720194085919d1922322403f86ab01120b041408209190e0d8c2e0819517ba041c00a86e30f221d648a741959872042c6488c870b82197c33385d100262e3405b82670e923224355808905820a04012911b0d661ac435791b506ce1154645815102aa109c0e08bc5120905de0e8807f021607bc35580b701120b04140802522361d1c0ca826b06ce05dc61f8be119522ef4071833482ef1abc358911b08aa022413f82c10d5609f41418281004a01fc0e881770cbe199c2e8874722aa082413381c5080610145d68c41183a109c0718043186e459c0b08c06880b0bf45f18ba9067e2a6a201d11b04ce0da42028bad080631021b4c6a906d2297a202c5c1193e2eec201c4270c56292a1b4ca73080229220e2c07f17ce32cc5e18c51194e041c0e2426b80fe074432f8669032a13b20bbc74722aa004c5cb817706ce09aa0cac65f0216199c2e8874722aa1aac05b808905820a04012827d0506446c13f82670d661ac435791b506ce11540ca80f502b2036c0a881550a8207045e28c8306d22eb46218c41180e154c481842718f50da663c8c0d18fa31fc2e0855312410d9e07e830b88e6036a135c01317461b445cf410b816e042c1608636838b0d8c021842701c6025c00a8c950e0106560098b9702ef004c5c28b9917062dfc15d8043084e038c0b7d165012d02de333865f0d5602dc0b78bd703a2322461c8c4f1922182c2e88c8706ce17040bb8aba82df06545fa86cd02dd06563668a8c816f02dc86d417f91760ce4468410986121fc419c8814816f02dc0e28bd702120c2c0aa865f0cce174418586b30d621aac0bf8c891872321c64885bf0b82182c55d817522ba24b20bfc65f0cce1744184817f187e32746078cae82ff0c2432f86670ba203d403586b10d521ab4355817f0a9215cc1b481950c162aec6528c3d0b72311a0cac65f0cce174435486ab1892329c65a8cbb07a216f45558abb152610042498a9882ff0c240bf860b0da247a20bfc65f0cce174407a86b10d5a329c65b850108060da42b78405196504260e280b7021205541854109816e0714185810902b231ea084c65f038a199c8a2806b016e0c2c08485d108e60654355817f1872321c64885c10c160d9c55d817522be24b20bfd15508b6031c35486ab061210341358aad0c16306c07480bd0e121e44393873f225205fa206d17f193d09ae184865f0cce17448aa845b0d5609ac305821515761e4438480bd01d2301c2e08c1284d7116c0638c491836083c07480bd0e121e44393873f04d60a0c87f817b020a05445e744058d521aac18486d11552154460d4109818e199c32f85d108fa11fc1b48109191243ec65641098212323c65b83090c1647a2084c65f0cce1744280810908060d9c3058c9088071aa435583090da22aac62485bd19750da61f8860121de01e2185c0130cce197c3558b85171a2e5c5d183090c1617448d28b94838b042c8fd40b780262e1c0aa8c55038a31742348c3100ca004c5c380f5032a451435986b10d5230241b480b7017a03840748bb318ae021402684030616316c2a4849322ba02a2201c04d01ea01ac03c40b798ba11a461880650e161e343ad8c5306c602dc1df43699812315462e8469186201940ca8369017a03a462b84730616316a1b4cc5d08d230c4032870b0f1a1d6c1858c5b18a611cc1b180b718ae0ee41e58c58838b004c5c381552366315c1638013170e03d45f78c5500d61ac435486ad1812042c36680db0ade316c280885e832b065415b82b5187106563068c4e80e731ec2808c8080e30b1c16f40138026022c03886a90d5607140ca8031084203642024013802646bc2018073080a0b2c1698368880b1aac038834d00e507160e284038dce01ca1b4cc691896182c639407380e6093684590da80e701cc0e2c01317e105161b1912280e7004c8d7807100c21aa43558073028a2fd48d48c91010e06548ca8031038a020415c860b19121084643845b08e211dc2028c8b191e0f3c0eb9100838b05140e282c1189d051603980710d621aa43578365028a47c41618403049a0da423f808b083a10849039226828b0d9400980710d521aac2068145011610845fc803103290516206807303de0d9400991af00e2051420182c1194e324c8458c5517b2075435486ab010e01c40ca81012116004c8d78061010611a43058c3117b20bf40a187210f161c3405e80e501be302489a8bb2881b01cc1b2801300e20184354840d01161074210842300620d741b590e317ee300c5f6916d007e0f2423683bf0eae1e3c3a78387002646bc2bc826104ba1662206c0730cbe19a40a2908b09d1100e35986b10d521aac206436980262f5a1b2c0c704df036416f424d802646bc0388bfd1806450c8c74145802646bc6018bed0e06463a05bcc5d0b8230c2056c0bd0e161e343ad91ba80e7004c03886b30d621aa435582c7236610140398bf51916021c88a81950046043c1b4801317ea4654030845b08f23224643836306c901ce16386372366004c32f866908f602dc03980ad17f902de009847b02de116c06980cd23661014163807100c21aa4355826f17f2020415b908b032a) (q (ReplayFast.packedGroup 6 0x16c1244c259852073c6124c29985239ac0eb8ec4985307540e881d91cd92f1607d8bc4984b074c0e88e86983f1bfc3ac430b83c203ec1854c1da2821bf260dc19f0125306633b8248982f14b40e14c15807e0f241dc8c1385aa01d2607cc0d1f7a0f7c7d94c0d87920f4c7db4c0b9bfe17046f94c09809a02a231ac4750c69301e0f181150319301630d84569803144439f4571818e031431b456b8ae21ae42b54bab81262eac0fb4bff81ea2ff6029907c97ef12e4290853d0a2d2fd606c849c97e71b443214bf181fa0b6a2c8c5910ce52fae15086c897d314c43644be781020adc88f4be5858a06520d9c1b30aca0b7c17080d9014a127a5f1c4b109a92a6e1518a9a97c30b1407c82d697bf42e41244bdd83d20d3a5ebc4610dc12f4e03a8bd1a3d602525e0c0f517812f3e8a0911697970b1c16b41dd80d607725e3c2b922b12f162b08206978714bc3644bc1858a0b7a5dfc2c503da0d9a5ddc1ed17412ede25890d6976b154c2464baf86be0eda5d6c1f7012a2eae37f872e97530dbc1d84ba388f62ab25d0c2d321312e7e38b8700973b441c0954b9985ce0c325cbc42b01292e56379914105552e460198248971b154c0fb4b8ba14209225c4d179088f429c37441b781e206dc22380a8970f16dc3024b8580660eba5c1c54f03ee47648bc4b818dc2445a5bfc4c702552aee85c8242955b0b4c31c4421a2f230840be427182f610841384aaba142092a0ddc0a90376081a54dc44901550aae0e7810722f10a9e15586c5054d2a663b6848c952716a41d84a8d820e071c37e824d02f60c1c1a34a8781e2111405549898e0224168a4917886df0dbc1b6867291ef0b4c1a7485f894e0df4264447d820a11f20b7c07d02dd12b60709166894712b4251447d856e11f2411c08123cd2066073921c8f2301f48f6478f8cea42b23c6c5d321691e2e35590b68f1303e484141438392050a3c3c1c918e11e1603e920c8f07016c121477b87ca42aa3bcc6a9213d01d6030807482f701fc0bd409780fa025a136c08104d905f603f817c830301fc0c043bb80ce0eea1dcc0670771024e03e80928813020c20443b780ce0eda1dfc067077d0ef603383bc84a70194129414780c6051a203c083080d025603e80948eef121c2164271810209c23b9c67521351b963c686e48ed71e343bb47178f1a1c5a370c78f0dc11d8e3c787628e9b1d343c347698e9a1dea3b2c74d0ee51d563a687548b0b1e142c247618f161e0a3a8c78b0ef11cce3c587328dc71e4437146ef8f221d422c2c7890b09005637780148dd71bac00a46e98dd20052372c6e500291b8e37180148c1b071c306425580da09523adc68b21a91d5e04490be8dbf022436f46a78cea1a9a3a5c67521251d2602f907c8e8f03ec843441981161062057c085015d02ae04280aa8b5f19dc2d7441b8116106a20fc08b083d0966036825884af01b412b425b80da096a140c089050109e6044827884f7022413d427d811209f2190c6ab06411a8633a86a089af19e426b45198d52146228dc6a90a351476354851c8a2f1aa428b40a9810a02a2053c085014d16b633b85ac8b6b19dc2da45b18cee16c22d9c6770b65137633c84dc89b319e426c44d58cf2135226dc67909b501e603480788d4b19d435246a38cea1a8a193c6ab064d0c8e3558322863f1aac18f473f810e416a0c7c087031d0636043818c8327021c0c9451f8d52147a1a2c3fd06891ce6028907e8e6f03dc3b4472b80262e8a393c01317391c960098b988e43004c5cb471f80262e5238dc01317211c360098b868e17004c5c2470980262e0a383c01316fd1c0e0098b808dcf004c5c646cf80262e82366c6170d91183603f8105033205ea2e2c6dd0d9106ee2248564837306ec36381b88b7f186c154447d81020744184847d02f5140e062863888fb1084138446f8a9212e428e4421a3ae1caa20ed1af0d52483c3138b6488071d343b54345a35a01ca126c78f0e49050e0818142842b47fc157419581fa0b7a085c013171502de16082de80e709340398bf100e62fec05b91f117ae2fe41b1846505a22fd45f782b700262e048a291b308422ff460083cd02162fa40b08bf28217019c0e580e9180901ce0398c7700e6100c0ca4073883a065405b821502c2042c1688345231a01ca10ac21502ed042e641810b18f507760ee80da88d300cc1d9442185861714319441d816e065400991f1170e05846264195842a318c10a8c69016e08540bb819523e2312c32f866909d205640858c82838b05342744195816e0b4410a91f100da30bc06680d708f607140ca4215842a02dc00984171719085610a8013172e105c05b440d83d613a210ac0b7081a085420bc0f5239108568f880130d521aac5d18b870c160c2455682150f221d645ca846906c61aac4118627077d10368da80b705864632202c0f505bd100e009816117190da63428654866b0b3431d427f80d2014403c410b8d560c24085426b8a06195205bc0b70cbe19a427480131712056463041ef81121acc35786ab225609f20e2c0130d621aa435686ab1712302c63780eb0a02036c23a856f18d615445718337155102f638680bc832b1acc35881bf18960c2435486ab18162ed4637819b0a02235a0bbc0131711042e3058a86816f484c05b80890d560b041408025002605dc5c080f501b6) (ReplayFast.packedGroup 6 0x32c61968cb0a44b149c0c481bca447034406082dea44309847694e459c8a33341308e36a43f0974789521d80da468290dc017004a092290cc0d301821282316c6f90eba0f3c316521786520c8290ac35f078a0eda281c0c70a05484621f920f86d61062288c51121c148368699138a413029c05590678656419a903c501030147f625d83730ce547ee06080bf06d6017401a4253856a094a210c1cf020e066421051f381d601e28f6c38123d715e42cb51e98c96132a2b7c52d0add479e2f385990c921a4a8ecc1df2105475e8e0864f0c1d474636286c3037e06f402a80aaa337161c8cd4c8d8b5e16b402f8c8c98f731ec17b51cd8c46472e2bc860ea38314dc28251bf8c4215f430751bd865a186c05282aca3730e3c1d08034a36f0ce41aa51b580b202ba8d7ccff1eae46b61e48f58a3533d047ad860b1ec946963108f64a343161c2e6519d823e0be28cdc5f70b594656343857d0ca9463e242863ea31b15dc32a5189891618fa8c0c0cb22ff00ac89c46258c221b8c31291f4a2ef124c2b95173823e1332713c53308a938567138e15033635da8b7c2e505ed45b604280870a6204e40e05167823e07028b2c68d09d1457e2948c669c4b38840cd8d6e9ba70a146e94e138af216626d6c0891c2636b40cd819d1c4936b67098085011235cc0cc8daca2bb032c064808b22b70d4403951258be21a4a74dc4f1189d3a5e25384ca9c2f12c434584e89003022c0438523096614723fec0190056090a3ecce9b1d2e1ff43ec80c90282032c1a3880105da4492402c2df054d200606480bf0f36203c70b91430d721b6c7c48207100a200270bc15702a6385a74dd1550fb13a5e3ec91551d35384e0428089010e365474b819f1c25455619f83370fe9454e19f8800a2a30ab48a6c0cb017e0b7a895c019224300ac1244e9b8ffa032c06483471d361e6c3fa8085010e0d540f88e1702a6448475d4e9b8fb2050417686810601385e04280871b6336c470b4e2985da4532402c0870f361fd4402817503e63a6a2c2c5850dd536c68958e29033a36c270bce171d3545360ba830ea28f128422a4f8d8a6e141a7c4c08b010e226625c851c907b00e403a91eb0f091ff63ec8141010a021c7c488991f1a1ff435c86bb10793e3606480cb068d20f60df814f03811ff67c690c5228e454441e914d0ffa13c4402483d906613c441e5151810a021c8a7c52d040206fa8a3cf8d218a1b1c8a3914d106613c441e82010ada14d419f90cea29b1a04176914b86660c028a3c6c7218a1fd43fe84f1100a08042b68535228b0cdc8674f8d8112021c75f8f8d06123f7244cc0c91f121f6406591450d760cb41a388989f130214043815702a606e244cc0892286203c42487d506663e241348898a28b1f640428087228a07c40a7815703821ae48a1880f10920ccc1aa5145810a021c0dc81bf023e054c35c9143234e1fb28a1c68b0d4544d60cf81991b4144c606580bf05b51f663ec88149c2f385c0cf8d98a25706640cd8d788fe306746dd47d98fe205043ec912986720b94892c6850601448e29b881aa24337740cd8ee4a23f0b241108256a21b0b0c886511d80b202aa88dc4b109d1445e31590e4a22b09a418651138d6a1ab4113c227045219ca887c673045242c2886c21904ad440e2e083bca203149462450ff81de0a4c05550fb81f2077c06d50f581f243be0f080daa1cf0b0416d50df9f260b047e350d587021672866c4a70a0d42fe2f3859ca17b01ac27550b78af2166a85ad08301b6021c85850ad884e10946bd50ab86c611941e9909f98260eda201c4fb0ed21bea00ac4030029426e01c84270129426633284e8a1271994338815709d142462539064a10f039c22e905a96ff01245bf508381120b2c06d507f8a9613da38ac3df098e1c5403a507d86320d2283cc2c5069d1c5638a812aa0df0464870505b80c6443a7c8c05f0b520922482c1cf120a1ca40bd4ec580be00d2743c20b050a4792736c5b30c2e18640574e6b88da16e41dc4df38392451c0a34cbb8c2232de1988267063d32d632486d285c303bc05542d985c2031416c4cb384d2188c7c84cb18a6602940e14caf88f641da656c627195717843204ca98aee1662653c52d0ad9329629484d49947043c0c64ca18c461b5264fc6db0ee532762fd87729937135433685ac99330b2c1a74c978966135264ac535076b1a2c27143ab8756007c1da4c9381e202aa647c059087e32361b583ac99131a8433085ae990f0b9417a4c858d1612e429e84e299070ce41a94c818a6e433263fc5230966135a63dc6510b2d0c4619b831098f301f40408288911b020c040888c98ef06240e04c738746136a638c39d18df12c426c4c6d8be24372635c2e506720c02634c66d0b5e16b402f836d0759319e25884d698cb0e8c2d9488d911a184e311861298c3149c6304c6386ee1352630c1890a3131761ce90bc98b3162c01a4c578a6e1422629c67d0d293146165834c989f132c3258694989b162c2c4803498970624624c4b90a31080e19486c883f7080c0fd80da988f04e426b4c45824a0692189c2e70625310e10d827a987f020c03e8c3e9883020c0408c3c987f121c21741a380fe01f40f981a2987b15e430a4c3b894e142a61cc2cb0636466a619c01b048530c6292851c985f01640544c2b8816467c1b590909853))))) (q (q (q (ReplayFast.packedGroup 6 0xfa47e0806d1e9e09746da8f169f7f10d48368c7f07593eee7dd886d1d3e3efa81ac53109b93a7e74f8fcd8ac242f27dfcfbf07ca0f7c8124fbfa04e0f6c81e4fbb9e66084a7b8c19f01c20252436c06910d93cce034806b23b539a62988c6690af215c27a885a9ccf1c5c39445ed804e005c29485ec975b067c5d64e5b885202525cfc04101c22e7a6a7c5ad0cda136a6a3c52f09b9342e34685cc9833161c2d64c0f8a761d343914c0d80d642525cdc627067243925c9c6710cca13b25c7cb8f1a4a0f7c7f04b8f87a60f146914213842614d485e478387a20f7469e4721879e3fd22e7c3e51fd5157e2af902707d240a22afc3df07c2411a2aec3c907aa0f4c81b427987a60f3c1ea904c84270f0406882130b9e09e42af8783079e0f241e9855d171e1c8483d85728e4303440ca455d8e4240d42ae902e971f09e43c18c0d04f21e0c1e983d51f9e084c13c878307a601b40128f5124ae097478d47838426173c13c855f07822e3c5c983df07ca40943c18fea97270f047f6903d07b61e0c8134b8f84f201b45c98f71171e09848234b9384f20fa45c792231f812e3e13c80d1171e06546074b8f842609e4012925700da488c3ddcf4f04ba3c5a2afc0d10f762e3c2af81951f7d2e3e9118fbb07ca3ef23ddc0d1079e0f4c3dd855f1527488c7e347bb9f9a412a13cc06904f21eec436d2231a2d1eee3dd87d180d2488c68d47bb80d20f2c9118d188f071c840ae85728e43009c00b84d30bdb14ac1d642798782034c060827909390b766a783c51a8d09e62e78213217a09e416e806917362e4c1e28b8e85bb0b7403480d1032a346a16ec7210abe15742f680d100d20b740ca8d1685bb0f0406880c100d20f141e88d470f061b2430d82dc8f0701a406880c10d8a49343c1832d05bb0b7468a47838046005c91d813e8e4317b40118017004a48a43c18c1920ea0cb409f85e38962329213cc27901a2030416f80690bc517b603590da8bc7347468b83d11a3509e610983c10bc6110c21a85cf217a008c00b85ed20ea09e41958721027d09e610983c10bc6110c2e790bd086a17b483a80d1032a009492b844504f21c861d19251247617f213cc0d301a201a40118017004a04fc19682790c6e1c843dbccc319e60a14685472181a2033c1a680690f6e1f443dd83370c4634ea2f6c0d1019e1aac8ad45e3804e005c33c867707610d161a287208b9f17b42e7923110fe494443885e31e6517b62e7923110fe215c27980690bda0f0490c878d0d2d17b62e7923110fe215c27985ed0782034c06083cf07aa21b490d80d3018201b454984a124b23dd2436c3c9079e0f0406980c1094240ba2f6c5cf246221fc1e080d3018201a42f6886d10ae13cc6a5902707b6493a436c5ed00d221b46a58d3d07ba3cca436c5ed0782034c060886d204e0f6c81e849b19ab14bc5f1486d87d23cca2f6c5cf246221fc1098e6910da17b423f923110fe01a4012885709e6399c72d486d8426034c06083c1094233522f6c3a310da17b47994f358c9a0bda799c5cf2462437443f4cd580da01a40128f6f19aa3522734c3c101a60304013801709360eb472d92390d1a48d2733cd4b19ab333c92b825d19a9396e0368f71247e3dba66acf3507ca3cca667cccf07ca0f9c8234ccfa07a0fa48204213842601a46678cd51cae0f9472c4cd58426396c66a8e9e8427084c1ea83d31cd2084c1e08e6724320f241e78e5524b636d471a525b80da097471d4e6784260f4c1e78e671cbe3356034806b0ac2058a109c06919aa084c1e0921924b5084e035806924ba058a108c2130422195292ec56124b7334c1e58cd091231d748ab90a722b2002c8bc45cf8a96173c24583c101a60304034889109423522448c5cf0782034c06084a11121494e2c385ae9a0f19b433084e89123122c91880d301a201b40348d071aae13d492988910b8218e46ae524d8c0e18142c385b2a497144c2a444ad80fe12b22e7d24d07a60f2492585cf09160f0406980c100da00942508f75205e495c92cc25d1e6d495e2d48c28a49b48c492684f50fd649568b7880ca49b122c1e0924ca4a713d4277885b24a31a3491c524d81a60304927524b89160f0406980c1249649341f4924f894240f2926c3c101a603042509040a4970f4c1ea848b0782034c060921b894241322e7c48b0782034c060921b0b9e0f542508e628b9f122c1e080d30182492a2e5c5cf0cc2172a90dc48b0782034c060921b2497128472b52498a5e319a90dc48b07820f2490c8e55243648c4303521b80da38ec2d4825d1c693a7e1e092189527009c00b8a929b6b16a490d4b9f833e2e7a6cecd9d1d3e06746da4d9d833e06646ce4beb88962faa639c4b10a5e31ca888c67d0da537ce17e82bb1be5336e30d80a508b1332e1b184069993073c8884cc18472460a65fccbf199632f40cd8cc8997f32fc660819d19b532fe0cf8199197d491e11e859c973f02545cf812aa44b0cac9125245807e01d41c386ef0de9490e3799127076d307e60f8094a48318643644c1586be305291fc06d00d20f2c1f28d02a47b097468d523781a6033c0359236a4771a2c91cc06b223548de27484b90a913f360ca8fcca46b200c1288870a46718dc2e75231a17a034c067806b0a921a2c917c4b909d148b631386d2a4570ce48635229802e009430b861b0495) (ReplayFast.packedGroup 6 0x18ac504530b8c5627fa984c057015d0da61728368a60f08f46434c3d870630f421882850fe13106293832b1881265e4bc8997133a0e0c26684a507694c1611e82faa6070244218530184261fda97fc05701514bf60f98354a5f708b42da52f9824a4bc297bc0f101514bd611682f4a55719f495552f3834205b4624418b8982062c28c52f1a4121332977c3f300a60fe2976c58725d71a3433952e98a5e10d423884d5096a12cc8cf42038d56080a973c14f09d54b9623884a0a5c7469c17b82e514314b8604584b709aa135c1b5813500694b7e8cf847108b14b7606b834ea5b700c48cf52d98bce17a4593482d842620b296bc2c105014b560178031050203648cf52b781aa035c95b52d3823e469a968cae115ae4b348d58ad8a59f122c2f9863ea5870e645fc4495892a036a013c02725854b3633a86db0d914b2e33685c6a5931a1419c86d4a58f07e406d52c59876047c0b681c0a587034c8cf52c18d1a138a95fc68d0ba14af609291a6859b11e416692b6a4e349c430a52bb86e60dac2d652b98452086c2d752b7850200cc8cf529d93d24a744f752b589e213cc58c52b38cda198427152b18732466a957c1e3022a063a956c33913614aae2788694a55303ec25052a7a52a2da2952cf350d254a8e2fa858725354a8609282fa983317d460c529f8d0648b294ed1ab13d54a6e34485c6a533189c5ab52978a6e122c8295295894e4702949c12522dd4a4601a82f10ef712f4339427984f21dea805c53720154a3e00f8248a51b13c4267528b804a034414050ed8c4643b2944c05f08b14a1e1d382410b654a1631390e4a507076c06d5281874e116293fc5e721b949f63458672a3db17a48f641a183e6068293dc48b0c8d49e611082c9050149b6087813ea4d3076c103525d84360922910c62b1565482632982f6a40f13bc27889dea3e31aac9044bab81c22eaa5c1c1cd17052f9e0e88be6a3af012492e46f188d61bc233fc5d70cfd262607089888c5b039c3164f15a4423b826e9cdd31e292e8607281f68eaf19bc3ab455f810a2e822aec55d0abd46ae31191d6a2fb074c9034ca78402329a881c46d22052e5e0718b96a1f70b1487d4905820e241260dc0411835208e15b88229ee305048d5479180721e4266dc52724d932a629192689897088c12c424780be091a203c45d080d228e0f388a29807079c42d47afa2be1eba5fdc0411ee12fe62998cda97df17546544bed83da23da5e2c52718952a6e0f08bc48f0b03c454d414380c6050a3bcc0df0f09004e00987788fa701fc0418bfb17f202045f791f117da45f460186670cbe1f4a93bc6a90d56064c018819101ae467c0f280728237079c08d52758db6450a8f9c04d23e530060f38c00836f01540db515d8d5645723f4c7e9015649ce00e801f04f6036420d52718c9e142a936c1890a3531060c48519110b19c485847e9818a031c13d803308351f9623d82cd01b51f4e2e085d111191f0e24385548f831f9493692650a6a310403f808300fa1f044428c3f0862142443c8377070621943f488588f83499429a8c4100fe020c03e8c790fa630fc218850910f20ddc1c187c30fd21f02936c7e51882020c03e926d085e499443c86c30d6e49be23f8568a4db30fc62047d38fa6221630c8884a4d701fc04184a50966142c42e52698312486a933c2192271310604180811882185c429c61310a53106620888524cb020c04086129883499c932861b1882214a933c08100fa08f4145526598821f4a931c56d029e13923f2c7e5194b31e43d947e9896632923f2c6190fca31043f452618bb608d4654525f8586096a92ec4c7025d2f56017801b0491000e5ea8003001a427a92dc02f0d560c9c18f90d3065612e40c7475786420c9c1948756a4b3043400d8031076249241d7525784320962928c66f0b99493e1af83baa49b11e419a4253841e094a925c05b027d1fc61c190b68fa31f443f88ea2a47f14a426b523b8bd2177c2f78b78999f189c3118b228f1b17c42f08b2484f309e43c6477b84f2356c3bd8d6084f309e46674b218be617c459052358baa17a42f38b248a232c842ee8b1c8237046c2884ba180d203ac5d05229809a0fc48f94c0981d63022123c28f0b52086c123521b8966146290cc1e7194505be071846302dd476e339836f22b7163c01a440786c2109420346df84421b7a86dc11b0a2a4382451c4772495226e86d889b0472228a86dc233046a22d2319c68d0b8d18c631880d90c65308631386d4830330840c04fcd80b2029a378c07f00ce074c37892148cff19fc3494fc185ca1952799c53303853a7e06980d10c6d2eb60d580a89527129c264498980822eb2436c0410206262242dc513031d215e12185b28bdb42a41df421390da17b41e983cf1526084c08f806b00d23a7c0b147d1833e06646d147af80d613ac06980cf0f5d17b64368213023e01a43e883cb078a3ccc6a085ed0782034c067806b004e005c2758857075a1ebe63f85488bdb21b43e883c5079601a47998d4104260f042f68fc10f5e1b6c2b9806901a241ec68c47af80d2047c03581630402457c3d7885b024a1faa7e0c86d0fa20f4486e4f3384261f4408f8f331f9a0f0406980c10936215e924923110ae13bc279887e931307244c48f709f7707247a7c10322f136d60eb917890db21b49118fbb1f7a)) (q (ReplayFast.packedGroup 6 0x12bc2448377034a0ff40c587a90c520ff46df8125251a1a5a3d4c99112464c0c59b418b895e12241bb81a50c2e10ec1cc83a7120e2fcc1b583770cee022c1fe91f11e72062c27788ff189204940b681a11589062e0c583770992133c25281250f5224c4345839711e13ce679c8125265547c65f984f123864bec09288fe97e7244c587848b15be07cc1aa8bf30ab1241e5a792f912451bc653b859b8466321a257c48906d606942cd8617188212bc1b5919f08f20e64378836b233e11e433b861720ce10d41cc86dd2546241c85fcae9158a45c494b4907887e0ddc1fe8907023e3ce6267929509de2c52483c32b261e3cca378cb0f23864b62257c1a509120dac257859b978a107a257cb4f06560ddc1fe8617087610fc6208b5d094e4b142664489895e06941fe859b091218a4955869787fa1a5c09286f103e645bc0d3894f0122292a378c963085e2b4a34bc931120e121c321861f0c4e4a8c496462993062cac489842f890e024421744898b36069425784890a4a1a5c31486170de230644788c4902da4d524b7c6270c8523c609288f1125a189c96488cc8de324c457f812525e518a630b8b5918322d5c3138adf2592295a2cdc4af034a2d3c491812522de29a2244c4af034a166c205841f018e11c423c8031003e029c09f848912de3ce2244cb4f16ba26444918b37094e04940488d7b188a36046c28d891afa122431486f10995166e30b859b07fa1a5c8f890bf254d47c685f8b588b370ff45a78b5d0b362dd460c868b16e2138c313866d23e21902591c33106a512be5e281a5095e2c8c923840b08f23ce61fe92d9254e4a8c79c52d996b24a8c7985247895e0cac33b86ab0c2e14cc36483fd0dba42fe60c8f399e624a545b286270c86190423f848b0ba60fcc58a4f31968e22545ab4b23834a12bc34b896f881611c462990dd09e213d42e983f3161d1a5e30b90dd18a6177459184f125622d5a257c32b07fa2d3c5ae8c3b02da12bc79883fd16ba166e2538af12642314c86e8643256a174c23f83f2895f19b433883710f16107c30b85b2872f1aac01a82ef23b506962578ca90a4612cc28c816d07fa069434b896f06ee0e5c2cd8dbf8eee241a1cbc377072e166c452892911fe17a49234697834a12bc6548523096614640b683fd13222db49ab90d7163217a464b8377248d06960d284af1952148c259851907fa1a5c4b7837707461ddc1da8b3e8d2f05b429184b307fa2f9c9ab41a5895e148c25983fd034a2c1c26a83770d2e1ddc59d90bf12f11a5e1cb93530d2e4ce427a8a3c960f49fc5b641a5895e32a429184b30a3205b41fe8dbf26ae25bc1bb839d034a1ddc27a8b0692df325c25741a58d2e17bc583896f034a23fa6dfc52309662f9e1d184d49647174c2f785dd0b5a161c59144af9e7212bc5f3840b083e031c23884790066007c1b8836b049602ac6df4be797ce0e5c1bb8f39095e12c41da899d16f608f496c859c97cf14bc79c84af26c612c426d8be7023e0ff41da899d16f608f49a382f8a6c73ce49b144af895e0e8c904c36b083d12be1fe93632412102c20f80d908b611c40198371095e2f9e1da8b68895f09ec1da84ae912b14dc94f44af933a225459f84870a6e470462b842f1f2a192c257808f01222f9c36b5209a6c648249ad8b68a41314bc9b284db023e0ff490491c0a6cb14bc30b8027011619b425a85b3233e031c238845900ae029c25b832b217206bc26e536396ea4d6e25883b4a6a7179c2f78b1e9e733ce49b1935b06d6107c1cb84b118a64b049a9535b99aa102c20f935b01b2035c019803106e209ec26a86c726314d8e8f3841f0066007c1b8837306d6215c36184d4a3cf0e8c66a4f399e7226445b6823d23cd42fe11e90bea6c3047c26c535f80aa029a79ccf390816107c06c80d7006600c41b8836b04f61354363853126313ce69748f38a3e3174c2d64f39874614bc30b84591e72467c1b884d49e730e8c29786170d1e19e40638f3918ca19b426a4f3980ae1b748f84dbf9e620ed46df4f31876a2dd26dfcb69133a2dec59f823d1e6214dc6df8f38a6bb14dc36b535b883e0dac1b8853109a94d6608f8c668b374d6c29184b315ee4d644b1823d05f21944631859aa6b706849acc11f18fd4d5e59b8923034a26429aac2f705ca28bc0d088cca6a713d458f867f1645325e2918c96a6a326349838a62a69f14dc915534d82da430a9a5d0b106420b2c13d5349890615529a3c65323814d161988322a68707cc1ad534187c60f741e89024a6734ce48b7533f86d601741d7533d84ea0aba99dc68d23b506960488431034a0ddc08f84da96e746fc5b95339823e135a99bc1f3236d4cd633285cc9b7f10ac6df52cba596138a999c239190d4cc61b884e29e6308f47988f2f0c7a1672997c98b252a2642996cb61252a2db2995d29512354ca61c1859ca64f44e42e650678d56419a992c62b26471a0c369532186a61b44282531f82da0c8a98ec23d1c254c6e3688352a633063c1a78322a62f0d6c98b828c98b316d42d783a718b14c5e0cf82fa98830cac29284110312310428c866d0ce21e2c19085b3059610fc13d81bf262600948ec53158cde1e2a97dc6970ba6132c267865306ee4bec17c5313813607fc0df52f3a5e62dd2988c2fb05ee194c32684cd0b2a1a4a987c1f106b54c36198831e9413) (q (ReplayFast.packedGroup 6 0x34406280d924e646e424f91d126f2056c1fa44ab811e12ac6298625256912ae86284ab0b0218965e2853523e116068e18b0e895743144898b0c87ff3234634851c841b0c8c1338610811f1714047820d0956278c4f989fb13f2121c58389f70b0e17dc34685cd0c661b7c16886370bee161c319847b0d1a0cac1ff833121d912ae10684ab141617144f384010b02280a255c5c5041a431421884ab255627ba218c32b14022fcc4f24211a6de2cec17782f1237108362e2808f041a084459a843116bd0ffe1ff831e8bbb18cc168913888632da4135c4870463188c3214211846210c4253832b042209ac7c64211a18a0cac59c937b080241940b68b730a6a0842218c6f1133909ae94a826a846343149bb420d841a08c495584308b0b1adc2da44af99762cc2218d0c512f6166c5274231930e166c52d420d8b8a023c11892ab041908ee2c385b084234d142fb868d0b9a138c36f8884841b083411d84a720be065c183890520be01fc200832b032e0c1c33e84af05ca0c0c17a82f700ca0844023843087ff19c4271423b92e6166c522420d894e0cac2c98b3710f221d44c8867d14d20b9486e865505ea0bdc2e98575041a08b411d811f024616c42d783a10d864de40b685dd18760ffc2c245838a6a13aa29cc331254d08c629c8231218a160c4c1859b14ad160e20085818656185229cc231218a2cac255c67d0a6e12a631186d2846343141188b288863419432a905f03a616040828b02846343145a7832b17e5023e2e2808f218a481c11889e713be27c442f89fa8463023c2e290c5240e08c42189021135110c6218885f2042268a218d021134908c604790c5240e40844d3408f8b8a431419588f108620cac9558583162e298c5b4886910d6263459a84ef06fa120c17284c9099e10cc2aa842d0c9e12a42558127011e119c29c82f504620a1431245839f1a09ac2c1887d89de217a2c1d295164d09ae59f8a4d0c2a1a1429b82e504d618243694431865643144788197060e2c045358b391636220443e932f16be2dd49bd82e506fa1a148328655080210c499681d30b0616040208123160705ec89f86e896032c0427992b516062fcc5894b01a042291451b885f14b523c64788b011616470c5a44b0196024dd2478cb2916a229445868b41169e1004340869521ba0f74478529588024a524f0c9e113d24a764f7840125394dee59c932f16be417c5ba5379837a070407680aaa6ef0cac5a48b5126eb2d648e08b2ca6e7129c82f5371803a00cc1d6536fa68a1e2c2d74b0198a613d45808b0b23822c3a9b6c2f50c9a1a527c6c4a71f194dae2c5858925bd4da619593450c2e16b42d7839321724b7a940c5330c2e028494053678d0a1b529b2c5330c2e007c05083a725894d8e3119188a6af15249aac47b0ba14d4e8fb824305de0c7a610c68518414d3653584ef147d4d1e172868105fd062e451818a981b06140c18189010e162c2c490a3181a4b7a9a2c66f0b164d2a13dc32b06420c8c99582ef04f54cbe5af84a716a14cb62668b50a40f481c4ef8a0309de27c2903d32d240e13d44e9532d93ae13cc4f54cdb94a213cc51b442f819210ba620c6171882336a8a3c085011602fc0669146a657021c01092f2a6434ae413d531fa5b20c7a98bc025045609dc06d427b84f64b7a98ac08700564d2a013c0c101a6009c250844e90af00cc00f858910ad1f8e3f187e125bd2746243848b13a14c3e29b89f8a60b121c31f4c0d8a92303213dc0d104f54bee0ef81bca5e70c84191808925b14b86043808906454b7e19592d9006a06149a54ef5a5be40542a98ef4a5bf153c2a68ef0a0373bcc809855120354b6617782f10069421e0419086a5a307fc0e180eb02c54b1696f8456a563115c07884a0a54f0d4c5785297825644240fb528d94b6417c522524786d6106a8f8c623222147062008614a2cf19dc35582ef0b1619ca880c401235532ee2be862b19764392831c64b066218442838f3984ce4c7a352c5f50d4936fe17182f4995318c47fd4bf38c46100483184890c1e099c198864f064605b482f4acd959a4b245224b3b8b5a4c542da4b078c4e177431f48f187c610b2217c0d503da430a0c5cbc5031610bc478832b07fa18543118ad72592293a4cbc6172561244e2f790dc920f177486e48ff8cee185c83348f186561aac1fe862311e2185c29985c50d1e4b449648a5091e3188c5a0808b07fa102c59480d90c1e12243278331269a417a2e2c32b0cee1aac30b85330b89185629b8c57238205b4327864b0c2a1b5c1339344895f12bc52d4697a142090a217cca9004e14c419586ab085e107c019801f25c110be33b8617085e1b22257c6230c26122430782670662193c191816d0a151226311860f0c921b52217d35b0db9069635d831e831712240c581a5095e1a5c217896307fa4a544c588a5024a4aac3d4816d189214944cb442f834a062c24484af0d2e0ff4217823d190e4a8446647a9824a0682217c92915ee4cb409281a1085e05b48808b3a8d2f26444918b6d024a4c12257c98312262d4c11e931715bd0a2e17c828b011a459a244cbc507fa06940c58489095e4cbc996823d252a18a66438a60895f2f141fe8b470a6e3cc428284a5258112260c581a5169e2c1c5ba832b07fa2f145ae83b5187613ac338816d064242c41658bdc8317) (ReplayFast.packedGroup 6 0x2ac0df814f09d11f8e29381890cea0cac3458f89097230c491884130fc21f7e3ef92d88fc31aac887934a8d071a0c36b47df826e02840e0467d88fe11422e1c5790c2115f64ae931d15c912562be86870c4209442e1448f891e1252216c4010859171611c8bee8993121c32343a795b6270c98e895a85e30b44906418b8b5a017c1214027804e06240c585c505e228043f084c9074e17d44d589c713fe0ce488b45c5804e062417885c524620e9c2e985f50bf621d22e2c02709930bc41958189268a149c5e2842f0b8910c606b849a804f062c0138a01004e062c987818b139a023e91589b0804f062c04789f3004e19f4047818b04d6278a047c027031613242189365011e185c1cc85fb0b5a162c2c487e2886313240c584308993009c264867d87324d9430b808f065617ec44a8b3a8993062c86289e1094e14dc83284ab1349084610889c0895f11dc2054027804e023a1ffc471081508368838758804f009c2fa85d3031621d4500930b0c81009e0c590c5041a14cc9b28617228e009c1c983ff140227ac49e87e113e60e9c96c816d18760ff443543ff831643141ff89ef095e274a1ffc20d0c2e14cc8a3802706ee062c1ff89f913aa12be245823087ff129c1ff84ef09910ffe0c587df074e14dc13dc16d21990836106818b13ca08340c589e3041a062c4e08537042348ac4d2420d83164314195820d14022fcc4f9420d841a27e44ea84830461083694e887d238227720c5c2f1218a0cac13d818b0a4e06245e2842f24620e9c43b86710cca147404583ff0421062e13d818b05e2431410684af0b0e1a2433e87ff0c46200c41c8aca90074b2441c8a428fff0cac4018884895f08340c582f10ffe0cac42b84af0ce223dc64a9324929346e42d648f794be2b9c478c6232591215e30a853708024c94568922b149112be13584ae9073121c32147ff841a09ec0c5832b0c2e4d9441c808703061ffc1cc88570b5a4c84337936b063e03441a747ffa18a4d9441c816d010e009c4788393030a060c30b88f70cde4b642d787ff122708b464348f78c2e4d94990832b063e0d3c0688c59045a321c65d8a5e91e314dc7c693250c4629549648adc804f4d942998617004e4dac2d648858c2a3e3429b8401159248ac520420d84f6062c17890c5041a161c3448885100705b419583ff26de16bc17192f48cfb0bc4344921d0b0e0cac30b853326ca265c1d385af0b5a451c0c1839325be4d4c10c88f70b910ffe35b86a0841b431433e8f310656244c40183ff02da2ba49a2820c87ff14dc1ff467da18a185c9b2883902da23c433e48398c2e0cac41c49139f1a2ccc5b2848712dd23c61cc8895981a16b233ec67d1e6122164408f8d15d2320c5304881968e2b7c9a78a568b8b21dc33886650a3a11dc20d801f06d64de455d85b30d6e17140ae86a290ef42c464c832084f721a413d48758c8e19042458cce84f70bc42fa827b178a14d41ff427b85e217ec13d84990bea174c0c588750c620ffc4018535067242fa13dc2f104f6310429a85f507ff0ffc342922b22e21b4a1ffd29f14e509ee0c590c505e217d447f869f07fe185c2fd85d306564d9433e816d268a2aec2d9839304f60cc443ac8030d0a1b5493d8cce9007298444a8a728cfb3e345b28b150c4e4b3a1ffc63105b22d5c144c6271f4908361728c8706b60bdc11681f1023e16bc36181bc831719f40c5832b05120ffc5e285350c461b4c36c8649066208321ffc32b0c462b345f9880284234d1410883fe90d3174c378c6230c8114e64b98bf3130d0a2633e818b05e22cdc57886f105122f1429a922b14d10a264c890c5169e0cac9a28b5d094e14e41338287051208b404685af0b621b0c1bb9173038114e629c83228de3174c2fd8647090a2c6233ec2f1031619f43788c410a6a48c499283a70c4617d4369868514cd1bc6195861703164d94378883996760e9c1c980cf01a20d3c13d46f185e2062c33e88ff0c461bc233ec877074e174c2fa8b710c13189c32043a78a66185c1958b3b07320e9c8a39368831706240b690c50656062c33e860910711b2e10c85cc8c1318245718c8314b518262538c3b20be141c9468acd0d96182241ccb4117e62ca233ecaf114d20ce4953418b83120bc447f818b10d2188c378867d10072b8c9648a5a8cfb188c0c4832b0c2e4d940b6808718760ff433e8a2910721a149b586d50b5e0cc49a9467d8a664b24401894926d619f2435c6230a660cac65d867d0b0e21c49b546098c123f02434c53303124d940b6808716ba264443b8af1094e4dac285850707fa4c6c33ec6170c86190423f85d308aa16bc046822d0519062e8628b4f0316188c33e46f18bea1a7c16c86311f4919f686285330c2e190c320847f089e0e642f98b0c8c4b13c42ab45c5865610bc0df91d1010a21a2255c6230d0a1b4a178c4ab0c4a1714862808f0a4e0cac33b86ab178a1b7429a86c90cfa1bc457f8ad50c46121c36c8555066213bc1788ac68de319dc19586ab0a4e1b743648189085e14d437884870ab207c48e880bf10d3031442fc34f21851bc65268339167e188c36c467d96b209ac596462589562bcc0478bc50a6a48ac535458188ee106a255c32b011e149c2e286770d562f1429a84ab0dba1b241788331219d0bc6195852703120c8c19080890ce20bbc17890c30a3a)))) (q (q (ReplayFast.packedGroup 6 0xcdc50e4a01807601d24fcc4f5151527be0f684ea93270164543497192e2264c277898493d70c140b549e388e6126a4f0ca89067e28c24eec4830ab527567af8f2904ba34a24e9d221156926c60e181c103f243824cec0a51c4d26469a68a58931b13c4509498b9e92487c688498785e60dba001c067000525a653e833f1449258e19c8337143d2566575853715e5253e29692cc82230444089867283ff07fc963493b9e92098468848f78a663012444c5270a2d221625d837490af0b9c1728a16906719cc08b84e88fc71214323467d89821462255c9a1067e26d2207c7e30b3908f684b8c2b081e1cea114d27f0452215c11e896511e2254211ec857004e14b4255823d0cf912ae4e788f1136508a686284ab004e1b6c1148963129e1a1419c86d70a6a329a114c0270db614b4442868b0d4208a42e988f71276129c419857912b120ce8f689368957431401386db0a5a1a2c35082290ba620cc4448969095608f486a4889804e1b6c34586a10ba608a4296931d111120ce013852d11ee20ca4c1c68d0b9112ae56284ab147925ce06280c3069d215e42b899c92d326c425589cc92b347ac1c08369128d24ee8f68968911347ac1c0888891ef174c36d83a7138612ac4d342298a5a08041144889934612ac4df423188fe08c2442c53d17891f7e29685728c2b14b436d8539840215ca255d22b0c8e14d4937442f8656060c21744918d121b6c2fc86a084531b6c8bb408f892e124406d40278452185401384ab16da023c5b785390ce20b8c332866f13fa299417b811f0fbe2d2c435c53109ad1f7e34086930ba613148ca8b6b0b9a13a41278141060514e630a802709561f7c4fe8a650a6214e23efc2290c2a009c2558b6d011e2dbc1958b4b13fa32ec5b5868d14ca0b9486e82f70ba613141b485750b9a093c36f930d268d12ae4358615004e12ac3ef90c5110912ae862886b0c2a009c255888598a613c45298adb269e2d0a435c615011e009c57c886b14e21a1419c87df26ba2d8a435c615011e009c57c84ab16c614dc9158a7090bf14c4623483393de295c98389828fe31fc426b47ff8d1a19cc314c58d22b508a662982288c2b49fc11444ab865606242558bc48453431411444ab8a8e21da114c08f004e0cac1148b6f16aa2dec3ff867105c629c434284ab16c6129c30a8bdb0c5112ae5388b7b18c214d425547ff8452023c0138b6f16aa2dec19587ff12762d8a3ffc88906560624293832121624d2c0198bc5097210bc2a2851d21064c4c20d4229811e08a44c98a03047a321c535457d8af20a2e31186108453023c3ff822912ca263429b922b12a108a63ff808f110a08a4171885710d63e340b684a7065615e42be86550a66185431486850c160a2c4d94229811e215c04788850ffe15f404788850ffe08a40b68f8d10d508a604787ff065642c49a586df045115f6435857d106508a62bc832b2162099c308861f06420cc41148cbb0a66217c29b86d70cf6193414585d11411217e95f8b668fff23dc3efc52703120cac338866518c214747c485450a8e217c06880c50fbe106c00f87ff26f123de0c4832b21620c841659315178a10bc42f4885811e27c44c2823d190e2962440d1d3091921f6337863290d74d444fd485794164c1c53b483393ce4c1c52647e3898e0bea29cc2e508fb4d6417b408f811e009c23e8a6508fa023c0138aed11e22db223ec08f08fa2644500823d190e29a223ec47d0fc6023c1958539046a20ca23ec08f10ae11f449e48578a6608d433ec6230cfa472a419c5eb1c251f7e29381890656104c3ef47f1823e0bda17cc16d037909ae2fc8772811f009c3f182f9011e1fc413585371066440447b48338a6e48ac523426b96c209ac59747f186562bdc56791c115c915f62008c3c811f009c17c87e3065615f43f8853710662204047823d050e099c6df8537063e42c4198816d0dae141e3258506811f14dc04747f18fc60be44428b33090e17ac323457d8afa215c195883315a6273411e90c50bd64ca456f457d95962ba44e2895d047a15f42e990b70fe21dcc1bb8ad70d722f8a42bc9592202258a17cc2f9004e0cac3f190c510ae21f4435493b8c4618a243ec53710fa23de9158a6e90fb14dc31186292456294a435cb610c464b2452e485795ee2b9429b84ab145518a629b8cb510ad0be617c86290a6e21ac43e8881a456253a43ec629065620ca435c6290a6e0be419585330fc648ac41990c511023e340b689b1047a0a1c1468267011a21aa419c5370af2188c36c90630da518a63f18629127611f44c546298fc622144fc823d0c5115ee591831e85f3009c3f1889524620be44b1893508fb17ac1d3c2391c250be629b90c5065614cc0cb83a710fa273411e8f8d02da17ac2cc86490ca215ec36b82f908fa0a2a1d3c833074d225657488858c4621d243ec5790c46215e29b86d91f1a18441988f38874f14cc1d389cd15be08f45db8be3158a0ddc42b43a78d1614cc33a8623074e2edc2588be318ce04d409e8391072e21f44df8ac30baa4c721d3c5eb074d21f62f4918890eb17ac320467d87fa0a340468287216e182c1bb867d0c8521ae19590b103820b8c8ce48578bd21672145c23d051520e63118fd290073cd436b47e38656062429387e30d163e245e284b90a8e151428e841b003e217c9bc80c50fff) (q (ReplayFast.packedGroup 6 0x222a995c0cd0192327c2a451818ba64602994c36308ca0efa8c0c689019a032c8c09232a64b022404387d906461aec350481f8112021c19483228f9b021404482a70bd6221c3e68269103d222e2f5888aa6430c24698531d819603241a7531b810a032c05f8019011200ac12488052262345a6a8c4b90a3d340e6a885bb1a05316630b8c58a62b185c2d6528b855e0ac49458bb0a6274a14477530f855e4c3607780a8a6170c7433943598a9e0d62175c5e9231d0486175812105ed2ab623c8aaca5bf268c09288bea59f489c2e452c793fa08d449e52b58cea0c125c8c05f17220ec24c7c2390466263a953c65105e9427e84f8074a53b039403a5297a29204943988b8ca52b449c3ba42d585aa329a946c6ff17f54a1e2a5849ea4e7449c3a7526f888a30ba60fc0e3194e109c60f525b83aa3d3a923c5770b2d4886073878683fb07f42a1856c8aff1a0434943038afe0c0a60ec0491839487e342833f0da9143e0878c0286e30dc4287919e8a2f486428b521d84ea0c925c2c01d1709486e02a80aea2e745cc6335201859e48328f8c6190b5d2f9e2978be696cf11ec5b34b0383ce2c0a7a9cd1d1ea6097478e51ed839e071c0e98e72a3c70ba417b4025806600ac012801d06564c7a8f0c10303924a5a8e8c5210a5a063a8e1c6c30d8e0ab25a4c04d16914706522836b00e546760a98c66a2ff457c294917380ba135274cd17f1d3245ca8c4c6170b69136e29884daa2ff067c8b9503b833e06646c94fa39fae16f47aa4f73950a0cfc5164f6d839603a438848718d0e09444384e9d9f463c4c12f8f488a0f14dc28386d286ff0dfc2cb4e2d8ad203ec2b64db39b663db42dc8f729b6716f42dd903a9b37366c0ce81991b65366e6cd819f1d39388e7118d7c9c2338446b84e2b9b06387c0cd8e309c3338640cd8e2a9c4738b40cd8e1a9c2338440cd8e22a2e736bc0cc8d9691eb0f1426388f49d33067474c4b798be22de2503c233046a281a8b8d171135a08cc4a55171847208d4499469780a21a5a5bcc5eb0bc22de28add17f01b5443e01e8074a217428461450ed8782329a86ac4770a26483a861c477241d42fe27f818ea16f0bf40a34703a4ee1c0a84fc6f90ea213da84bc03900e9423e06180d7093941de2389246a0c714a42b94fd380363f4a80dc2ed061d3fbe040807f1b293f4e01883ae930f00cc01889869f8341c42b947558eaa1c127d2c0510492090c30c85ac9f1303dc1f884a123e6126423884569f031b6c2b94b8d81d22e327becef520353cf6463825112413cd62c385f50b5d0b2611082c922712ed6163920120ed11a61e58bb4888f0dac2c0430386063cd403184468497017c234824a9e73017c12543738cda146428e83730b013cd617f830303aa45e2798c47708311dfe29d817d225e1dfa794c4bd09d13c2636d86a09d6b01bc49dc93b1f453a7e2e085bb1fdd37ce13980269ba7186c16c46e986c2012c3744d61835e063a671d0d304b12d0e01d8105033203940be8b4300e9336e0eb8f4e999311ac90a4cb588be4852097c71d220e04ba653c46506c60eda64cc105038e05f25e9c3df08522f4a646c54f039a2e82634c11518053196054801f08351c5601d8714983b0d7c1e284c70709050e5fd8c1d028531860788471087202a400f84189063148c90d46958d161a54847806b00d20c140b4469590961a5463084f118ca43144184c6590961a5463084f1217a14d491590c50ff5318662390bd0a6a48ac40646958d2a311c91880d1019e20341a78339060a3f72623c68b108d310619991a28d2b19ec34a4c3d86560c82619c52f09a930c667f85c11a4921fe291851690e30bb419982fe90973a7c438806d0b96084c42585f923c621fa438c8712462241c43f462d88be18b247bc0a511ed30ae30d92869837185c632455f83da157a606c6db194d2fce0708c1a962b148458a467d8a4e19f259bc619166d291e3558a46837703c40dd4bdb85de496a448c0651be506ce07881b288a7018c448445188a61b0c228478787b600fc03a40058c5a0f3c85387870022001484f4bc580fe33225cbc05121912dd602e83ac96e703ec8c54b67858e43d25b2c537218d2d866718ea704ba3ad25aec3370da92d5e042808b08ad22262ae8d43111235825aac32b0192032c1a7932a969f4b6401a8131030a12f45954b4981d602aa5a3c589072a16b25a1d12f0de92786238849a932327844c84b3b883e01ca59bc58b047e16ba59ad2b905012cce0c3813103812cc67aa825d1a412cbe01a818525e52cae0a5811c96533cf46b0825d1ef92c8e0ef8876963309a41434b158a7a3122589c4b126751dee346877a961f021c04490b096171aec0e14b079ba63e024fcc08b13f12c0e0f6832096033e146ec82851e35250e19c8337128519f60c3867c95e31b248f081be95a711bc28d4431818610c2566c05f0b592b160228b96831719bc10e818a957707948704a8b805e30ca4fcc36b006913ce4fc8a8f09e62a824fcc4f113f12a1e2a786d10a9a3c22530d17900161b8252bc2cb050109b6305826c948f00cc01786a921c2442c06b8a45a3ba01ca521c3710831278666d84f513c1287619b835491130f1c6a544c18a4e13040c388890b021472444c5271112146420d81872145278651a8a3709e228fa4b1c96313c1282e19b8a0e9413) (ReplayFast.packedGroup 6 0x350c38892031a0909b615c826c995f32bc6d5d1c91ae132be2db85c1195e36226d4c0f708e6335c6b680691a5635d467d80db244e2efc1638d711af236240e58943928a250c6b4445388a60eda680cd2b056634026a1c0e701d2350a6cec3c3175d364e11382809ad710d424e4d439ada335c65e4d3b882e35d2695c0c301aa0b7c6ba49ef83d227ba687c72324060ef2686c28f05b534162db91ba9a07117c3b79157242917b62f681469a0333e46ba4cfd81fa360422f8d7c928741c46bd8d7d128635d43ae8be5214e42dc6bc4a618ede1db48a48a6099f7006404580bf004235fc6c3807907e236046618d7c99f301a407a80da99eb020415b915899bf0dbc7624cc3998635d4074845d17fe42b46c184690bb61dba66bc1611aed330e1e58d82996711b41de437188ee0dc2612c43520ed304e1958f3295a7455c1de4a19997a0f4c6c1498d92a6071c0e681cb1ad636146bc84df09c22e9c5d2898d240235c2505c30723c9263661c8d731afa056465e8d8307a6021c035898d1b1215c45dd498d931a440c0038c12931b11b42e08081057a01ac0328ba7174a0ee412e9157240635bc37d898d22b2055c60a80751ada35ec01b81c7039a072c6b58d851af2021c08a84e109be428483e836f00692636072895382ae35b24a2c1591aed250e2e0835f08da0efa449c29d1325223e4478d43079e40ba447c3c30792355a445ce991c29221e4418a2b067e2a0a441c339066e286243dcf7306720cdc50d48739286251419f895290df39bc2a68e7290cf258c43383370fa20ce44c6486792d213c4431ca29067e2a02192c3290649218627889c709e20494475485195c223cc09289ce909f429c374484986be39aa0a4c103029121160d8882a907b017c1d9483981be20f2415c055027d209e02e813e9043416c229881f80220eda40ec81d1e563d8c12e8d2a903b2074130825f19e92076787826319fd0c9619281e5063d206e6ed8cc304c23702407cf1519cd202e0c582448feb097c1308cf88fdb129c28247d1866e0ce450b41198232063234bcf530fa21a5c67947e78672282a3e8cf5304c6097c67e47cf81ea1f3602980788a1b0f6481e443b8876143486147c9876200cc79c47c5803a00cc1d847bf89624baa3d2c12505ed00862f880208eaf1f44715463b873a2f8a16bc61b20d109a689c85c8804309a4010863a828b389470741099b523a4c0ce8e208043008406480cd017e032c8ad801900560d3c084881f05ae090c34b41098212174c995868b0116021c0a2851d0d721a820a2c4b92655042604580871aa2008406480cd017e032c8ad82610eae0d3c0458089010e04247548f451e8614048a9881a8213008406480cd017e032c8ad82610eae1f64043834f184a0184045808500f604247588eaf1b263ab423383d501be0adc0a24109819603241a782610042033405f915b02120b7c7a54757819603241a78089010e3d1c7b481091d6d1a5e13082631e1918ee2e982690042032406680bf0196456c18282df1d69176e8ab8ca68a3f185c8a3839916ad11be0ce8daa84d34534134430d9b3a388a134d31d0a3e174c134846f101e212431d830d10560ccc689430d8196022404383230bb61b14186463b8a3e212440780cb011200ac04385d31126095c31d882b064e0c8c3f6866f0d8a244c2d7463b8d2e0ccc2de8d0088df147c13485d30c761d5c23788408eaf032c01585870d124c9a31dc51f04d21d5c3d2846f8196033431d802b04ae11bc68147a58196033431d880b111e188c19c8d3a8eaf0334065863725451a5e04480871a1e4c8466f446f8b7a33ea186d26724a509a634b82690ba60c343b9915d019a032c064808b010a022401580870d6e1ae435d86db055a11bc31b851b2546095c19b87570f921f3c80587c48eaf0cdc0448cb31f5e21ec29b8866861b174c186915d019a032c064808b010e209c3ab86b90db611bc40e86370a36448c41c47578ba60c342f086a10d122082134c5d3061a09a440a430d8112021c191881f0d8a1aec3d24269908a1fd417687570f7e09a419f830c8f4b0064015824319111d5e3fa82ed010a022415392f50fb91a5e424880f0cee174c34b882b06661d5a34bc0210192033405f80cb22b645740448087064e207c18286710cca1a5c74e47578042032406680bf0196456c2e9875711260c147d14757817e008406480cd0196456c31b85ca8a3f1f9c28f888a8d4f199492845db8b96022404383270eae4cd228fd15d019a032c0648021017e021400c80890056021c2e9915b069e0b7c353932b109e1994344851f064e05840af81b904921f346d687a70bb61e92427c5d3011602147849233109e1a82353c0cd0192022c043868b1e121a8435c8ad28a3f022c33180870a3e1a2404285d30d4e4224427c84f0d6e1ae422a8b5707da451a427c85110c2175442748618baa21bc443910110c12146439888f10c6440442847e7a3024c6c06580c919f616f4441880b111e335c1a787e7103e4c1c3e74cd7819603241a88cd699f7032c0668639019600ac12b808b1a0a022467d8d090b72223a66bc7d9019600ac12b80cd011218ec66b8d0d19f616f4405833f104133ee67d860b1a113436686860b1a75335e065802b04ae022c6998cd71a0a36cc17e880aa46703340659232a65b066c0fb5181a302))) (q (ReplayFast.packedGroup 6 0x63a5d6c0ed1759361602d90c89ad703849964d4980b20dac21f83ae9a7b11c46b54ba58a261cea424c3c71091223e5d2888f07a60f2c1e28d40974b2e9469e83df07ae352269ed02507ca34f25d2cba5204d360e167825a8c931a4c324864d0b2e0bdc1bb93609b03009c6bfc61b20cd35f634492a32342494c168c2d124cd35ee04c80fe9af3187c8884d7782760e7c26c42f9823e0be26bac68d259535ce34684b109c527364e692ad06a535c630d82028bb319dc9204577a2be12c4931437f8bb215dc1bf4ba5974a40f26b7c5f90e9530a610f85a118512df6311862716f935b6292861708260e4c22b4bb188ea128250cc2671762437c2b08ede851b0244146499b8b1e0a0208bc11705e526563138a18930312cc8af853d17ee3094272814f0ad525fe545924a92f70b2412d82cf063d25c62f0849492db3d041848f5492d7169430049678aee2fa24a5c4b118ce24fe0a984e8926735b44b88967126624fc4a5896b128e0ce42fa928512d9252e2fd85f9132a2e6c4a54933926624fe4ab85f91ae22582499c5d3081e24dc2fc893f173624ca4b3c9711ada259c2fc8981253e14d429b868b12f612e4271497192e235b427889670ba618244c085f724fe25fa4b8c9850a9625c42e98941133617dc4cc840f8472103a4cdc9850ba613c46b7899a8b3308e42cc4d718ba635be313929f0a9a18fa6b6c48b1ad3174c32346458c4e19121acd0cf06b2314a3aac045070a1d5404a4599a54e16623f8c2e70d8e1fc2635c68506720b9436b82f70a6e31ac50e84212389359e3b98304800b117c0024d61839207da6a5c02f00664dc462c83b0975301745d44d4389ee1dd43b591270e620edc05d80b903ed34ee235854f076e4a5427b4d2b8eb21bd41db80b900e93436233854f0a7534261ef8c8d22f64a72682cb8d22122dfa680c1050e2933f60df8055037933ee05f80c9040d33d62a084ea8a2f145c44c4ce7821e063a66bc05525ed330e08781db031d32f60768caf80aa02a2129d23b04a531767688ce704ba3b4a3fac7f51efe3cfc12e8d668feb1fd468482631e212fa61c1859697cb1ae422c4bd7897613a20fec6bb0d8e07f25e0c4710872102a5d3c08b08ee43ba229c4531bb52e9644783db1a952c2e30d849c95a710042844a198baa18fa137c06d04dd267630c85b2931b19843318c5c92a70ddc1fe88f6928b186c01340a788ae03c4053482186561aac33c8be88f0f186c4ce45ed887e4822288c10f1ac1114e7c382851e39105e35c8b0a86cf03a45eb4253a46a1442056c43f223900f601e8d7d08be11b42358d811b120d9c6c2403d807a35a405680dd04a632f46ba80fd01f236046b680051af90a7e062913884df086466f4247851e0b6201ec03d048e35c201ecd7d007a449c0568d7501f203f46c080dd04a632f41e7845f2206329c1de8d891afe16dc9268d73056a000c4c6816a848f00f489380ad1aea03f46c08253197a497c2db8d7d19fa46ea01ecd83015a094c65e8d75048e35c437980fd1b020f9401e8416848f1bcc0568d7501fa360406e8253197a098412e8d871ade35dc6c183e50f0e35ec1238d73056a35f422f898d00050756238829e815b35d46d584531b0e20841378d7d04a632f44a28d7f053e35ec1e48d7d08a6361c1378821128a35fc14f8d7b06be34146c4846d015a094c65e80610772455c5f281d505be35e46b682c101ca36a214fc3eb1ad507566be8453104234146c4846d1b0e09bc0568253197a2e9c5d2825d17ca0b646b78d771af20a7c14d856509420fac0ab8d7b1ad20d7c17e81d50bd925166be88211a0a362423680ad06c625141dc875922d20b7c16c82c1050635cc107826c928b094c50c48219afa360422f8253197a0f3c6a1826f015a01844108d7305be35dc1628d7912a62b4c67a48219a561d7e9118bb08ddb0b248d882ae815b02b46b880711b1217046be40ad858602b40ca8d80815b16dc88f8d730c6236246be8253197a02b46578d8488a7094c65e826104c635c420bd1b11add094e20b8d7504a601c46c4441781ea35d2129c4171b0e094c2dc8d7c84a7114c6c08d7d08da105c6c390711af60f1c1af83b90ebe1bb44108d7104a635d44a28d6905fa2f046bc425381ee105c6c3825304be35cc6ba8d6f05823432410ccc3223e35d488688209987187c20b8d3b0b95208620b8d8708a636048388d6f1afa11b46bd83c706be0ee43ac916901ee00846958d731aea082c91382c308e235fc16d828304d9114e20b8dac801b117c0e483cb08a600344104417882e35d2229c3cb1b65105e66b8d6d19f6105c2298d88882f105c6c08cd71ada34ac67c8d7d198635fa229cbff1af6335c6b68cfb1afa105c6c08d8307ae118c6a18cd71ada25146b481c919860d7c22984eb1afe11dc6804417882e35d267cc479058e33e26d9c1c908a536b631e8d86807b00f494e8d6d01f235d26d4cd73039633d2682d1b31ae91c4607e871086cf0d9c9118d7486cf34146958d75058e0d9a682c08b1afe11946be46dfa42e1b7c19349539af207546b481cb12a5250e27f853a882f335c6b680fd1a5601a467d87111b12105c6b88cd71ada36a46c281cd12851c46163918a815b02b40ec81cd1af243ac6b640ad88da0ae40408711015a170492f8d70815b020415c846d00ce350c056471180ce) (q (ReplayFast.packedGroup 6 0x41402085d702b233bc77e806101be1e4404983c90dfa1bfc77c824d20da05ec7808465068247d22ebc08d0ac205b43ab847f1ce2058c482806901ee0c248aa8ed91432036a2abc15302be39c467782ab0e3a429c37f86f90ef2385421183c109ca3be41e48efc89cb42ec413403789ca0cb4141814b1dda066c0e38bab006e010409f8e4a86b30cb419486c70d821acc35d84b122be15dc2f1813306b201ac8ce815109c21f644c38e211b0a434c4ea43598d7615dc2b0915f24320d640af8ebf0bc6457c35d85770ac20d640af8dad1bca1aec8af815f0aee15842a584e59d020aac8a487311ad63bb21b9c33f11790d660b486c70d7612c47548304861f12c427241a1865206841968b15180e14f427541a186520cb40d084b90d8e0a0c2ab867b0d1a0d6418783730d06205c2eb87f111cb4ce445d45d7a1b24bf486e887b0fce175c31d8886902f314c27a881725fa219e19c8337133d205e45b88af0cfe18ec45a46838652155c1ac867b0d0626d44d0833f0dae14d4715468389721b1c3418421a67228321b9c32906b20dcc1418329065a06842ab8359061e1a3440b43738d8e12e43419339142d0c3e363896306e6280c55b8af314d6215c9158535189205b4187437392c61b1c1b98421211a194e173847c88434bf4472437391724bf44e743598aae19ec0d08329065a0a0c329842106e624a44338358925323cc472c8e118d6233a1acd2ab06b2239a1b9c6c71252219c36b8535189205b41b991a318a613c453e442191ca1084494d2fd10cf258c4338c52884322e421084f1116123964e78c5309e2270a329c1a10aae1a343298a03102f241c4ff46538aae0ca442b81a1065a1a3432987a5124a241c49046538aae06843468b51120e2d322abc6c70972194c28c81a106520a0c6368557102e237c4d987f1143d237e29a922a902f42344e78683a5a631fa2abc6c7097214640d0832d05061a0c2ab908c8d070ca419681a10a6a1a0c9158a1f24560cdc97e88ce8d072d445018ab7257a249208ec11d0c51194e194832d180e48ba2abc851234e273a219c4b909cd108662988b886e70dcc50f896323450dce8c9908d266e23820d3c33320350686196832903421a2c25c8b150a7a3ac20d0c329065a069c21081a1136a22ac19ed34313710686194832d034e10842ab81a106521aec3638ead14fa2a840f991b71425068635d86c71d5a10842ab81a114f62a042198a7904d61dcc19e85d30c4e4c120d0c6bb0d8e3ab42108557024a1e94172885705f64be452081a1045a0ddc1c1816d06e64b8a2abc8d1190622ea210c6bb0d8e3ab4210855723be22b22abd1df1382271c4e18433137e327413587731392272c2e9896688670df424184ef099e156c0cf843288433ab434582e708421a84329918305ee1a0c3d288170aae17d446ec969250a2b72341c68323be230647184ef11d5194e1738ead097232748c182f7102e194c1fe851d02da47148c988bc902f0b9c3d288168ca70b9c17b8683098e477c472877711d510862108c9d0ca5205e2ab823915b5194e173918305ee477c11c8e9288430b9c25c86530d060bdc21088e511c623ac9a485351c49108627f91c7143a05b42108519225214d446392df26922302341c8e7121a31ac461465385ce1e9417b85571592289455f8ad9232606644ee4557943a06648e341a78d76069c3b944cb83e6287211bcedd0c7a3b8a0d3c329065a0a0c5b886c7034e17d425c868b1c4a155c44c83fd1d6e14d42e984cb139a194c11b91cd24f6276211bc2371371194e8e689c88aaf301c27444cb8ba6132c2ab859915da4d8c56045578b322bda265c5d30b32132c2ab934316d9155e2e98237152249ec55844cb91b624a411bc623066e1b620d3c6bb0d8e3adc5b8868b09723aa427184e90a6a301c44c83fd034e08dc94f833d950a2b7495e88ee846f272c8df89cc834f0ff40d389cd237e276c4ff89ed116e13bc0f98556834f0ff421181a7046e2a948df8aa2846f48ac19b868314a9069e0d391df11be46fc46e41a7824a0bdc40186530c9a0b9c19d833d0da60bec265823713a613bc0f98559102e05bc0d34b718d1612e436386bb1d6e2dc429a8eb118912dc63b985d304d63ad432086270c462dc49a1892c9e2b1bc44e64eb584d63ad4788d29f13953ad61358c9d1d6a4a7c5164eb5a6663ad21b9c6c70d8a0dcc2d94ed393fa22d40f989c89d8b052c6834a419482269446092bd14213ade29e8e249d6b221c8634eb1980e139a15bc2bb056e3d0234ac69524713abe61782a69d5b12e4754c68b18ce3a7649f875a9d33066450e4e9391da049456d4e738d2a48da715c6c706520cb4712cc49180e13aa711c6650cba19ac3388d929c4304cc09d80349ad7071c6b545778a5215da5a1c1c71685342601f8d08801b03a400647bf8cf21efa260c02f0981332e2328cca976303f45d84d9d88be367267cc08b19f12f2e07e8bca8e1f02143874e1581be425a64cc199193100660168018997b06c465e4cc38352330a707c07d1fdd376e258917e9b83078c8824db38cbe199c2e686309b5b03c49374b138cf22c4a5cbc069172d2f6e1779316965f0cac5974b5584422f6a260c01b0981006600c8b549b5714ac8bb4c0f981e3d3a6d4c2450492086c8e14d8981ae081a6c3c0ed185d21fe25890c510fe) (ReplayFast.packedGroup 6 0x1dcc2fa9333123d0d6635d8329065a108427884f511560d6445444f5865a108427a88cf065a108435d832909e20d6447044f58d7609ac3b985d30bea13d22f7c599119113d6196859924f623ea278c8ad11e61dcc2e985f5098b1664476442189ea108426291a6884313c427a8329006e108426286c70c922a3c2f792a48c9312c431d8ab10bce1922278c4f5065200dc210832d11b213143628aa109e2174c95244f185f64be4988822d06ee16d455844218d020cb41948421098a22bc2788814915f0cb41948c4f10291a062108329098a3a6c53e4421865213d4363868109621082340c4b106520cb427a86c72686239227ac037065213d4340879993724d0c4da4681806e1a044e383530f2f0ccc4d5468189ea068434084cb13891a0626284f521a214dc0f990cf067e268227ac037065a0ca436386b3115a22ac4598c5309ea13c445788b118ce04cc5f1863b116a12c46bb87970f3219fc45b9165162622a40a082e30d02452a430d0711f11200e079827e898b2184262832d1152220c4d381a1135200dc4d5880302ea3e32441c6c726b1218608f86c718ce220c26288611449242e4838adc90c30cb4441803710c2314a441c883024a00dc363811f18ce131452893431105236e2fb92529107314c08f86c718ce200c0d0832d110613c48a285371215220e01b832d098a231a401cc530d8e0ca41968803006e047c6338883154220569a188d4898b00dc1968329098a2054810888389e2236409289b8902b1b1c194832d098a047c40a8c6711a920563638329065a1314401811f006e319c55081f30d8e0ca419684c506b6200e08f88d1136a04946338a7c898b0cb401b8359098a218481044c5806e06841ac811f06521b1c6338ad915ae25a429b90ce86e70c140b2435986660d4a0fec175232500de0fe80370672237c1ac4171937a05c4470403783fa0ca419681a1006e0dcc207cc6d143d0dce19b88150a6a0dcc8a288cf14c605d48e34373a19e26ca1acc6c70d7615b40f88354806f49d436386bb006e14d41b94037a4ea1a2c363894b03fa48ac64f81fd006e0ca41ac8337133e284c19b85d3081e4a7c44185f514350d6619481fd006e068419684c51006469c1ac44c582e613141acc9a911520d644d344c585ce13144618a4f02ea4712262c4c5024a231436c85051732182c46648039006267a469c06b00d2059a427c21324561fda40bc6231261205636386bb0ada07c450e4811a50a27b23f8c8d3193a166446d42978062007c09f4023845a494a00bc017004601a414b41fd8fe20ca440881fd05ca28320fec1fd22be047c17b87f0902307f48af811f234e1fc635d86c703fa1fb44e790dd0bde179c4df863b13911fb62588ea886e70dcc27547438b322b6a1b9c1570ad907f61b986c70d7615b40fe82a524e91a0e311863e83fb0cb40d083730d8e1aec2b681f1050631b40fe4557966e25221b9c1a1065214d4196855706e61a0c4d092bd14491a0e19f86831c522b5a341c33f1c524af44e245d78d061cc22abc8d1068229f21b9c373218e22f21acc17521990d06506929313690a86347830483fb42344798aeb10a243420c8ca4309d105fe1308f5082e3049455340378d8e1aec01b8573040a07c42b485410a6a0ca40d0832d03fa0644141817f24ea05740ab816122be05c450e82a11c3e334c7068e5f0556429c3168e58854348ac0b9c99f11760494509417182e205cc45e89a1144e28940928e9682e70cfc8634171832229f44688811102a26d453f812501b6387c6698e0d1cbe1fb4159817302e2421a0bfc6bb03fa0d2436385730ad214d40c8817f0542314c84642a1a456314c50f417f82fe48ac0bf8c53066e233c53181751d8505fe0bf8c53146105fe0bf815d22be0cfc81088511ca105fe19f8fdc82f70dcc0bf40378652068419681fd032200dc75f832903420cb40fe8191006e05ec1508da305363a9c02180fd0a961b1c35d828306923b0c1a0856d1d4615040e58bab0eae057c5b0806d0586456a1a0c32d15360a960ab84ea852f04fc0b3417b8652068419681fd03223ae401bc6c70d7600dc2b6817b02ae3e7c35d86c7006e15b40bd815702aa065414d82c313a905ee2758037806e05ec6f283590ac205ec19686bb0bae05a40b58291829620aa0bdc54b0a86158401b817b0aae0ca41418341052e363c155871d22d23764148829b1b9a36f4105825d1046371c6f782c306990a5e2b0817b00de00dc2a585570682058c030835903420cb46308297054a0a844158dad020201fc7c28f1b1f863edc73e820b109e0aaa341d14905550d060a983408aaf0cb4194803b06921a0c0cc80e50aae1cc439786f7225e01d430683731bde40246d683c920090dce19b83728d0736ec1508ede8aaf071c0cc8ba082f700dc2ab90a7055605ea2abc0370aae1a0c0bdc17b02b2363c1508e7c8d071d0c08f80370ac2150c19686bb0282058c34185d706520a0c6ec82911b9a208c88c8dee8d071a0c6ec8291053637341058dbc8d07047c0a08163065a1aec2ebcc091b5647ca2abc17b02be0d0601e82a11c8505ee66282a11a3500de2b083590a9606841968329050600dc0bd819b038e35ac5d58731008200e48a482ab0682054c0af8cd8868338340ac8cd282f702342b085410a8601fc0b683491de607442ab87571c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e0688017019e0304035806911a605a409c820681a30344144806900d6034c0b4820100d601a488d84eb0cf62a6c1fc85d30d25034646980d10fd6047c92a4809839a07da144c06b00d20a2200bc06b00d242f40b48017040239ca144c28902d1034e069806c8513080400b40d3a17a14d442740d1907e4c043c785f901a2034c31c80c105be20fc1448808907f01b406880cf069e030416f83391f2d20b6310863e80db20b403590bd1a0e14d491b806d188d20b6416806b217a341c29a806d108e1b6c135883e80db01b441fd29f107d01b60368d79257d21f65be902285e319bc332866b0ce21734178887c91cb0b2c71148e38c2e0e8c2978d4e8b6317ec1ce86a10d6e1ae464d45858bf616142fd86a10cc216c246bc6770d56459c94848d58cf204442688d8491a3162c10c85ae9183013c03c4145931e4b1a084c109028922f645e819d033638ba45ec03d033236e245ace01033e3c0a459c63d1fa122be0439282821304240cf81991b2122ae2f58b20910724e449b84ef1279143601b82b0878f0f1c2864871a06e411c1e1904c85a3086402882d1053d21be03e80831b3d215e6879178902b0ca418f47f18846106a168c2d124ad1f9622e8427091a474c04b42d18432014489982d089b3388426c4389898e01241c447978a6a1e5c2a7886e8f2f1e5c74747a9855a1e6635b85728f2f154473842d185a208643a1c0510492161c7d2411d8cda0472319c141039247b40eb8ea483bf077c10342d187de0b4410c925700a209242d186328d0f014412446539e163bfc2e08ed686f7065406c837a8c93492c41385b28c77112c61745ef80ae09222f4c5fb0f1d14e684a8982863302243f2411983ca0c6408c45078186035c25044cb8cf22f0a14fc29f00f1131634585fe88fb014c1d9444f86924b6443b4421a1520aaa1bdc0fd09410d66499897c86af1b0c35b85388683332c5e48ca6867b079c23b90e300624772199c6650cde1722181c4551f9a113a0d3c0a50c364b120d0c479241d05e65f3866d183505c62f58598806f0cb419486c70842069c181803711c20b9c0b8847d122905c6181803708420cb40d0891d094e069c19488e105ce05c44978931232a233a01bc03708420c0c0d3832902f22adc36392bd0ca62d420bcc42103420c0c0d3832906660cf40d3832902f205d42108303066604948b78a1e82f3069c19987a902f10cf695e8aae86670ccc19e8329060610840d3834105ca287a1a0c6c708fa069a19ec6c70ca6069a199c17903e610841818329143a2a9a181c17906064d0c0bc832d0d760ca40b881a70ee6174c199833d117e32742f7433d867a21c43f8433d91fa32742cc892686671aec199817906060cb4363832902e21fb419e84ef19010cf648888d510e2230a199c17903420cb419481710666235c48c887111890cce35d86c7065205c43f6817903420ccc54f8b4510e2293a199c1a10652069c09291a725262852181c1a1006e0cb435d86c7065205c43f68179034e0c0c5548917257a2d02181c6bb0d8e1fb418188d91542049442b82f686070c0c4908871118d0c0e0ba92bd188229420bcc1a7084200dc19683290d8e1aec0bc8a8111d62bcc3f692bd15b105e60bc81a10d761b1c194832d08422bac3f68ad714fe23a495e81a682f310840bc830315c212c40b88afd0d8e0ccc57c85d518c6491a199c6c7084205c40bc830315c22bf431d8ac70bbe122c31f862115fd0c0e35d86c706520cb4210817906061fb453e8175034e468c0bc86bb0d8e0ca43f68968860723cc3f688e682f3129c01b832d034e05c419486bb02f213bc181868b0d42174c19992bd118232742624333950a29e464e8a0d15060b94343918c8607108401b81a1065a0a0c84688f302ea2564866417988420cb41418f8d02f242340ba88f282f30ca41968171034e3e3435d833302ea22f447782511d2e049c343817905ce01fc253918d11da32744718a9306f60c0c32a4333868223420d3c03703420cb419486c70d76069c3f6833d138627144e38333219a14dc4e2433d865200dc1ab833d06b60d4c0f9879686af0ca419688ab02e222dc43888a88667271445681751369069e01b81a1065a108419481a7137a22e44fd8175139e280c0f985590916121c4ef89e7176e43344f841a7806e10840d089fb0a6e280a0b8c421034e0ca40b88359139e00dc50181f306ae26f419b89ce82e310840d3828302e242341ac81a115d605d401b8af305064234189850718ae182c57f417182e200dc21081a706b20ca48d39343156d05c601b8421065a069c1ac83290d8e047c092833303e6220c50e81708667319c5a841a786b21a3401b86c70d76069c19986a10ba617d48d3811f024a319c26585991695132e3638359034e0ccc35d84cb0d1a1a842fa85d305ce0bdc08f812518ce1d0a199c1a706b200dc19486bb0bd24d0c3b985d30bea0cca2f4c26b14f21a0454185e90b310cce2cc8ab0834f0d6401b83290f320ccc1ac81750d7609ac32489bf034e268a340c5f50ee5192601b86bb23be1a3435085d324f6271a199c1a10d760ccc4e287730ba617d42cc8ae486671aec1ac803703420ca419987730bea4d0c52d933316b50cce4db89f313520ccc97e44f58be649ea278c16300f203d407b8fc686b31aec196803708420d6445988c7124a) (ReplayFast.packedGroup 6 0x46dc51f4c9b964e2c242008b169887310c53dc31f069e288e18f81e52161110e221861c8ae70fac2b94889911215b2508ca11067e0ce453d4a1194220cdc5114457a5ca115a509c0d925b921f625d927c90e3188c94c43758cc619841ba43c7878e4d0443e9033079640a21e3c871078e40bc1e6902690fb0f5c1e290408bfb4c3c15442538bfa094c43e496992d20cdc19c8a1298c7415c631460ba0223e3c305901e9903404c69b83cf2011313635886a90d5e01cc8e08c4c83fb07f453b488988e61272403c2c324191e0e2b9856b0a864742237c46f197d15762808d5485bb22242ae878305b915962b28e448ef71dec4038034825f040c0978f4e98ef00c41d84c639612121c58d4721a41201cc89690f925fd11be084825d08dd173e2e7872083fb24c455e81fd16d130966318cfe971f2e3c6124c6b98d616ec2de8ff098d73d642dc8f648e433fb43908d2898c73d641e78f5c98c33d4491e8f1a93c301741d84437886e278262cc0df01ca36ba3e4c5a90f91314e7878dc3050a3d02627c48506fa02446f84c4d88b2102a624c2d32309311e01d803900790b762ae82dc8d9719b433186ca8b9f173c69383cb1a49173e1e985ce916722cc7e74c25984a3f9a620c0d922e930ce7f88f650b7a3ffa612cd2907923fb260dc6a90a4e17625fac18700692f9e8e38e99234d2f6e24992c297a70ddc9814bc9811202148a849eb9812361c4f54bc3811202141574bbfa3e633fa4c0c9810bc52eee0738074973347cc5ff82b0827304e41948b0f1732267a5d3c32917330bbc13a90b1064a339a5b9c27512b12dc62c387be96db16a45fc4b678ef61ffa5b0c0c1016e1fea09ec2af25ae0ac209ac13d026a25f25adc25113952d465fc89330f0d2d3e11c823512692d36245882c8133026406d4b4b81be2d2a4c3c02b130d11a60748468800b0394002491995022462551c5f71545276e40089da8fd7149c3f5498d8bf62632260c03109812a062c48a8090df01fc43748e5862e23924b3c6ab12cd29860318a60969701145e9477f83a61dfa5a2c02b17b52d062fa8d7c930f00744c34b2f839a34321b3c1cd06cd11a622f84688dd3020c37449f38d164cc24acd2e112b1145e28b841b01ae328c4f94b2186de01741d94b1d8ce60dbc2688b74916722cc7e34b15873a178a589c6b70d760aa2170c29d05c12c160a884ea8bbb2cdc2c385dd15452b5e0b5810d02d10cce3388665241a0cca554c18500690bc632e82f0954b0714338814d160613aa237ce11207611bc74a481b984a0fda0e2c68d03891b2e365881a81a31a340684aa38d1a4682520ca410551133e09284ce9543188c4e64a9f8a2e31fa265c61b09952a461e88d30950b267c6334a838c521722540c393262927ee4fd91a094fb0e8c98a47998d861e62535c03314d5155e30c855694d700c400f90e90c3229aa53cc0c501b2127a535c0210ba623ec4be85ac949f0b448d04a438222059a218c4312195290697f82ac943f00842e985b50b5e0ea44be418b8cde062c2d74a1b82ce200c0b24a19818e362250ac401237d27ee16883f693b731fc4ed8c9693f3089c15449f3906211dc28bc4b30a46145a4f6c6790ce61ac426b44dd868a05da25bd17300690e9601b82ae872314bc1d284d709aa0e444cf43a58a5e12d425b899f074a13722c6c58f0b1927763e681628b1b19b42c6899f09ad17be15485ef0559276e1c6899e900f12ec3ff457f890e2c122bbc5350aed14e6295857286030cb4176c0a50a6606fa127c24f147e2a5490f8623164d093e93f8a390602241c58e833f05da43742e9824e8603283c403857e849f1a1436b853505fe0c0436a824f0282187c29c47e78fce28843f3833f14f127660628bf493a7031484049b7936e274c21384251bbd274e7f1842b1bc126de6f18ff308523f923fdc32d0ff5085610a82a8900f201c54a48d583ca4bea00bc01711a90c6600b8318915f005c457411d802e047226cc01709b1235e00b88d6936b005c6c2499f802e3882227c017089d155e00b8556931f005c5d34987802e352a314c0170c511ffe00b87fe913f005c44f4983802e337a388c0170e2125f600b8c4c92cf005c9484959802e4c7a4a4c01716e524f600b8b669273005c5974937802e2d3a0ffc01703fd24ce00b89f8811f005c047448f802e123a497c01725b124a600b92f2872f005c1cb4919802e316247ec01723b523ee00b91b891cf005c8ec48df802e43d2469c0172105213e00b90b49097005c87d41fb802e07ea185c0170615211e00b8bba907f005c5df40db802e036a01ac017006912de00b84b69037005c82c480f8802472a406c7290e2e04a2403c5e715211fee30d80a5055d1fde81c902d0a023b223f5c32b18ed1f5e1c88c32816f03e405b47af81fa489a34ac35f0709189671b8ccd04ba38ca310cf090cc648fa2b2c80f033e206a150c6210c810a2622f83b6842713fc20c40d389fe05f2068cd070b99033e33b86190ac901b631089cc802f084c00b87f700da237c85e40c1865a029430d82b080d70cb430c894e802f01ac2758535002e48ac0364069816a01d200bc069002e203406087d6802f0a8400b40c1993e174c2fd8599100d01a6060884b00d601a40b19231023e203434a8e9b0ff50306425801703e2057485e87af0a6a1fec91886251019)) (q (ReplayFast.packedGroup 6 0x3f439b872b0e3e036c3d787030e1a0b1438585d10dce17041849160822b023c8b58131011e45ac08a82d102ed045630f808f0cce197c08a413182ee1aac8f989970bf631b43188963192104562e886230839042e39b8176818305342b3865f0cd21032047c677065a02940858cb105da043c0478d7f05ae306c5788abb148e035406b8c4d050236f2047c10b19620cb4176810f010e02940cb84230506164c04780c10ff646f4120823f1d3625f45a8921306ca0d7454083930f5e1c4439b85d118da04541bd83c10bf60c141aa89b11862316492287911bbd045635680c1237a1fec1b2832d02160bb40439213048232c4087823f16a21ebc047897d1d361c442e88a8117b601ac30240c1811e1ab40858cb1065a0bb40878087014a19dc0608e9b072635b447b91fd063a4adc83740c1821632c419682ed021e021c060813126ca25f44ce8393006a09d408a413181820b04196810b05da023c35686770312337c6c9408f8d5a042c658832d05da043c04386770cc619943308c2b011e24644ce869907321ffc3024115a4264382047c115021632c419682ed021e021c0528e9b072635b447b808f256e4382047c10b19620cb4176810f010e3a6c5408699014a35b408a8183011e1b7208ac661185619940858cb1065a0bb40878087014a1fec8de823f1d36484c5a88d6d032a3844870410b814a14cc196861903f2042c9408bf91c4e38dc1c9811503822d8411f8e9b030a061c5fa92d501b241ec8de41158c32042c5fc83930a6638dc0988ebe8217080428f810b16da042c100851f166e0454481451f8a66147a08ac10b014a14cc19686190262070408a8185030e04f40d3839914360804299851f014a0cb430c815d03822d8474d8b33030e06140d3839925520dec06c8b3523792db65b08b33814a14cc19685a91d362ccc0d3410b84020294299832d0cee00c454083930b1235b447b899d08e21cdc08586cd16da1b724d8cd2d0f22379a085c6ab136205740854b6d8bf64aa45b68b609d7f3a6c5b04bf59a1a35b45fa4d858d564adc8714afd896a14bc19492171b0a24a253ac27504510d561aa8afd067229d23c3c40109110d561a98afc85f30d540f882f8891f123c3c34eb78d0a0cfc9ae46118c22194417b4d3d886a41b469e8b8507563f4c8fd8c7e9d6b03945c04c818cee16cc357867298ef26fc0b88ac0989332046248c769d63233c0928a589d5b144c79845d58baa27225e3c081178d33be7568eb119da0f2c6774eb1879e0f4c7814ead9df633ac1f28efc98930f941e99006940f14043bf49999332281c11c89409333281c4cc47e7803e3aa43f386ab1c56007c018803312661c7c38d83c50e4d1f9e00f8ea90d5600cc624913b0fcd31263558ead18921f9e3f386e69d5b199c32f872b0ba2333a754c6ab23e601e406380f70ef743c4626402d805a0bc43bd46a58d121a92047c27304ea4d940478b508adb14ac2b642ff8d0a0bfa753c5f5193d3a961a98cb7050d2c661198b189d4703cc5fe4e9b848208fc01a4e99925e0c9a08bc21d022d38367068e959f62344c1308f4a964b2c943158b2697cb1adc5f24e938ba61e3a5a7cb4f139208cc4af4e8189d213ac25c90ae949f293c8cd4e738d761adc16c92130ebe0aba738c5f523e1392e02f805902793916013827c9c6f021404584549c67188c24486d90a02471a3f1c5f30fc538c625883950752235a715c34900e538a63118a769bcb19dc6f24e2589be13848504e23970a3e42710c45d084a206270fd0c5249230ba40fd141224e11ac40f8db49c3b446416291d498ef34c41e58d3496472c8c90b401b803631da70cd1fd0831384616288149c1b15940bd4de58c2e41826e6ccbf117a0f3c1864dc79eb211ac7b04dbd832a46f211bc2371dc1029e05384989b7711dc2a440b7855e02dc15848bd917a3a8445e91351c39240e59b80350482246247cc90311f136ae30c858b047e16ca6d1d0a11b112dee5bd8b3d237d29f62ef8d7891c7238c2c58a7c91c72a044cf88e29b3f0a147c14af18a66185c57846cd8a661b326cdc63116fa3f524a9d1eb12a6183a6c8c09d01fd115e22b84989b1f06ac1564d89844e17f234ad2730d29343e04480850559059e68781669b0f09d40124d858ce245ca1d8c0530761028629980a12511343696d90e0953300cc94742f9a34e0be48d149fb8ec62a62197c037065d136e26d813c899b0e0c266498d981230bc1fa487d829a34323ebc67510f912d625a87d68b6326342d845f78bee27ea527c3ef149d35f6133857c9af3189c8c74d0d8a8e13aa60dc32d18351f9607187e489b7015468644d98962136209ac66d026a136a6aac5b307de16ba54fc13f02d5145e54f8c7f192e0dac28b46918222192215ec12523d21a4211dc5f7047505be15e816e9a9f1b1c1584d4b8d1a259a687c7cd01e60592686c5fd195e03141404b3196623c82607c1d7181d337e0ca85150f0d3366112897d0196095a557ca9d08022aba669c15b07f120160448085017e032c4024ccd94f20652665c1611f811eee3dd8d16998b30245d68162967b2cf45b1840116f50c96192818e8b2342842c8401586c6005466542e180ae0b8208ec66f023924ae5b7892b03e62be20d3c533034d240e24584851205328e029893290c7366c70c803c8fa31f444314c9d958e) (q (ReplayFast.packedGroup 6 0x3d7c2a681471eae001c1e0811502a233fc0308343091a108c6178dc300fa3854379840306cd0d0e074876f0dee38548878dc305db3c3c8b58f48828f3d7c7ae800707820bb47b0854d08c2147c76a81471cea054467f92211a121bec0cb8765087a20620a3c1cd01d211842a684570a7613fc0a38eab020e0aac5c18723032e1d9421e848c828f043c1a2843d031e12340f2876f14c23d548a48343028d0d160cb81af068a370a22bc0e90ec21d343b88735091a115c6b0451f9eba0bb47b084611ebe15340a78e750a3e075c7558cc309fe14ec0ad878119fe1bdc910451f9eba053c73a82ab214e1be4910815b19fd0bb628f8ed502b6001c1bb851f1daa151c73a8f5d19fe488437991410ec60bb4331451f86ee001c28f8e750a8f05441fa451f9eba3d7c2a980e9000e0f042a3843d0b8e3aac08781e71806147c0c745c79eba10847ac454783923d747af8197171a1cbc37f8ac51b8606bc2eb8eaa88af065c21e44218842367221ec115084610ac6578dc288070acc0ddc2df1e91001e17f80071ebe481c08f82ff000e3d7c8b78990800f06ec0038f57022a42147ae85c719fe4884379912708b106ee347811522861a2c35b86b90d7606ec4608cfe83773d847af80071eae045461a8c37007e0f7c2018ed5087a15347ae84570a0e01540d881ba887b3d7c7b080071eae00fc1ef84031daa13ec0a787751cea10cc8a085468807153c201929c822749b4755400782263d6417f8f5f11be33fc1e988f70846220485389031eba117c0038ed5087a480c37d8e15108a370a21ec1131eb2017417f8ca7076e3d6c1ae843d126627842c586950f5d24f60a78e74800f117c1e984690ede455c37b8007076d240e22284351b8616fc7ad48f79eb20f4c17f811516ea0dac7ad85bf194e370c3ae8cbd185e06bc3998ed5032e3aac64681c71ec22e344f18f5c91bf017408a807883eb44dc65341139eb20bfc089810d021e42ec73a8eab0846073c15587232292429c3b287311ebe13ac27485350d1626444408cff02b63b542348f5d088a370c0cd80e1245607d2440c6f907a618b470a8f5d088a370a42dcccf0c623d92385c7cd02d11a5608781a90c91171e08a88c08a8b054467f42ff9eb23d7c2e38f5d0e1615147af85c71eba0f2c34a8e75000a33fc0ad8ed50aa600344eb8a3706860b9417f40058c5a00148538ed50a8f0aac6618eaa8a8b3d7c2e38f5d08be0454400885b1cea13ac2a3854501b60acc0068ed502b633fc0738bc51d5606a4934485b9ebe171c7ae870b8e16154c3f2c14f1da91c2e7af85c71eba0f2c26184f702a21d443168cfe8d2b12c442f85c70e163d645db83c11ebe3d742618115195e370c34a8f57071a0fbc67f862d0b7e429c3a88f5b09ee154c2a68ed51ec23ab43d7ceab029e1d561558e748d2b3674022842b0d291c2e2e3870a8e1b31b427c470b8f1e12c47b183f307f20e740a8916516f1187e6368b388b8f171c24c861f0e163d6c1e08f5706c2130c5f181b71b86011421483850e9e449c6538f588e17171c383c1150e05187e2e381150c3e1c0e238849e8c3f187c1f68cff0782171c08a8f591ebe130c7ad87031ec211cc24f470386c634ec2df8ed50dcf32f46e146b3a52a13e230fc4990b8f3d6466a8f5f088a10d46e18f5b0c3e05442e3461f886a3d6c30f8ed51ebe108c2618e750d660f447b181690d9b2ffc7a446b386c634ec65383411ec21d7427f84730a92429c0f3866385563aaa30fcf5f19aa111421a8dc31eb6056c2e3ccff0b7f0f4c2c9c36308ca490c70a456782b63b520eec2c708f20772231c2830fc911666ce8f58881b10343a7441d88c611847b2893d1ec1101e21587548727109c2464345885622045624309820e39d2176ccc309fe144c2038f5a822b107405f80c7068a031408a8ed511be3d2214ac45d1eb5045614a8cff00723d7c1a28393022a3d742a9929d0dea1be437d86ff0e661d946b58eab06123d5c1768423084e1162176c393022a3d7406e80c317f602542468e3908ba0bb2184c29519fe3d7c01c8393253a1bec3b286f50dfe04547ae8553068a030c2158ac51c422fec184451f9eb613fc22e89fb080d13767558459a1aa3d6a206d1271b390d1608a8f5d1ec20d142a68f5e868b3d842068dc3068a3b5407c8f48868b0d140e681151eba11841c980dd018e11643b78781091a108c213842b1eb63d5c4a1920e88b30e4c37b8e14800f001c94e441d9b8610360778f48872704547ae8f5f07ca0d1614a8cfe861338e4176c1771eb50a5607a8f4883df067c5e78fba830f0f4c7ac4177832e066c755810f10b505be2a78f608263228c755411581fa3d22085c57912a5030633b86cc80870cdc719401580ce020c00a40138cce30ac047861900262a048f885ad0732010c8b591f302ed010e359804300f21f3c06281ef0559010e35486670cbe1b3c26e8435233e1c7c3928479079a171c667872a80271ac430c80c100260a3c2d4829502161162009c6ab018249e404786b30d5219ac333865f0cd2108c30c828319020e641c98b990e061c243858065022a0ac43838345008610d416680130e4a1cac0e9816e822b0a4c0bb40c18cce30ac35986a9011e186406082af1cda16fc2f68bff0689030635986b10cce197c04786190b522d5c0608115055a301422c91b308e2) (ReplayFast.packedGroup 6 0x31b427d400d9eb23d7c0a8815b1cea003476a41139ebe0f2c2ed40b9a5ce15aa02ac0071b5a3d7408a8caf1ebe000c2a580e707ca013a003c003000e370c05c8f5700aa3d740d88ed5035e3aac0e3854b032e03a40fb873122ae116202ac0b91eae001c6e181b11daa06bc75581c70006065c2a5805519fe00fc07281f70e621bdc8d6807480ab001c6e181b5000630d461b8f5900aa112483a8b0480ab02e47ab835f1ebe019c0038dc3035e3aac03f81b500aa000c08a8c35186e02ac7a48785053a43fc83a8f0f1e823d84025820b19921d643718151061102e60038dc303623b540d78eab038e065c00180b9022605be8388cfe82273d642a580e503ee1cc437b81131e1e443c098c3d31ebd044e4498f488173001c6e181b11daa06bc75581c7032e000c2a58f5d01d207dc39887350dee1d9405c8cff184a443c0278f0f05c23d2205ccf5d1eb2117c0038dc303623b54001854b032e03a47af83cb0225013e211843f052a1232003c003032e152c0038f57009e33fc0988ed502de3d7405c81f581be385420186f91ec21ccc404416f82de3aac0988ed5009e33fc0018f5f010e037c0cb854b1eb20f4c70a86f90e6607dc64681cb1ec23d540d4c83f1e9105be0988ed5009e33fc01c80df011a000c29681970a9604540b68d6b037e1cc439786bb0dee1bfc70a80950782108c44487de8263080400140b987ca3d7a027c56701723d74001804f1ebe065c2a58f590796117c089c11302a239d2089c1c91ac20bb439640b9800e3d5c08a83ed02a2056c385404f81c2080476a4007800e037c070856719fd001e7af80071cea013c2a280979d56000c2a583df1c2a1be43998d6b0fc9013e0038e75032e06a476a8f59078a013c211842b08523d747ad815119fe34247b0851307fd013e02281470a89001e0018197009e1d740038f58809f065c001854b214e1ccc1558d611d5606a476a400786be0f14022854b196a33241db8f5d1ec202ec23685611eca3b545d5800585062f2c7a44003800e0f0400280031eae044c0278197012e108c21c8dc3008a051c67f81511eb239d405c80950e021bf48a4881f055604c47b040b9800e00141e0804f032e025c21181130872370c0018f57008a051c67f8f591ebe054473a80b901c2485476a875d0352429c33141479c2a037c5e84097800a1c1c089404f8226001408a804f087232ba027c0050226000c7ab80070782370c0a38cff07e23d8c7ac815b1daa03840278f0f0b2a0d7c6e1804508e2045424f8423070e1d3c3a991270e0239ac1dd80971eca16dc9268c52809f051c67f8115000e00140a883f11ec6013c08984710116000c61a8c37093e1e3c683931516f21a9c3658b66828f370c0a3810f1d56001c1e08e150de645040868754828f00140898471000e0bfc92583c11b86045424f842310720a0c6298f49184e1d7a089cf5f0226054467f8f5b000e0f047ac81471eb6001c0028f5908ca000c7ab81150226054467f803f00c2020c1e0808502de065c0d881af1daa3aac072929d1a12071c3798f610dc211cc0f581778566036a0b7c05505fe30b4089cf5b00063d5c00280070782045473a811307e23d7c7ac8cff007e05dc2c98ca71b861d749018caf214e1bec21182ab253a0d047558ed509fe076c28841139ebe044c027805b1039044e73a8f5b00063d5c00383c102263d6465387590eba1bfc85382ab1d5605bc0cb81a9035e3b546e1804501c2396a0b7c00707823d64653875d214e0aac75580031eae056c76a816f084610a46048dc282df001c1e08ca70eba1d441a084ff18da339c27d81e702dd044e73a8f5b000e0f0417f8cff02ee07d437991410556044a0faccff1c2a24ec40e916b1b8505de0018f57007e001c1e081971696370c0d881af1daa3aac5ca929c8007001400383c107da33fc7ac80031cea05dc7ad8593194e370c3ae8dad214e06bc331417799fe3d647af89030e0d000e0028115000610d43814003800e00147ac83ed19fe0f047ad800302ee06bc0a340039eb6001c0028f5907da33fc1e0800302ef36b40a3c5931b85000e08a8007000a0fac7b18021029e3b5475581c71eb23d6c23283ed19fe03947af83c1032e051c7b0847303d6036c1598002828f07d464640059eba3d7c0bb85531daa053c73a8f5d1ebe05dc2a98ed506863d840a38f57000e0f047ac834507de33fc002862d09fe429c1558eab0a263d6c1a0859308461b9a1a2cf5f000e3d740bb855319a63b520bbcf5d02ee053c73a834508ba3d6c045841d1e910d160bb81471eae017417f8f59068a073c75581a924d90d167af8f5d000e0f0400082ed0de60d145dd8cfe868b056c0bbcf5f1eba3b540bb81511eb239d4006c00d056610147a442eda24e45041db801122f105de7ae8ed501d20d0c7b081471eae001c1e08cff068a0bb46e18e15080605a437d81eb0eca05dc7ad845d07250bb60748115195e108c21f8f5b08ba12343b786f7221e0bb21a2ccff1eba3b541a18f61028e3d5c00383c1032e100c1a28dc2880703a401c8e150dea1be437f8733012a426c6b5842309b90d160cb8cff1ebe3d740d78eab038e100c5c643439ebe3d741a18197068a39d40a88cff0a3e115c76a451f868a24f222bcc8d08071ccc3168f58868b05042c143438a6a0d0c9738ed48687160c7ae80e908c2)))) (q (q (ReplayFast.packedGroup 6 0x744008820d1ead04be05d8cff1ebe3d641e98e150df21d4437a86ef0de6449c1fe81471ec2000c71c8513025e41b47ab84c706be493c27c867f071104be1fe80bb028e3d842898cff1ebe3d641e984771eba00440cb8c69214a075473a40bb9ebe000c7ac80bb1eae0bfc7ae83cb035d02ee7ac8f5f0176055473a80031c720f140eb81af0e8e3d8205dcf5f00060f040d7847f05fe0fc47ab8f630176055473a40bb9eb20d7c0018e39098e019c0f8804100fa045408181d71ec207840ec9215249e02ec635812f17120c641748f4104160bd20ecc4c70eba1d442ac84f683af336c8548cc8835f3d647af80031c723d740088197033a3aac0aa8e7503aa075c7b0854d035d075e2898477214907560018e390a9606bc7b081b18a26300c018873a835f040c22f81d7103e215c3ba890709f506861fe8147000638e47af80e1039a067c2a7801103ee0bfc3988f5722ae33247ac414799fe037c095c12b1eb505068938f5b08f23d647b28627196504ae7af812b1eba153467f83e5000638e401d81b100e904ae7af8cff022a11c4095849f000638e401d8115084610e421a8dc31eae0f7c0a38197033e067476a92691d5504ae23f8f5f000638e467f803b0a9604ac21184351eae0f7c26380750dea1be43778751071613f42f38646825733fc08a812b03aa24ec40e82e11eb2370c0d781411d5504ae2a58f5f000638e401d8f5707be131c84f4101800638e401d84711eb642ac7ac40e385aa01d204ac2831e92023462982c1022a0b6a008cf49034230940d0812b050633fc1c3801100be000c71c8095020a3aac04381031cea00240808f5d01c6010408a81471c2a108c21386f71eb60dac4998ead04363d847a0846103ea3b540ee8be11eca3d540ec8bc683430e1c008805f000638e404a81031cea041475581e31eba010408a87491ec601e40aa83c11daa3d7c2a9863d1eca3d2467c82c71eb6118c16d4011811a0454008828318a6439c7a440119eba038c0018e390082024c380915704963d8c1c381a100a602540828eab010e040c73a8011022a01e40aa83c11daa3d7c7ac85531756117c1dc81cb039a31ac7aa88471ec1092e0d086cd070d06860d0812b99fe30943c84095870e3d740018e3900823d7c1c9836b0766025467f81471c2a1e4421186f50506441c09584c30342017c12583ad0b520fe20d0c283011a04544c590e718a502567ae83871ebe0e4c1d980031c72010404a8423034204ac38c8769088e3d842a684f683433d741c9838706d60254211805309860eb41f78f630c7a3d947a481a110fa33e204acf5d1eb2117c1c38f5f07260ecc07180031c72010408a80950e021c148ab87170eca04ac24684690986153476a8f61077a263c1a183ef1ec631ac1ddc2c71e910ece1e58f5887273d7c1c38f5d000638e402081151eb6109c1c98cff07660f043e643b3800638e40208f5d1eb6307c7ac439387ca051a1c3cf5d1eae0e1c1eb8f5e870f3d747ab80031c723d7c56287010e2e038c2638b7f0022101a1a2c43f022a30bc0018e69022a10fc61783450a4e17b21a2c11500060d1402c843f06d60ecc0458c2f223a0e1c2f68619000612e433e85191d3625f40d58d5502d50e1e21f844683eb000c71c819f0aa207d21a2c43f185e39a46474343991e370c071836b1eb2117c0018e3900a60eb42118f5f0686055476a8bfb23a611a21a1c003022a39d42758165131e0acc5e28ba51d55085e1e58f5e83a731b463141d1800638e40ce81050de609340be81d303a23d847aa8477042d0d069578c131b810a460018e39033204147af829116fe33fc17f8f568613045444f8471000638e4394860d1e921d7c162896c85ff0dac02983ed1f7d0a460018e39038e2e347ae80e51a023d5c8368f5909fe0f4c5a1420d89fe41b20edc1f1000605920d7c54b035e3b540ed820c842f212c7a4420d88e2022c7a4871110963d943688f54835f01f42358067000638e408a81cd01c2067c5c081f705661cc444f914903c63d3c73a4141800638e42a5819d1ebe044e0018e39020a11ac3bf84ff20da3d5c04bccc9041a2dfa01fc0031c7207ac0f081e71cea3b5475581991ac1003691082171c41000e0018f58800f00fc94e40038006001c00685e2800f001c04b8dc302260a4473a4113828206bc08a8007012e370c9af861b001a3d5c0018c35186e13ac29e8543006e144483a8eab08423d7204bc0070006152c0898f5d012e39d4275853d0a8615846738ed5052a3aaa04bc1af0006044c7ae8493001a3d7c7ab83c502a2025c67f8f5b01be119460a85b710b506be17f8f5b08ca06ba17fc115000e32bc6e181131eba000c2a580971cea06bc6e385611daa0a542878eaa852b175c6b540979ebe00347ab83c5000e054467f8e150de6449c6648f6118d2025a0d7cf5f001a3d5c1e280030a962ebc0d7875c82273d7c0068f57078a001c001854b08be10f40718d03091901562df8f5e801b00347ae8f591ebe41c467f83d3001a3d748388cff000e36b46e1805d1c2a1bcc37c91410ea20154261813f021a043c3318e7480ab3d7c83f8002801b3d647af8007022a117c1e5800d0ede1db437b81131eb601546e18e1519fe05440ad8e751daa07241764055887e32ba006cf591ebe0f2c001854b001a33fc02a8dc31c2a06c637c81af8ea2) (ReplayFast.packedGroup 6 0xc71c854f02de00ec94e917b174100360018e39032e067c6d68dc2800b00247ad800508ca3d62002c005001a003e0468f5c801b3d7c002818719fe00348388f56801b3d7c0028007878a3d62002c0071eca00347aa81cb1ebe3d840048f5b0106000c71c8115001e33fc01d80e5253a025c37a86f9056e1bfc3998f490632001401f81e71b86154c75582931eba066468089931ead003e0038f65001a3d547b081f10006045404a800f003e0adc0498318812b3d840f8800301d203847ae8dc31e920214388809383d6059200fcf61000e3d9423d800d1eaa072c7af80091eb6020c0018e39022a47d437f80051b86021400f81991d56079c1dd80da803f072c0048f5b010647d437f86e10e5a00146e191590ea62e045c6854b1e923d745d8922907da3d8c00f8f56800b000c71c8011000a2fca003c00d1eaa072c0048f5b0106000c71c82bf000e3d5c0498dc300820384008809502de025e03080a8812b3d7c04a818719fd02560498dc30022000c71c80e1001a3d5415f81cb1ebe00247ad80831eb2019c1e891f51ec61bfc39b809517e5024e0038f571ec2045461a8c3701260f040468f5d08e6264c6d68445012d024e0068f55057e072c0048f5b0106000c71c809319fe018401d80e5015344f494e4093800e3d5c0068f55057e3d7c7b08115186a30dc7ac806701263d7423989931b5a11141f68097865a2c2c83a849a8127072c0048f5b0106045407485531eda2e043b2804f832e013c6174007800e003e0338f58800f00247ad80831ebe00347aa81cb057e001c67f80031c72003c0498dc301c210a494691f481270f048f9400f80123d6c0418f5f001a3d540e582bf000e33fc00780e901c23d746e18f4924523d8c00f874f224e21247ac401f80123d6c1b080031c72131c0248389070a165421182e11e1d003e0048f5b0106072c15f800719fe0d840018e39098e01248ac91f50e2e1d4c8b48385084610a46e1804d18122d240cb828316fe3d2400790ff04da3d02003c06107be039489e8006801b07c4001816b000638e47af801f1eae131c7b080091eb604540068f650abe211c6e1808708522e7c0828eaa801b000c71c801f1eae01247b081ed022a003423988d31e8207c40048f5b05723d2441f8087010a3aac0dc888b1b861e4c21484ac803f00340b78f5f030e03940018e3900763d84006929d0dea1bfc00f8dc3033e024c1418f49058a2fc200fc085035100367af8f6100123d6c0018e39022a3d7400880e90aa6370c04288471eca007c67f803b001a0f9494e8f570de61bec02c873d0eca3d2402780ab21fe0b841418f411e1e082c136401f9ebe3d740048f5b000638e47ac801f1eae10940588096803f3d7408a8f610022370c04288471eca18f47b183ef003d025e2128c1c803f004400f408d87663d7a00fd1f31b8500460018e39033e0042005c4ff233d00260468dc3016601347af80031c7204547ac80090152108c21c843f1eba002c7ab4009803e3d847af8f59000638e40048eab020a02346e18197012e0d147ab40b3803e3d840048eab011a370c7af83fd022a33fc0958f5d08e210e47ac83d30166065c94381128167000c71c8dad18da3d5c26386b31991007e00f808d1b8610fc7ab84391eba108c7af80031c72002c7ac401f8166007c2c040b381663d5c23b80031c7200247558105011a370c7af81150152065c5bf8713049a02ec76a840b09fe05f405a81cf0e2a39d4069c15519fd02ee0018e391ebe0024755810516fe1c5c0e38d051eba0c240f581da816702341a28dc28017103460e400980123d8400581970361002e05d8f5d1ebe02346e180091ec211dc28992111eae000c71c800b1cea040c5bf8713224e32d47ac400b811a370c0048f6118d206ac76a851308ee48447ab80bb1eba3d7c0058423174a0f5c0018e39098e01241ae83851eb202c63a9876f08d1002e0468dc31ebe02ec7ae80091ec231a40d58ed50aa6144c23b92111eae0f5c0018e39098e3cc41ae8d431eb1002605d8f5d011a370c7af83fd000638e42a680b1016606ac76a81cd01a603a40fb87310e5a452466d8e7503c600247ab843f0766050420d400981d215340e681f70e621c5c396808b07fa000c71c811507ae2dfc004800b028205dc1b340b3816202346e183fd01763d740958f5f0a9a14d40018e39181210fc7ab8d47098e24342b581551cea075c7ac40b1811a370c1fe80bb1eba04ac7af854d08c2000c71c81971812108c21f8f57098e0f5c058848d0ede1dac63684fc816302ec7ae8f5f011a370c0cb83fd0256302421f8f5707ae000c71c80490846458c2a6846102da02cc05880e91daa3d240aa829322d639d47a08f0f0416303c251850a825733fc073812a817702346e1811508e210e405d819718c902ee08a808d1b8610e42388c65011a370c05d8f61087211c47af81ab1daa106c069c54f000638e41ae836b1eae3d6426383c51a8502ee2898bc0811b3d7c0018e39022a023402080bb1daa03840cf81a100223d840698eab0a26079c836889f1eae131c0978e7523c2152c451412f8a2631a41a08dc10656305c53c40d381763b540d08f61000638e40cf80111ebe04140e381db03d60c2438b8b7f05223d5c397906d225e034a05dcf5f0116000c71c80bb19fe037c7ac83d31c2a04bc755819d1a02)) (q (ReplayFast.packedGroup 6 0x27340ca85eb02ed065678a819513fe17cc2f589d7132e27f20d4c8f11399068665089cc832b271c5cd89aa830f31b45018f150be6001c4eb417d871e466a0bbc9e50af2188c0b9d1cb0c7e10942cb416f98024c2a011c16f004631b40038ab6804705cc0bb8023156e13cc9b689b8804705bc0be85f5004505f60c385f3151d05de54785f3137208b40b781771566161c11989551ce231b455b4177937205dc0b78a8f046625540478d79152d05de4dc822d11b205dc55b816f151e05f479a8ab30bca05bc79a818795660a8455a417d82e6023446c812502de2a3c30c861702fa255454b84e524361264627417d91b205cc046816f151e186430b8955152e1264048837d090a00f48da8e5482ef05cc04684f30be20af44dc417382de2a3c8f387e3152d05be55881711371059688982ae8047285c34486a10d6e26e49998c8700462ac2003c5fb000d051e355832b259a009a0a0c5290fd904c62958d70825f01b44e78b5d137904ae0b982fa822b2c9c64d91be822724c448e84011211042e56685ae8203258c07140bb9b6202ec498891d1212100480840e99d6226ca073caaf1579038e7ee8fd707a63482069d117167d02f659286d2817702ec1f483d3201902ee5488d38816b25e43158976816719dc97640b18d92197418f40a9896a12da051c32905622c4c05182750069025e311810a801b06fc67e80f10019025628a873e812714ac966408d94a2320c56c4069811a4374034408d8be201a616c824513320c1478940679faa347c1318f1e80b3008404280892262114c3ea405586aa2df4991400f801e0d52024cc6d06a9003e0078000808f3de482a85c1208100fe7bd85bd2085003e74f8c32800f1a2c003814b1e51001e3b986ad0d6e1a2c64f800711a2003c16890f707ee011c47d932509d5003e2da8f350b5e0e8466c4007993e1a2c3c787730d761adc551803f02be01242758d0709d216bc2d6800f0ce205841f683991692105c60086310f16001c0bd83532625001e1a487571b6222f443d87d1000e154c32940498f1e056401fc7730d5a1adc345878f193e011c275815702a6327c34587730d6e1ab401f804787ee0e841cc83f90cee11cc24f80bf1d0223ec4be84df214216ba01fc3f907ee0e641d087730d761adc95983b509d616bc00786710972324c20b92af0f160fe464f83f7073229e43b983a11926105c666814d06a2383200fce9b004d003e5e485568013289c4b88ae8800f178443d4005818a0b1c9674003820a06745034001800a3b5400081551eb233fc09880031c7200ec0078007032e00247ad8f5906c6019c0028ed5010630d461b85931a56370c88381ab1d56041437181291e9208bc0d98f0f00ae1e12007c00f000a3b547ae8001003e039c069401f80123d6c7ac8ca724061bec0028ed50002000c71c8a0101a5001e0008f59000a3b540048f5b000638e40038f5d02aa33fc612803b01ce038a003c0051daa00040048f5b1eb2000c71c815519fe3d7c2df83d31b86329c6d6875d1eae1d44263870c80033d640048f5b06c6119473a8001003e0efc00385b70c61001e7ac80091eb60d8c2328e750002007c1df80070e3a2ee48d2840880230c6c52b400780123d6c7ac8e750002007c65383c106c6119400380031c72040c0338083022a36d4155925b1ec23aac7aa827f1e1e011c00884090ece1b941058c391e81004608a8087108e0024008401f800638e408180091eb60d8c23281150eb21d745dc90a7081236d4155925b1ec23aac7aa8087108e004661c91a8800f39d47ac80091eb6000c71c8cff0076001c0088ca6800f33fc0988f588003000c71c8e7500123d6c7ac8465084600047ab84291b86001c67f91af00922ebc008c75d2406429c37d80691e9d001e0018e39020600247ad8465000a3b540268c09175a065c7558f5f039e0f145bf82ed0e25000673a80011eba108c7ac80051daa04540038dc3002233fc1f684eb0ac2278a008c00900aa3d6a003ce7500023d740028ed5186a30dc7a48dad00b21e140d940018846000c71c810300123d6c7ac836300ce001476a8083022a109c2128dc31eae016488e8bad1d56073c7a48293053a3d7c7a08f0f0002082c5c44005800e00446e1801f000a01845df4005800a001c7ae80e900123d6c23381cd010600fc8ac80071eba3d6410b80091eb60d8c8ab800705123d72027c21d05e500fe15981150375007e7ac83c1000e00446e180051eba154407481cd00123d6c08a8363003e3d5c7af82890eba455c399876f009e2e3200fc0091eb60d8c00280071eba15440748467084a12343b79157051100362248b0b1925001e0048f5b001a3d5c00280031c723d7c263801f1d5600fc27f808d03b64abc81a8007000a3d7c2a78b0d24ea31b4588408d80123d6c0068f57000a000c71c84c706c20f0469d8f58807f3d7c01f8775000638e4002800d1eae131c2a7800709ed00fe0048f5b000a1df4597401f820a06642808b7f1cce3262006c03f000a003473a80031c72040c00f83c100123d6c23381cd0106416c0728f490f9e33fa006c00d20e233fc0468eab010e078c7af80e500c200247ad800508ce073404181150a9e04040bb8eb4811b33fc07280031c7201840048f5b000a119c0e680830a02326489f80bd007f0acc0ca8f48803f3d7c0068005039a) (q (ReplayFast.packedGroup 6 0xdc258888b09c6199443b834902f63aec7ee8ee51fbe3f647238ddd0a9e119c001413d829a13aa089cc7f18de457c00790af022607ac0f089dc8227003c8af8c7f215e12c426b8c6f08761b0c5c28fd303b6431401b818f040e1524509811309d24594332887718da093c09e89630c0609fc05d411398fe457c85790c5040e003c6378fd3031e278c25884d7087614d40ed837718da044c0ac81fd147e48ac56341fd98da33bc6e68279125624c42e991ea8227222c0898901121224942418ff283b7076c0fe90c519ae047c604800f0b9e31b451f916f13bd07f60a9805589624594275853518da01520edd0c51812003c01b84b122be31fc6378139005236b40618973215e063c96084e30cca0c84127860304f106de01b84b10cf21a343df82f3043a27e209cce1f18dd04be90282b081cf2de492340d386723df2007c1db176e00dc2588679218a35dc00785e317c631bc64b86c3025e034c68781b709b236ac5d38c6d027217f41a0868b0d1a039a09cc1391b5106de3618037064a2a641588139836e0c244c640d381a62edc00785e31999034e2588d77176e4314986800f18de325c0978be30d720fd40af81510eb64594274866506ea04e4636835512c626dc069412f87fe12bc58283f481cf099c15381fd16fa170a007c00f071a12c46bb803705962dcc5db90c504a64824636800f073a12c4073916505d212c40739165218a094c5db82cb025e0e741bb8d7703b600dc33c82270bfa1adc36187ed0511039e8628253176e0c2c90482cb005604bc007839d096235dc0ed80370cf20534073822721a617f435b86c3233a1d6c1a28d730b1a4d5a1a2c37705132de414440e798da19ec345868d01cd0c2e165800f218a0d141a8868d06150d468af8153218a2edc09784b1029e054429481db006e19e41a090d30d6e15cc40e4345a18a003c258916509d20c2e5db8253241231b41ce82e98cf61a2c07342cb825e0e34165880515090b2e097800f071a12c46bb90c5176e00dc36184d30bfa0d1416586c3027a0a04062863a8597052c01b84b11aee43145db85fd125209cc6628e17056241ec1b9412f801e0e341ce84b11aee00dc097925d12b104be0ed839d096235dc33c8b8b0d1a1a2c33d8bb7218a094c904800f073a4494073c35512c60c140978fd9167a330407342a794e22dbc5b18eb7157105a601a892f2439003e8628bb713de003c0b48c41054d05a61c689ef001e05a48628bb705d2022416542e993de0e348628bb7133e09d4165c97320f23aba0b4c4b11aee43145db803718ce1b0c5e185fd18722394165835104ea2cac01a400f93de0e341ce84b11aee43140ed8679001e1a348b28d732142052c4ed803521461f642a482e922bd003e4f78169001e457c63f8384801f0e742588d77218a003c1a482e9974e0922007c133001e0e341ce81db096219e440084c5136905a6007839d26b617fa007c9ef073a12c46bb90c5176e00dc0078c6718fe1b0c0b484eb255e09245ef821b21e24464520416998fe457c4f784b11aee431401b8549188209245ea82e8801f0d9c3c790f302d205442758ba318da003a0b4c39d22560d9c5db83f910360d7427581690616158453c435d873a12c46bb8249225604cc4f7838d03b600dc33c8e2506b90d9e258838702a642641b3438793de0e341ce84b11aee431401b915f18fe0e1427592af2242113a1c2ca130a910d9e1c6839d03b619e425885910d1619ec6bb815f02a60fe489084eb107e2de43498d9a86bb21fc22742a7a1e2446461788d3054d076e5db803709621aac357865f0cce19ac35486b113da2f8c9048073188243e486281db195e27bc94541db8d52482403986ab1c3a076a1a2c03718ce31bc361839f178600d21a0c34109b50d0e11383a4868300746c4433fa2da33ea192c58911090c6612e8f2e861303ac1fa42ff9b0e009a176c05f00a20fd2132c23304c90ba610e821b064a42e2033c7f524be019a170c5fb19110aa6164925f05510b6e062920a85ab2fa432784cc85a308e41198974857f0cfc61042bd89721cfa15cc4bd10650ade2d38600855f122c2bf402980523f4a150d03d209e17047ba40cd819a18a49aa4291a306008a144cc6d06aa491c5bd4029805e00a41c8801a84a712cc86b8516849b17d4016424b98ce1ae43ad423b8d72319a05bc6b7016e105a117c6db0fa1085e3548d84841b293c46d420b8bbe2d320fbca6b153107d62c38e7083bb18c412941db8d521c820ecc05f0f91075e2fb823a805b1aac2c386770c322cdc085802d1a95075635487e71675074663386b90ee507361958b0f15524d2a0d9c32b063d051e0d781470ba606cc2fa8609147506ce2e990dd147d051e3fc81b311c628d40a388bf024a4a84978822d06ee46220a3c1b30c2e023c299894705b208cc8c18a0f039a161c63681470f1a366a0e6c32b011e28843fc86171502042c2d7892f23ee15ea0d9ca33036622fc6368a3f039a178451d86891e1228dc24386430c4628f20e6c1cd0c2a11fc32341cd9466132451b41b38366047c0928a35039a31b451f41cd8c4228849a18a368367469c17d82f70376283c11682e3128e31b430c8329147e06cc51e41bb84660bea0d9ccbb1e6a28ea0d8c2ef0bdd06be5608a3911e22c7a0caca6706722bba0c3c2510c623dfa0bbc18713fa) (ReplayFast.packedGroup 6 0x1f1a002c0050db631e403d87b518f201ec0028c87173608e444686810f950046008807b18f21e5203dc07d010201ec04e808d000a01fc42e80830a1249ac64a409d90ba01fc0418c3a8103001436d807b01060204309807f0106219461d85090aee216203ec011013a1eac008807b00fa1e8a04ec1a300f620d4421807d810646aa03dc07b00fa02740d1811480fb499403e409d802201fc040879d06221e7a03ec005190a21e203dc00500220274194807b00fa028493288790a421f0496640a1987e068c3d0407d80f620bc0028c3f190a20ea03dc083010201ec309884280f700142928011013a0ca430d92cd24ca1eac0d188788023001405d8011004e004403f808118f21ef418887b8802304f400880a500fa21bc6e0807b09d501f6008813d00fa036406b8479069a0284064407d80f6004409e80a5016e383c06d807d237a484c071407d810201f47078bb30201038e8708031021e41ec658841881b7035468640c980220d24052807b031d02de008813d059a02dc62880a181b601ec052807f00fa028205bc011027a4ada050cda51b4e1b446cc407b827a0294345807b01ae079c0f081eb10de0c040c8407b827a00440528dbb0d1619d4041807d177a21bc870906f023600bc339854900fa020c0408dcb01b211ec4cd814f1119004609e80a5019200440508dbb00f502860c181f9060101ee05280c9065a14cc03d8301038201fc03e815d1b2d01ee064807b063641e48de407b9b0e0614052813d01920cb433a8d81128a01ec5fc8b510142017405b407b802210d44f981a68023251403d808300fa02047138dcb10de09d41398183002246442478deb1bfe41cc0aa40c9814a01f404180e310de060c09e81370a6a152408984730192121c6fd413781c6020c03e80a50102372c13a886f063a1aac196807b02b605d449b813703860a946f04175a5661f5a0adc0e3010601f40528dfd0102372c13a886f002237ac09e81ad02b605d46db40e3827a12bc071418f80fa02046e88dcf0da237220bac07f010601f404086d11bfe11d46fd855110ba49c443c415b814a01f4041886f0102372c18d8deb030604f403e80830102372c60885491bfe05563688dfc829f302c12b8dc4827b0294196807b00fe01f40408527027a06243f5886f037e365413a8273029e13040ff8137082a428a0a7c527065a06240df841103fd04f6932807f0102209418989cc822b01fc040881306261f6a089c07f109a21e4569885c814b020c04080a50c2621e2067d0c50119029605280ce8203370433a868b172613b470c80d721b5038e4f9841e819f30fc064c0830102214a05dc0cf065a032405d40dba56e4b5487040c9810601f404086ab0d521f4c06d8bb301922ef206dc7d3148e1aa435580a501b60044140807301b2102a06dc7d32116020c0408bd918aa3dc419e8c5a819f1b6c041807d0102033c3e99199176631548cb909d067a15ba067cca501760cac606853500fe0204189881324561fba064d2d5042d02ee3e0894e813b49dc3e940058106020430988968007457c00280b9000a000c8f385e3001e260490480bd18da0e546ed915f218a00dc258852919ae033c847830f0226339c0a992c103fa0d544948101022900162948003006e479c2f1800f1302482405e85d9072a18646ed915f218a19e429a854320ea158c6738c6d006e00140fe892912c61b5c3428e290db1001663680851812113c494896318922a545848b1712022c9c0ba8ad28007000c4c0861b22be178c00780051a9210d411e80b8800b003c86280031302457c05d80c90a86339c01b8ddb096a02142278afd0a82027406d80bd0996186c2948c6d12c607742c6868d22be003c33c8111036e42cc00240c98006178c22280b922bd02ee05e80030c3600dc294867908aa41d463680ba817b1aac71540bb8a5243144c08ddb22be178c007803709620c3c9319259255e1ab405d80890192032c98c87d88177000c25a861b001e12c433c80a902d20d244b181dd0d1a42841a14003800602ec0a784b1001e13a433d90c509d62a6c29a916502b605742e78c6d017902ee1828003218a003c258813d03b63f4c99f815518da02ec071824e81772fdc01b818f017628fc5638b17164e0ce43c341fd806e284c4b989ef093a234c83c87a8831f047c0fe908f031e21dc17182f71366273447889ce83fb173c05c8543031e21dc0a8909881c70d244b18fd701c63f741e581131fb505560078003218a12c40aa825318da24ac0fe837f06a9094e8b281510932173a0edc13d0006431400785e30276325c0ed815483fb242456a81f31671076e5c7815109d642bc03c415598da2c6c48081f3158d04f6001800f027a05546368c9c82ab003c99f85e309320554775413d83b636bc0078ee9027a3bac21380bb02ab3b9c1e58eec827b3b9c774800f0932076c6d78003001e3bb408985bf19d1044e0a880f719ea127205dcc6d1611000e08984eb001e31bc7e990c518fe12c40ed915f022604f40c784d7170a00dc0aa8a1909c64b0433288770176000c651816a8177093c5098a19018e05640fe843718da258c30180ba82ab0c140aa41fd869237340bd8c4882ab31bc63f920f001e3f4c25890c503b6457c089813d031e00dc001843102aa138c2e786651646093a001c00f18de3f4c8628c7f031e))))) (q (q (q (ReplayFast.packedGroup 6 0xca4591416f8d5605ba054c52f01510a8e151831a861319ac1844433995a0122218caa107ae4b241dd402d8ba6178401680488857121c1fa428b851632dc6504429a2de0ffa213cf171b3e3752212d1eb07590fce1a988ee84a323241288926878f0fcc1e380468767055c88d42e785ce0b9420741c3a3e605440e141b1865206c21d6c3b319060eb21a8cc6d06a106466368190868b31b41a2407b98da01ea040cc6d010103a663680e8884331b440b405998da016220ecc6d16f910666368962882b31b4428441198da2152206cc6d0f6110266368a88880f31b4579440398da2cb21ffcc6d14990fd663689e687e331b456a43ed98da24221f5cc6d12490f5e63689ce877f31b44de43bb98da26ca1dccc6d13e10ece6368afe875b31b453b43a798da28c21cccc6d14b10e5e6368984872731b44b2439198da1f521c7cc6d15390e366368aa6871731b4414438998da25421c3cc6d11e50e1663688e0870731b445c438198da233a1bfcc6d1229051e3138146810747cc39c80828257321c8c1812a86fb22d472f4375818e1aac3bd42dd85ba011a106c20d07f10dce6a8800886df44ac4024367906200221aec43300110d561be804686a329dc8808a4c869b4894004434595f20d4c19c8a70868713444f04341990a002219eccdd0a0234fa199c88f07ea011a15cc6c31a9d02c605882b8864b02c46d1416f816205ba18dc0b117d50c4e0588e24862302c4590430f81622c72185c0b1100d0c260588332860302c46c042eb816235c2174c0b10ffd0b5e0588ba884df02c413742cd8162260a165c0b112cd0afe058910a855302c490042a781620b5a148c0b119c50a260588b96822302c4088427981621f8212bc0b1072d094e0589066840702c4101424f81622d52126c0b111f908f605890d2845302c490642278162089a10bc0b106dd082e05890a083bb02c436441c1816219ca0dbc0b1001e12c455541178a4a0022050c0b10ce6428449782f3022e290a004c0a1038207745138009036e2b8c36d8c0d0d0214d4342922d15cd06de0db81ae83bb028444a8ae4836f06dc004820b0142077457285eb012e2ba2105c0a103ba2b942f580a103ba2b945658009218a01fc1c191eb15d106de050895d144e166c4e240a1842e011c0db81c1041627d44d48009067243144f492850be627dc75385f502ee122c27780a12099085e0db820b03ba27d2105c875154206de0b88c83036e29720fec7e3008d06de0e08009036e1b6c60686810a6a4a7c52f41b7838206dc52d41e78bbe011a0eec0070381076e1198ea4838331b45758b690c464b24531400998da00240e08a62839b121402340098012070436d81cd02e229743408cad14bd070664181c0839b070464189a8838327140048c6d15d6289c17288e90382011c2488ae70f4a01fc2d885c515c907060e681c115c90736058800918da2bac51389c50db61a04573859b12ba186417288e9057e1e9453f807f0a52080a0e0c5f3138a0e9c57441b38702011a004c1b3001231b45754009836600244e2817115ca06de00381ae836700249a181b2801305dc004802315c62f9c48b4009838206dc0e68c8302e2166c572895d03b6002457341db906e09320e6c1a9138907060d98a272686296a0dbc1b318da298c575933716bd06ce47488c511e2246a0d7c4f5008d04c60588130826b04d42c4858b075207320d6c0970451069e1eb8046834731b44cc41918c462d62058d2b518be02c40d186bd0d82064432c865b058a47fc37692bf17da4b02058c365032219d41828c750d7e196436086570d6a1af4636896301620b2460892be8347484c33a83050cee09146118b4f22e241e419c8c74832319dc33a85ff0cea19dc5bc8c6d0cea18c45be8cb8828f188c5bb40938a5a024a023c14718ee051c4df8a210346064402389131e69051e641814702e2268a0d1c1a31476320c56141a38b6e333c65540938d56024a0c8c191139a06444d188f1137d06460b881470d861b143578171035e064435b85d90b36255a0c8c1711906051a0b9c57902e5063e4e88176808f31b451f8c83158d00fe01f804682ff3b140bf418595ae2a7a0adc14502b505fe2c48b370c323a6c01a8e4b0b6905d691589a6807f00fc2dd85b91edd056e148817682ab0ca44e98a19115e2c8a0a3c1471345024e19592cc80ff055455f807f15ba05d4570867501262b6c0ad86db02fe189c1758ac90a5635c4930895a82b705540ad8abe812701fc56e8155157e024c53e8ac88127024c4ad8a250b36270a049c61702ea2b8403f8add02aa2afc009817f0652024c56f820b011905fe03f88dc82eb242c03fc07f18da2b8203fc07f02aa2afc753815b811a122c2f9868315bd05566368ae1000e01fa0a7cb5b134102460488d1a802f2d1c4cf858b0b5a005c2d741498e721f3c2da413d8cee1a42002c005171104de0028148822b00144484113800a4562080c0050dd5038e00286e481b7495c15440d78d162f5a064cd0b1d8a18a205dc233051902de17f8938814b18043c740a186f63f3a04ed2e9083502460bf8fce810704bc3434081919e166c453407f938605c456d407d85c606ca03dc9e7117202444a040118cbe199c3678db30be217245be872a800b31b400287db0fe601ec2cd87bc800b01ec63c87b3002201ec63c80050346) (ReplayFast.packedGroup 6 0x3c2e981a30b39005e258868b002e018c63381d1049631bc43592490d6210e41bb80a9001e17e41cf83ef036e46d414884e9029605340ab90bf01a611bc44d40d38ba604242ce82d904a23c32054c06303a2005c0548600815705dc45680d3115102a6031824b096245940ac814d2582457c924849903a231bc63381ef0872005c22e80c706ca04e415c82d901523c6c0678f1881532d3c0a2934f22e102960f0845c80c705040548037026604ec258885f0156005c34580a506de4b048b28153029a450c35b86ad0d720afc0658be302de018c4998d4902c905be31480370d1612c4603816f04ae12d42fe406388ba10e403141359aa614046ac40cda0260a8443d40a58156005c3458601014a1a8435c894a8197036411480cc815f2c043db83d3084d02a6258868b015224fc93a40a989620b6400b885f01522d3c0a2889b266e45c2054c017048a02a40af8f128153005c122813301561a2c2588709015e3c6409a8229047a032c05489d8826b1a2c258893f131502be00b8245015602bc63080cf87ca33ca057c709096202ac3458291045208f4065899f086a054c79283cb1f3d02ae34584b11d3a1ae45f186ad001e005c345824505b212c40558d6f0f1e0a441f7898a81571ab400780170d16091416c84b10d3e054c0af916505221a5a00bc68b01561a042fa85870d6e1ab435d81d1002e16bc5e487fc815712c442f91e70d1602ac5f18c6722e60e5409984e902a6450c3c786b70d5a1aec2d480cf01562f8c2588c670d1613a40a991430f1e1ab414885a902a20b644c540ab8962217c8f385b10d161b0c35c86b10d8e14a421c875b0ee60a4424c83b30ba602ac1d483950b52134c88d814b029a056485f80cf015e04d48b3818302fa23344e6859b1149060e3ab8cbf07ca22f20bec17d1152227458c88ba82fb25c432382af124104d601a846f0f361eb44b887a6819f2f0c192803481571ae4345875b096224fc63740998c0e3cea04bc0ab0876026404b90910759025e055853101321b0c00c843b071a01fc19b8096815b10ac0bb40ab8d860064299838f23be0fc204bc6d70c96025a04cc52d087614dc36180190046477c2034097a0ca0eb200cc0970132006405583ad0c461904321843308fe174c2c3868d0b5a0ddc549820d07c5006604b80cf045a000c00c81350b5e174c78a80cf046602b209ac66f0269033e41086dd22be047c17d8430815b000c1c98c83071102ae055804900fe2e6c1cc40ab815611840c88640815701fc001839700320cac034817d23360e8449781db077102660c4801900060cac04c866d0cde198413c4099887602641b684528133026406786ab065610ec0ee8003015a00242178563037e33f40c190b1091a24bc06284130155060e19587e92182104c4698928815b0264067843b00060cac338843d21621e2c9a5841b04ee29d486081fb068a06fc05685b2819f10ec22380ce8133000c0134097800601a2016c0850131000e1d681ff000630e40c48183142641e48c391bd0816188c01683ff25920fc2016c62308023f12001c0970006080440a8267005a09cc1a2420183fe0624016834508620804253933307310806016843103fe0c74171818902da0d141d6857905ea417c11687fb06d20ffa0ffc02d068a0cac0ff8201064509ce2be83ac83ff07fc0f68bed06620cac43b834f0cca19bc16785d10092107487242019afa0eb20ffc32b040207fc43b866509c508060f484ea83ff12ec04b8019065614b48a7809f02d2080482e40cf86da002204bc0970876062419580190dba080c0678323064209cc14c8671037e114c004847703fd033e04b843b03120cac0678299062e0c6c0df40cf875a10ec0c4832b216219c4332866f08a600241fe848d17da46fc16785d10091025e2478097005a0d141d68623019e203c30f40cf875a188c01683450656033c13385c2819f14dc19183310dae1a141a84097805a0d142f580cf012e0eb2067c16d019e431430f808d26e60eb2067c40302da033c1d64403a18a05b42478537219a100a067c40118ae4dcc067448f8dba0c02016c019075a188c0168640891b0cac19181ed069d122e0c4843b08ad1216313892c890710041d64481877208cc1cb44739ac6157467243cd879a3bec78383d519d90f3623983cf079a33c2239cceb07ce3bfa238c71f079a1c92236c2fb00f50f061a2823908610ef64b98a1309410e0e2f085eb14d90d6e1c1835b03e215ac23f8aa10c850e0e0bb9343070501d61e08074876f0f041db437987820ef2023c379008d0f0e1e18046879b0f3402344698902011a1e5c3cb008d0f261e48046879f0f3c02343d387a6011a1edc3db008d0f9e1f3804687ab0f5402343df87be011a1f1c3e3008d0f461e8804687b30f6402343e187c2011a233c48b008d0f161e2804687bb0f7402343e587ca011a1f4c3e9008d118e277804688c317cc023445d89fe1522205c4ff0815107e27f841e88b313fc870419389fe064a004c5190011115e28d800888a7147400444498a2a0022209c4130011111e29f800883130624004443d897e002221dc527001110e62918008886f1484004436d897200220f7c5a91c45050636d8140801b1b1400640e181c207ba04ec47101390d0e1b68342886b1a345eb406391321522002c06300090036361800c8637)) (q (ReplayFast.packedGroup 6 0x1d202bc1391fea3af403b805f00ae016c6938fe51bc6019c72480df1a01020e041824482733fac7fa83d107a6349c1e28ff91fca2ffc7ce4135806604ce4978275102904864d68995135d034e0698101021b294c03f88f116a504261e587ba82030404641807e8203000c0038461035e0234753860914a903a6233864681a701fc0698c83134d039e1a0800281a7034c0468003193e174c2cc40d3a68601fa068d2750005032e431830d079232fa004c5350a6e10ec00440bda562126205dc00304b608a4336929a817311c43674089811202e405d80bd07c204d467040bda056140476340bb87ce0f6419e40b981720f9c1ec8d44817335641f09030811311cc3fb83db011102ce0c48c3c815302a40598d3107be4022059c3c5079234da054d0051a5e0f4c800409d89d613a45818099857a21da04bc0030126094c24c4085800617e4068407382e222b2031ca6d19062bd2025d16f14c9010e0bb8171123d006681f904b07a6356200bc07308ee2912008cd291fce0f247f64003801e018c0088003070e0f5c20a81bb257a0e4c00c84088023000c04280630022005c55083bf00060cdc36c853506b5005e1d680170c46049417d8043066e0cec1c587a525f204848f186110ca2012c30783610dd2040489f87451d0e1934622917d0da5010e36a864d0f49005e1d6838508420fb419b91c70086122436c816d022e0ff400b4085810a025c00c839700060dfc240828c812f01fc8ef838c810b0eb43118085012e0044964840e802300640084097810a000c204838700320e4c05d83d6810b000c0428387257a0f5a042c3ad0c460cdc65084890f0e1b6432683fd0a6a47140b68372800702140018010810b10c417380850832025c1a98393222a0eb204bc419012e0e9c34286d50c460eb204bc419010a10c4196809705f102162048c83081d02060f6845c80f71c9c2fa85f90e3e0f2c3928d3d017901b62f7821916250066007801900c701fc6418398803300dc001843100c6049417b8055075900460088019004e0eb41188356801306240044011801e004403d80e900da0bea03dc00f190610548b740638702320c1c340558ca20b8c326828a809315941868cbf03b20f2443140178a6a115a008c3d706b614d491583ba801f005c008800f1156005c024822d00220d1470983ac8093005c0088345084a0ddc024800f002e178c66a81d28093012400b8cd506ee00442128344809301240078499002e10c400885e306ee457c08f801718f60d12024c01700220f04008800f002e0262008c00f002e00448af8c730932074c0318c6718de1b0c21c83a9072a01242d78085075a107c762904912fa100420840498092004463783950752319c21c86b1218a018c00b800f22be31cc0e9849900f608fc040814d029642fc02a893301133b3c828850120910206182816680f70124044801118de0ea463384390d8e43140318017001e457c63981d3093246d47028a8b048601ec02c8193010206747674049813a004463386b10d86018c007801703ce01240c58b70813b00840088c6f072a003c00b84b11d36079c0a5916500910226008801700c6003c8af8c7303a612647318069010a1ce472040858022319c36180630b5e3b1450f406999a2398c1ea8e5680c700446338017002210e4298915f18e631bc1bb806913d6018a034c3ed07d6120c3bb4063802e00448af800f18e612640e980630a6231bc2cf8069010a0224024868d1c62301c0b34089802e003c5c34085802e0c12034c011002e457c0078c7303a6126418280679bc63af40ce8e4880c714c43638087010a103419f88bc80ab0c4c851845c8023015402d8063001e005c25891e702662f8c1bb8395002208fc74d8933010e10441d68453039a10b2008c4b1002e003c031805500b643148f38be30b5616a4116811f2612062c008827f1d52031406380b30c72012420e81e708da3822008c05500c62f8c2d485ab0962005c00790c523ce062c87e9309045a047c00880b30092079c2368cc71c0e0f4c6fc4055802e0154862813b02f204340318017075a019c2c5897d010e01a2033c06300ce2f8c1ca814d027605440bc86ab021a003c00b84b10112021c49788d70166138443f841b013a11e420e80b903a6410c6ae83d3209d022600b83ad00c6019c09d81790d56043408f84b100d20bbc8b380b309c201241b38a1508520fd2034cbe3072a005c2588a8512660224208840d08a610045e983910c3200dc2fe4067801e005c2588069074602a40a880ad0166181420e863100cd02b61a581d4815301a41d487d9021a0e5401a801702a2054c111841906922cc2034cbe300c7018c269852f0a52003c0a884990665018e00b800f1a0e134c36185ad096245943024059805e0bbc85c821b144642fa007c059162a003c00b806880b3018c3468059073a075a02cc0590962018c8b28151026604ec00780170346091438480a90ba6008417882e8815312c4031868d00b204ec0998d7322ca05440078245002e068c38480cb068a018c25881c51ae6117421c8be306ee1672031c0170092016408f800f176e018c17d916f00db08cc1c44063815a1784036863e80b331bc007801706ee31c4031824500b202a41a280e7009102a663386b118de0e7c258916505e2052c1744063802e31bc1bb8c71068a) (q (ReplayFast.packedGroup 6 0x230a01dc0030d16019c026803b009e015c02d85550a6a14dc1ae405b8006118c032800700c2016a038c383067217544e540618006021413585f905e20b240d2405b82420ce44e589951391013e033804d009e393c01d8e832026040c02d8463008a065c096871322823eec66d855880b7000c026804f1c9e00ec74190130002040c003805b202e04e40b08ef11f761c7439191072406475c801900701ae11f4211886d1bda10fc876900e80b7000c033804d009e393c01d80070d16152c809800119161a7c2fc8811098e400c1f7816301c613ac74080d7048a20f40f082a7040d00ee000815700b6065c026804f00ce152c038803b00ae152c0cb8071007601941a6800102b2018404e8a9280c3152c0cb803b0102018204ec37706650206032827b0699018600184630a96065c01d800102b2019419581b9037a0c8c36186b923f209ac17081070672048201dc0011c9e3bc480a81eb02b234d403080e50076027476081c7020a0204094845d0e261c5c22d847b08ee449c08990072032403c3179328813b404c45190072156403a040c105101a3262038c5350a6e0d340328f7c80b7013402780670a9600040ab804502b201c406181eb03c602ac7be808100b60272040cf051cc20664766407180e2020408781f30ab1043e2aa81078006118c1fc85f91e210206456922b115101c629a854b0002055c0558f7d013a016c07788bd057a0df454392c10a05016e368805b00e2413a02dc071150d01360338001066201340f4907902ae016c02280811f92027676e854f1f8d0206001800102b214d42aa8463000e0fe42fc90c70241016e000804d12e6055c50981e911a641e41a4804f00ce152c195805b216206f4338843b0012043a02dc54b023d0136033804d00b602041988349134e2d940c4408182da04ec1a4405b809a000c1a4831502321a2c04e404d809e019c04080450a9625cc0ef8349060e0d2c198804d25fa22a402d89050f2e48aa02dc0030d160cc47c6836d0552016a026c34906621f744d088ad117a058c0269163065230844e58aa5086a113a040c197009e019c2a580010692284c18381070a6e02040a8410786920cac21d88d5037a424c43b404f8002054c02780030d160db4274405b86da459402d9285116d016e088805b1d42041c75941119cde39e4083c1f3029d016e0e7814c809f016c027800106920c1c509834b02ba054c033854b0a6e041c04080031d223c1476689050336380c3459095022220aa083c0670a6e013c5098973032e041c0b288d2820f013c00083490656065c033853700b60c1c509834b02ba054c2a590b10ce219941548165069e117415982d31d2218cc7668f771f2a414c083820f0c4609c20b2c05b009e00041a4830702a607b40a8ce91120a3b3202dc04f14260d24033854b03ca41e402d811f831214dc087c45d1f91016e001804f00020794087805b02be054c08f80670a960114413924b1056118c1fd85850ba61a7415e84e70a6a228c22882110ab20b54769405b809e00041a4830702ba054c08f806700b63a3c78181c9029a3b2c0f290791f8d053615581070301016e74b89a700ae2d92027c11f00ce00040af815302ba1c94027805b00ae05347478e9702a2268417e8f7505923e4c0b2816f064e2054087897f126a20ac79b82851c0105be338866506163f1a0b2c32b03120c8a0a8cf030a960ce40f98fc711520cac0c4843b064606fc6f9829323dd0536033800100b6015c231814182be35a41fc405b809e00040af90131a6a04e480b805b07a6401a02dc00301c617ec02d824515320924895813282773e340c4404f80020574033806520263bd429a815f0e4a04e480b804f01c6118c0ba807e809f000c34f869d18520444027811100b604fc0e083330b520c448358244827334d41f4826101c63eac8d88f6681c734d40018f2d04ba098c7d58f67202e17e492f406780ce05da043cc9f0005019e00180670d1235a4784406780ce021c1a989ca810f019c6109285135d019e0018615008a1b6c033808704d632b44d7408780061b6c4e68087135e1a243408f09135a174c0d991ea810f079c41640678006185402286db0672019c04386890d023c244e485d3036647ac4e64087995a272a033c00300021b6c13589cb1ace174c322406590ce12aa02bc07f0672269a022c0d3116100060018139007217e465480011e4e01140018139007217ec2fc8057028e3fea02bc003027200e42fc863080731e3c0014001800604e46b780030072021c09c80571ff217ec5ea8245050601947fb8feb05da13ac1da846b0492078c1b682090436086422c8f8b00020c1c09a82b523ca1d048ab83b706f20d8c2e08ff3155a3fea032c003027249d434585fb0072228c7f98245050600e409c8c7d1fd60bb4232836304920edc104821b0432082c3ac8f8b0002046c8b482b51415015e74980028073000c3c7800300723c9c09c85fb1ade18c47fd8147008b08e45504039800604e42fd912b15322f54122805702d200d4104821b1f1600e400181390bf644ac5ea8a9900ae00d410c800100ca086c7c58209048a05a41418ebd07de3f947f5835f00ce0114071874110460d247ed4045808a378c14e8f9c80cf041c0828e7f02a2392201cc28302723af46938f9d24260a7488c8de31fb6037c01c8823239e) (ReplayFast.packedGroup 6 0x32c22081dc802b00bc06180c70066003408380891d0204a40a9800f0932108c07880fd018a096c1a38a4500ba08240dc82a708b20db4722820b09c6228c0128b071f5a1eec312888306b20f4c0918127002a34ca044c00f0226017404480c3018a0d1c07e849726e202a44b48a1106aa029a044c53926e20cca016c00d0c0100963e8896908c63182006c00d044600ac017801d0c52031c0628637257d0036012800d0c3600b40728245004a003430d80c5011209f40168dd312e60394015802f003a18a402e822b015603fc2268332815703140788443015e21cc0544089804a00344b986c50d5e00ac017801d0c52041402e80c3006624bc49481c10156125c04440ab81861e64044c945057900364b98025005a0394019802b003a0034099861c801b00b40728033003a0ebc01286b70d8601740638333093238b4044811b001a00bc00e84df0156058a044c02d01ca00cc00e83af066603f44b980a9004a1b0c26a813d014d009601680e5013a0ccc07e80f1004a00dc0974025866603c407e8089005a03940628973015200944438873046a02bc12287bb18c20f4c1e28cf6815f0b2493380ae804b25cc338802b005e007431480c7018603140198571257e0b2453d8e99004a1aec3638095180238b405e40cd814e31841e283df1a2d029e68a8fb307a63eda044c033003a00ac0178629020a031c4b98a45038224bc1058227047a00b4072800f0f8a0ccc05480fd01e214343dd8c6110e60f4c3db402d805600bc00e8105018e031408f86ad005a08f431b8a82805b0414015802f003a18a401682210b9900b6082802b005e007431485cd018e030c082811f02260db422e800f0d761adc01680cd0d720314019801d11a2499c3e282150016029c04440cb92e63a0419980a901e205ec0a980ca819b030c15e402d80ba0414015802f003a18a405c811f02261aec35b80c306da116401680fd01e204bc013402d818600bc22c8105023e044c35d86b7020a031c06180c5005e00ac00e8637004e2a0c01686ed1af502e6338811f0d761ae435681bd037e03c404d8190816305f4231896880bb02c407d80f301da01a400786b90d6e0ccc3e2898726e2234402e84548163081405880fb01e60ccc00787c50b52041c74080f301f2031412d81571315006600c80b91a9a0f2c6af40b987ca0f3c82240b181f603cc19980e5013b003c3e2402980520424630408b88ce3f1a03dc0d3122101860bb808d00c24a4c2cd88a080c3231c092862480bb0ccc1b5805f011616a42d180b9001e041c01c80b1191e047c4998e9b0d76082c10e821b05b20db41b884eb001603641528bdd14f6054c20b8193030605ec74a403f807e2f7453d80cd10f601741f48d3480bb41041e98d5a80533f1c3dd83d31a31006e000806100f6057c0ae801b022614e402d906309ca0cca00dc061000201ec0af8725028201a408880d702ee062c02e801b013a16941a18029028a0dbc12682e305ed05160a2807483170184000815f0665035e007805700f60004030815f028201a426184631aae0ccc0428f3704ba3f1c7ba825524be03943e2409d8002018403d815f0e4a1adc03481110316065c04e80d6832f057c12c8c4b044a0646187833281af00040af86b700d20adc4b580d6813b0004030815f0139062e30b86008313003c02b401b801e0004030815f00360cca09ec9690366221a060c0c100fd035e6a083191ed503060d98355159d006e000807b00c2057c0a08d6702221c9406089e107561f1400d82d705e6094c14b40c18282018403d800102be1c940a980690222167c09e80d7018213a40da84a506da389c1fe84eb0a6a141206bc0d716e9050603d806100020464230800102be356c82683d3208101ee03081410001000e03d80028127024c00140d781ae000a0c0c681000505f6117800282f307d400141758d4a000a0b7c7d7000501ae035800282db17a400141659682000a0a8cf090005053e79a8002829b3e04001414984d6000a09dcc19000504e69668002825b30340014129a286000a090c74b0005047e350800282331a7c00141138db6000a088c69d0005043e34d8002821b1a6400141078d16000a082c689000503962fa800281c717e400140df8d46000a055c00f027d01d616c82451e3101a63b9800280c3390400180ab00ce01842fc910d1c7601a414d828f0bf62ed47328a9900ea334420280511cae0b144ac85c110f6393a03ac0ab00d20a7401e8067188e037c03a800300ce01842fd80ab153217e45da8e65221a38ec034828f1c7a083c14e803d06ca0a0c37986f50e7a1bfc13687790fe23972055ce351c82000c03380610bf217ec007803b176a08e40a38e6480d30b6472040618006398c72083652426019c03080691cc200845e6868b193e11741b6830b1c76098412f8cd11c6a07dc5ea828880d314d473180671c82018403480ab1c5e153c72f40ab9c82000483d8161058633441308e3a80d317ac0018c9f0bc22dac6ba83f9058e1012033c0671cc6397c72b83d319a201a45ff8e40810b16a45c8408180062ff40628053053e096c2fa87c480d3395472f83c51cad019e03385d31c821f3c03440679caa0f7472f4007800e000a030c003000e01a40a4861905b1016e30a800280af00ec0b88003021a001c2308646809f034c487404d81a6)))) (q (q (ReplayFast.packedGroup 6 0x7e019801d0056005c4978005001a1f149b886170d76044c012897b142600cc00e802b125e00bc4be810713de459c5a2801f01310096002801d00f200cc35d81131252256417f9269257204640c24017800a007400687c500f24dc40198349004a25a401680b1007a19a432f801709c500b600687c5000a007403c93710c2e1c9c0168b3711a20b64048402d800a007400687c500f20d240129371008200b2012c047004a0f941e58d308083497c4b48041009202c401e4049a4be346c1e78fbc8083000408c8fc7007b118c3e8805b065e3792016c7c50b52001400e807926e2185c016811900821c9401e40479a6a401c1e9901280830d24002801d0f8a01e49b8861706ee01040128005003a01e44b4802905b2023c0bd84cf00c901061e5871f007b00a416f82c105b20a8c1d2402d800200fc4ea40259a6e0f3c804400d800a0074005c0790665001600580f501ee01740168edd001603dc007800d011200b400e80c5018601740758375012a13c4002800b01ee003c0068089005a019c0cf8041018a030c02e80eb06ea025407a802500b207240818fbb01c21c742318b9c804b4dc42118048800b002c07b802d01d601746dc800d060e003c0448067005e030c019801d005624bc70080c506ea02546c68fbb0e3a44bc3068da1004a37d41e28df1076216a4040897d0456001461c8dec805b0314061805d001603ac07b8375001a003c0448095005e00cc00e802b125e025c0168061007a011c1e585531b1605dc04681c9252e3eea04ac033003a00ac497810702b2037c35d84170132089c53d4089805e030c02e800b01ee00cc00e802b125e025c09f897305fd00b6030802f0186017400580f7001a00cc00e802b125e025c0078089008e154c1e581a7004a03ac04a83b126e216a44be80e5084602040b3822b023223fc0168e0b1cee067c79e402d83920a54436802d1872386a04ace891ca6072407040618112002c07b809512e6018204ac089008e00bc061805d001603dc0068033003a00ac4978097004a003c07580f5018a0ec49b885a912fa108c040822b04ea009c09f8e431f5a376473e819f17f630e45468eb8808f002c07a805d008e3b7a044c05d001603d40448047001603d402e8ede8113002c07a80eb005e030c02e80f7001a00cc00e802b125e025c19882ff001e04fc01280951f7a0f0c06e8fb70102022204ac1a70796154c04a4097829a1b1c8e88876812b0cc4017801d05fe04fc0e580951c7e072c0708dd4812b3a246c58e0b26e2108c4c440899cfa3d440e582bb05fa02246fb8e59028611a409b408988be0452023c3cb1db5001600580eb01ea03dc6eb800b01ee019c02081cb001603d407b82090092108c9b88059020600140238fb480b33a3c74683c51d1501264368e7a805b00b402480591dde0f2c779405990da26242a98e84809339441e58e4c805b37a41e58dee801b00b406180c5068e0094007800b01d603d407b805d006600bc024815f00b203941d8806112d204f47db84630fa2016c3c1800d02f50186030900920260f0c802406180c2401c1e2900280b3002c00e804902b20094088802f001e057c01680c3018a0d1c07580f700ba031c019802b0c7218044be8e810a7205343cc805b26e2474421b85b3001a084c10d817b00b20184033900711ea400a030c1a70796400202cd01f0c161212024c129005b002c0128119001e03d406180c5068e3e7c0588f96804b00e4005815900d2044c0878e80803301fc09288ee802b119c47c400d8eae0c341e588bc8017003c016800d0c02012400680c50032002c12d80cc801700540168019066600942d38097001625cc019801d0056005410d802f01863a6485f80e68017031c00c8333005a169c00a8025012e126402c80bd020e002a02cc6c700b2045a005c0c70066002c00e8015043600ac8b3844912e63a62012cdab003a00ac017897d018e030c35b86b90d76044c08685b3017a42e48b380270129006600e802b005e00b4024801500ba00cc9b885a90b4a006424b80250232028c0138184804b00bc00e801526e2006424b8301027e1104175802d0b5200ac4be8049006624bc063800d00ba03140b581630222459c12d84df0456018419a8c5d18c21eec1e984630a9e21c46b24019805a16a49b88049002a003402e80c5005e007407f8d91004a20ac225814d030a04448b3816304b6137c030836d0a6e0062024c02d002a03f40778333001e1f142d485a505b20ca499e403f87ca0f2c692402d85ba00b40079370805b01a4017802d003a005459b802b018a2464019892f0d76310a016c09d05b9005601980c7002a43c4522800d05ba017406180c5005e00ac00e800f020e021c74089870f8a047c1898219043a087c10d820b1d3618dc35d836d08b202e409f802d01e20b6474a804902f500b616c83cd003200fc2a887d11d29005601680c70066003400a83330b4a022400e802f018603141a38a450ba601740079371004a0cbc0c2818d027e04640ee8117089611740c1817b07e63df44918495118d0096047809b05b203fa00ac02d001a031c062801d005600bc4be825b0066030c1a38a4500ba03f4078800f020e005435c86bb023206140df845906da02844c54015820e00b404484990c2e00cc06380c3018a0d1c522805d005e04a400a832f031a) (q (ReplayFast.packedGroup 6 0x272c011d2530d6e0522004c087004601243428027100a0024172804f02f247c402983310672003c03f866f0aea0cb432a84a7016605fa029c6851842320c6508afa809f01240048c830de205c457b40098012012434281a080130024024802300ca0ce44e489cd0c4606b40b989c0801305dc01380490d0a008c8f88aa10cda1b54369800900c9009e02486850046013c01389cd00ca3282027c2d90092008c01383490b3621cc7d840498092012e0168640803f007c0bb404980460124047804b0de213245254049804e01243788a2e80930d2416c86f114123ec2011c0230096012464188ea80971bc45344049801e0234949817680473c540258049024a45bc03486b700464d0c026c1711455012678a804b009a320c03486b700460122026c04b00d21adc039802311d9012e007807f19060132024c1711191008e03486ad020e053c2d780070cda341c231829100462ca2023c00708c101162f589c88087000c0f889cb143a26ea020d285140900f60438176807314d429b848a805b188c537862302e22732014c05f24b90006665800080470564000401582320002001c00f0002000c016802901c6058407283ab0665000e000802902c2000c0008029008e0054011852b005a04642b4853502c200f407280e3007100f630d832f0271008e0238015001e00b401480e50f1200f407180e50046118c045402382ee008c95e8042802b003c01480e301ca07c4020803d009201140bb8125002a012a024c043008b119c0224041800200a4071802d02c2039408c852b0ad204c429a80398072091416c804100e9011e000802d00520464023805b0601011e000804700520464153802d00b6038c072846702b5011e000802902320a9c000802d0052003c07180e5023207c402d830100ae056c022c4630ab501060678f1a805b000401480e30e8e0a92001c0e30e4e000c38d83c50e3d00a6082811f022600a40168a1913a618dc0228001020a047c0898029006a011c020802d13a628643c486bb0d6e2f240b086ad0c6e0c242e481550b1e03b407d82b1045a2f5416683fb007a01240bb92a10085012623180908083041408f8113005a274c50c80290c6e0104022c105008901060008041005a0d24082811f02261e240b08029006a3a52023c00102ba041411d811e8083041408f8113005a274c50c8029020a18dc0208045966e161c134402d800200a4082811f0d761adc5e4815d02ae1ae496881f9005a0d9483d9227058e172a020c88702e20192016c105023e00a435b802d02ca00d2016c00102ba00a4082811f0d761adc5e48157005a06ac04f811d0b9900b6082811f0d7600a435b82ad059217342c38001020a047c35d80290d6e0ab416482b1025e07e45e481610226092402f83c707ee172c16d8948805300040b0804107f200040ab8105023e044c01680d9005100b60168105023e1ab48c880ba8083041408f81130d5a010495482db08ea02ec2e5404180020b640b08041008a3f2c1f48d18808b0f941f18d1c8083346c7e383e71f9d00fe24389c0807b01140b8804e807345c49158b4e806b1aec35b82c900da0b0c8d88214805b46442e54025801e01fa00fc487134900764d78125119500669158018802b06cc978400584fe1ff48748a8b00a2001401a4011a42641e2005c27f00a20014124400182521adc35d800100160b2400880db02ea01b41b2870f0dd9004616c8011002a01047cd401585b23e7a008c1290d5a0004083803f05220db4068800b04b2360c127816d02b614dc12d80d908ba0b647d0400b81860354000803901a2003c12d913902ea038c00e87c50a0e002a006c623139a05c40a34001808e00f400080250021000601e801f02521aec35c86ad0d6e00e40688107001e47cc430800117ca00345e4850d025e0ab4041827f00a2200c2d080c505020b2c018816f063a06fc324888b0029003609486b700721ae40688861001e00b41228051001a090a016c0d102521adc01c86b910c200040e680d102521adc01c86b910c200048f98be5031e00b40ba8f9f05a2069c791402d81a204a435b80390d72218400091f317ca063c03785d30c6200b413280b4807b04a435d86b90d5a1adc068800f0072041c01e91f310c21f347518053000202fc0028e810386052c499803508aa085c0c783ab002a0b8c3d28100807b00e4007801f010a262a00fc12901a2011c1bd8001003e0d9401e4047808e00e42e98608808f05b401f8063007e05c44e581a9135d01061e583c507a600047cc90711a2100fe0718120807b03d439c91f31ce500ce089856c805f119c0ca402d9ffa069c7f4402b88ce2bba014c10709d213ac052836c804b009469283df1fc100961e283d31a45007e01f8d29079e3fb200bc34912e6284c47390eb0636363c0aa400d802e003408280e52341005e002801d00f20ccc9b8861711a20394006c005006600bc015801d001a1f149b88617002e24bc00f88ff00d216a401281310a560b642b483030052300c6c186de804b007c00e800d0f8a4dc430b8017000a00cc015802502660b6401788ff125e01e44be85af0052096c4bd86df01aa274c36390bf030a0c0c088844922cd00a6002801d00f200a2012c02f003a005c00687c526e2007c47f813f000a01e4015897d1426360c0ef81851ace16a40b181e91689) (ReplayFast.packedGroup 5 0x3c03d400b801e2952001c00b195a2bd4001800914561a1400b80050ba6038c00f80150065007e0748aec802f28ac342800f00fe2b3c51582e5000a038c3d280c107560734476801715da1264231902e802f04b400ac53509522bda006c0150009002e0b88009939a21a4002c00b0012001400b8cab02e2018a005c009000a0032004c017001208b46438021001200141228017045a002c00882471b7e2052005c01f00160d4a00fc005009a005a005c331000a041400482450042002c08f86b7006a008c00f80290362205200fcfb9003e3d341308d1480470cc41bb83f7003f44ac122874300a204d2005c00f172211847dc8fcf00160f7c68e40058042021c00480230bba0b6401380050662007a002c04906a6003c03f80051451009e00b89130011008e00b8009045a321c011802706a628b2013d285004732b400780230662008400b8009045a2954013894d03760a1c17a801d04ce01f2013c01700420024116832914e6015417a4023801e0cc40108087002e002411683390b3601fc011819512c2210430c8241254223bc05b808f0062162495d8ad10aae00e423187c28047002492b85e10c4e061a010c017001208b40109183190e0d4c5064021801e021c00487d112d2008416c80690d6e0012010c087002e05c444387d10046023c5088487004225bc43d4023801e005c004822d0255005e01e8017000e06ba00fc58703021adc35d880b021647dc18f4017802e011401183390bd626b200bc6470a96005c01f8c83003d005e004822d002e0d240328023004e40742a98ef70006010c5f78040804f005c032864700470d4c0224017835e003c00482450652186c54c8bd52256152c011802900be25641248169125e25cc0088a1303ca213c00b812f05a6111411b88b30aa600ea011c023004e11fc1e34027954218fc1c1807126cd008e0048bd50d562a6489583f7020a1b2c144400590161ff45458245020e01a400386ad000a118c048826f0276495a010c61902c9002600485eb0042008c1a94021804e013c013810502a20024010802d1391009e01180090bc2014c51640238012009c02b8023008e178457a40238012009c02b8023004204140a8804f005b28ac230859b029200b44af40578bd60022013c0090bd6009a027d25300931adc03440278672002401184610bc2009c08f81490cca19841c1887b23e216bc4a686c503b5009e00484610672009c0038382804f044c35b800908c20084001925314ca009c016c035019201dc1fb92ef0d2e0e6c6664027805a0b648b88f1b1da2154c3214023804e0ce423085eb0bc226b401189ae804f11842f585e11392))) (q (ReplayFast.packedGroup 3 0x344a006c00b0a56000c0098037003d002e001800501ca32b4006887b0692002c0088a6708ce003a008c003000a03942e98cad190600ac323400b8022320c001800501ca32b4005400d800600140728cad001a0044641800b8016118c5334011800600140728cad004a118c577400d800600140728009195a004400682db06f60ef431a8fad1fa2065436885548023000c00280e5195a00ac0178352801b001407281891f8e006c16c8bb500220d9490981250c32413c80980170da2412c22e843b001a232a007cfad06f6404a001c003190600142e9804a801b003c00c4001801a000200fc00d0bb1005e0068202802b) (q (ReplayFast.packedGroup 2 0x3e001800501ca32b4005800d145a009400480ad15a20d542cd92f912c201ac477400d99060034001800501ca32b40fe8a48801b000c005800501ca32b430b852b001a0b640078093000321ec1a48000801f0034001800501ca0d4c656801500120ce400e81bb129900060058fad1f520f141e98fa70002) (ReplayFast.packedGroup 1 0x18007000600140728009195a00340128a2d05ca003c00087a511dd0006005852b0006185c00280e5195a023c04982d90001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36052 : (runProg 6 (evenMask 217) (s36052,get4 s36052 0) p36052).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h46 h54 h56 h58 h63 h64 h76 h84 h90 h91 h96 h99 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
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
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36052 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4340 u91 91),(R Z7769 u99 99),(R u1 Z3 1)⟩,⟨(R u76 Z797 76),(R (R Z5399 u90 90) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1879,Z6288,Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7027 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4667,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5514 u96 96),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2031,(R Z6560 u28 28),Z2031,Z2031⟩,⟨(R u57 Z3022 57),(R (R Z7253 u28 28) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z5000,Z387,Z387⟩,⟨(R (R Z1364 u28 28) u155 155),Z5653,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2310,Z6809,Z2310,Z2310⟩,⟨Z3375,(R Z7475 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z625,Z5272,Z625,Z625⟩,⟨Z1726,Z5968,Z1726,Z1726⟩,⟨(R u57 Z2524 57),Z6896,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3753,(R Z7634 u24 24),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4404,Z7795,(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R (R Z5431 u91 91) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),(R Z6360 u24 24),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2826 56),Z7068,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z291,Z4930,Z291,Z291⟩,⟨Z1116,Z5544,Z1116,Z1116⟩,⟨(R Z2081 u120 120),(R (R Z6640 u99 99) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3118 u108 108),Z7302,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z446,Z5037,Z446,Z446⟩,⟨Z1496,Z5696,Z1496,Z1496⟩,⟨(R u126 Z2377 126),(R Z6839 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,(R Z7522 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z5314 u90 90) u91 91) u96 96),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1754,Z6024,Z1754,Z1754⟩,⟨Z2590,Z6927,Z2590,Z2590⟩,⟨Z4079,(R (R Z7694 u24 24) u28 28),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4452 u96 96),(R Z7825 u99 99),(R u1 Z40 1)⟩,⟨Z909,(R Z5454 u91 91),Z909,Z909⟩,⟨Z1961,Z6432,Z1961,Z1961⟩,⟨(R (R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64) u184 184),(R Z7123 u24 24),(R (R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4955 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),(R Z5592 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6716,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3206 126),Z7365,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z493,(R Z5206 u90 90),Z493,Z493⟩,⟨(R u63 Z1568 63),Z5761,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u107 Z2432 107),Z6858,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3521,(R Z7568 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z703,(R (R Z5341 u90 90) u96 96),Z703,Z703⟩,⟨Z1818,Z6092,Z1818,Z1818⟩,⟨Z2632,(R Z6960 u24 24),Z2632,Z2632⟩,⟨Z4215,(R (R Z7716 u24 24) u99 99),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4628,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z980 20),(R (R Z5484 u91 91) u117 117),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1986 7),(R (R Z6496 u24 24) u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7164,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4977,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5615 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u107 Z2234 107),Z6774,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,(R Z7442 u24 24),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z589 76),(R Z5242 u96 96),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1666 1),(R Z5824 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,(R Z6879 u108 108),Z2489,Z2489⟩,⟨Z3651,(R Z7594 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z740 71),(R Z5363 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1834,Z6212,Z1834,Z1834⟩,⟨(R u56 (R u20 Z2673 20) 56),(R Z6995 u28 28),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨(R Z4286 u90 90),(R (R Z7741 u28 28) u99 99),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4350 u91 91),(R (R Z7778 u99 99) u108 108),(R u1 Z9 1)⟩,⟨Z811,(R Z5410 u90 90),Z811,Z811⟩,⟨Z1894,Z6304,Z1894,Z1894⟩,⟨Z2731,Z7036,Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4686,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R Z5519 u96 96),(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u56 Z2046 56),Z6580,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z3046 121),(R Z7265 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z404 1),Z5010,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1461,Z5661,Z1461,Z1461⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6817,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3384,Z7482,Z3384,Z3384⟩⟩,⟨⟨Z635,Z5287,Z635,Z635⟩,⟨Z1736,(R Z5988 u24 24),Z1736,Z1736⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3773,(R Z7643 u28 28),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4413,(R Z7801 u99 99),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R Z5436 u91 91) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,(R Z6376 u99 99),Z1931,Z1931⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7073,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨Z295,(R (R Z4937 u90 90) u91 91),Z295,Z295⟩,⟨Z1124,Z5559,Z1124,Z1124⟩,⟨(R u57 Z2091 57),Z6656,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7320,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5043 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1535 126),Z5710,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2386 126),(R (R Z6844 u28 28) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R (R Z7527 u28 28) u108 108),Z3445,Z3445⟩⟩,⟨⟨Z679,(R (R Z5319 u90 90) u91 91),Z679,Z679⟩,⟨Z1758,Z6036,Z1758,Z1758⟩,⟨Z2602,Z6932,Z2602,Z2602⟩,⟨(R Z4106 u117 117),(R (R Z7698 u24 24) u99 99),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4464 u96 96),Z7835,(R u1 Z44 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5459 u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1966,Z6448,Z1966,Z1966⟩,⟨(R u57 Z2939 57),(R Z7132 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4960 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R Z5598 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6732,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3210 126),Z7375,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z5215 u91 91),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z5766,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6864 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3610,(R (R Z7578 u24 24) u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5346 u90 90) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1822,(R Z6128 u24 24),Z1822,Z1822⟩,⟨Z2661,Z6973,Z2661,Z2661⟩,⟨Z4228,(R Z7724 u24 24),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4641,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5490 u91 91) u117 117),Z1032,Z1032⟩,⟨(R u7 Z1993 7),(R Z6512 u24 24),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R Z7168 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4983 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),(R (R Z5628 u96 96) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u107 (R Z2239 u99 99) 107) u108 108),(R Z6783 u28 28),(R (R u107 (R Z2239 u99 99) 107) u108 108),(R (R u107 (R Z2239 u99 99) 107) u108 108)⟩,⟨Z3323,(R Z7447 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5250,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R u1 Z1678 1),(R Z5833 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2501 u108 108),Z6884,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3666,Z7602,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z748 71),(R Z5374 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1838,Z6236,Z1838,Z1838⟩,⟨(R u56 Z2678 56),(R Z7002 u99 99),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨(R (R Z4299 u90 90) u117 117),(R Z7747 u28 28),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4370 u96 96),(R Z7783 u108 108),(R u1 Z16 1)⟩,⟨(R u1 Z825 1),(R Z5420 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1899,Z6320,Z1899,Z1899⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7055,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,Z4702,Z267,Z267⟩,⟨Z1104,Z5526,Z1104,Z1104⟩,⟨Z2058,Z6600,Z2058,Z2058⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7284,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z421 65),Z5016,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5670,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2334,(R (R Z6829 u24 24) u28 28),Z2334,Z2334⟩,⟨Z3390,Z7500,Z3390,Z3390⟩⟩,⟨⟨Z649,(R Z5294 u117 117),Z649,Z649⟩,⟨Z1743,Z6000,Z1743,Z1743⟩,⟨(R Z2556 u117 117),Z6918,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3868,Z7659,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4430 u96 96),Z7809,(R u65 Z32 65)⟩,⟨Z869,(R (R Z5441 u91 91) u96 96),Z869,Z869⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6404,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7078 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4942 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1128,Z5566,Z1128,Z1128⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6680,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3198 126),Z7326,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5052 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1553,Z5727,Z1553,Z1553⟩,⟨(R u126 Z2393 126),(R Z6849 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,Z7545,Z3471,Z3471⟩⟩,⟨⟨Z689,(R (R (R Z5323 u90 90) u91 91) u117 117),Z689,Z689⟩,⟨Z1762,Z6052,Z1762,Z1762⟩,⟨Z2610,Z6937,Z2610,Z2610⟩,⟨Z4116,(R Z7703 u24 24),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4536,Z7846,(R u65 Z64 65)⟩,⟨(R u20 Z926 20),(R Z5466 u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1972,Z6464,Z1972,Z1972⟩,⟨(R u57 Z2946 57),(R Z7141 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4966 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5603 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z6743,Z2171,Z2171⟩,⟨(R u63 Z3231 63),(R Z7400 u24 24),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z574 76),(R Z5220 u91 91),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5772,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2463,(R Z6868 u99 99),Z2463,Z2463⟩,⟨Z3633,(R (R Z7584 u24 24) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z719 7),(R Z5352 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1826,Z6172,Z1826,Z1826⟩,⟨(R Z2665 u99 99),Z6981,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨(R Z4238 u117 117),(R (R Z7729 u24 24) u108 108),(R Z4238 u117 117),(R Z4238 u117 117)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4654,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1049,(R Z5497 u91 91),Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z6528 u24 24),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),(R Z7198 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4987 u96 96) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R (R Z5634 u96 96) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z6791,Z2254,Z2254⟩,⟨Z3328,Z7456,Z3328,Z3328⟩⟩,⟨⟨Z603,Z5256,Z603,Z603⟩,⟨(R u65 Z1703 65),(R Z5843 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u108 108),Z6888,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3692,(R (R Z7614 u99 99) u108 108),Z3692,Z3692⟩⟩,⟨⟨Z758,(R Z5380 u90 90),Z758,Z758⟩,⟨Z1863,(R Z6252 u24 24),Z1863,Z1863⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7011,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨(R Z4316 u91 91),(R (R Z7753 u28 28) u99 99),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4390,Z7790,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z5425 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,Z6340,Z1919,Z1919⟩,⟨(R u126 Z2816 126),Z7060,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z287,(R Z4716 u117 117),Z287,Z287⟩,⟨Z1112,Z5537,Z1112,Z1112⟩,⟨(R Z2077 u120 120),Z6620,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3102,(R Z7297 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z430 65),Z5031,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,(R Z5689 u117 117),Z1485,Z1485⟩,⟨Z2344,(R Z6834 u24 24),Z2344,Z2344⟩,⟨Z3420,(R Z7517 u24 24),Z3420,Z3420⟩⟩,⟨⟨Z653,Z5301,Z653,Z653⟩,⟨Z1750,Z6012,Z1750,Z1750⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6923,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R Z4060 u90 90),(R (R Z7689 u24 24) u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4442 u96 96),Z7815,(R u1 Z36 1)⟩,⟨(R u20 Z879 20),(R Z5448 u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1954,Z6416,Z1954,Z1954⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7097 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4950 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5575,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6710,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),(R (R Z7349 u24 24) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5198 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u63 Z1560 63),Z5736,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2411 63),Z6854,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3503,Z7558,Z3503,Z3503⟩⟩,⟨⟨Z699,(R Z5333 u90 90),Z699,Z699⟩,⟨Z1788,Z6072,Z1788,Z1788⟩,⟨Z2619,Z6941,Z2619,Z2619⟩,⟨Z4199,(R Z7710 u24 24),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4575 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5471 u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1976,(R Z6480 u108 108),Z1976,Z1976⟩,⟨(R u121 Z2951 121),(R (R Z7154 u99 99) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4972,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5610 u96 96),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R Z2186 u108 108),(R Z6760 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7430 u108 108),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z580 76),(R Z5236 u96 96),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),(R Z5784 u117 117),(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6875,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3644,(R (R Z7590 u28 28) u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z725 7),(R Z5357 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1830,Z6188,Z1830,Z1830⟩,⟨Z2669,(R (R Z6988 u24 24) u108 108),Z2669,Z2669⟩,⟨(R Z4260 u90 90),(R Z7735 u28 28),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4659 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1070,(R Z5509 u96 96),Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R (R Z6544 u28 28) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7222,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4995,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5641 u96 96),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6805,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3355,(R Z7464 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z618,(R Z5264 u117 117),Z618,Z618⟩,⟨Z1713,Z5855,Z1713,Z1713⟩,⟨(R u57 Z2512 57),Z6892,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3729,Z7625,Z3729,Z3729⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5393 u90 90) u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z6268 u99 99),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2700,(R Z7020 u99 99),Z2700,Z2700⟩,⟨(R Z4324 u91 91),(R Z7761 u28 28),(R Z4324 u91 91),(R Z4324 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4342 u91 91),Z7771,(R u1 Z4 1)⟩,⟨Z799,(R Z5401 u90 90),Z799,Z799⟩,⟨Z1885,Z6292,Z1885,Z1885⟩,⟨(R Z2716 u84 84),Z7028,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4676,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5515 u96 96),Z1076,Z1076⟩,⟨Z2041,(R Z6568 u28 28),Z2041,Z2041⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7260,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z5005,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5656,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2313,(R Z6811 u99 99),Z2313,Z2313⟩,⟨Z3376,(R Z7479 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z628,(R Z5273 u117 117),Z628,Z628⟩,⟨Z1729,Z5976,Z1729,Z1729⟩,⟨(R u57 Z2525 57),(R Z6897 u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3754,(R (R Z7636 u24 24) u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4405 u117 117),Z7796,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R Z5432 u91 91) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z6362 u28 28),Z1924,Z1924⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7069,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨Z292,Z4931,Z292,Z292⟩,⟨Z1118,Z5546,Z1118,Z1118⟩,⟨(R Z2082 u120 120),(R Z6644 u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z3120 u108 108),(R Z7303 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z450,(R Z5038 u117 117),Z450,Z450⟩,⟨Z1497,(R Z5698 u117 117),Z1497,Z1497⟩,⟨(R u126 Z2380 126),(R Z6840 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z7523 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5315 u90 90) u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1755,Z6028,Z1755,Z1755⟩,⟨Z2596,(R Z6928 u108 108),Z2596,Z2596⟩,⟨Z4091,(R (R Z7695 u24 24) u28 28),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4455 u96 96) u117 117),(R Z7826 u99 99),(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5456 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1962,(R Z6436 u108 108),Z1962,Z1962⟩,⟨(R (R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64) u184 184),(R (R Z7124 u24 24) u108 108),(R (R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4956 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R Z5593 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6720 u24 24),Z2136,Z2136⟩,⟨(R u126 Z3207 126),(R Z7366 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z5208 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u63 Z1571 63),Z5762,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u107 Z2434 107),(R Z6859 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3522,Z7569,Z3522,Z3522⟩⟩,⟨⟨Z704,(R (R Z5342 u90 90) u96 96),Z704,Z704⟩,⟨Z1819,Z6100,Z1819,Z1819⟩,⟨(R Z2635 u179 179),(R Z6961 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,⟨Z4223,(R (R Z7719 u24 24) u108 108),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4632,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z986 20),(R Z5486 u91 91),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1987 7),(R Z6500 u24 24),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z7165,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4979 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,(R Z5625 u96 96),Z1235,Z1235⟩,⟨(R (R u107 (R Z2236 u99 99) 107) u108 108),(R Z6775 u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108),(R (R u107 (R Z2236 u99 99) 107) u108 108)⟩,⟨Z3319,(R Z7443 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R (R Z5243 u96 96) u117 117),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R u1 Z1672 1),Z5826,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2490,Z6881,Z2490,Z2490⟩,⟨Z3661,(R Z7595 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z742 71),(R Z5365 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1835,Z6216,Z1835,Z1835⟩,⟨Z2674,(R Z6996 u28 28),Z2674,Z2674⟩,⟨(R Z4288 u90 90),(R Z7742 u28 28),(R Z4288 u90 90),(R Z4288 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4352 u91 91),(R Z7779 u99 99),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R Z5413 u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1895,(R Z6308 u24 24),Z1895,Z1895⟩,⟨Z2735,(R Z7046 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4688,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5522,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u56 Z2047 56),Z6584,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7267,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z405 1),Z5013,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1464,Z5664,Z1464,Z1464⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6818 u24 24),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3385,Z7488,Z3385,Z3385⟩⟩,⟨⟨Z644,(R Z5288 u117 117),Z644,Z644⟩,⟨Z1738,(R Z5992 u28 28),Z1738,Z1738⟩,⟨(R u121 Z2542 121),(R Z6910 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3823,(R Z7647 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4416,Z7803,(R u65 Z29 65)⟩,⟨Z859,(R (R Z5437 u91 91) u96 96),Z859,Z859⟩,⟨Z1937,Z6380,Z1937,Z1937⟩,⟨(R u63 Z2836 63),Z7074,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z296,(R Z4938 u90 90),Z296,Z296⟩,⟨Z1125,Z5561,Z1125,Z1125⟩,⟨(R u57 Z2093 57),(R Z6660 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z5045,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1536 126),(R Z5713 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),(R Z6846 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R Z7529 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z680,(R (R Z5320 u90 90) u91 91),Z680,Z680⟩,⟨Z1759,Z6040,Z1759,Z1759⟩,⟨Z2605,Z6933,Z2605,Z2605⟩,⟨(R Z4107 u117 117),(R Z7700 u24 24),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4486,(R Z7843 u108 108),(R u1 Z45 1)⟩,⟨(R Z915 u90 90),(R (R Z5460 u91 91) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1968,(R Z6452 u24 24),Z1968,Z1968⟩,⟨(R u57 Z2940 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4961 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z5600 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6733,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3228 63),(R Z7388 u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5216 u91 91),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z5768,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2454,(R (R Z6865 u99 99) u108 108),Z2454,Z2454⟩,⟨Z3611,(R Z7579 u24 24),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5347 u90 90) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1823,Z6136,Z1823,Z1823⟩,⟨(R Z2662 u99 99),Z6976,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z4231,(R Z7725 u24 24),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4643,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z5492 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z6516 u24 24),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2960 121),Z7179,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4984 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),(R Z5630 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 (R Z2240 u99 99) 107) u108 108),(R Z6786 u99 99),(R (R u107 (R Z2240 u99 99) 107) u108 108),(R (R u107 (R Z2240 u99 99) 107) u108 108)⟩,⟨Z3325,(R Z7448 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5252,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u65 Z1692 65),Z5838,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2502 u108 108),Z6885,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3670,Z7607,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z749 71),(R Z5375 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1856,Z6240,Z1856,Z1856⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7003,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,⟨(R Z4306 u90 90),(R (R Z7749 u28 28) u99 99),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4371 u96 96),(R Z7787 u108 108),(R u1 Z17 1)⟩,⟨(R u1 Z827 1),(R Z5421 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,(R Z6324 u99 99),Z1902,Z1902⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7056,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z268,Z4704,Z268,Z268⟩,⟨Z1105,Z5527,Z1105,Z1105⟩,⟨Z2067,(R Z6604 u99 99),Z2067,Z2067⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7293,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5017 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5680,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2336,(R Z6830 u24 24),Z2336,Z2336⟩,⟨Z3412,(R (R Z7512 u24 24) u28 28),Z3412,Z3412⟩⟩,⟨⟨Z650,Z5296,Z650,Z650⟩,⟨Z1744,(R Z6002 u99 99),Z1744,Z1744⟩,⟨Z2560,Z6919,Z2560,Z2560⟩,⟨Z3898,(R Z7678 u108 108),Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4432 u96 96),Z7810,(R u65 Z33 65)⟩,⟨(R u20 Z875 20),(R Z5443 u91 91),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6408 u24 24),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7084 u24 24),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4945 u90 90),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1129,Z5567,Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6688,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3199 126),Z7327,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5193 u90 90) u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1554,(R Z5728 u117 117),Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z6850,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,(R Z7547 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z692,(R (R Z5325 u90 90) u91 91),Z692,Z692⟩,⟨Z1763,Z6056,Z1763,Z1763⟩,⟨Z2611,Z6938,Z2611,Z2611⟩,⟨(R Z4191 u90 90),(R (R Z7705 u24 24) u99 99),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4539 u117 117),Z7847,(R u65 Z65 65)⟩,⟨Z943,(R Z5467 u91 91),Z943,Z943⟩,⟨Z1973,(R Z6468 u99 99),Z1973,Z1973⟩,⟨(R u57 Z2947 57),(R Z7145 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4967,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),(R (R Z5604 u96 96) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,(R Z6744 u108 108),Z2180,Z2180⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7412 u24 24),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z575 76),(R Z5222 u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R Z5775 u117 117),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2472,Z6869,Z2472,Z2472⟩,⟨Z3635,(R Z7586 u24 24),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z720 7),(R Z5353 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1827,Z6176,Z1827,Z1827⟩,⟨Z2666,(R Z6983 u24 24),Z2666,Z2666⟩,⟨(R Z4239 u117 117),(R Z7731 u24 24),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4656,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1051,(R (R Z5499 u91 91) u117 117),Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R Z6532 u24 24),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2964 121),Z7199,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4989 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5636 u96 96),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2256,(R Z6795 u24 24),Z2256,Z2256⟩,⟨Z3351,(R Z7457 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z606,Z5261,Z606,Z606⟩,⟨(R u65 Z1704 65),Z5845,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u108 108),Z6889,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3696,Z7622,Z3696,Z3696⟩⟩,⟨⟨Z774,(R Z5390 u90 90),Z774,Z774⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z6256 u28 28),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7016 u99 99),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨(R (R Z4319 u91 91) u96 96),(R Z7754 u28 28),(R (R Z4319 u91 91) u96 96),(R (R Z4319 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4392,(R Z7791 u108 108),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5426 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),Z6348,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2818 126),(R Z7061 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,(R Z4921 u90 90),Z288,Z288⟩,⟨Z1113,(R Z5538 u117 117),Z1113,Z1113⟩,⟨Z2078,Z6628,Z2078,Z2078⟩,⟨Z3104,Z7298,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z431 65),(R Z5032 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,Z5691,Z1487,Z1487⟩,⟨Z2345,(R (R Z6835 u24 24) u108 108),Z2345,Z2345⟩,⟨Z3422,(R (R Z7518 u24 24) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z654,Z5305,Z654,Z654⟩,⟨Z1751,(R Z6014 u108 108),Z1751,Z1751⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6924,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4064 u91 91),(R (R (R Z7690 u24 24) u28 28) u99 99),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4443 u96 96),(R Z7822 u99 99),(R u1 Z37 1)⟩,⟨Z881,(R Z5449 u91 91),Z881,Z881⟩,⟨Z1955,Z6420,Z1955,Z1955⟩,⟨(R (R Z2877 u117 117) u127 127),Z7102,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4952 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5577 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6712,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3203 126),(R Z7353 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5200 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u63 Z1562 63),(R Z5739 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2423 u43 43),Z6855,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,Z7559,Z3505,Z3505⟩⟩,⟨⟨Z700,(R Z5335 u90 90),Z700,Z700⟩,⟨(R Z1789 u43 43),(R Z6076 u99 99),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2620,(R Z6942 u108 108),Z2620,Z2620⟩,⟨(R Z4202 u96 96),(R (R Z7713 u24 24) u99 99),(R Z4202 u96 96),(R Z4202 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4582,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5481 u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1977,Z6484,Z1977,Z1977⟩,⟨(R u121 Z2952 121),(R Z7155 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4973,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5611 u96 96),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2187,Z6764,Z2187,Z2187⟩,⟨(R u126 Z3302 126),(R (R Z7437 u24 24) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z5237 u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),Z5817,(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6876,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3645,(R Z7591 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z733 71),(R Z5358 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1831,(R Z6192 u24 24),Z1831,Z1831⟩,⟨(R u20 Z2670 20),(R Z6990 u24 24),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨(R (R Z4263 u90 90) u96 96),(R Z7736 u28 28),(R (R Z4263 u90 90) u96 96),(R (R Z4263 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨Z194,(R Z4660 u117 117),Z194,Z194⟩,⟨(R Z1072 u117 117),(R Z5510 u96 96),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R Z6548 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,(R Z7243 u24 24),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z369 71),Z4996,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5643 u96 96) u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6806,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3359,(R Z7469 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z620,Z5269,Z620,Z620⟩,⟨Z1714,(R Z5858 u117 117),Z1714,Z1714⟩,⟨(R u57 Z2516 57),Z6893,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3732,Z7626,Z3732,Z3732⟩⟩,⟨⟨Z788,(R Z5395 u90 90),Z788,Z788⟩,⟨(R Z1870 u108 108),Z6272,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2706,Z7022,Z2706,Z2706⟩,⟨(R Z4330 u91 91),(R Z7762 u28 28),(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4344 u91 91),(R Z7772 u108 108),(R u1 Z5 1)⟩,⟨(R u76 Z802 76),(R Z5403 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1888,Z6296,Z1888,Z1888⟩,⟨(R (R Z2717 u84 84) u120 120),Z7029,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5516 u96 96),Z1082,Z1082⟩,⟨(R u56 Z2042 56),Z6572,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7261 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z5007,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),Z5658,(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96),(R (R (R (R Z1442 u84 84) u90 90) u91 91) u96 96)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6812,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3380,Z7480,Z3380,Z3380⟩⟩,⟨⟨Z631,Z5275,Z631,Z631⟩,⟨Z1734,Z5980,Z1734,Z1734⟩,⟨Z2530,Z6898,Z2530,Z2530⟩,⟨Z3756,(R (R Z7639 u24 24) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4407 u117 117),(R Z7798 u99 99),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R (R Z5433 u91 91) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z6368,Z1925,Z1925⟩,⟨(R u56 Z2829 56),Z7070,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z293,(R Z4933 u117 117),Z293,Z293⟩,⟨Z1119,(R Z5547 u117 117),Z1119,Z1119⟩,⟨Z2083,(R Z6648 u99 99),Z2083,Z2083⟩,⟨(R Z3121 u108 108),Z7304,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z459,Z5040,Z459,Z459⟩,⟨Z1498,Z5700,Z1498,Z1498⟩,⟨(R u126 Z2382 126),(R (R Z6841 u28 28) u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,(R (R Z7524 u28 28) u99 99),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5316 u90 90) u91 91),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1756,Z6030,Z1756,Z1756⟩,⟨Z2598,Z6929,Z2598,Z2598⟩,⟨Z4100,(R (R Z7696 u24 24) u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4456 u96 96) u117 117),(R (R Z7827 u99 99) u108 108),(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5457 u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1963,Z6440,Z1963,Z1963⟩,⟨(R (R (R u56 (R Z2903 u24 24) 56) u64 64) u184 184),(R Z7126 u24 24),(R (R (R u56 (R Z2903 u24 24) 56) u64 64) u184 184),(R (R (R u56 (R Z2903 u24 24) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4958 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5594 u96 96) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,(R Z6727 u108 108),Z2140,Z2140⟩,⟨(R u126 Z3208 126),Z7367,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z5209 u91 91) u96 96),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1574,Z5763,Z1574,Z1574⟩,⟨(R u107 Z2438 107),Z6860,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3524,Z7572,Z3524,Z3524⟩⟩,⟨⟨Z705,(R (R Z5344 u90 90) u96 96),Z705,Z705⟩,⟨Z1820,Z6108,Z1820,Z1820⟩,⟨Z2646,Z6965,Z2646,Z2646⟩,⟨Z4224,(R Z7722 u24 24),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4635 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148),(R Z5488 u91 91),(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148),(R (R (R (R u20 Z996 20) u24 24) u28 28) u148 148)⟩,⟨(R u7 Z1990 7),(R Z6504 u24 24),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z7166,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4980 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5626 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u107 (R Z2237 u99 99) 107) u108 108),Z6777,(R (R u107 (R Z2237 u99 99) 107) u108 108),(R (R u107 (R Z2237 u99 99) 107) u108 108)⟩,⟨Z3321,(R Z7444 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5245 u96 96),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u1 Z1674 1),(R Z5828 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2495,Z6882,Z2495,Z2495⟩,⟨Z3663,(R Z7596 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),(R Z5366 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1836,Z6224,Z1836,Z1836⟩,⟨(R u20 Z2676 20),(R (R Z6997 u28 28) u108 108),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨(R Z4291 u90 90),(R Z7743 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4362 u91 91),(R Z7780 u99 99),(R u1 Z14 1)⟩,⟨(R u1 Z821 1),(R (R Z5418 u91 91) u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1897,(R Z6312 u28 28),Z1897,Z1897⟩,⟨Z2738,(R Z7049 u108 108),Z2738,Z2738⟩⟩,⟨⟨Z247,(R Z4695 u117 117),Z247,Z247⟩,⟨(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),Z5524,(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u24 24) u30 30) u54 54) u150 150)⟩,⟨Z2052,(R Z6588 u108 108),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7273 u99 99),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5014,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5665,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2323,Z6820,Z2323,Z2323⟩,⟨Z3386,(R Z7490 u24 24),Z3386,Z3386⟩⟩,⟨⟨Z646,Z5290,Z646,Z646⟩,⟨Z1740,Z5996,Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z6912,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3854,(R (R Z7648 u28 28) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4422 u96 96),Z7806,(R u65 Z30 65)⟩,⟨Z864,(R (R Z5438 u91 91) u96 96),Z864,Z864⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6392,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u63 Z2842 63),(R Z7075 u99 99),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z297,(R (R Z4939 u90 90) u96 96),Z297,Z297⟩,⟨Z1126,(R Z5562 u117 117),Z1126,Z1126⟩,⟨(R u57 Z2100 57),Z6664,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3195 126),Z7323,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z463 u12 12),(R Z5047 u117 117),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u126 Z1546 126),Z5715,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),(R Z6847 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3469,Z7534,Z3469,Z3469⟩⟩,⟨⟨Z682,(R (R Z5321 u90 90) u91 91),Z682,Z682⟩,⟨Z1760,Z6044,Z1760,Z1760⟩,⟨Z2607,Z6934,Z2607,Z2607⟩,⟨(R Z4108 u117 117),(R (R Z7701 u24 24) u108 108),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4527,(R Z7844 u108 108),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5462 u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1969,(R Z6456 u28 28),Z1969,Z1969⟩,⟨(R u57 Z2941 57),(R Z7138 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4962 u91 91) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),(R Z5601 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6737 u24 24),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3229 63),Z7389,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5217 u91 91),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5769,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2459,(R Z6866 u99 99),Z2459,Z2459⟩,⟨Z3613,(R Z7580 u24 24),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5348 u90 90) u96 96) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1824,Z6152,Z1824,Z1824⟩,⟨(R Z2663 u99 99),(R Z6978 u108 108),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z4232,(R (R Z7727 u24 24) u108 108),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4650,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z5494 u91 91),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R (R Z6520 u24 24) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2961 121),Z7185,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4985 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),(R Z5632 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6788,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3326,(R (R Z7449 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z599,Z5253,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5839 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u108 108),Z6886,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3689,(R Z7612 u99 99),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z751 71),(R Z5377 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1857,Z6244,Z1857,Z1857⟩,⟨Z2680,Z7004,Z2680,Z2680⟩,⟨(R Z4308 u90 90),(R (R (R Z7750 u28 28) u99 99) u108 108),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4372 u96 96),Z7788,(R u1 Z18 1)⟩,⟨(R u1 Z828 1),(R Z5423 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1908,Z6328,Z1908,Z1908⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7058 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z269,(R Z4713 u117 117),Z269,Z269⟩,⟨Z1108,Z5530,Z1108,Z1108⟩,⟨Z2069,Z6612,Z2069,Z2069⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7294,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z424 65),Z5019,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R Z5683 u117 117),Z1476,Z1476⟩,⟨Z2339,(R Z6831 u24 24),Z2339,Z2339⟩,⟨Z3413,(R Z7513 u24 24),Z3413,Z3413⟩⟩,⟨⟨Z651,Z5298,Z651,Z651⟩,⟨Z1746,(R Z6004 u99 99),Z1746,Z1746⟩,⟨Z2576,Z6920,Z2576,Z2576⟩,⟨Z4055,Z7679,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4439 u96 96),(R Z7812 u108 108),(R u65 Z34 65)⟩,⟨(R u20 Z877 20),(R Z5444 u91 91),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1951,(R Z6410 u28 28),Z1951,Z1951⟩,⟨(R (R Z2874 u117 117) u120 120),Z7090,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4946 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5568 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R Z6700 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),(R Z7328 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z473,(R (R Z5195 u90 90) u96 96),Z473,Z473⟩,⟨Z1555,Z5730,Z1555,Z1555⟩,⟨Z2401,Z6851,Z2401,Z2401⟩,⟨Z3475,(R (R Z7548 u99 99) u108 108),Z3475,Z3475⟩⟩,⟨⟨Z695,(R (R Z5327 u90 90) u96 96),Z695,Z695⟩,⟨Z1764,(R Z6060 u24 24),Z1764,Z1764⟩,⟨Z2612,(R Z6939 u99 99),Z2612,Z2612⟩,⟨(R Z4195 u91 91),(R Z7707 u24 24),(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4548,Z7848,(R u65 Z66 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5468 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1974,Z6472,Z1974,Z1974⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7147,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z330 71),Z4969,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R Z5606 u96 96),Z1177,Z1177⟩,⟨(R Z2183 u108 108),Z6745,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7413 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z577 76),Z5228,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5777,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6872,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3641,(R Z7588 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z722 7),(R Z5355 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1828,Z6180,Z1828,Z1828⟩,⟨(R u56 Z2667 56),(R (R Z6985 u24 24) u99 99),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z4248,(R Z7732 u24 24),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4657 u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1054,(R Z5501 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2013 71),(R Z6534 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7217 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4992,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5638 u96 96),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2259,(R Z6796 u28 28),Z2259,Z2259⟩,⟨Z3352,Z7458,Z3352,Z3352⟩⟩,⟨⟨Z609,Z5262,Z609,Z609⟩,⟨(R Z1706 u99 99),(R Z5848 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2507,(R Z6890 u24 24),Z2507,Z2507⟩,⟨Z3725,(R Z7623 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R Z779 u12 12),(R Z5391 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6260,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2694,(R Z7017 u99 99),Z2694,Z2694⟩,⟨(R (R Z4320 u91 91) u96 96),(R (R Z7759 u28 28) u108 108),(R (R Z4320 u91 91) u96 96),(R (R Z4320 u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4396,(R Z7792 u108 108),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5427 u91 91) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),Z6352,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7063,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z289,(R Z4922 u91 91),Z289,Z289⟩,⟨Z1114,Z5540,Z1114,Z1114⟩,⟨(R Z2079 u120 120),(R Z6632 u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3106,Z7299,Z3106,Z3106⟩⟩,⟨⟨Z436,Z5034,Z436,Z436⟩,⟨Z1490,Z5693,Z1490,Z1490⟩,⟨Z2346,(R Z6837 u24 24),Z2346,Z2346⟩,⟨Z3424,(R Z7520 u24 24),Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z5308 u117 117),Z657,Z657⟩,⟨Z1752,(R Z6016 u108 108),Z1752,Z1752⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6925 u99 99),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4067,(R (R Z7692 u24 24) u28 28),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4444 u96 96),(R (R Z7823 u99 99) u108 108),(R u1 Z38 1)⟩,⟨Z882,(R (R Z5450 u91 91) u117 117),Z882,Z882⟩,⟨Z1956,(R Z6424 u99 99),Z1956,Z1956⟩,⟨(R u56 Z2884 56),Z7113,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4953 u91 91) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),(R Z5582 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6713,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3204 126),(R Z7357 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z484,(R Z5201 u90 90),Z484,Z484⟩,⟨(R u63 Z1563 63),Z5741,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u107 Z2428 107),(R Z6856 u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3517,(R Z7562 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z701,(R Z5338 u90 90),Z701,Z701⟩,⟨(R Z1790 u43 43),Z6080,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2623,(R Z6955 u108 108),Z2623,Z2623⟩,⟨(R Z4203 u96 96),(R (R (R Z7714 u24 24) u99 99) u108 108),(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4623,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z973 20),(R Z5482 u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1981 7),Z6492,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z7158,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,Z4974,Z334,Z334⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5612 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2188 u108 108),Z6771,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z7439 u24 24),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z584 76),(R Z5239 u96 96),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1659,(R Z5819 u117 117),Z1659,Z1659⟩,⟨Z2482,Z6877,Z2482,Z2482⟩,⟨Z3647,(R Z7592 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5359 u90 90) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1832,Z6200,Z1832,Z1832⟩,⟨(R u56 Z2671 56),(R Z6992 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R (R Z4264 u90 90) u96 96),(R (R Z7737 u28 28) u108 108),(R (R Z4264 u90 90) u96 96),(R (R Z4264 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4665,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5511 u96 96),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2024 u99 99),(R Z6552 u28 28),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7244 u24 24) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4997,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,(R Z5645 u96 96),Z1358,Z1358⟩,⟨(R Z2268 u12 12),(R Z6807 u24 24),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3372,(R (R Z7470 u99 99) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z621,Z5270,Z621,Z621⟩,⟨Z1723,(R Z5864 u117 117),Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z6894 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3750,(R Z7628 u108 108),Z3750,Z3750⟩⟩,⟨⟨(R u76 Z791 76),(R Z5397 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1871,Z6276,Z1871,Z1871⟩,⟨(R Z2713 u120 120),Z7024,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4332 u91 91),(R (R Z7765 u28 28) u108 108),(R Z4332 u91 91),(R Z4332 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4346 u91 91),(R Z7777 u99 99),(R u1 Z7 1)⟩,⟨(R Z808 u96 96),(R Z5406 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1893,Z6300,Z1893,Z1893⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7032 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4680 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R Z5517 u96 96) u117 117),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u24 24) u30 30) u54 54) u150 150)⟩,⟨(R u56 Z2044 56),(R Z6576 u99 99),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3033 57),Z7262,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5008 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R Z5659 u117 117),Z1447,Z1447⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6813,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3382,Z7481,Z3382,Z3382⟩⟩,⟨⟨Z632,Z5285,Z632,Z632⟩,⟨Z1735,Z5984,Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6899,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3757,(R Z7641 u24 24),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4408 u117 117),(R (R Z7799 u99 99) u108 108),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R (R Z5435 u91 91) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z6372,Z1928,Z1928⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7072 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z294,Z4935,Z294,Z294⟩,⟨Z1123,Z5549,Z1123,Z1123⟩,⟨(R u57 Z2089 57),(R Z6652 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3123 u108 108),(R Z7316 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z460,Z5042,Z460,Z460⟩,⟨Z1499,(R Z5703 u117 117),Z1499,Z1499⟩,⟨(R u126 Z2384 126),(R Z6843 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,(R Z7526 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5317 u90 90) u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1757,Z6032,Z1757,Z1757⟩,⟨Z2599,Z6931,Z2599,Z2599⟩,⟨Z4104,(R Z7697 u24 24),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4462 u96 96),(R (R Z7828 u99 99) u108 108),(R u1 Z43 1)⟩,⟨(R Z913 u84 84),(R Z5458 u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1965,Z6444,Z1965,Z1965⟩,⟨(R (R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64) u184 184),(R Z7128 u28 28),(R (R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64) u184 184),(R (R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4959 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5596 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,Z6729,Z2151,Z2151⟩,⟨(R u126 Z3209 126),Z7372,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5210 u91 91),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5764 u117 117),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u107 Z2440 107),Z6861,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3609,Z7575,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5345 u90 90) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1821,Z6112,Z1821,Z1821⟩,⟨(R Z2660 u99 99),(R Z6967 u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z4227,(R (R Z7723 u24 24) u108 108),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4636 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R Z5489 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R (R Z6508 u24 24) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2958 121),(R Z7167 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4981 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z5627 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6782 u24 24),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3322,(R (R Z7446 u28 28) u99 99),Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z5248,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u1 Z1677 1),Z5830,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2500,Z6883,Z2500,Z2500⟩,⟨Z3665,Z7600,Z3665,Z3665⟩⟩,⟨⟨(R u71 Z746 71),(R Z5371 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1837,Z6232,Z1837,Z1837⟩,⟨(R u56 Z2677 56),(R Z7000 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨(R Z4296 u90 90),(R (R Z7744 u28 28) u108 108),(R Z4296 u90 90),(R Z4296 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4364 u91 91),Z7782,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R Z5419 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z6316,Z1898,Z1898⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7054,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z263,(R Z4696 u117 117),Z263,Z263⟩,⟨Z1103,Z5525,Z1103,Z1103⟩,⟨Z2057,Z6592,Z2057,Z2057⟩,⟨Z3071,(R Z7283 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),Z5015,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5668 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2332,(R Z6822 u99 99),Z2332,Z2332⟩,⟨Z3388,(R Z7491 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z647,Z5292,Z647,Z647⟩,⟨Z1741,Z5998,Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z6913 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3866,(R Z7656 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4427 u96 96),(R Z7808 u108 108),(R u65 Z31 65)⟩,⟨(R u20 Z866 20),(R (R (R Z5439 u91 91) u96 96) u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6400,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u63 Z2843 63),Z7077,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z298,(R Z4940 u90 90),Z298,Z298⟩,⟨Z1127,Z5564,Z1127,Z1127⟩,⟨(R u57 Z2102 57),Z6672,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3197 126),(R Z7325 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z464 u12 12),Z5049,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5726,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u126 Z2391 126),Z6848,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,Z7541,Z3470,Z3470⟩⟩,⟨⟨Z683,(R (R Z5322 u90 90) u91 91),Z683,Z683⟩,⟨Z1761,Z6048,Z1761,Z1761⟩,⟨Z2608,(R Z6936 u28 28),Z2608,Z2608⟩,⟨Z4114,(R Z7702 u24 24),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4532,(R Z7845 u108 108),(R u65 Z63 65)⟩,⟨Z917,(R Z5465 u91 91),Z917,Z917⟩,⟨Z1971,Z6460,Z1971,Z1971⟩,⟨(R u57 Z2945 57),Z7140,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4964 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),(R Z5602 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6741 u99 99),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u63 Z3230 63),Z7390,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z5218 u91 91) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z5770 u117 117),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2461,(R Z6867 u99 99),Z2461,Z2461⟩,⟨Z3632,(R (R Z7581 u24 24) u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5350 u90 90) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1825,Z6168,Z1825,Z1825⟩,⟨(R Z2664 u99 99),Z6979,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z4236,(R (R Z7728 u24 24) u108 108),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z141,Z4652,Z141,Z141⟩,⟨Z1047,(R (R Z5495 u91 91) u117 117),Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R Z6524 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7197,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4986 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z5633 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z6789 u108 108),Z2253,Z2253⟩,⟨Z3327,(R Z7454 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z602,(R Z5254 u117 117),Z602,Z602⟩,⟨(R u65 Z1695 65),Z5841,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2504,Z6887,Z2504,Z2504⟩,⟨Z3691,(R Z7613 u99 99),Z3691,Z3691⟩⟩,⟨⟨Z754,(R (R Z5378 u90 90) u117 117),Z754,Z754⟩,⟨Z1860,Z6248,Z1860,Z1860⟩,⟨(R u56 Z2683 56),(R Z7005 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R Z4315 u91 91),(R (R Z7752 u28 28) u99 99),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4373,Z7789,(R u65 Z19 65)⟩,⟨(R u1 Z830 1),(R Z5424 u91 91),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1918 u117 117),Z6332,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 Z2815 126),Z7059,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z270,(R Z4715 u117 117),Z270,Z270⟩,⟨Z1110,Z5535,Z1110,Z1110⟩,⟨Z2071,(R Z6616 u108 108),Z2071,Z2071⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7295,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z427 65),Z5029,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,Z5685,Z1484,Z1484⟩,⟨Z2342,(R (R Z6832 u24 24) u99 99),Z2342,Z2342⟩,⟨Z3415,(R (R Z7515 u24 24) u99 99),Z3415,Z3415⟩⟩,⟨⟨Z652,(R Z5299 u117 117),Z652,Z652⟩,⟨Z1749,Z6008,Z1749,Z1749⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6922 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4058 u90 90),(R (R Z7688 u24 24) u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨Z35,(R Z4440 u96 96),(R Z7813 u108 108),Z35⟩,⟨(R u20 Z878 20),(R Z5447 u91 91),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1952,(R Z6412 u28 28),Z1952,Z1952⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7096 u24 24),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4947 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5570,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6708,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3201 126),Z7329,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z5196 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u63 Z1557 63),(R Z5734 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2404 63),(R Z6852 u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3501,(R Z7557 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z696,(R Z5332 u90 90),Z696,Z696⟩,⟨(R Z1787 u43 43),Z6068,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2613,Z6940,Z2613,Z2613⟩,⟨Z4198,(R (R Z7708 u24 24) u108 108),Z4198,Z4198⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4562,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u84 84),(R (R Z5469 u91 91) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,Z6476,Z1975,Z1975⟩,⟨(R u121 Z2950 121),(R Z7153 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4971,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5609 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2185 u108 108),Z6758,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7421,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5235 u96 96),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160),(R Z5779 u117 117),(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u24 24) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6874 u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3642,(R Z7589 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z723 7),(R Z5356 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1829,Z6184,Z1829,Z1829⟩,⟨Z2668,(R Z6987 u24 24),Z2668,Z2668⟩,⟨(R (R Z4254 u90 90) u91 91),(R (R Z7734 u28 28) u99 99),(R (R Z4254 u90 90) u91 91),(R (R Z4254 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4658 u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1060,(R (R Z5504 u91 91) u117 117),Z1060,Z1060⟩,⟨(R u71 Z2018 71),(R Z6536 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7220 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4994,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5639 u96 96) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6798,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3353,Z7459,Z3353,Z3353⟩⟩,⟨⟨Z615,Z5263,Z615,Z615⟩,⟨Z1712,(R Z5853 u117 117),Z1712,Z1712⟩,⟨(R u57 Z2509 57),(R Z6891 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3727,Z7624,Z3727,Z3727⟩⟩,⟨⟨(R Z780 u12 12),(R Z5392 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6264,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2695,(R (R Z7018 u99 99) u108 108),Z2695,Z2695⟩,⟨(R Z4322 u91 91),(R Z7760 u28 28),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4400,(R Z7793 u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5429 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),Z6356,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2825,(R Z7064 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z290,Z4929,Z290,Z290⟩,⟨Z1115,Z5543,Z1115,Z1115⟩,⟨(R Z2080 u120 120),(R Z6636 u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3115,(R Z7300 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z440,Z5036,Z440,Z440⟩,⟨Z1495,(R Z5694 u117 117),Z1495,Z1495⟩,⟨Z2347,(R Z6838 u24 24),Z2347,Z2347⟩,⟨Z3425,(R Z7521 u24 24),Z3425,Z3425⟩⟩,⟨⟨Z663,(R (R Z5313 u90 90) u91 91),Z663,Z663⟩,⟨Z1753,Z6020,Z1753,Z1753⟩,⟨Z2589,Z6926,Z2589,Z2589⟩,⟨(R Z4071 u96 96),(R (R (R Z7693 u24 24) u28 28) u108 108),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4450 u96 96),(R Z7824 u99 99),(R u1 Z39 1)⟩,⟨Z897,(R Z5452 u91 91),Z897,Z897⟩,⟨Z1957,Z6428,Z1957,Z1957⟩,⟨(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R Z7121 u24 24) u99 99),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4954 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),(R Z5588 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6715,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3205 126),(R (R Z7358 u28 28) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z5203 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u63 Z1566 63),(R Z5748 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2429,Z6857,Z2429,Z2429⟩,⟨Z3519,Z7566,Z3519,Z3519⟩⟩,⟨⟨Z702,(R (R Z5340 u90 90) u96 96),Z702,Z702⟩,⟨(R Z1791 u43 43),Z6084,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2629,Z6956,Z2629,Z2629⟩,⟨(R Z4204 u96 96),(R (R Z7715 u24 24) u99 99),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4624,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z974 20),(R Z5483 u91 91),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1984 7),(R (R Z6494 u24 24) u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2954 121),(R Z7163 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4975 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5613 u96 96) u117 117),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u107 Z2228 107),(R Z6772 u99 99),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3317,(R (R Z7440 u24 24) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z586 76),(R Z5241 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1663 1),Z5821,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,(R Z6878 u108 108),Z2488,Z2488⟩,⟨Z3649,(R (R Z7593 u28 28) u108 108),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z739 71),(R Z5361 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1833,(R Z6208 u99 99),Z1833,Z1833⟩,⟨(R u56 Z2672 56),(R Z6993 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R Z4266 u90 90),(R Z7738 u28 28),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4666,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5513 u96 96),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2030,(R (R Z6556 u28 28) u108 108),Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R Z7252 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z386,(R Z4998 u117 117),Z386,Z386⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5648 u96 96) u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,⟨Z3373,(R Z7472 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z623,Z5271,Z623,Z623⟩,⟨Z1724,Z5956,Z1724,Z1724⟩,⟨(R u57 Z2522 57),Z6895,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3752,Z7632,Z3752,Z3752⟩⟩,⟨⟨(R u76 Z795 76),(R Z5398 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1876,Z6284,Z1876,Z1876⟩,⟨(R (R Z2714 u84 84) u120 120),Z7026,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨(R Z4338 u91 91),(R Z7768 u28 28),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36052 ok36052)
