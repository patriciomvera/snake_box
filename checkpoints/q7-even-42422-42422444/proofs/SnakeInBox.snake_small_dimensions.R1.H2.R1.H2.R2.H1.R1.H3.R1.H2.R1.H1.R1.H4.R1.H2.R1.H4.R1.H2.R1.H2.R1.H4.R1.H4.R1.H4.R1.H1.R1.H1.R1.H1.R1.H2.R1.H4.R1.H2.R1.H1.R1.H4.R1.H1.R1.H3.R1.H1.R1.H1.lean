import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s34036 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981879286095626284) (lf 1071967774337515594) (lf 90117)) (node (lf 1369121227842879504) (lf 7822239236948668891180) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14967005383) (lf 8412724223781565628506) (lf 14967005383) (lf 14967005383)) (node (lf 140203773386943) (lf 855765297221763080) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 9887797121270329483268) (lf 1144024265575612488) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 69823350956087) (lf 1116992771199516724) (lf 69823350956087) (lf 69823350956087)) (node (lf 1576312652513886286) (lf 1130484879725854732) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3293467) (lf 999903577189629960) (lf 3293467) (lf 3293467))) (node (node (lf 14295408773) (lf 774702705905336344) (lf 14295408773) (lf 14295408773)) (node (lf 125907840311429) (lf 8486421108292781178934) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 1130494776270176282) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342675) (lf 891794094777614356) (lf 3342675) (lf 3342675))) (node (node (lf 56628003266595) (lf 116561118134336) (lf 56628003266595) (lf 56628003266595)) (node (lf 120960038027460) (lf 918844282260521032) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056419) (lf 1130514568956166192) (lf 2056419) (lf 2056419)) (node (lf 3506559) (lf 7231889373497756303386) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597573) (lf 119852807651335) (lf 1597573) (lf 1597573)) (node (lf 12282388643) (lf 9150449846254446313516) (lf 12282388643) (lf 12282388643)) (node (lf 16711852185) (lf 1117015860944126048) (lf 16711852185) (lf 16711852185)) (node (lf 3162371) (lf 5368889352) (lf 3162371) (lf 3162371))) (node (node (lf 1302673) (lf 116555346771979) (lf 1302673) (lf 1302673)) (node (lf 35738356162593) (lf 1026930672914726964) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587343) (lf 1103512759985618956) (lf 17114587343) (lf 17114587343)) (node (lf 3309863) (lf 5682263784414951669772) (lf 3309863) (lf 3309863))) (node (node (lf 6107127827) (lf 918817893981454360) (lf 6107127827) (lf 6107127827)) (node (lf 15503777987) (lf 1026920777712959542) (lf 15503777987) (lf 15503777987)) (node (lf 59930564976683) (lf 138000520839200) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277151) (lf 855785094202769428) (lf 3277151) (lf 3277151))) (node (node (lf 90068884478223274941366282) (lf 139651399532616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 9371954905720602493000) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 134706147819630) (lf 8523817079) (lf 8523817079)) (node (lf 918817895927611416) (lf 891809487940616224) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 1409392645) (lf 954863185621057590) (lf 1409392645) (lf 1409392645)) (node (lf 855785096552530086) (lf 9371864818334892130348) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12765561280206010400794) (lf 16441851912) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3211529) (lf 107756703186952) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 1117015861950873696) (lf 3288473613) (lf 3288473613)) (node (lf 4765294659) (lf 1117009263874179124) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 1103492969312894996) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 891789696731103244) (lf 3440955) (lf 3440955))) (node (node (lf 990895282450497676) (lf 119858310889516) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 99739700883462732043010058) (lf 918839884214009920) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 1130500274633703462) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457387) (lf 765696601867108374) (lf 3457387) (lf 3457387))) (node (node (lf 103915460059277) (lf 125358956118106) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107603027) (lf 8265123241897275113548) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 1130534361507938372) (lf 206716307161204) (lf 206716307161204)) (node (lf 12214919222) (lf 882806693175001126) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 9739988966106397196292) (lf 1116998269764829248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228276267) (lf 9150593961442522431532) (lf 4228276267) (lf 4228276267)) (node (lf 6510321741) (lf 134702925594632) (lf 6510321741) (lf 6510321741)) (node (lf 3326223) (lf 101166881308680) (lf 3326223) (lf 3326223))) (node (node (lf 5570224147) (lf 94568200896536) (lf 5570224147) (lf 5570224147)) (node (lf 15235375299) (lf 139646433312820) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365607) (lf 16443179030) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342663) (lf 7453232280287582666764) (lf 3342663) (lf 3342663))) (node (node (lf 3422871587) (lf 868404) (lf 3422871587) (lf 3422871587)) (node (lf 51132727140427) (lf 8486511185782886891584) (lf 51132727140427) (lf 51132727140427)) (node (lf 958547) (lf 138001058709546) (lf 958547) (lf 958547)) (node (lf 3473785) (lf 12348686358) (lf 3473785) (lf 3473785))) (node (node (lf 7449600047) (lf 17046683754) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262509879364) (lf 8412697198885266473044) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105565) (lf 76967290437640) (lf 2105565) (lf 2105565)) (node (lf 15435874315) (lf 1071957878195994672) (lf 15435874315) (lf 15435874315))))) (node (node (node (node (lf 548871) (lf 94565113888775) (lf 7305793463174249873470) (lf 548871)) (node (lf 12953460911) (lf 8486322023603420708908) (lf 12953460911) (lf 12953460911)) (node (lf 1745097) (lf 8486529214475047567450) (lf 1745097) (lf 1745097)) (node (lf 9445881521099197104318) (lf 81369229328392) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11610988677) (lf 981896878281670732) (lf 11610988677) (lf 11610988677)) (node (lf 140200686117047) (lf 954868679756480564) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321435) (lf 137998104789004) (lf 15101321435) (lf 15101321435)) (node (lf 3244321) (lf 1071964470836232200) (lf 3244321) (lf 3244321))) (node (node (lf 1252013892092182534) (lf 7379517368183718068248) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 8412634141899923931268) (lf 8265096208204882935862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711999717) (lf 138001058578458) (lf 16711999717) (lf 16711999717)) (node (lf 3473749) (lf 792714901499150356) (lf 3473749) (lf 3473749))) (node (node (lf 10847144907794593103878) (lf 126456722931776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120960037978252) (lf 8412670170690432434248) (lf 120960037978252) (lf 120960037978252)) (node (lf 1859763) (lf 1130534360165761072) (lf 1859763) (lf 1859763)) (node (lf 100064618266635) (lf 8191120065332397817882) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1597575) (lf 125351036878859) (lf 1597575) (lf 1597575)) (node (lf 1387172460461703188) (lf 8043681230626878980140) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1117015867118911640) (lf 1144039658134257764) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3252619) (lf 747682203089190920) (lf 3252619) (lf 3252619))) (node (node (lf 1433739) (lf 1144030862041055243) (lf 1433739) (lf 1433739)) (node (lf 106115691421881) (lf 954875276826345524) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690051105) (lf 137998641659924) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244337) (lf 6493920523659648335884) (lf 3244337) (lf 3244337))) (node (node (lf 14698111123) (lf 8412697165899917639704) (lf 14698111123) (lf 14698111123)) (node (lf 44535120453701) (lf 1144014369366818870) (lf 44535120453701) (lf 44535120453701)) (node (lf 13355938164705535475754) (lf 138001460477984) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3440993) (lf 999900282278887444) (lf 3440993) (lf 3440993))) (node (node (lf 95669055742090) (lf 125358016593996) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714439) (lf 1035937872572366920) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 1130512370872401982) (lf 8523800631) (lf 8523800631)) (node (lf 1008889888475185176) (lf 108863999754272) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 565253) (lf 1026920777309929483) (lf 565253) (lf 565253)) (node (lf 1107989974287311014) (lf 954857686116761644) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245001371) (lf 7851999240) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 130849265942536) (lf 3326217) (lf 3326217))) (node (node (lf 5435957257) (lf 1144037459110920203) (lf 5435957257) (lf 5435957257)) (node (lf 5570617411) (lf 1035947767908483124) (lf 5570617411) (lf 5570617411)) (node (lf 15369789603) (lf 137998642053140) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 6272586616372495335436) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 11543593004) (lf 14966841503) (lf 14966841503)) (node (lf 113813212455107) (lf 8265096213702441074752) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503584176538449985582) (lf 1130507971215212582) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342703) (lf 108856349032470) (lf 3342703) (lf 3342703))) (node (node (lf 103365704237196) (lf 125359358771296) (lf 103365704237196) (lf 103365704237196)) (node (lf 14698586323) (lf 9371927886321861476428) (lf 14698586323) (lf 14698586323)) (node (lf 2040055) (lf 138001997496390) (lf 2040055) (lf 2040055)) (node (lf 12885426187) (lf 999900283486847014) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 106507) (lf 918844284475113544) (lf 106507) (lf 106507)) (node (lf 172627486720026) (lf 9371972904725949218860) (lf 172627486720026) (lf 172627486720026)) (node (lf 14832853205) (lf 134703462531080) (lf 14832853205) (lf 14832853205)) (node (lf 3293461) (lf 999895880608120840) (lf 3293461) (lf 3293461))) (node (node (lf 12013707411) (lf 112160387203096) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 8265006136212335362102) (lf 46734412161093) (lf 46734412161093)) (node (lf 65427854647335) (lf 134703328296982) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260747) (lf 855785093665898508) (lf 3260747) (lf 3260747))) (node (node (lf 12013854883) (lf 109963377180726) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710789) (lf 1026926275271098432) (lf 59928551710789) (lf 59928551710789)) (node (lf 811091) (lf 1130512369530224682) (lf 811091) (lf 811091)) (node (lf 3219847) (lf 891820483057057814) (lf 3219847) (lf 3219847))) (node (node (lf 16040468655) (lf 900814488306352172) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509764628) (lf 9371927890719907987540) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1810621) (lf 792710503452475400) (lf 1810621) (lf 1810621)) (node (lf 1138794) (lf 882809992917844030) (lf 1138794) (lf 1138794))))) (node (node (node (node (lf 286739) (lf 100059182432267) (lf 8191246189211708604484) (lf 286739)) (node (lf 12953460881) (lf 7379562415175108132908) (lf 12953460881) (lf 12953460881)) (node (lf 2040033) (lf 1117012562409242714) (lf 2040033) (lf 2040033)) (node (lf 17249067233) (lf 2147663880) (lf 17249067233) (lf 17249067233))) (node (node (lf 139275) (lf 1144026463994478603) (lf 139275) (lf 139275)) (node (lf 140200551833759) (lf 1035933474257109044) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321375) (lf 134702523580428) (lf 15101321375) (lf 15101321375)) (node (lf 3195173) (lf 1071965570347876360) (lf 3195173) (lf 3195173))) (node (node (lf 18143619768341) (lf 8412580072309605793816) (lf 18143619768341) (lf 18143619768341)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 2040037) (lf 1130514567479771162) (lf 2040037) (lf 2040037)) (node (lf 3391835) (lf 828753600833699860) (lf 3391835) (lf 3391835))) (node (node (lf 127005875298467) (lf 112163608428616) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 9371900862525073948744) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 138001998348358) (lf 991349) (lf 991349)) (node (lf 123154362793995) (lf 1071957876719599642) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1335443) (lf 136347495333899) (lf 1335443) (lf 1335443)) (node (lf 34638307581975) (lf 9150485875051465343020) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398278171) (lf 16845283336) (lf 51133398278171) (lf 51133398278171)) (node (lf 3318163) (lf 891797393312530440) (lf 3318163) (lf 3318163))) (node (node (lf 1695879) (lf 1035947770123173978) (lf 1695879) (lf 1695879)) (node (lf 106115557171377) (lf 1035940071326974004) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348640) (lf 1130496974890811412) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391797) (lf 7305577262904345001996) (lf 3391797) (lf 3391797))) (node (node (lf 12684845197) (lf 9150611964845915668504) (lf 12684845197) (lf 12684845197)) (node (lf 1477224663142137864) (lf 8486403099391829803072) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 7315742821) (lf 138002265882656) (lf 7315742821) (lf 7315742821)) (node (lf 3391845) (lf 7305793440084505690132) (lf 3391845) (lf 3391845))) (node (node (lf 3288703019) (lf 119860995244116) (lf 3288703019) (lf 3288703019)) (node (lf 53331750412361) (lf 9372062992111659581512) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712130743) (lf 1130525565012131902) (lf 16712130743) (lf 16712130743)) (node (lf 1116976279532273688) (lf 891820483057057824) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 1105927) (lf 1116992772475125814) (lf 1105927) (lf 1105927)) (node (lf 136901614297241) (lf 8412697176895033917484) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029609626) (lf 137999849668616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260685) (lf 891803990382395400) (lf 3260685) (lf 3260685))) (node (node (lf 11879456909) (lf 126452897759334) (lf 11879456909) (lf 11879456909)) (node (lf 13356277955) (lf 1026943867054456884) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 137999044263958) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 693631313797922828) (lf 3522881) (lf 3522881))) (node (node (lf 1297071879269580816) (lf 12885426228) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 981897982156300482) (lf 9371900858127027437632) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040911023) (lf 1130514568285077542) (lf 16040911023) (lf 16040911023)) (node (lf 3424627) (lf 91264834125846) (lf 3424627) (lf 3424627))) (node (node (lf 3288719399) (lf 139653010145376) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 9371954907919625748556) (lf 1728707) (lf 1728707)) (node (lf 2089211) (lf 138002265931850) (lf 2089211) (lf 2089211)) (node (lf 14228217940) (lf 891803991053746214) (lf 14228217940) (lf 14228217940)))) (node (node (node (lf 1155211) (lf 981894679258415176) (lf 1155211) (lf 1155211)) (node (lf 12953559213) (lf 1116987273641803820) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 7852392456) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 108863999754248) (lf 3277079) (lf 3277079))) (node (node (lf 945853788618653843) (lf 125354526933016) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 97926090784102505085681668) (lf 9150449851752004452406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007367) (lf 138002265882646) (lf 15504007367) (lf 15504007367)) (node (lf 3457357) (lf 7453376395475658784780) (lf 3457357) (lf 3457357))) (node (node (lf 1017911383730471075) (lf 123157516910646) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 44535388872717) (lf 9371981922920320254016) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 1130525563669954602) (lf 2023669) (lf 2023669)) (node (lf 3441021) (lf 999907975236206614) (lf 3441021) (lf 3441021))) (node (node (lf 12819226791) (lf 1008900880973856812) (lf 12819226791) (lf 12819226791)) (node (lf 14832803989) (lf 9371954912317672259668) (lf 14832803989) (lf 14832803989)) (node (lf 69826975096895) (lf 76971182751752) (lf 69826975096895) (lf 69826975096895)) (node (lf 17046683659) (lf 999903583229689918) (lf 17046683659) (lf 17046683659))))) (node (node (node (node (lf 1106053) (lf 112155286732811) (lf 909835981749305414) (lf 1106053)) (node (lf 434227) (lf 8265006130714777223212) (lf 434227) (lf 434227)) (node (lf 2039961) (lf 1026943867457142880) (lf 2039961) (lf 2039961)) (node (lf 17249018049) (lf 12348211208) (lf 17249018049) (lf 17249018049))) (node (node (lf 647215) (lf 981901276328181844) (lf 647215) (lf 647215)) (node (lf 1144019871287591070) (lf 918844280247222324) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 17114587355) (lf 1130514566540247052) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 122052099571720) (lf 3162407) (lf 3162407))) (node (node (lf 1261025489527668744) (lf 9150485864056349065240) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 98531217785703672605851654) (lf 9371927874227233570870) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030211084363) (lf 134701314785312) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539291) (lf 7305676346494193844244) (lf 3539291) (lf 3539291))) (node (node (lf 1035927981531652230) (lf 125357748158536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 9371927884122838220872) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 16443179088) (lf 2040053) (lf 2040053)) (node (lf 83571943833624) (lf 891803990382395424) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 872488965) (lf 864791188308672523) (lf 872488965) (lf 872488965)) (node (lf 105015777091763) (lf 8412634126500250615852) (lf 105015777091763) (lf 105015777091763)) (node (lf 50033349713947) (lf 137998104625160) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 91262015504392) (lf 3514795) (lf 3514795))) (node (node (lf 7600842271574581133446) (lf 1144034161180262490) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1153027620231151792) (lf 981901273039798324) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17248821471) (lf 1103486372243030036) (lf 17248821471) (lf 17248821471)) (node (lf 3359031) (lf 8781316788803793485836) (lf 3359031) (lf 3359031))) (node (node (lf 103364428988556) (lf 105564659515436) (lf 103364428988556) (lf 103364428988556)) (node (lf 1646789) (lf 8043699256020504772672) (lf 1646789) (lf 1646789)) (node (lf 7315693613) (lf 134706147213344) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 8781541973183208931348) (lf 3457383) (lf 3457383))) (node (node (lf 3288702989) (lf 14227947604) (lf 3288702989) (lf 3288702989)) (node (lf 12396576851988690042896) (lf 8486457149184428113996) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023655) (lf 107759991914564) (lf 2023655) (lf 2023655)) (node (lf 11543085067) (lf 828755801064947750) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 581639) (lf 918839886160166976) (lf 581639) (lf 581639)) (node (lf 1116998273120780440) (lf 9371927868729675431980) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321755) (lf 138000520839176) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 1071947978161569800) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 139646433312779) (lf 1812111379) (lf 1812111379)) (node (lf 13624729795) (lf 1144037459110920244) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426180) (lf 137999849668630) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211591) (lf 891789696731185164) (lf 3211591) (lf 3211591))) (node (node (lf 1335331) (lf 14630469684) (lf 1335331) (lf 1335331)) (node (lf 981896882577490058) (lf 981890278997311552) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2105583) (lf 1103512761730449446) (lf 2105583) (lf 2105583)) (node (lf 3375481) (lf 104465953177622) (lf 3375481) (lf 3375481))) (node (node (lf 4228243499) (lf 15435907174) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1117004865827848268) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 134706147213392) (lf 2105595) (lf 2105595)) (node (lf 15033171979) (lf 7453340383171314171946) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 1155085) (lf 1035937874518523976) (lf 1155085) (lf 1155085)) (node (lf 4362592311) (lf 954863182198259764) (lf 4362592311) (lf 4362592311)) (node (lf 1810637) (lf 138003608223752) (lf 1810637) (lf 1810637)) (node (lf 3162395) (lf 130854232637448) (lf 3162395) (lf 3162395))) (node (node (lf 10268876947) (lf 139648178307096) (lf 10268876947) (lf 10268876947)) (node (lf 125908377182403) (lf 7822338321638029361206) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 134706147213334) (lf 16577781959) (lf 16577781959)) (node (lf 3260753) (lf 8781559983183671934988) (lf 3260753) (lf 3260753))) (node (node (lf 6778429445) (lf 136351656640566) (lf 6778429445) (lf 6778429445)) (node (lf 100344827939109294114897932) (lf 7822338331533634011208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2056439) (lf 1103486374122078256) (lf 2056439) (lf 2056439)) (node (lf 3359103) (lf 6272640667264605274138) (lf 3359103) (lf 3359103))) (node (node (lf 1450033) (lf 1116987273641361452) (lf 1450033) (lf 1450033)) (node (lf 1728711) (lf 9150621005030519259220) (lf 1728711) (lf 1728711)) (node (lf 1720444884563509310) (lf 81366008102920) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 900814492802809900) (lf 999906881764573252) (lf 900814492802809900) (lf 900814492802809900)))))) (node (node (node (node (node (lf 155653) (lf 1008900883591462956) (lf 122058139484240) (lf 155653)) (node (lf 11215908654132681342992) (lf 8043600165833586163756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577716423) (lf 8486511200076538052698) (lf 16577716423) (lf 16577716423)) (node (lf 9445881521099734106334) (lf 882786895388639240) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11611021453) (lf 954875276826345483) (lf 11611021453) (lf 11611021453)) (node (lf 8523341879) (lf 1144014369366392884) (lf 8523341879) (lf 8523341879)) (node (lf 12913288357932669026382) (lf 134699569823756) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3326235) (lf 909834881834975240) (lf 3326235) (lf 3326235))) (node (node (lf 954846693886673028) (lf 9371720692151699734552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 125908377182341) (lf 918834386655871030) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 1130496975293464602) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375445) (lf 81369229344788) (lf 3375445) (lf 3375445))) (node (node (lf 56628540137507) (lf 119859653066816) (lf 56628540137507) (lf 56628540137507)) (node (lf 990904631520952460) (lf 9150503904843137646664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 134701986218032) (lf 2056403) (lf 2056403)) (node (lf 3539327) (lf 7305676349792728727578) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1138823) (lf 119852807651339) (lf 1138823) (lf 1138823)) (node (lf 12282388627) (lf 9371810775139363586092) (lf 12282388627) (lf 12282388627)) (node (lf 15101141145) (lf 1144037459111002208) (lf 15101141145) (lf 15101141145)) (node (lf 3187075) (lf 122052099096584) (lf 3187075) (lf 3187075))) (node (node (lf 1433745) (lf 1117009264881107028) (lf 1433745) (lf 1433745)) (node (lf 175926223028272) (lf 1035937872303685684) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587295) (lf 134700106694676) (lf 17114587295) (lf 17114587295)) (node (lf 3195179) (lf 666609712812425228) (lf 3195179) (lf 3195179))) (node (node (lf 1270064574753816586) (lf 9150503878454858579992) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 15503843527) (lf 9371972910223507357750) (lf 15503843527) (lf 15503843527)) (node (lf 61030076604459) (lf 16443179040) (lf 61030076604459) (lf 61030076604459)) (node (lf 3318163) (lf 882806691967041556) (lf 3318163) (lf 3318163))) (node (node (lf 96218878664867) (lf 116561923440716) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 8486529204579442917448) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 138004682702958) (lf 8121147495) (lf 8121147495)) (node (lf 954846692946640920) (lf 96762392346656) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 106501) (lf 954863185889493046) (lf 106501) (lf 106501)) (node (lf 9076653869361651925158) (lf 8043735273822407524396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287405265141786) (lf 16844505096) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 108856349032456) (lf 3227913) (lf 3227913))) (node (node (lf 5435957261) (lf 1117015860944044043) (lf 5435957261) (lf 5435957261)) (node (lf 5033730115) (lf 1144030862041055284) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1130514567077117972) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 909804095509020684) (lf 3473723) (lf 3473723))) (node (node (lf 120958896734348) (lf 123156845821996) (lf 120958896734348) (lf 120958896734348)) (node (lf 99740291179273090748661770) (lf 9150503900445091135552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 134702523793446) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539307) (lf 84667764260886) (lf 3539307) (lf 3539307))) (node (node (lf 103915728511117) (lf 14630600794) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933395) (lf 8412697194487219961932) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161204) (lf 1103492972668338246) (lf 206716307161204) (lf 206716307161204)) (node (lf 12214255627) (lf 891813892429758502) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 79791760533807327459983364) (lf 1144019867529101376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228210715) (lf 9371954890327439704108) (lf 4228210715) (lf 4228210715)) (node (lf 6241820749) (lf 138001460477960) (lf 6241820749) (lf 6241820749)) (node (lf 3178773) (lf 882802288551657480) (lf 3178773) (lf 3178773))) (node (node (lf 3422773267) (lf 10200973336) (lf 3422773267) (lf 3422773267)) (node (lf 8338874188302428700867) (lf 1144050653250650164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 16845832214) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457353) (lf 828755799320117260) (lf 3457353) (lf 3457353))) (node (node (lf 6644097059) (lf 16643981364) (lf 6644097059) (lf 6644097059)) (node (lf 59928820162635) (lf 1008911876761583680) (lf 59928820162635) (lf 59928820162635)) (node (lf 974947) (lf 1130507971483648042) (lf 974947) (lf 974947)) (node (lf 3506553) (lf 122058139484182) (lf 3506553) (lf 3506553))) (node (node (lf 11879702699) (lf 139654620758136) (lf 11879702699) (lf 11879702699)) (node (lf 12544308438262509879316) (lf 8486484175180238897236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105533) (lf 693631310173929480) (lf 2105533) (lf 2105533)) (node (lf 15436177510) (lf 7305793455477668479024) (lf 15436177510) (lf 15436177510))))) (node (node (node (node (lf 155659) (lf 94567328989228) (lf 882809985938522174) (lf 155659)) (node (lf 106114751766673) (lf 819749697295401004) (lf 106114751766673) (lf 106114751766673)) (node (lf 2040021) (lf 1026940568922259546) (lf 2040021) (lf 2040021)) (node (lf 9408965512754617893054) (lf 999880487445102600) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13758472325) (lf 1008918476045942860) (lf 13758472325) (lf 13758472325)) (node (lf 140200686117039) (lf 981890277923356724) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862875) (lf 1103473177566429196) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277089) (lf 909835981346619400) (lf 3277089) (lf 3277089))) (node (node (lf 1252030384833748998) (lf 9150404799263056248856) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 8412670170696942895236) (lf 8412670160794827784246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023753) (lf 1130507970409906202) (lf 15504023753) (lf 15504023753)) (node (lf 3490133) (lf 101165002129428) (lf 3490133) (lf 3490133))) (node (node (lf 10847144912193109417990) (lf 12885770304) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1695823) (lf 8486457146985404858440) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 134702926594110) (lf 1728691) (lf 1728691)) (node (lf 112159246352395) (lf 855785094605422618) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 1204363) (lf 125353654517812) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 8265042159511796252716) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1117019159479009382) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 765696601867108360) (lf 3260675) (lf 3260675))) (node (node (lf 1695883) (lf 1008926169741606923) (lf 1695883) (lf 1695883)) (node (lf 106115691421873) (lf 981896874993221684) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332689952801) (lf 1103473178103300116) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 828743704692031500) (lf 3309873) (lf 3309873))) (node (node (lf 981871590588432522) (lf 8412724187497681911832) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 40136939708425) (lf 9372062982216054931510) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535279146) (lf 134703328296992) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3490145) (lf 1071957876316946452) (lf 3490145) (lf 3490145))) (node (node (lf 94569476931722) (lf 13691076684) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 9371981927318366765128) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 1130514569895690302) (lf 7986798647) (lf 7986798647)) (node (lf 1008889885857349643) (lf 12348686368) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 10000375941) (lf 1035927978913873974) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220161190) (lf 9150539918246993887276) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 120410684874907) (lf 16441933832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 792724797103849480) (lf 3178765) (lf 3178765))) (node (node (lf 3288604689) (lf 125351439925259) (lf 3288604689) (lf 3288604689)) (node (lf 6644359235) (lf 119853881704500) (lf 6644359235) (lf 6644359235)) (node (lf 15504007363) (lf 1130525562193559572) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 7010456379322219577356) (lf 3375425) (lf 3375425))) (node (node (lf 122058542669978) (lf 136350985551916) (lf 122058542669978) (lf 122058542669978)) (node (lf 120410416455883) (lf 8412670166292385923136) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584176538181550126) (lf 1130511269750145062) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3482023) (lf 5368971286) (lf 3482023) (lf 3482023))) (node (node (lf 103365905588364) (lf 126458870415456) (lf 103365905588364) (lf 103365905588364)) (node (lf 14295916739) (lf 8412724216084984234060) (lf 14295916739) (lf 14295916739)) (node (lf 2105593) (lf 1130525565549002822) (lf 2105593) (lf 2105593)) (node (lf 13422878792) (lf 1071957877524906022) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 221195) (lf 954873081225707592) (lf 221195) (lf 221195)) (node (lf 172627486654490) (lf 1035922479409578028) (lf 172627486654490) (lf 172627486654490)) (node (lf 14832853197) (lf 138001997414408) (lf 14832853197) (lf 14832853197)) (node (lf 3162391) (lf 1071953475719790600) (lf 3162391) (lf 3162391))) (node (node (lf 14161191059) (lf 116558433779736) (lf 14161191059) (lf 14161191059)) (node (lf 55530505183301) (lf 8412580088802280210486) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219142) (lf 138001863180310) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293515) (lf 882806691430170636) (lf 3293515) (lf 3293515))) (node (node (lf 15235080355) (lf 112162400469046) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 9371972915721065496640) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1130514568553513002) (lf 811059) (lf 811059)) (node (lf 3375485) (lf 909834881834975254) (lf 3375485) (lf 3375485))) (node (node (lf 11745452199) (lf 918828887084269612) (lf 11745452199) (lf 11745452199)) (node (lf 14295916741) (lf 8412724220483030745172) (lf 14295916741) (lf 14295916741)) (node (lf 1153058959936684220) (lf 101164465094664) (lf 1153058959936684220) (lf 1153058959936684220)) (node (lf 16644104312) (lf 891817192172601406) (lf 16644104312) (lf 16644104312))))) (node (node (node (node (lf 548883) (lf 105557411659787) (lf 8781541999571487998020) (lf 548883)) (node (lf 864788446912544912) (lf 7527136367765052981292) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1843353) (lf 1144034160576118874) (lf 1843353) (lf 1843353)) (node (lf 17249067201) (lf 91262015422472) (lf 17249067201) (lf 17249067201))) (node (node (lf 647185) (lf 1144026464867303500) (lf 647185) (lf 647185)) (node (lf 864796144030826654) (lf 105560230330420) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862863) (lf 1130507969470382092) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227941) (lf 111056043720712) (lf 3227941) (lf 3227941))) (node (node (lf 13745439023113) (lf 7527172385566955733016) (lf 13745439023113) (lf 13745439023113)) (node (lf 56629748359235) (lf 8265123229802647207990) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876169) (lf 137999044706330) (lf 1876169) (lf 1876169)) (node (lf 3440987) (lf 7010510426915794632724) (lf 3440987) (lf 3440987))) (node (node (lf 127005875364007) (lf 116561655005256) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 8412697192288196706376) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 134703731900490) (lf 958565) (lf 958565)) (node (lf 126452897726475) (lf 7453340374375221149722) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1597587) (lf 139647037456436) (lf 1597587) (lf 1597587)) (node (lf 65424633159703) (lf 7822338316140471222316) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398212635) (lf 138001460928574) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 84667764260872) (lf 3326211) (lf 3326211))) (node (node (lf 1433759) (lf 1035947770391609434) (lf 1433759) (lf 1433759)) (node (lf 141300197695665) (lf 112157300195380) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457250336) (lf 1130500273425743892) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 7453151215494289850380) (lf 3424565) (lf 3424565))) (node (node (lf 14832328845) (lf 9371972893730832941080) (lf 14832328845) (lf 14832328845)) (node (lf 13490512069) (lf 900825485704495168) (lf 13490512069) (lf 13490512069)) (node (lf 7315742797) (lf 16442327072) (lf 7315742797) (lf 7315742797)) (node (lf 3424613) (lf 882786896194338836) (lf 3424613) (lf 3424613))) (node (node (lf 26941055131661) (lf 123159530176596) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 8043735291414593568844) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 1130534361105285182) (lf 17114783975) (lf 17114783975)) (node (lf 1143997877296545816) (lf 107757508788256) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 73735) (lf 1144014369970962486) (lf 73735) (lf 73735)) (node (lf 136902151184537) (lf 8486484153190006341676) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224362949183415074970) (lf 134701583253512) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293453) (lf 909818389160312840) (lf 3293453) (lf 3293453))) (node (node (lf 11812348044) (lf 1117019160485757030) (lf 11812348044) (lf 11812348044)) (node (lf 13624713411) (lf 1035951066443415604) (lf 13624713411) (lf 13624713411)) (node (lf 59930162520133) (lf 16441933846) (lf 59930162520133) (lf 59930162520133)) (node (lf 3547567) (lf 8191048000041778364428) (lf 3547567) (lf 3547567))) (node (node (lf 1297089471455625232) (lf 13422362676) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8043708269824413548682) (lf 8265123235300205346880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 134701315129382) (lf 17114718415) (lf 17114718415)) (node (lf 3473779) (lf 891806189405683734) (lf 3473779) (lf 3473779))) (node (node (lf 4228259887) (lf 15301689444) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 1026932872340865100) (lf 1728659) (lf 1728659)) (node (lf 2056411) (lf 1130525565817438282) (lf 2056411) (lf 2056411)) (node (lf 14630871130) (lf 855785095679164458) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 1269899) (lf 1008916276754251848) (lf 1269899) (lf 1269899)) (node (lf 1581245) (lf 1144008871808679980) (lf 1581245) (lf 1581245)) (node (lf 1843421) (lf 16442327048) (lf 1843421) (lf 1843421)) (node (lf 3293463) (lf 111063023042568) (lf 3293463) (lf 3293463))) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (node (lf 117111478853827) (lf 7527172402059630149686) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007335) (lf 16442327062) (lf 15504007335) (lf 15504007335)) (node (lf 3178833) (lf 891789697402585100) (lf 3178833) (lf 3178833))) (node (node (lf 6778429475) (lf 125356540198966) (lf 6778429475) (lf 6778429475)) (node (lf 100344827939109294114947140) (lf 1116998268758081600) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007267) (lf 1103512761998884906) (lf 2007267) (lf 2007267)) (node (lf 3473789) (lf 111056043720726) (lf 3473789) (lf 3473789))) (node (node (lf 16040452263) (lf 1026915279751774252) (lf 16040452263) (lf 16040452263)) (node (lf 14295802005) (lf 1026937270387376212) (lf 14295802005) (lf 14295802005)) (node (lf 69826438225983) (lf 1071933684510195720) (lf 69826438225983) (lf 69826438225983)) (node (lf 94567328546860) (lf 1071961177267748926) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 1138821) (lf 112159514787892) (lf 8191264204709729747014) (lf 1138821)) (node (lf 450611) (lf 8412580083304722071596) (lf 450611) (lf 450611)) (node (lf 15101239497) (lf 9371972933313251541088) (lf 15101239497) (lf 15101239497)) (node (lf 2105569) (lf 107756703105032) (lf 2105569) (lf 2105569))) (node (node (lf 9961593105863934033926) (lf 1008922874092453972) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 9371810785588483047582) (lf 954873077803057204) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967070879) (lf 134699570298892) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 130849266335752) (lf 3211559) (lf 3211559))) (node (node (lf 12416393365) (lf 9371846792941266337816) (lf 12416393365) (lf 12416393365)) (node (lf 12027736542807803314182) (lf 8412724203990356328502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030211084331) (lf 137999849668640) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342685) (lf 828759098391920660) (lf 3342685) (lf 3342685))) (node (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 8412724213885960978504) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 16845832272) (lf 2007269) (lf 2007269)) (node (lf 819738704125280280) (lf 91264834125856) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 1409359877) (lf 900819990092513334) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 8486421102795223040044) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625001034) (lf 81371712356360) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3547567) (lf 96760244731912) (lf 3547567) (lf 3547567))) (node (node (lf 1187857) (lf 1144034160575987723) (lf 1187857) (lf 1187857)) (node (lf 1153027620231119024) (lf 1008922871206674484) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668572) (lf 1130507970007253012) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522871) (lf 693631310174011404) (lf 3522871) (lf 3522871))) (node (node (lf 120956615032972) (lf 109962706092076) (lf 120956615032972) (lf 120956615032972)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 138004682096672) (lf 7315497005) (lf 7315497005)) (node (lf 3359083) (lf 909808493958610964) (lf 3359083) (lf 3359083))) (node (node (lf 7315267629) (lf 136353669906516) (lf 7315267629) (lf 7315267629)) (node (lf 12396644407632502292496) (lf 954875278302806092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781943) (lf 134703328395332) (lf 16577781943) (lf 16577781943)) (node (lf 11543863340) (lf 7453250308979743342630) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1368199) (lf 981890277923356683) (lf 1368199) (lf 1368199)) (node (lf 136351858475160) (lf 8412724198492798189612) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241869909) (lf 12348989448) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 101166478606344) (lf 3244303) (lf 3244303))) (node (node (lf 5570207763) (lf 139647305891946) (lf 5570207763) (lf 5570207763)) (node (lf 14161600707) (lf 1117018059967332404) (lf 14161600707) (lf 14161600707)) (node (lf 15369789637) (lf 134701583253526) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 909804095509102604) (lf 3227975) (lf 3227975))) (node (node (lf 319523) (lf 15033172020) (lf 319523) (lf 319523)) (node (lf 981897982089117834) (lf 9150566950839874437184) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958065) (lf 1130534359494672422) (lf 1958065) (lf 1958065)) (node (lf 3408249) (lf 107764488110102) (lf 3408249) (lf 3408249))) (node (node (lf 7449468971) (lf 136354877866086) (lf 7449468971) (lf 7449468971)) (node (lf 51132995625029) (lf 1144026463994724428) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056413) (lf 138004682096720) (lf 2056413) (lf 2056413)) (node (lf 15301927012) (lf 891806190077001770) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 9887652990688889487364) (lf 109960223342664) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362592303) (lf 1008906378532012084) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 134706147213320) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 882809985133166600) (lf 3195163) (lf 3195163))) (node (node (lf 14295408787) (lf 774702702281457688) (lf 14295408787) (lf 14295408787)) (node (lf 125907840344261) (lf 8043699250522946633782) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 138004682096662) (lf 16577781927) (lf 16577781927)) (node (lf 3293521) (lf 693635708220522516) (lf 3293521) (lf 3293521))) (node (node (lf 1315106069726642180) (lf 139650191573046) (lf 1315106069726642180) (lf 1315106069726642180)) (node (lf 121509793849541) (lf 8043699260418551283784) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 1130507971886301232) (lf 2023651) (lf 2023651)) (node (lf 3383707) (lf 828753601236353050) (lf 3383707) (lf 3383707))) (node (node (lf 35737416622125) (lf 1144008871808237612) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827015) (lf 1117009263874359380) (lf 1827015) (lf 1827015)) (node (lf 1720444884026638398) (lf 747678904554258440) (lf 1720444884026638398) (lf 1720444884026638398)) (node (lf 918828891312324652) (lf 108863999836230) (lf 918828891312324652) (lf 918828891312324652)))))) (node (node (node (node (node (lf 286725) (lf 1008900883859898412) (lf 130854232637520) (lf 286725)) (node (lf 1369129474381430800) (lf 8264961094718503436332) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 135254830104774) (lf 9150593986731289870426) (lf 135254830104774) (lf 135254830104774)) (node (lf 9445881521099734106302) (lf 891794094777597960) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 13758505101) (lf 954875280517398604) (lf 13758505101) (lf 13758505101)) (node (lf 106115691372719) (lf 900825483422728244) (lf 106115691372719) (lf 106115691372719)) (node (lf 1576329145255452750) (lf 137998104707084) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3178785) (lf 107757508788232) (lf 3178785) (lf 3178785))) (node (node (lf 30238247673875) (lf 900803493190074392) (lf 30238247673875) (lf 30238247673875)) (node (lf 8412670172896167502018) (lf 9150503894947532996662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 1130500273828397082) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 999880487445118996) (lf 3391829) (lf 3391829))) (node (node (lf 56628540203047) (lf 123158187999296) (lf 56628540203047) (lf 56628540203047)) (node (lf 120960038027404) (lf 8043735289215570313288) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056371) (lf 138000521101360) (lf 2056371) (lf 2056371)) (node (lf 83571943604235) (lf 7453250302382673575962) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1204359) (lf 119856096297012) (lf 1204359) (lf 1204359)) (node (lf 100067571941522) (lf 7527172396562072010796) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711950489) (lf 9372063005305799114848) (lf 16711950489) (lf 16711950489)) (node (lf 3195139) (lf 130849265860616) (lf 3195139) (lf 3195139))) (node (node (lf 1695889) (lf 1117009263874179083) (lf 1695889) (lf 1695889)) (node (lf 175926223028256) (lf 1117002666804314164) (lf 175926223028256) (lf 175926223028256)) (node (lf 9371954918371161129118) (lf 137998641578004) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178801) (lf 6124985642184786214924) (lf 3178801) (lf 3178801))) (node (node (lf 10671579283) (lf 8043735262827291246616) (lf 10671579283) (lf 10671579283)) (node (lf 8486430125394151096454) (lf 9150620988537844842550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 58830516477995) (lf 16845832224) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342687) (lf 891813891221798932) (lf 3342687) (lf 3342687))) (node (node (lf 783720904639398026) (lf 119860458373196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 1026930673317609544) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 1130511271360757822) (lf 8121147447) (lf 8121147447)) (node (lf 981868290710913048) (lf 104465953177632) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 172037) (lf 981884783653765174) (lf 172037) (lf 172037)) (node (lf 1107989974287311026) (lf 8265096202707324796972) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 121510733373595) (lf 134700509380616) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260681) (lf 111055640723464) (lf 3260681) (lf 3260681))) (node (node (lf 2214731785) (lf 1117015862219309152) (lf 2214731785) (lf 2214731785)) (node (lf 5570601027) (lf 1008926169741606964) (lf 5570601027) (lf 5570601027)) (node (lf 15504023779) (lf 81371712847892) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 76971182833676) (lf 3506491) (lf 3506491))) (node (node (lf 12819095707) (lf 125355869110316) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385855918090) (lf 9371864829330008408128) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438291535) (lf 138001058676774) (lf 69826438291535) (lf 69826438291535)) (node (lf 3285391) (lf 96760244731926) (lf 3285391) (lf 3285391))) (node (node (lf 103365905588394) (lf 136354072559706) (lf 103365905588394) (lf 103365905588394)) (node (lf 12470404363979179180050) (lf 981896876067078220) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 206716307161204) (lf 1130514570432561222) (lf 206716307161204) (lf 206716307161204)) (node (lf 12885426183) (lf 909828290939273254) (lf 12885426183) (lf 12885426183)))) (node (node (node (lf 9740205138888510980100) (lf 1144019866924613643) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3422904347) (lf 8486529189186280128556) (lf 3422904347) (lf 3422904347)) (node (lf 12839366271999406669900) (lf 134703328296968) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 3195157) (lf 891809487940616200) (lf 3195157) (lf 3195157))) (node (node (lf 5570256915) (lf 100065759117336) (lf 5570256915) (lf 5570256915)) (node (lf 1613893) (lf 7822284278442500816950) (lf 1613893) (lf 1613893)) (node (lf 65428391780391) (lf 134702925594646) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490121) (lf 7010528436916257636364) (lf 3490121) (lf 3490121))) (node (node (lf 3422904355) (lf 17046683700) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921869) (lf 9150593972437638709312) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 1130511270018580522) (lf 974931) (lf 974931)) (node (lf 3539321) (lf 130854232637462) (lf 3539321) (lf 3539321))) (node (node (lf 11879702695) (lf 819749693805723692) (lf 11879702695) (lf 11879702695)) (node (lf 12544308434414017740820) (lf 981901274113589332) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007261) (lf 76967961526280) (lf 2007261) (lf 2007261)) (node (lf 868359) (lf 882802289357127728) (lf 868359) (lf 868359))))) (node (node (node (node (lf 286731) (lf 1144008871808172043) (lf 891817185193279550) (lf 286731)) (node (lf 12953460909) (lf 9150404810258172526636) (lf 12953460909) (lf 12953460909)) (node (lf 1745049) (lf 1035947768177016922) (lf 1745049) (lf 1745049)) (node (lf 17249067257) (lf 1071938082556772360) (lf 17249067257) (lf 17249067257))) (node (node (lf 13758734477) (lf 112159515033676) (lf 13758734477) (lf 13758734477)) (node (lf 140200686117023) (lf 1008911876090232884) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321423) (lf 1130494775330652172) (lf 15101321423) (lf 15101321423)) (node (lf 3293473) (lf 108857020432392) (lf 3293473) (lf 3293473))) (node (node (lf 1252030384766599174) (lf 8043645190834743672856) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8412670172895966150788) (lf 954863183674900534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040039) (lf 1130511268944838682) (lf 2040039) (lf 2040039)) (node (lf 3539285) (lf 891794094777696276) (lf 3539285) (lf 3539285))) (node (node (lf 88859811120685952352403462) (lf 136352327729216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 954873079279550536) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 134703329247300) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 116557292929035) (lf 909828290133966874) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 1335435) (lf 9329000500) (lf 1335435) (lf 1335435)) (node (lf 34638307680295) (lf 8412616112101741101100) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189259) (lf 9372063008604333998182) (lf 52233044189259) (lf 52233044189259)) (node (lf 3285391) (lf 101165404733448) (lf 3285391) (lf 3285391))) (node (node (lf 1302663) (lf 1008926172627337306) (lf 1302663) (lf 1302663)) (node (lf 106115691389105) (lf 1008918473160097844) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332555735073) (lf 1130494775867523092) (lf 53332555735073) (lf 53332555735073)) (node (lf 3326257) (lf 7010429357724455305228) (lf 3326257) (lf 3326257))) (node (node (lf 10403094669) (lf 9150593950447406153752) (lf 10403094669) (lf 10403094669)) (node (lf 44535120453641) (lf 7822320312737077985344) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355929156955920744490) (lf 134703462531104) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3514795) (lf 7305766418486741418004) (lf 3514795) (lf 3514795))) (node (node (lf 95668988559498) (lf 136353133035596) (lf 95668988559498) (lf 95668988559498)) (node (lf 1071978770998051014) (lf 1117002666804592712) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114800375) (lf 134702925742142) (lf 17114800375) (lf 17114800375)) (node (lf 1026904286984699928) (lf 122058139484192) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 13221601413) (lf 100064887128118) (lf 13221601413) (lf 13221601413)) (node (lf 106115288719513) (lf 9371900847131911159852) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675210) (lf 16844587016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195149) (lf 101166210138120) (lf 3195149) (lf 3195149))) (node (node (lf 5436088337) (lf 1117018059967332363) (lf 5436088337) (lf 5436088337)) (node (lf 5570650179) (lf 1117012562409111604) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 1103512760522489876) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 7305604284502109274124) (lf 3408193) (lf 3408193))) (node (node (lf 35736342700049) (lf 139649520484396) (lf 35736342700049) (lf 35736342700049)) (node (lf 120410282221763) (lf 954868681233039424) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718439) (lf 1103490771497566246) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 101166210138134) (lf 3359091) (lf 3359091))) (node (node (lf 1433647) (lf 15033253984) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1008918473831350348) (lf 14295916691) (lf 14295916691)) (node (lf 17249018041) (lf 1130534361642156102) (lf 17249018041) (lf 17249018041)) (node (lf 13691314252) (lf 7305793449980110340134) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 352267) (lf 954873081494143048) (lf 352267) (lf 352267)) (node (lf 172626681348122) (lf 9150620983040286703660) (lf 172626681348122) (lf 172626681348122)) (node (lf 1810651) (lf 134703730999304) (lf 1810651) (lf 1810651)) (node (lf 3211543) (lf 104465953177608) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 119856968712216) (lf 12013756563) (lf 12013756563)) (node (lf 55531042054213) (lf 8486367065097252634678) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 134703462531094) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 909828289194442764) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 116560447045686) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140421) (lf 1035933474525855808) (lf 51132727140421) (lf 51132727140421)) (node (lf 679987) (lf 134701583564842) (lf 679987) (lf 679987)) (node (lf 3391869) (lf 107757508788246) (lf 3391869) (lf 3391869))) (node (node (lf 12819226795) (lf 954857684640104492) (lf 12819226795) (lf 12819226795)) (node (lf 14295916693) (lf 1008922871877861460) (lf 14295916693) (lf 14295916693)) (node (lf 2089087) (lf 882782497342062600) (lf 2089087) (lf 2089087)) (node (lf 16643981323) (lf 909831590682116158) (lf 16643981323) (lf 16643981323))))) (node (node (node (node (lf 548899) (lf 109960223064116) (lf 909834882237677636) (lf 548899)) (node (lf 1466419) (lf 7822284272944942678060) (lf 1466419) (lf 1466419)) (node (lf 2040009) (lf 9372063002007264231514) (lf 2040009) (lf 2040009)) (node (lf 2105593) (lf 93461307113480) (lf 2105593) (lf 2105593))) (node (node (lf 385035) (lf 981901276059746388) (lf 385035) (lf 385035)) (node (lf 1144019871287656622) (lf 1116998268757737524) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862815) (lf 1103490769752735756) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260709) (lf 999910174259494920) (lf 3260709) (lf 3260709))) (node (node (lf 18143619768329) (lf 7822320290746845429784) (lf 18143619768329) (lf 18143619768329)) (node (lf 56630151028807) (lf 8412697182392592056374) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040009) (lf 1130525562596212762) (lf 2040009) (lf 2040009)) (node (lf 3473755) (lf 7305658332095684329492) (lf 3473755) (lf 3473755))) (node (node (lf 819750800901554310) (lf 119860189937736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214727) (lf 981894677043822664) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 138002266783818) (lf 958549) (lf 958549)) (node (lf 10201653272) (lf 891797393983979546) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1597603) (lf 139646432870411) (lf 1597603) (lf 1597603)) (node (lf 11437512784544503578646) (lf 8043699245025388494892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909905995) (lf 138003608412254) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 999883785980035080) (lf 3350935) (lf 3350935))) (node (node (lf 1695903) (lf 119856096428122) (lf 1695903) (lf 1695903)) (node (lf 869299194305118384) (lf 1117004865827602484) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401323032608) (lf 134702523645972) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3506485) (lf 666609716033650700) (lf 3506485) (lf 3506485))) (node (node (lf 12684796045) (lf 11543150636) (lf 12684796045) (lf 12684796045)) (node (lf 13490512069) (lf 9150485886046581620800) (lf 13490512069) (lf 13490512069)) (node (lf 7315742765) (lf 16844980256) (lf 7315742765) (lf 7315742765)) (node (lf 3457381) (lf 7453376399873705295892) (lf 3457381) (lf 3457381))) (node (node (lf 3020251149) (lf 125358553464916) (lf 3020251149) (lf 3020251149)) (node (lf 53331750363153) (lf 8265096220299510841420) (lf 53331750363153) (lf 53331750363153)) (node (lf 2089207) (lf 1103490773510832196) (lf 2089207) (lf 2089207)) (node (lf 11543085063) (lf 108857020432416) (lf 11543085063) (lf 11543085063)))) (node (node (node (lf 188423) (lf 1144014369366392843) (lf 188423) (lf 188423)) (node (lf 105565532897432) (lf 981879283881033772) (lf 105565532897432) (lf 105565532897432)) (node (lf 9224371956382669815962) (lf 138000118136840) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326221) (lf 91264834125832) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 1144040757645852683) (lf 1204243) (lf 1204243)) (node (lf 14161584323) (lf 123152416636980) (lf 14161584323) (lf 14161584323)) (node (lf 6778806341) (lf 16844587030) (lf 6778806341) (lf 6778806341)) (node (lf 3195205) (lf 8781343810401557757964) (lf 3195205) (lf 3195205))) (node (node (lf 1297089473536073744) (lf 13690830900) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 927853687049044106) (lf 8412697187890150195264) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718383) (lf 137999850012710) (lf 17114718383) (lf 17114718383)) (node (lf 3506547) (lf 909820588183601174) (lf 3506547) (lf 3506547))) (node (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 9150611993433217990732) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 1130534361910591562) (lf 893021) (lf 893021)) (node (lf 15033171975) (lf 999900283755282474) (lf 15033171975) (lf 15033171975)))) (node (node (node (lf 1400971) (lf 1008916277022687304) (lf 1400971) (lf 1400971)) (node (lf 1548461) (lf 9372062976718496792620) (lf 1548461) (lf 1548461)) (node (lf 14832804045) (lf 16844980232) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 12348686344) (lf 3326231) (lf 3326231))) (node (node (lf 46732801155093) (lf 10201415704) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747289283) (lf 8412616117599299239990) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911047) (lf 16844980246) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 909804095912099852) (lf 3211601) (lf 3211601))) (node (node (lf 3557138437) (lf 126456051843126) (lf 3557138437) (lf 3557138437)) (node (lf 100344237589254090412032012) (lf 1144019866924957760) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2007251) (lf 1130534359763107882) (lf 2007251) (lf 2007251)) (node (lf 3506557) (lf 765696601867157530) (lf 3506557) (lf 3506557))) (node (node (lf 16040583343) (lf 1035922479140732972) (lf 16040583343) (lf 16040583343)) (node (lf 9003002017000365523092) (lf 9150611997831264501844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563640414) (lf 81365337014280) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 819749699509993516) (lf 891820490707484740) (lf 819749699509993516) (lf 819749699509993516))))) (node (node (node (node (lf 1204357) (lf 116553870114827) (lf 999907975236288582) (lf 1204357)) (node (lf 417827) (lf 8486367059599694495788) (lf 417827) (lf 417827)) (node (lf 15101239449) (lf 9150621011627589025888) (lf 15101239449) (lf 15101239449)) (node (lf 2105537) (lf 108856348950536) (lf 2105537) (lf 2105537))) (node (node (lf 1187979) (lf 1026937269984591883) (lf 1187979) (lf 1187979)) (node (lf 1144019320927797406) (lf 981894675969933364) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612367) (lf 137998105182220) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227943) (lf 1071978764487606280) (lf 3227943) (lf 3227943))) (node (node (lf 12349284500) (lf 7822338305145354944536) (lf 12349284500) (lf 12349284500)) (node (lf 12027736546106405347334) (lf 9150593966940080570422) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 59930565173323) (lf 134701583253536) (lf 59930565173323) (lf 59930565173323)) (node (lf 3162463) (lf 7305703368091958116372) (lf 3162463) (lf 3162463))) (node (node (lf 7181017131) (lf 13422641224) (lf 7181017131) (lf 7181017131)) (node (lf 7449731143) (lf 1008916274808094792) (lf 7449731143) (lf 7449731143)) (node (lf 2007253) (lf 134705074077790) (lf 2007253) (lf 2007253)) (node (lf 864774700399067160) (lf 101166478606368) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 73733) (lf 900819990360948790) (lf 73733) (lf 73733)) (node (lf 105015777091751) (lf 918828889097732140) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 134700106678280) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3383707) (lf 12348293128) (lf 3383707) (lf 3383707))) (node (node (lf 1140957193) (lf 1144034161448697946) (lf 1140957193) (lf 1140957193)) (node (lf 1153027620096901296) (lf 1026937269984591924) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1859683) (lf 1103489670777962516) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 765688905285681164) (lf 3359035) (lf 3359035))) (node (node (lf 120958896783508) (lf 112161729380396) (lf 120958896783508) (lf 120958896783508)) (node (lf 58829979623499) (lf 8412634137495366893632) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1103475378334548006) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 999880487445594132) (lf 3391851) (lf 3391851))) (node (node (lf 103915728511147) (lf 139652204838996) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644407632502259728) (lf 9150539935839179931724) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023607) (lf 138001863278660) (lf 2023607) (lf 2023607)) (node (lf 1105972) (lf 828759099599880230) (lf 1105972) (lf 1105972)))) (node (node (node (lf 1630343) (lf 1008911876090232843) (lf 1630343) (lf 1630343)) (node (lf 1116998273120780440) (lf 8486511174787770613804) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241869901) (lf 16443179016) (lf 6241869901) (lf 6241869901)) (node (lf 3260687) (lf 882798990016725000) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 1144050653854679160) (lf 1812127763) (lf 1812127763)) (node (lf 15235342531) (lf 1144039658134208564) (lf 15235342531) (lf 15235342531)) (node (lf 134155788370116) (lf 138000118136854) (lf 134155788370116) (lf 134155788370116)) (node (lf 3260743) (lf 76971182915596) (lf 3260743) (lf 3260743))) (node (node (lf 352291) (lf 15301640244) (lf 352291) (lf 352291)) (node (lf 1679437) (lf 9371927879724791709760) (lf 1679437) (lf 1679437)) (node (lf 2105521) (lf 1130500274902138922) (lf 2105521) (lf 2105521)) (node (lf 3424633) (lf 108863999754262) (lf 3424633) (lf 3424633))) (node (node (lf 4228243495) (lf 139653412798566) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 9372062994310682837068) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056381) (lf 1130534363252768862) (lf 2056381) (lf 2056381)) (node (lf 15301959780) (lf 855785096081817648) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 9887797105876965343236) (lf 109960491778120) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8523358271) (lf 1026920777309929524) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701915) (lf 138004682096648) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 891817184522125320) (lf 3244315) (lf 3244315))) (node (node (lf 10268876933) (lf 7379472332187444281368) (lf 10268876933) (lf 10268876933)) (node (lf 125908377247941) (lf 8265060179407863906358) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 137999044313114) (lf 15503777959) (lf 15503777959)) (node (lf 3342673) (lf 792714901499068436) (lf 3342673) (lf 3342673))) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 8412634141893413404744) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1103490772168654896) (lf 2023635) (lf 2023635)) (node (lf 3408255) (lf 6494019610548032061466) (lf 3408255) (lf 3408255))) (node (node (lf 35737416605713) (lf 7084369473998944649260) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023647) (lf 1144030862041235540) (lf 2023647) (lf 2023647)) (node (lf 141304358887615) (lf 792714901499052040) (lf 141304358887615) (lf 141304358887615)) (node (lf 954857688331354156) (lf 999907981276201030) (lf 954857688331354156) (lf 954857688331354156)))))) (node (node (node (node (node (lf 548869) (lf 1035922481355735084) (lf 1071978769453793374) (lf 548869)) (node (lf 11879702701) (lf 8412535047308448284716) (lf 11879702701) (lf 11879702701)) (node (lf 1843413) (lf 9371954915616207143002) (lf 1843413) (lf 1843413)) (node (lf 9445881521099733975230) (lf 909808493555515400) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 112711552868493) (lf 981896874993221643) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115691372703) (lf 918839882200645684) (lf 106115691372703) (lf 106115691372703)) (node (lf 1576329145188302926) (lf 1130488178260787212) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3211553) (lf 999906875724562440) (lf 3211553) (lf 3211553))) (node (node (lf 10256632912558071889926) (lf 1026904284635496472) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7822338331541218279556) (lf 8043735279319965663286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 134702523695130) (lf 1892581) (lf 1892581)) (node (lf 3424597) (lf 693635711844433940) (lf 3424597) (lf 3424597))) (node (node (lf 10846928735012479320070) (lf 125357211287616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 990904631520952460) (lf 8265096218100487585864) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 1130525564072607792) (lf 1859795) (lf 1859795)) (node (lf 1105931) (lf 765696604417376282) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1335431) (lf 123154631229492) (lf 1335431) (lf 1335431)) (node (lf 3557187605) (lf 7822320301741961707564) (lf 3557187605) (lf 3557187605)) (node (lf 16711753881) (lf 1117018059967381604) (lf 16711753881) (lf 16711753881)) (node (lf 3219847) (lf 84664543035400) (lf 3219847) (lf 3219847))) (node (node (lf 1302667) (lf 1144030862645379156) (lf 1302667) (lf 1302667)) (node (lf 175926222913568) (lf 1144024264971190324) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 134700106776596) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 6272559594774731063308) (lf 3211569) (lf 3211569))) (node (node (lf 14698143899) (lf 8412670144302153367576) (lf 14698143899) (lf 14698143899)) (node (lf 1646665) (lf 9371981917422762115126) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535475786) (lf 134702925594656) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3408225) (lf 101165002522644) (lf 3408225) (lf 3408225))) (node (node (lf 783720904639398026) (lf 123158993305676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 9150611991234194735176) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 1103490773108179006) (lf 8523800679) (lf 8523800679)) (node (lf 981868287690473483) (lf 107764488110112) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 4630683653) (lf 1008906381418037302) (lf 4630683653) (lf 4630683653)) (node (lf 1107986675685277862) (lf 8412670155297269645356) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122610245066907) (lf 137999044263944) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 5368971272) (lf 3293449) (lf 3293449))) (node (node (lf 3288473609) (lf 1144037459715145824) (lf 3288473609) (lf 3288473609)) (node (lf 5033746499) (lf 1026940568519524404) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 134700107169812) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 693631310576697356) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 126455380754476) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385788735498) (lf 8043735284817523802176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 1103486373450989606) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3309935) (lf 12348293142) (lf 3309935) (lf 3309935))) (node (node (lf 846773498580123788) (lf 139652607492186) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1745107) (lf 9150566957436944203852) (lf 1745107) (lf 1745107)) (node (lf 25233924212) (lf 134703462613062) (lf 25233924212) (lf 25233924212)) (node (lf 12886007872) (lf 101166210482214) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 1138699) (lf 918844284206678088) (lf 1138699) (lf 1138699)) (node (lf 172627486720042) (lf 1026915280154820652) (lf 172627486720042) (lf 172627486720042)) (node (lf 15101305051) (lf 138001863180296) (lf 15101305051) (lf 15101305051)) (node (lf 3277077) (lf 96762392346632) (lf 3277077) (lf 3277077))) (node (node (lf 10403094675) (lf 109961363914776) (lf 10403094675) (lf 10403094675)) (node (lf 42336097181763) (lf 8043645207327418089526) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029808136231) (lf 138001460477974) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 7453250294686092181516) (lf 3195211) (lf 3195211))) (node (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (node (lf 51132458688581) (lf 9371954901322555981888) (lf 51132458688581) (lf 51132458688581)) (node (lf 974899) (lf 1103490771766001706) (lf 974899) (lf 974899)) (node (lf 3187075) (lf 891817184522125334) (lf 3187075) (lf 3187075))) (node (node (lf 12819243183) (lf 864785690750517292) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726246480931749908) (lf 9150566961834990714964) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007229) (lf 747674506507681800) (lf 2007229) (lf 2007229)) (node (lf 868363) (lf 891809488611885104) (lf 868363) (lf 868363))))) (node (node (node (node (lf 548875) (lf 100064618266676) (lf 891820483728162884) (lf 548875)) (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 1843401) (lf 9371981937213971415130) (lf 1843401) (lf 1843401)) (node (lf 2105599) (lf 84664140349448) (lf 2105599) (lf 2105599))) (node (node (lf 7527046280383705464964) (lf 1117004867103031372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 140200551833775) (lf 1026926274868150324) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603743) (lf 1130496974353940492) (lf 17114603743) (lf 17114603743)) (node (lf 3178789) (lf 999907975236206600) (lf 3178789) (lf 3178789))) (node (node (lf 1253401) (lf 8265006119719660945432) (lf 1253401) (lf 1253401)) (node (lf 8412670172896167501956) (lf 9150539923744552026166) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1892553) (lf 1130512368456482842) (lf 1892553) (lf 1892553)) (node (lf 3359067) (lf 81369229426708) (lf 3359067) (lf 3359067))) (node (node (lf 100617059360931) (lf 139650862661696) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465223) (lf 9150539933640156676168) (lf 5436465223) (lf 5436465223)) (node (lf 2007157) (lf 134703463465030) (lf 2007157) (lf 2007157)) (node (lf 119855827861515) (lf 999900282681540634) (lf 119855827861515) (lf 119855827861515)))) (node (node (node (lf 1597579) (lf 136348502523956) (lf 1597579) (lf 1597579)) (node (lf 30239992635415) (lf 900814490588217388) (lf 30239992635415) (lf 30239992635415)) (node (lf 52233044189211) (lf 1144050653250650218) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293443) (lf 882790193923571720) (lf 3293443) (lf 3293443))) (node (node (lf 1433735) (lf 1026940568519524363) (lf 1433735) (lf 1433735)) (node (lf 141300197744825) (lf 1026932871938015284) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348688) (lf 1103475377126588436) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375413) (lf 7231790286609372577804) (lf 3375413) (lf 3375413))) (node (node (lf 12684845205) (lf 1026904285038542872) (lf 12684845205) (lf 12684845205)) (node (lf 44535120437257) (lf 8412616123096857378880) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164155175485482) (lf 138001997414432) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375461) (lf 855765298430066708) (lf 3375461) (lf 3375461))) (node (node (lf 1417261) (lf 139651667968076) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 1144024264971468872) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040055) (lf 138001460625470) (lf 2040055) (lf 2040055)) (node (lf 1035911486239457304) (lf 130854232637472) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 13221666949) (lf 1116992772206690358) (lf 13221666949) (lf 13221666949)) (node (lf 136902151184567) (lf 8265123224305089069100) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 134701314785288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244301) (lf 882796790993436680) (lf 3244301) (lf 3244301))) (node (node (lf 5436219409) (lf 1144039658134208523) (lf 5436219409) (lf 5436219409)) (node (lf 6644392003) (lf 1144034160575987764) (lf 6644392003) (lf 6644392003)) (node (lf 1035953273856082082) (lf 1130534358286712852) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 7453178237092054122508) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 12214255668) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410416439491) (lf 9150539929242110165056) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040911055) (lf 1130512369261789222) (lf 16040911055) (lf 16040911055)) (node (lf 3391859) (lf 891803990382395414) (lf 3391859) (lf 3391859))) (node (node (lf 3288719403) (lf 136354475212896) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 9150593979034708475980) (lf 1794259) (lf 1794259)) (node (lf 2039993) (lf 134703731048522) (lf 2039993) (lf 2039993)) (node (lf 14228185172) (lf 882796791798988838) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 614411) (lf 981894678989979720) (lf 614411) (lf 614411)) (node (lf 1414164371210584090) (lf 9371981911925203976236) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 15101305045) (lf 138002265882632) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 107764488110088) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (node (lf 55531042086981) (lf 864791191127326774) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 138001997414422) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391821) (lf 7453340366678639755276) (lf 3391821) (lf 3391821))) (node (node (lf 15235113123) (lf 119858981978166) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162629) (lf 9150620994035402981440) (lf 59928820162629) (lf 59928820162629)) (node (lf 13651122103079349665842) (lf 138000118448170) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 3416479) (lf 108857020432406) (lf 3416479) (lf 3416479))) (node (node (lf 16040452267) (lf 981879282806980652) (lf 16040452267) (lf 16040452267)) (node (lf 14832804037) (lf 9150593983432754987092) (lf 14832804037) (lf 14832804037)) (node (lf 69826975227999) (lf 909804095508938760) (lf 69826975227999) (lf 69826975227999)) (node (lf 16644137080) (lf 104465953325118) (lf 16644137080) (lf 16644137080))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955995041803) (lf 999906875724660804) (lf 77978150488493595035746308)) (node (lf 3691421747) (lf 8043645201829859950636) (lf 3691421747) (lf 3691421747)) (node (lf 1646745) (lf 8486529217773582450784) (lf 1646745) (lf 1646745)) (node (lf 17249018081) (lf 96760244649992) (lf 17249018081) (lf 17249018081))) (node (node (lf 647179) (lf 981901273039798283) (lf 647179) (lf 647179)) (node (lf 1144019871287656606) (lf 1144019866924613684) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14967070927) (lf 1130512367516958732) (lf 14967070927) (lf 14967070927)) (node (lf 3309861) (lf 1071967769371164680) (lf 3309861) (lf 3309861))) (node (node (lf 18143619751945) (lf 8412616101106624823320) (lf 18143619751945) (lf 18143619751945)) (node (lf 12027628456416746422278) (lf 9150566945342316298294) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136354878750920) (lf 1130534358689366042) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490139) (lf 747678907372978196) (lf 3490139) (lf 3490139))) (node (node (lf 1035923583015338118) (lf 123158724870216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 9150566955237920948296) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 12348989520) (lf 958517) (lf 958517)) (node (lf 10200743947) (lf 101166210138144) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 7158066364012550996100) (lf 864791193073483830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512780695877238806) (lf 8265060173910305767468) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 134699569741832) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 1071941381091704840) (lf 3449251) (lf 3449251))) (node (node (lf 1695919) (lf 1117012562409111563) (lf 1695919) (lf 1695919)) (node (lf 1153027620231151800) (lf 1144026463994478644) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321437) (lf 138001058529300) (lf 15101321437) (lf 15101321437)) (node (lf 3522869) (lf 8191020978444014092300) (lf 3522869) (lf 3522869))) (node (node (lf 14832279693) (lf 100067101294636) (lf 14832279693) (lf 14832279693)) (node (lf 1646791) (lf 7822338327135587500096) (lf 1646791) (lf 1646791)) (node (lf 7315693645) (lf 138003608223776) (lf 7315693645) (lf 7315693645)) (node (lf 3506533) (lf 891794095449096212) (lf 3506533) (lf 3506533))) (node (node (lf 7315234859) (lf 126458065109076) (lf 7315234859) (lf 7315234859)) (node (lf 101553310987325458780586000) (lf 8412670172889455689804) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114783927) (lf 1103492972534120516) (lf 17114783927) (lf 17114783927)) (node (lf 11543830572) (lf 111056043720736) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 319495) (lf 900825487650652224) (lf 319495) (lf 319495)) (node (lf 136352328261814) (lf 9150566939844758159404) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 134701985955848) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 999890383049900040) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 136347495776267) (lf 1543675923) (lf 1543675923)) (node (lf 15235326147) (lf 1117015860944044084) (lf 15235326147) (lf 15235326147)) (node (lf 7315693637) (lf 134701314785302) (lf 7315693637) (lf 7315693637)) (node (lf 3162439) (lf 765688905285763084) (lf 3162439) (lf 3162439))) (node (node (lf 10625756967207516176400) (lf 14227767348) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 981897982156300426) (lf 8486484164185122619456) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144045712428351662) (lf 1130525563401519142) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3252619) (lf 96762392346646) (lf 3252619) (lf 3252619))) (node (node (lf 3154468903) (lf 139653278580836) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 9371972922318135263308) (lf 14698569875) (lf 14698569875)) (node (lf 208914994790492) (lf 138003608223824) (lf 208914994790492) (lf 208914994790492)) (node (lf 15033491552) (lf 1071957877793341482) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 1663115) (lf 1026930675263766600) (lf 1663115) (lf 1663115)) (node (lf 1564735) (lf 918834384642424884) (lf 1564735) (lf 1564735)) (node (lf 1810645) (lf 134705073340424) (lf 1810645) (lf 1810645)) (node (lf 3424537) (lf 122058139484168) (lf 3424537) (lf 3424537))) (node (node (lf 10182981044251920580612) (lf 136349643374616) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125907840311491) (lf 9150485880549023481910) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 138003608223766) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 8191264172823892541452) (lf 3244369) (lf 3244369))) (node (node (lf 6778429485) (lf 12214681654) (lf 6778429485) (lf 6778429485)) (node (lf 100344827939107644646129676) (lf 9372062987713613070400) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007219) (lf 134702523875376) (lf 2007219) (lf 2007219)) (node (lf 3539325) (lf 101165404782618) (lf 3539325) (lf 3539325))) (node (node (lf 8781505959783715651750) (lf 94565113954348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827027) (lf 9371972926716181774420) (lf 1827027) (lf 1827027)) (node (lf 1720444884563640382) (lf 693635708220506120) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 900814492534374444) (lf 107764488208452) (lf 900814492534374444) (lf 900814492534374444))))) (node (node (node (node (lf 1335429) (lf 116557561364532) (lf 999910174259544138) (lf 1335429)) (node (lf 417811) (lf 864785693569187884) (lf 417811) (lf 417811)) (node (lf 16711852233) (lf 9371981940512506298464) (lf 16711852233) (lf 16711852233)) (node (lf 17248821441) (lf 111055640641544) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 1581121) (lf 1008916274136809524) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 1130525561656688652) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260711) (lf 666609712141336588) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 8412634115505134338072) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 8486529194683838267446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930565173291) (lf 138000118136864) (lf 59930565173291) (lf 59930565173291)) (node (lf 3244383) (lf 792714903646765076) (lf 3244383) (lf 3244383))) (node (node (lf 7181033515) (lf 136352864600136) (lf 7181033515) (lf 7181033515)) (node (lf 7449862223) (lf 9150593976835685220424) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 138003608961118) (lf 2023543) (lf 2023543)) (node (lf 900803497418096664) (lf 891806189405683744) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 4630585349) (lf 918834388870463542) (lf 4630585349) (lf 4630585349)) (node (lf 135802505322663) (lf 9150503889449974857772) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955624935450) (lf 137998641561608) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178761) (lf 104457765650440) (lf 3178761) (lf 3178761))) (node (node (lf 2214731789) (lf 123154631311456) (lf 2214731789) (lf 2214731789)) (node (lf 1597507) (lf 1035944469373550644) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1130512368053829652) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 882782497342144524) (lf 3391803) (lf 3391803))) (node (node (lf 120958896783500) (lf 116559775957036) (lf 120958896783500) (lf 120958896783500)) (node (lf 58829979639883) (lf 8486421113790339317824) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 1130496976098770982) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441003) (lf 1071938082557263892) (lf 3441003) (lf 3441003))) (node (node (lf 97318390292621) (lf 123159932829786) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 9371900864724097204300) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1103503967650562116) (lf 2039929) (lf 2039929)) (node (lf 1138740) (lf 855785095410728998) (lf 1138740) (lf 1138740)))) (node (node (node (lf 40133852209157) (lf 105562445267008) (lf 40133852209157) (lf 40133852209157)) (node (lf 136352328261784) (lf 1008900881645305900) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321749) (lf 16845832200) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 93463857414152) (lf 3293455) (lf 3293455))) (node (node (lf 3422740499) (lf 1144050653250650123) (lf 3422740499) (lf 3422740499)) (node (lf 14161633475) (lf 1144040757645852724) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 138000520839190) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 828753600296828940) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 15435874356) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 8412724209487914467392) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181819056) (lf 134702523826218) (lf 17181819056) (lf 17181819056)) (node (lf 3449251) (lf 111063023042582) (lf 3449251) (lf 3449251))) (node (node (lf 7449468967) (lf 16643981418) (lf 7449468967) (lf 7449468967)) (node (lf 51132995510293) (lf 8265123246295321624660) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105589) (lf 666609712007053320) (lf 2105589) (lf 2105589)) (node (lf 15436144742) (lf 999900284157935664) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 81000834017446539126980612) (lf 1117002667811340360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35738356211759) (lf 1035927976698888244) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451407) (lf 1103463281961631756) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277083) (lf 104458973855752) (lf 3277083) (lf 3277083))) (node (node (lf 14295441557) (lf 8412490000317058220056) (lf 14295441557) (lf 14295441557)) (node (lf 117111747289221) (lf 8412634131997808754742) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1103473178505953306) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277139) (lf 101165002047508) (lf 3277139) (lf 3277139))) (node (node (lf 30239724199971) (lf 112163071557696) (lf 30239724199971) (lf 30239724199971)) (node (lf 121509793800333) (lf 8486421118188385828936) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 1130512369932877872) (lf 2023603) (lf 2023603)) (node (lf 3473791) (lf 828755800259641370) (lf 3473791) (lf 3473791))) (node (node (lf 11215908654132681342992) (lf 7527091331768779194412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2023623) (lf 9372062998708729348180) (lf 2023623) (lf 2023623)) (node (lf 140204310388927) (lf 101165002031112) (lf 140204310388927) (lf 140204310388927)) (node (lf 981879282806915079) (lf 999910180299456586) (lf 981879282806915079) (lf 981879282806915079)))))))
set_option maxRecDepth 524288 in
private def p34036 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x461e2918d50a30b04540a851839aa241a46a7512980aa44a28c0c77b0d7945fe05a829ca2fb174c8bdd0691b9145e684a85c2a2ef433c0658d1e8d4f1a9c32651758d461a9e3538200a2e700ec03051719aa2139c6e2516f8ed219328b6d0c9040145ae11590cca2d3174c6808d1109ce41a468750358ade175c81a874ca2cf42b42fc463d8c7a1de42fc51658ed21a8a897d12f0d39458e02b914ea2c33544637914f018e419a8afc6570ece192a8aec0c1037208028adc0390c6201940c4863f002a188c36b8318a24f0e641ce8dc48c6b1b8404d86350cc118c634c86a10c4618c431f86df224d456632d809aa2af026c32b865b0c4618a431f86db224f449c032515581360c6432d91538eae1b6a8a8c1590359453e0af8188a29b17742ec85d10b0a15e412382bd0529452e163831ea29300c40d6514783da06b28a2c5d307320e748a1cd8120d235fa8a0d0691b9544fe3378106a27b343c8348d10a27701840018106a27301ec0ff91378c9a1a9e3b486a6a26b44c404d512da25a026a899c7570cdd44c6337912f8eae196a896c65d2257417408351298136196c314866f02191aae31886aaa24f001c18c512580d601b468149f58a7e27d2891c7670cd543e602a90f8a243015401e80c5022a447e030911d8136431e863863ea237032c0678d348cff1d1433f51198bba17642e880a1217143162ec855ea16f17444a4894d0a7e251a6d1c5dd216e431403890bd03e2368c0e2911782ce06b26d1d0bd1b4643762e882ad047a0a5286ad06503fd42f66ad815b00ae431403890bd216e174486a8d8903ce06fc6ba806d03ae445c86e829d053208ac15681870d3a1d5c85f865b01720e2c04d50dda16e43140df8d7503ae01b402b85d102923774861809b0cb618a434e90cd0456437288bcd3b018a31f286ed0dd052944560f385d10b0a15e4889c29d053244461568246a1ab356c0ad90c500e242dc0d785dd03f207140f681ad006243c468b806b22224354887511183da431403881ad004e42f41c590c3017205246ee510f83a2015c2e8809b2196196c14f8629052a1a741158186a21b0a7c1158294a1c3438434c510b83e2091a884c1ff20ca061a883c7670d3143162ee85db218a051409f50c5a16e43140f385d121ba0a62882c7690cf5440e0878150a18b17740e550bda16e17742e880a101460a6410581cb216e02842e880a30532082c6c4829f217a029404e81af0bba17642e9808706ae376c15e8c7d1baa08f4029806f1ab6074486251018ece1b5a87fc38f00b21ba604d865b0c521b6c18b462d8246026c33d86278ed21962004c1230cf619fc313862d0cb21ba404d8009068142de85b8da2a1fb1a140a950dba1b6197a877c5d1053202e414f838b02a2026c8638684a17f16142bc805b048e42fa85bc5d121de42dc6c482ad053243ee0508212a16f433c6ba81b1216d43e606e90f7813643d632d90f38c5219bc08450f1828a42aa877d0b7219e35d40f381b11b1143b602b8115020e061c875c67121d31d1434f50e78bba176c09e50e5820e0184871c66b21c31d9c31f50df8d0e19963b48664a1bb0ab46d150cf80ea433a82ac07720a9436e0c390d98c621a8286bd069080943560658d3aa1a71df439ec76f0e794346350809b0c62197a867c1ed035143360af8186a19707fc864c09b0d4a431e3b38656a18b174c06781ff0d4a188c32b809b071a0e3c86050c38ba60e6c1cb90c19b9a41a46ea50bf8ba202b4057829ca17b174405080a3053942ee1f98102a16f42dc2e78da2a16f42dc4a550b9857a0a6285bc277216642d62e8894ca167168484985f6a163169c857c5f7215b1de431e876b8ed6175a855c5d3215301cc09550298b4240a214bc0b709490a5614b80b30529429e2e881f50aae429605a82988d77183c2a686048c7718ec35d509d84d2427435e50a382d205ac2c6507584e611e483a46398c721d8a850d08b21271de431e9092a13f09cc2ce85eaa13b18f43ac85c4a13702141c450998b46170284bc5a10bf141ee83d86bca12b1d6c358c76f0d6118de3ae86370d9e0a8a849c7590b8142461108036a11f16842e2508d8c7a1b2a845c5a90bf142260a782a48d731dec35c5087895e1c143b78726a10b11dc2f5508386420b8a3a8c7510add1c1e3af8706a10317442d68604a0ff1c5c39686c4a0fb1c0c387c77b0e1d41ee3bd8758a0f315bc389875f0ea11ace3af86b2a0ef084410480b8a0eb021409f503d8b0215cc81e507384e617aa0d2c1ed034941c60f581a6a0df12bc836c75d0ebe1ca2835c01d00660c1a823c2d9208d41a603b83a105b20d6a833c20120cb1a643b386a4a0c71744309906184e217aa82fc6dd20bb1d14338505b864a13c427c858ca0b302ac0588036a0af175c399875f0ee141561d1835aa0a70eac05c505188e20e12827c38d07751c763b3871ca09b11c41c4504b8dae41263b386f2a08f01dc1d08352a08b31bc21b8c78a087175c151876d0ede1b32820c47904ea17aa81fc5830aea40f6139903b88f217aa81cc45d067a14cc81bc43b0bae1c3c81ac77b0ed540ce0f781a8a0631d6c398c76f0e6140be23885eaa05b117419e8440a057116421e50298b8617dc3ac90278ef61de22e3c5910b8d40962c890238b4a17121e6c3cb079a00da810c21b04f2099a2e0c5910b81) (ReplayFast.packedGroup 6 0x1da432b866b0c9a47f404a81d103ae35ec6b191b523da06bc03d8c92a3fb0514694811500a647f465d80d7021147f60a28d29018a051c6d88053025a324c034809b072e0e441cd917d1b5547ee6bd823119bd47e62ee85d300e604ac07385db0286034406a81d702be01b4083866b0ce21d9c3a286850cba1a7c0a9809b031a129c2e98073025600942e8838b0a8202e425281e9218637728fbc5d103ce46da8fad1330cf947ce08a8d248c4f005c04d86270c4947c636486e0a3df092c12d51ed80e206fc0d451eba2be026a8f4c659013541261de90490cad479e0628d1aa3cb035c66c51e39aba098c6bd51e180ea445a8e4c1132391477e8c98150a3bb04548e551db80a602f403d806323b3464432751d781ba041a8eac5d1028a079c14c508f8b22423a8e9c1e30359474613e82a2a39f1c8c32f809b07220e5c1cd917d1a61439e8738556a39b1df435fc76f0d7d472e02980c502a2041c8998688a29b42ac073914d194a472608b8cd4a38f173c12f46558d9219528e2c63f0ece19ac08551798e0a1b3a8bbc23d0571445e0b381eb035918be391862ea1e707940ca45c38b86431e2eb875b0ede1db285ac15121e61a22846c4fd080932de04d90c700c51f9e08d82b68b8b16442e246398c721c2a3f2c25b056d1d762e882ad05291c463b787108e0b1d7c3ae447f8cbe026a221c5d113c217742ec844304ee09f4141898b12ee0adc127824d13be25842c885a104321c143f3847f0fca23d23f3c24f13be164412688f512c2423484a91168e0b17444f08443050625dc2ee85d904ee09f44c582b712c2086412789df0b4216441268cd50e0a11fe8bc82288887110c23f8cfd235e335465491c50e0b23d40898c4c88ff471c23f84430e0a1f9608b8c428e0b33448d78ca488ff174c4e185d113c21f9423f88f5029e04444e68411080e277c4dc85910b4217162e283c108b61d6c1f186bd8ede1c1223fc4430ba21f9414f8295045627842e989c30fce16142bc8cb7053207340f8824704a242d44ef89610d7a1b1c2c885a104321dec36986af0d961e0c11482a30bf2035c065847e996f174c4e185d113c205140a491771a291f96221898b0fca32dc8e3c8f5238b47143be876f0d7e42d265bc1111a1246bc65b51c58ba6270c2e889e10832277c84b917788fa104c4e651178b2e044411447e5a16a1af43f2877b13be1abc8bb88f512c2044484ec597043208a23f2c591213a2582221c5dd0bb230cc6948ce7088607e43f2898b056e445c129896113be42748e1c21904d142762e889e10d7a1dec3ac908d12ee16a484e511791ea0454631508d849e423c4ef47e5a11a42d2221cd291a16339c2e989c30ba227843f385dd0bb20ae46bd898b0196110c0d781fb236a358c0d98c93025a32ec06b90b50d8e1b4c3c191170a7a4312221cd7b0196342c67385d3138617444f087e70bba25243f28d63038e073c0968cbb01ae42d436384430da61e0c88bc5f70bf616a423fc47f22511f962e889e10fd216142bc819b04d61b1c3698783088636cc2fb81ef0b52445c125897688871b1c36987830e32174c4e185d113c21f941cf83990bf2159422147e583aa1f9c3f2916ca3830a7c8dd51bf8ba229cc13e8a1ea37b0ab468451bb8ba246ec13c828316e946ee2e88b2904fa2bba846c2a3211a1af28dccdab073236ca8dac073236946de0a2829ca36b06ac0d48031016642aa8d9c0390076324c0968cbaa363086c1418268a29b04540898ca8a16b09a410c89608ef31dec3bc90968f6b174485a8da303aa25344a487b90f6a150c8a6509d8b22086484e514da23645b285ccd030a46344285ad0b503f217742e885d903ea453485c5045a08a311a8a6c1f5216a07e42bc85d10b0602d40a4855721ce45328d6c1cf03a234fa8c5c3ab0949460e1638016a21f0e6c1cb9182a1cf140420250b5a21e07e485a90c503ea174447091ad21ce051414e823d19b2462c68d51af81ce43c28d6c1f9218a446c07987b50f72174c4a085d1129a14f413b89350b2e086411486b70d5e1b4c3bd87830d7a099c0e7916d08fe17ea887c1f9221e43128d5c11b027946a627b8556a34f051409e51a58ba246928bbc5d104a6094414a510f83ea17448bb50b5a16a07d42e8910f22ef45dc8d2c29d049a0a628bbc1f50af217442c180b50292155c27a8404a21f433c8bb90f1224a42d488d9067221d468e2e885570716432a887cc551a3e337408a88e0a0cf07d40e880570ba2057c887838b0aae137c833914ea2ef42d40fa911b219e17448d180b50aae137c01580330ba602d41ad81d102fa015c0929125128225248b6833f22ed468e019802b216a07d488d81d102fa015c86785d30ba20a6414f894112921ee4865838b067e155c1ad84df22ef45846b5512ba25642de02b865d0d3e026c2a2818ca16b42d46d181d102fa015c2e985810af242dc4a487b90a0a150c834916d22ee032c2918d30a33b068404d86270d4518a62e98d6b20d235a2311c05703aa026c32d86290d3a195c31186a5233946860ce916ca33f01d40f681a9035a06bc0ac910ea33b1744866822b052a0a7c102512fa25e43328cdc7570d39466606e9128a32f33746588c55232b044c08351938d1246463ab8642a31f174c637906918d545ce02b9172a31b08ac894518b822a31428c4c0550211)) (q (ReplayFast.packedGroup 6 0x33c41c68cf49a6b174c1cc839d241909fe13f920b1a6a0774118921524354196832818aa43705f467e4d3584fe34d4694520583be014c0639204a427074405a80b30ba2155c26f818920cb41941024d3584fe488469b921b241605f467e8d35242607440eb8d211a3e0834867521382fa33f403580b50166029c02985d11a4a0ab469080c7243a34ec2ab84df040a1aa43ab869d0312453c909521d9a420e7c8cf86231a3d486e13f817d2436488490e8cfca4430524694521d84fe486c69b829f1a6a34a2874c325064e01923a7c76f0e9e15ba69ac0dd241609fc05980530bb6174c2e88295045643a46988437242a07440eb8d211a3e47b46448d35070a0d944d2521580a6037490a86a10e4619cc08650e9816a02cc05385d306b600d40d6810d1a3e19c40eb90e92199486e90585850af209dc118824b0ba209f44bd520f84c635c2905c27f1a35480613c920ea3cf174c2e88ae705062d7213fc27f23cb0454062805323ca1a243ab86430cde018408a8053000604228f2c115018a05428e4c1af229509fe14f827f239205f42e8822b052a08c468580dd0296045402981090cd61d9c31f91e507f636a41968daea3cb045406291cb80a600f403151c9853e174413f822b052a09e46a4514b807201ea887c115018a0744872467d89be155a13fc27f0bba176c0be813f00a6045433e91d70cd61d9c31f811521870314654c053007a018233ec115018a05f405990e503a2075c68291ed1a0509fe2ee85db02fa04fc08a80c5016a029c02985d31a0201ac06e91d70cd619c433787670e8a1d5c31f865d0cfa048c13f8d5120d20d5c1be8d4f1aaa352c196803f00c509fe03585850af210dc6ab8149049635248e0827b067e026a0bec0b50166029c2e98145028e05f4900827f1952479c6a48d571a3648748a58d3f236a06b40d7803506b6354403790c30542350490591ed0e8a3234328807aa187045490e91e702a2472c34591e50e8a32b4328812d211b01ec6464ca9828e478484690e7218632a2873c5d30af2160c036806f21ae35aa654d1e1028e05140298ca91ac6347c06290e7221e026a873d1e1016a02cc2bc85d10b0607848738d74a21f48048f08d1f022a443a654d201028a014c8c2921b239204546948ca903b200e404d86570ece192c0da807aa43f07640e78d7aa437051c0a280b50166014c2bc85d10b064614887809b03b2076c8738db2a21f09fc9008053221e196a654cc89025a32a28c2c0c5019234d2887c7570cde042a846d1e104fe48040a38145014202cc0298db11a6e35c4062811500da0764846809b0cae196c3b387570c961a143379185020e0a7c150800301ae361c6658213025a06bc03d8c9ea11b051c2e9864d1ba641a46e5838f1bad193605a80b30ba20e541cc8dcb1bba1406280855684ff09fc0a3822b02fa355c8f08d71023e110c05a80b3015a029c2e98195006a47141ad8ddd0a46374a13fd20102fa051405a80b3014e014c2e9908d23ce352468d8115221e48748a58d3f236a06b40d7803506b63544037827f0ed2193403d8c8d23da350415081d3219509fe32c8687013609fc0a8514b82fa443c0a28d4923ce047c22180b50166014c2e8806d03b2026c32d87570db6486c6a885231ab6155c26f914b09ea353a90ec039007632340968caca43705f488780b5014e014c2e9906906b6353c15f82d3062e0cac6a5510f8ba6443a861c39f238a430a90cc1e11ae9485e1508204a11b08ac0a380b3015a15e42c1908d033148060a38cf723fe0514673817d19b2478466e81d919aa0314029806d0136197c3918747023e110c05a80b3015a029c2e991c519f6148c678835b006a4804903c4df032d480e25583bca40317cc2a551fd811a07228e2c0b5016617448d4417d828e0514059805323fa471466a8ce719ee03140ee91ff02fa480404d865b0eae1a748a8c0b3014e43340c3915119b905f60a291c519ce077466a80c523fa16142bc817d0496014c2ee85d90572337c1508839240d471690191c5239f031488d8d20a38b47f40a38053238a077487291c9022a32a469b812d191201a490a91cf0d41485605980a7219a061c909d1511a3d4396029913b0e461a840c38011000a4392901d1fd028e02cc0538053238a077490992031a6e045489d87230d4243340c391511ae144ee02986470ce644ea909d1c503ba47f40598053018a02f4644812d23da32a468f811301ae43348758106a40747140ee91fd016a02cc02985d124061d1432e869f030e062c00684df0136155c908c39f2185480e8e291fd028a16142bc817d04961744905920312f547168fe814500a646cc69480c5022a4714030520f8ba6174413e8b18a41b34c48348d2ea41719c4904c053022a042a901c5f30ab634ea8fed1fd028a014c2ee85d10bb2335467380c503ba480c15c91fb0542481c1418864a40f33540a28ce70542051c67b91ff240b026c32b87670d4a0812901c14719ee47fc0a28ce703ba335406280b50166029c02985d32402026c32b87670c96480c642803900fa0d741ab8cf106ca33d2901c14719ee47fc0a28ce703ba335406280530166480404d86570ece18fc0968ca50076045c030520180da01a466e91ed190947fe2e98397073633c48348ceea3fb05140598053046246cc69480c5022a018431f86410ece) (ReplayFast.packedGroup 6 0xea4064839103ba155c87fc4df190933ae131839b086e01ac0be85db0ba6193403b83a506ae0d6c01a82bf05a60e2467590ff1ade07bc0d650ff80d634a6064832d21fd33ae0e681d3017206b40688d5c8c9b014c6988d6b1ba2031403a9117065a35440ee809b007a09fe32d919100c905f60be864d019209fc68946998a02372213fc64d018e031413f8d210d32437469246998c9a031413f91e10d32347a326c27f02fa02d405985d319d6193468790690a0248ca326cd2919d605f413f91e1224a02d405980530ba619340a49207238a490c834920d245e19ec3b486592372026a917c12301ba098c673520d816602d413f8ceb0292481c0be91e1224a014c91d922f0135471605980b504fe193428092428c9b09fc8f0864d238a02cc05a8ceb240e368c0ed920d247b43746b0464da38a09fc9068ceb0c9a34a40be91e1224a014c04d924521ba368c0be827f23c24494029809b0cb21da43738d290ba649249259069247a004c06e834719e148f6692817d04fe478489280530136196c3ab866f2479492e6758d90a49309fc923d1e11ac1491632c87690dce19ec89285d30246004c92282631b5236cc83483471b55491632e87450e42358c68f8d711aea17cc24184ab1add1986330809aa21b33dc21b8cf09a5333ac13f80b50166174c8868149240e34a4920924320d214048dcc2632371490e0a48ceb04fe478491f5241a3c235a4280923aa40f481c0ec81db1b5214046d95207a3c2358c6b48501243134a60be827f23c24494029809b221a48bc32d87570cde05240908263240e34a2917c65b0eae19bc32b87670d0a052413f91e1245e358a91fcd6904c636a291dc629073235d291cd219247d4436675817d04fe478489280530ba24884326814b2472368c0ed809b0cae196c3b387570d0a19bc91d8cf7221a34da91dc27f23c233ac910817d029648e46d181db0c9a44942e98437248241a4698923b19e14906675817d04fe47848928d2f19de48ee08a90f8a473483413f817d0296437467580b5016614046c8464d816a02cc2e992392422372c3269212a47314046e583911b9143062e990c0a44b174c6d48db120d210dc6d552218c5210dc6b84ceb82fa09fc8f0912500a647149128ceb1a2e340c91d921b83b6026a675d239244a47140be827f23c244940298ceb2436026c920922aa43748e4906817d04fe478489286590ed219ec09180dd2436339a675d239244a47140be827f23c24494029812119d6026c9109241829248fe6b181db1b65488613f91e102fa02d405380530ba6052c6d181db1a3e33746b88437246a35ac338835b0e8a0afc16986dd062e0cac6b24ceba472196c3ab866f19d605249109207a46a339a675c65b0eae19bc32b87670d0a483413f817d00a617440a590dd1a4a33ac886c11502a244348eb4ceba44a09fc05a80b3015a029c2e98cf7086e33c41ad920705a633aa6d2c35b240e0b4c6d2523da46a338a243c5f3090d48e613f91c502fa4784892922500a6486404d9239247748948e2827f02fa02d405980ad014e174c919835b240e0b4c686523982fa09fc8f09125244a014c8e292190136196c3ab866f0cae1d9c3428263245f48bc68f52378226042291ac053022a0422919c27f23c205f4918c4432172345a1a3c523068d48be0be827f23c2340c0298cdd022a475c13c8150a433076490c522d88f648ae18892298af2160c20252078cb61d5c36d82bf006a014c19592070631489e1158194a44b471413f91e102fa0e7468b8d751b46098c6d9522386b635aa90ed0dd1b3d486e86e8ce28a031744280515780a6455a90ac6350639484e8348dd2a27f1d5c89f520da38a4312905c11523ad449e8938dcd072a3752902c657013547168e2827ea3ff487c0e98d62a3f74494681815f190944f62e98397073644f28a8c4f51afd45068a081df03c235228a0cd5b03ba36ca874d1411ba5434631f90e88d33098c6944653866e0c9213fc27f02fa33443298cf7014e02d42e980b30d3233740d6803506b633c421b85db0bb2335467a84bb095626fa642d0d103111a6613f865319ee47fc66c869902fa334403580b50166014c2e881d722a233ec2ab84df03121a84391865f1909454613f8cd903ae194c67b91ff02fa3344035805322a233c421b852319aa031404d86590ed219ec37383472377004c091515182fa334403580b5014e014c2e9906906b633bc15f82d309ce33ac19583190db61d5c32d8c858136031466a465384fe33640a48ce719aa16142bc824b0ca60a848e0920119be482c34c817d19a201ac0ee80c500a6321435087230cbe026c19f8393073a45f46784c8583ba09e40c3465384fe336434c817d19a201ac0a48ce703ba335406285850af2092c05a80b300a6174c2e886530312137c8a8855719be33ec2738cef20d233c41cc809b0cae1d9c3258c84a2a31a640be8cd100d633540628ce700a617742ec81f9057246ec9098cfb0a82481234cc0b3014e05640af81ad19b9194e029827f0292339c0be8cd119b23354062915103ba1a643b386a50ca608148fd465384fe05f4668814919ce1a843918653190b32141318cdca417156c67d4c8582fa33440358cd5018a02cc05381a923da06bc8a58c84a2a301ac0ee80b50166029c2e991510d421c8c32f809b04c633740d6803506b6))) (q (q (ReplayFast.packedGroup 6 0x157a6c3c1d503be35026a5cc891a96478491e8d629a9732241c580b700d605f42e8908d1a96361c21c8d6305320ab46b04d87991208b41d58db30716323c6c38c8ca11b322411683ab1b660e8c1c58d6b1aa2361e0ef8d869a9700e4163836500fa193c3ab86db211932266a580c5018e02f469082631911497e1d38dc8a4bb016c0f280b89913347c21c8c88993b327421c8d6e9a97098c6a551a98ba20e4c8d490c0a4b701dc2e9835b05a600a41ab81e501720344826450183e6140292cc5d12351494e1fd8dcca1ff014c87f4c3580d630d2919c3a7075637328e0c32d1ba145f61d58ddaa11b014c9194d4b845a01ac846833b1a96452c8e291c121820e4c8be51c1873a0e3c6ed514b867618a46e0c38f1add352e2e983a300ee0d6c16982bf006a41a413b80532382445c8e281ad2282078c04d86570cb61d9c3ab863f0db637046a5914b1a9d352e0298317063e0cac2738d4aa383174c2e8817d07461294253807706b60b4c15f835706ba0cec3148d6524a60cac36b87670de60edc6b7508d845a327c84683fb224d42368e081e1045a01ac029809b0cb61d5c36d908d23c235ac92a925787f635a292ad1e1058e494e0298d6f24670cb418b508da382078486d8d87211a08b4035923324a30fec6a7523383c2014c04d83fb229701d432d87570d3a195c3b386a503c2014c6bf914b035e06ac0ac8187046233ba8a5c1e1040142360f0806b00a6026c32d87570d3a1b6c188908d1aa245c40c48015063d423603580530136196c3ab86db058e138418b832d1aa9138616380530136196c3ab86db09c1361e03a806b00a6026c11681e3087206a40d681af02b2361c1fd86570ece192c035914b192d361e03580530136195c3b3864b007a42340298d86a1b7078403590daa38308b464f82770b0a15e46ba8dd500ea445c6ad9233067e092c67d91c101ba08c48ee8d3aa46735d403a91171ab609dc8a0806b186a33ea90ec65b0eae1a746ba8075222e356c13b914100a6056c0c3823119f5327e2e883ab193e46a60f991a8993f156c8e48c9f07f647b2906c23121c947b68f68dc5071a37228f6c395071e37428e4c1d303ba350264fc3ab00d6014c2e8809b0cb61d5c36d869d193e47246b48ceb03de19f28e4c3ab00d6434486dcd3f186a3372868c5d103de13d42ab4ceb80a6353c6b4807503de06b40ac8188993f17441d580530c9a0b1c18f831709be0cb42ab81ef1add30d606e8231225108b62e98ceb21a208b48348dcb193e30d41318db109cb377427281db073a01ac029815f1b0f139c6424c9f99d643446ee85d3045a41a46e5839d00ee01ac6b891171aae077c2738c9f21a235c4063923303c6361a64fcc9f0ba641a48ab8dca993f174c8348dcb065a375a116d0d1045a30d60648dd68873078c8f6422d99d643446ee8dd3073208b46d8843909cb355c90e90c4887333ac8688ddd087235c403584e50c46361a272c17d0ba2079c9068298887301ac0be80530ba201d488b81ed1aae06b414e81df02b208ac86d422da1a208b48f0920e845b434490790d11aae33ac6ee839900d6014c0f0809b086610e464f822d1b0d1386273831e845b01d40f0809b0cb61d5c34e8c3522da06bc0d58159190a061c27284e1045a06ec81a4c9f80ea195c3b3864b21a201ac0f191ed0352472464f524f9b5e493686e8d9aa497026c32b87670de6196c3ab86db00ee174c19683b906ba0c5c15f8358a49336a414c82ad1b21491616980d1071143462e990d120d248a26d9cda31b65490e273865e9b83014c6e68dc1007e0cac0325233818e02f40648d6f1b0a47b464e5225807201fa32fc09b0cbe443639187470a95434667584371baa48440358dd1019243448868d6b04c636ac0f881e71aa2188c6c0510d8bb2078c2af50d1886e37440648ceb1baa4844035817d00a6174491290d11ad6076c04d865b0eae19bc1318dab053a08ac886920b1a6143460298075222e06b46a88027006a05640ef809b007a195c642876709be43448b85225886e37440648ceb1baa4844035817d00a617441d68311246635ac0ed809b0cb61d5c34e8263244a0a7411592431aa208f46ca524380a64332919c0ab19d610dc6ea921100d605f402985d1222e06b46a8815903be026c32d87570d3a061c115829d221a08c46d5504b871e03242e8855709be0ee4825922ea4470e3402982c7244548be0299223865a0c62910c083039548361568d9e84ff09fc04d51b98ece1bcc1dc5183865a0cac6de50ed82fa174414e822b1b0213dc0e78d5102be43b469850bfa0ee0ab485f4d2980a60cb418e4ceb824233ac69481f5230636c2694ccf702fa17448c18db1053a0a64115829f23ba34da675cceb00d6174c9068077074a0d6c15f91b9039a07d46d78d29244946e690680770ba60e941ab85db06b60b4c1c4802923711ed60d887b4a41b33ac21b812102fa17448868dab03ea0a7414c822b053e47746984ceb886e174c1318ceb004e008c01480af016206b4911518380d6098c6b88075222e07bc8e281ad1aae374c0ac81dd007a375c02985d101920e34642809b09be19642ab8769075218948c18dcaa37305f404280b8a1b7436c04d4ceb886e01ac1318ceb244201d488b81ef035a05648dc91c580ea07bc0d680350ba60e941ad51b980a617446e28dd11aa2) (ReplayFast.packedGroup 6 0xd862728d70868b160c2bc831107561012167cc0d0c9a478445c9239024201ac02985d30ba2026c32c87690dce121c6198d631b5236cc83483a71b5636c4166c5231926304c1a282cd059e09942f7836106c640d2243c64d23c222e491c806b00a6026c32e87450e42303409086e1090e098c6b883a71ad1303632691e1117248e4090806b00a6026c91686590ed21b9c6068db11b660e8c6d582c71925303632691e1117248e40358053013648b413191e11ae20e8c5abc65b0eae1b6c8f092551ad522e61d483ab24511b5e9058cf6845b196c3ab86db244648bc1168daa8c9b05f42c285790ba2444c326467b895622b485f465582fa17440f38299055a3492326c64d1b5e1934090817d0caa19ec2ad9115073a376a33dc38b0ba6156c9088ddd073a0e6490988b88cab193403580530caa19ec2ad91410136196c3ab86db1bb64234928864d0ab6450461a8cf48cf704842e985810af2174405580b7074e0eac1d1917d24be35546e8850509ce3034607852304fa436c5ab820d0351195603580530c9a156c8a0809b0cba1d1439086551bae0484243465580d6014c370809a8c9b325c33d8d490c9a05f42e985d11b9612942ad84a706a20cb436b86549b97048403583a707560e8c6d48db31b56139c163922319261b6636c8d318ed21b9a33dc67b192f0e3c1c9838d0ab6430233dc64d0cf6156c8a083fb192d346e03a81e30171325e2ad806b00a6026c32d87570db619546a78c3519dd323603b83568cab014c19686548cf719340358053074e0eac1d191410136196c3ab86db0cf6353c6988d508cf701ac029809b0cb21da437386570ece192c1d183a7016e02ac090867b065a48cc6e29151068a0d042918007192d19ee0358053013619643b486e70cae1d9c31f83ab074e0e8c090867b1b8a454464683408cf7098c03580530136487427391568c9b048403580530ba619346ab8d1b1b5241a46d5855b228236cc04d86590ed219ec37391711925355e2e98391071a43a268dc12100d6014c2ad9141013619743a287211b96355c6ad85f3090612ac68d4dcb80d6014c04d865d0e8a1c840908263186a46ec90e48b98ba617446e58dcd0be622e41318d69249f078c927526380a6026c32b87670c7e01940028c84a49f01d40d49215841e02e2649c3470682358c1b28439192546ee2438cf6a2e3048403591ba992f35a421c81a9192e06bc03f515186ca325c21c82631ad13236029800700c91936326855b22820cb41c7806b00a6026c32d87570db61952370c263243919561888317063a0afc163926122e23752326c32d071e01ac029864d1a92156c6d9914109ce4852326c38f00d6014c32691410136196c3ab86db0cb21da433d832d071e0484035805323760c5a326c3a5016e02ac196838f00d6014c18d809b03b207743268d3f058e10e40d48317191a06bc37083650caa489218dc0530cb61d5c36d8317045b01ac16382630c9904868c28121063608b488ac3fb1b9136f60be9114991302e4038813e824304848a89259218a3224090822d0ba205f418d915124b236cc1c991e100d607946de829d045648f61fd8d6919de076c8cc515182fa17648a88dbd222a157a889c1e72225454618d81210ba2156c91e81cd0aae13d48a881d11a9d48f6090855b063636f4832c17d00a617440fa8299053a155c14f822b09be13d48a890651a9d36f618d822d19120d461fd8da8863704841a8831b24b243126a5c09b0cae196c3b387570c7e1b6c03186ad800e0c5a18dcd4b06a20484644806b00a60c6c6d9839d211a361c31a431b9a960d442e9812124c6493c1ca831b0656470403b835b05a636f218dc12106a2352c644831b03ea36ba18dd26302fa014c2e8855709be36bc6c2923d05320c6c14f86aca4c735540e88d84a49f352c1a885d102fa048464480531b5e07d414c8557053e137c91e8d85063e1ab637082050d921ab291ec2bf058e49846e8521b83e6486a6a5c3510ba608b42e8817d024212942538c89218a0cb41c78053243607d436b8317057e0b1c9308daa86a332241a8924f06a207940be85d3045a174409084a524b647842538c8900d6014c1c7832d243636cc6a58dab1ad60a740ed822b233233c26a5c053024208b42e985d102fa1294253832d071e352a90dc38f0ba2155c26f923c86a33224090855b1b660e7403583512436014c31a908d873a0c44029908d057e0b1c930917123820c72930c5d3249301dc1ad521b83be3552846c39d00a60c7c2738d5486a33224090855b1b660e742e9822d0ba205f425284a700d6014c196908d06a2492490d9260a493014c090822d0ba617440be84a5094e32242ad8db3065a4922930c3110ba645c4273807706b634fc01a91d2a4930e7491ec6d706390d461ce83110ba6195c32d87670eae1bcc36d83b7062e0c741ae82bf06a245c2846c32d191204842ad8db3073a174c11685d102fa129425380531a970b1c18b86d78dae1d9c37983bc824308b42ec83ab0abe05f42e880b7191208b41d39249045a0eac2ec855f02fa174405b8c89024236bc14c82ad1b3534c619680532119048611683a3016e32240be85d10242352c6d5829d053208ac14f8d3123ba33c26a5c38b00d6322411683ab1b66352c0ed80530136196c3ab86db065a423616383169a9708b41d585d91a96)) (q (ReplayFast.packedGroup 6 0x2ac04c844300a6174c6878d1720d242e46888439035201bc64381af013600f41b2915f00fd193605b80b10156156c0be85d3181a04ac01880e7035a4864326819709be48ac1d1832d01920e2c05b80ab00a604841678cf1198601b401d8113196d193605b80ab0ba605f40958031035a039c06a85850af2092c91583a30c99303e2918cdc8c9b4864064838b0132110c0298c33181e01b404d865b0eae19bc326805309ce33ec6678c9384624652619c3110af2160428280c9071602dc05580530ba204846ea8d51059e33c4661815f00da08c4089912b164d303e6ba84e71a7d3036064838b0132110c0298d1703c230348f09125249642e2606c0991a2e078419680c90716110c68084e7181a42e41d188d4981b0264029843922b6321a46ac0991a2e340427383110af2160428281e101920e2c02985d11a2a17cc46a86db8136196c3ab86db1a512d5e039812b004a039c32ac65501711ab691b8cc88cab03440a14635a20218fa166c09902fa174c6858d6300e60b321a3c09902fa174c68782cd1ad10b3e04c817d0ba634446b582cda29204aa116c09b2372195a090c05300de18d49114099813203140638d210242026406286548243026406380bd019236146d782631939026635682cd013208b41a382cf0716048403585d31b0a49646aa90670cfb06744e142cf859e36121a3c3470cf91c8690091e68cfb08b404c82cd024217742e985850af2176433e86990dae0e741cc923b00ea445c6e482b91a6a41a41258dab0dcf0a848f346e18ba643a236bc5dd0ba617646d982b91a760a844c146ad845a02642e98ddb073a0e646e490691ba11a668a28d888cfb08b433d8d631b8218a419d8397193e35c233dc38b238a43448f6422d859a08b486242cf9ade07b433d422d859e08b404c817d0ba207d414e867d039e08ac035919919e919f616781f5045a026433dc17d0ba20a741158299053e014c6b78075222e433c0d68d55035e05640e89108868b480415c91e6859f026416783448c9b461c6ad45ef82b206ac272c1af22d90d1616690c5068a0d1e04c8346868b08b404c8d551ade36bc0ee807503de06b40d48159035e0d12116c099059a361204cc2cd0ba608b41c58099071e0e4c1c68d57218246a483284e520d236ac1318c9e89cb0e4c1c7838d218236a46e291c504c6452a1b0c5d3228508b616685d9045a157a1a2c06b00a6026c32d87570d3a0484865818704564802116c22d02fa17441a281f5053a0d8492c823d0bdd0d86166836109ca41948d681d121a2353a272c17d0ba207d414e822b00d6014c1d48d4f03a2467c04d912f1ad10d866bf83a921a2140483283611ab90d16116834523c249641d4923e868b08b41a2864d00d6014c2728da91a9243440e88d63036245b2272c26300d6014c116834503a6026c32d87570d3a193433d8d6909ca017427a8327065e0c941688d648cf717440f790d10aae137c675464d824201ac02980ab016e0ea46a78da903ba026c32b865b0ece1d5c352869d22da08140d79201035208ac8668d68868b0b346bf83a921a2478a116c2cd0bb2157c1a2832d0242174c2e8853d045a09dc0fa85570a1e141c2868b9917262e5c2c99028845b0d1492c832d059a01ac029822d243e0c6e04d86570cb61d9c3ab863f0db61ab4032422d859a0c6c11691c903a23522116c31b068a0cb403580530ba2026c27291c503de19f411644e580d6014c04d865b0eae1a7432b87670d4a18fc69f8d6300ca00140c3827904090c6e1668d7b1aba471418d4345859a17641a2855e890f45046c390bc890746b41b0c1d71a810c6e19682cd00d6014c8e4831b01350b360be864d03ca0b341c58361090e490434c921104c636cc1cc8482890f0d841c583950736120e2e985d11bae374492d84a486c30e2c2e985d1071e0e4c1c68d5721821294280925b1b890d1e1318dae859b0b34326924d068d0d4604d8d310cb10d1e166864d059f47846d782631add0b36167864d03ca4784035817d0ba20b3414e822b068e0d4492c8da3247a01ac0298d710dae076c89a4351868e0b34326817d0ba2079414e822b0532437413b82cf23c204842ed85d30bb211ec60684bb1b66140433d8d2e868f0b34326817d0ba20b3c03580530ba60cb4243922d068e368c27281db094a026c2539048868f43743708d9e859b19341a382cd06c20d446d84361a3c2483c1319256859b01ac02982cf0c9a07941a39207013619643b486e723c204842e985d10ab60d846198d631b6636a483482cd1b550d1e167864d23c20484035817d00a6174c2e884830ab648e404d86590ed21b9c3908d631b6636c41a384a524b636aa390c64d23c205f42e985d1241e129492d826316ad1b86196817d00a6174c2e884a5094e486a241c2cf0c9a07948f0805b024201ac02985d30ab648e404d86590ed21b9c1b08d631b660d1c6d580771b490d8632e87450e4219348f081210dc217cc24182630956347a167c64d03ca47840be85d1059e0a7486e822b06c217bc6068da28daf014c36b8d36981b01ac0298d6103b6026c32d87570cde338c8f991d68bdf0ea46c84361859e19340be85d103ca0a7411591e100d6014c19683451b4648b41b083a3090e076c04d865b0eae1b6c33785ee868f0b1c1a345ef862e004c163810d19e1121e32690dd248d) (q (ReplayFast.packedGroup 6 0x15e42c184e5025600cc1ad83a3080913968e48345067602640298d171a0a34048b4839d018e139493082d31a1a0cac9318631001a0622272c0990746235468943458ba641a404c817d00a60e948e2926100660b4c8558d0d1a0a343c892803f0656031c032863f0ece195c04d838f1a250b3e1a284e523c219342e9807302fa04ac07380d5068e473c90c82cf00a617bc6e28cf1198635ac089806d0ca6026c90883fb1ba5194e02990f48bdf0d1427291e10c9a174c039817d0256039c06a8347239e4864029806f0bde026c893839707320fec6ee45ef8132110c8f0867100a6196c3ab866f0bde148c37045ef8cb61d5c3378053121113961a38345228217bc2e9807302fa04ac07391cf194a0d148a08347059e17bc04c84430ca6139434c8399067e1b5a272d1b500de174c039817d0256039c06a91cf00a6026c32d87570cde22e4037805309c922e60298cdf1966324c6a046539866494c60645ef8132345c3268d051a2234040378399018e01d404c80530136196c3ab869d19a208c42f78186859f0d141a382cf23c2473c90c864d0ba601cc0be812b01ce035418891270132110c029865300de026c32d87570cde19c445c8523121348dc66748b980a61b8691b8cb08ce3303c67d465380a635ac6788cc300da044c87b44e19b0235742918d88859f0d1c1a291410ca6174c039817d0256039c06a80310b0a15e412591cf0622449c2e882cf245612942078413229a242419691c11bb6355403784e0859f02dc0d682ce8ca70c4489380991a2e3444680806f0132341406384e0868b22e492c834711721b8448d807302fa473c2e9812b01ce32dc0f780d52392014c3298d3f19b232b46a8806d0226042433887450cba0d1404d46539172174c0be8653068e1b8448d8073239e04ac07391c907f632721a2c5850af2092c1a38099088617742ec833f0689194e1a388b90dc2246c039817d0ba604ac0128033192e353c27a8652992f0d1c45c86e1123601cc0be91cf0ba604ac01280e7196e07bc01991c9192e32743298c9f02be01b402984df21fe453c1cb86a119ee332c3918231022644ea65bd1c90ba2155c27a8d4f193b33bc64e8cbe992f32c464e8cdc9237472404c8d111a1e0fec04c8d0f21a2340c221806f1a0a031c0298d15227a468221ac435085a40d2370c8b924b222e43708347239e174c039817d0256039c2c285792392092c48d81ef192e32966a88c9f99e2330c64ec2310226439264bc2c7072a01bc8e485d300e605f409580e701aa014c04d86570cb2196c3b387690eae18fc312866f0d3a0d5c64b8cd9246e32b264bc5d300e605f409580e701aa014c0af80170076329411890cc86af174c039817d0256039c6588cdd06ae34fa48dc5d300e605f40958033003a17442ab850f0a0e48ac252840708260c2c8a6918312111b8645c80991a220d1c04c8d0501321b840f78d03072a01bc0e980c70886014c8d046e1858e026422185d30ba2155c2878d13065a412c19e89948dbf487c8ff8d5c86af044c8b943478132110c0be80530ba6156c1a38d0b19ce36cc039812b236600cc0738cbb02260d5c03681db0a4636ac834835b1b520e2c8c28daf065a32da1abc347059a078c6b143478ab605f42ed85d3068e1b7c8f081e516ae193403b835706b6491492e46df868e02640be85d30dbe1b8403b906906b6343c019812a8dc31b7c2ad9141068e0264221817d0b0a15e448d8b570496078c3709253192e148c1fd8dc4992f30cc6b546e183c6026422185d1181a30cc31486e11aa233c42f98231033a081c5074c338ba601cc0be812b01ce035404c844300a601bc1cc85231a7e32c466e81130462041c33887450cba026c0628d1e981b174c039817d0256039c06a80531aea3774619806d242219c43a2865d181a026a48dc09902fa343c326805d249d1b7e2ad9141068e02640be80530ba6246c19d807706b600d401982bf2156345c6809169073a0c7c36f87230d42474c04c8053229e340a48dc3470ba617440be922b094a156c8a08099088616142bc8c9716ae092c0f18413081e46148a68c9d12120cb48e085231add24262e889090506246a64ec17d229a0264221805319f635d46ad8d3b046247e264bc311224e02640298d171a02344427382c7063e1b7c0ad87230d420622606c0c51a752d5e2ee85db0ba62d5a326c09924610d1e2ad83470c9a478490c80b123c230342e980ab02fa04ac01880d5071643cc115918519ea35bc0369128990f33748ee8d1e981b0264689464d81320d1c32680b70156156c0be85d3228248ac689812b0062035407381ad22f64614167464d816e02ac04c844302fa174c8be83a31a2637440958523006206b46b74347871602dc05880ab0ab605f402985d3019219341a38c8723c24864606812b006203540738197192e0cec834862919de32fc0368113013643cc32d822b227d325e27e83ac990f19342ad9141190d0d1e05b80ab0132110c91983fb07460d1c2918dc4990f03241c580b7015605f402985d3181a04ac01880d501ce06b4167833b20d218a46a78cef197e01b4118811322590b3e1c580990886014c167806d0136196c3ab866f1866148c6a88cf11926330a619c05319f6333c6498d5a859f0e2c05b80ab00a60b3c69f8cdd00de08c404d9131232d3036064838b016e) (ReplayFast.packedGroup 6 0x19e602d90f28ce3174435d466f80ea41c20d2c07503490d4e03b8352811f01c4047419580b606521aac07706a90d6603b8358832f016c0cb419980b606620d6c0750359069e03a81a6835301d40d441ab80ea06aa305c5d10c1518262e886088c0b174430246038ba2180a303c5d10c0d113e2e9844e88a3174c22844538ba6114a226c5d308990c9602e832489bb166c26e43f58b3a0fd222ac5d308a9098619d82608cd702648c74667813231f232ec09918f1196e04c8c748cb302646374657813231aa329c09918cd193604c8c548c870264628462f81323132314c0991885188e04c8c3e8be3026461c45dd8c2217aa2edd1df00c1160e32187570d520812292c0c722e5148613881c4827715642f54139827617a409c448383a6032c15081fe886b015c11891d6857712941e78452856b0aec2f182b4868b3f141188f5e84c3026c2c285790906098404d875d0871098613085790b0a091a166c6c90dd909862ee85db059a098404d81e70ba20ab414c814901420d5c037809918a231e462a839703ae057c10981af034210d435142618bba176c1668260867f1d9c33c42618132160a04dc09b087105f600b862f0d41026e04c8c63013231bc1a2809b23c217642ee82b904c2026462c911b18863134150817d187e035c08880991886015485a417d8132315462c8c310bba174c2e8812d01ce30e40e390ab036646fc50b814714461484292817d18f1026e04c8c63013231bc13083450b0a15e412585d90bba0ae4390811f08860cfc03791c906ae026462c911b189a0a8404d86570ece1a1488182548bdf035c0888106868b098408f8443068a478404c8c6f0b0731542ad852318f910e604c8c5e868b0b3c13085850af2092c1a2435780aa015c66c4345823e110c03980990ba617446288c6f189a310c02b81dd00de08c42ad8c7d0732148c62a91b50872078c0d681af187200c405f8043033e42ac19e8147163217cc63c4261868a478413092310b0647846858cfd1a06076468280cb054234141ab8d0f00b207cc8f08d03224a06c427b91a28b0709841a291e10ab648c2280c1f309cb016c27b819684c30b3c1a291e104c110d63b486590256026a1abc3a90a010d1621a8d0100ae344403783451a16472468285dd0bb20ae467e80cb06ae345c1cc809b0cae1d9c352921686af342c68084430b0a15e4272833f06ad139603780cb00ae0a8486581af09ca340c2a0c075206513960ce8442886b10d416744e183de155a040c1b9010110d61a290c5068a098403a81ef035206bc33d91c900d60d8404c8c51189a446c02b82a121950d8604c8c5886b7197404d435784961b9a1a2c345068f02646234345859e17742ed82cd04c10b3e04c8c62859b10e409f42618132098c62a419fa3d601fa0bec5f104c210d2095c099189a033463a41098e8a199a04cc19f230a02642728109033e461404c817d0ba207c414e822b05320a7c8f080770ba60b34095836116ae03541d28c8703b6368a166c17d021246141ab8099833e01dc0be85d3059a0264095803306b602dc1c583a5090e0d1a04cc19f059a174c83481090132014c2c085791a02343c68281d1068a368c282839d09ce47ec3f0919e833f461408482cf03e2478427085d30a8201cc0be812b01aa04242e8829d04560a6414f80990886067c64345418132110c0cf8d0289c30424167817d0ba207c414e823d053217742ec84e1057a0d862e9807302fa04ac06a8031021217440f8829d04560a6414f91e100b6014c5ab914d190e02941c5806d21de026c1b08cd489c30424167817d06af17440f8829d047a026468442cf821216142bc82cf06ae473c241d1d5222247da1abc0c5013233f2167c10902fa174c2c285790ba20b3c0e68299053a0a7c115835700e604ac123803101aa0ab40d68483190d0d5e084817d0ba2073414c80991a0207448de8d04859f04240be85d3059e01cc0958031228e0d5c16681090132110c02985831b4613841ce83990a8218a40ce91608b070d5c1c585d3059e01cc0be812b01aa042416685d103ea155c14c829d053e08ac6439065072a43b46784357859e04241a381ed06ae01b40378d6a86af026422182cd02120b3c1a381ed03ea13846d180530136195c3b3863f06ae148c3118d50868f174c039817d02560354018810900a6174414c829d035a0a7c115914d190e01b404d86570cb61d9c3ab86850cde05440838cd4859f0b3404c8d051a223404167838d1a250b3e04c8d1100de04240be80530ba2026c8cf865b0c9a340c3ab81f50d3a45ac14e42cd9b7a042604c817d00a6174c1a382cf1a1601cc09591cf006200cc06a80e7021236ac834835b06b236a405b838b074a0d7416681ad247201b42c1809a821302641678ce71a16174c039817d0256039c65d811301aa00940188347239e110c03781091a9247846b186df0a4636cc0f985ef00a60d8404d45ef87160e542808da886c3014c32d87570cde489c0834109868e0b3c04c8ce71a16174c039817d0256039c65d8113239e45cc31f87670cd603540298108859f0d1c167836109cb1394862458380a6195c32d87670eae1bcc33785830d5a33d22c1c32d077113961d2925886c30d1c8e485d3059e41a403b833b013205f427283611a1e353c063812b01ce3272272c347059e174c834807702fa))))) (q (q (q (ReplayFast.packedGroup 6 0x14d4426511388fa10f2888c07700e644261e78452a20709cc15b50ff80e201cc239813ea1fb09c410682bc9b030f046c086ac9ba7374c1f050f78bd20af287ac5910b8543ce3b285c0a1df07ac0b38196a1db438c08350e9809a023a873c9b513460bac4c950b18a6a14fc85850e18a6a06743b5918104cd43762ef85d902df05b40b7858ca1b701b40e7847ea1a3015c0ad862099930b4466450cd87320b1c273831ea18b0d54924846b1ab5430603783970da542fe06881bf011d42f62d385f68ef31de43ac5031a062170285cc36506be3aba80ac2eb067a405285bc591218e4092682cd05062d42d61d486028c6b0e3c1968635063942860f38212a11b06cc3ae8524a0e31c8436f506781920e34824506580ea07b405c505b83e20652829c0d701ba3a82826c0ed2151412e31286408ebb1d74320504980aa43da822c4cb0b761632353c1b90d4e01fa6eec3a11bb93c1678283fb1e0140d689a810aa06705140f682929acb117c6b284ae8d9f1acc367501b8506428280cc479011a050a7afc1e705393be630c85ea9de311bc2f54dd78b32375a6eec2d90649376e391873e861f02340e54305860a00841874dd78c2a17aa6eac04d06fa0b4c1834dd38e161b7a6e8c75b211d34fe2988d3e9b9b1af439884d90ad20f826e5c3c907e9372613e826a9b8b0bf41fa4dc18a6a1dac364852a9b7b16f42024db1842e0a0411a4daf8d761c6c2964dab85fa13726d4c489089d369636086b32139368e30d85ea9b3f16f41224d91825e17aa6c4c727095d361e23e843e9b0b1c2c3b185c08e2701ac0378d2f07821c4c6c0c70707c535fe2b6826c9af714d42964d7583da0a626b7c75b0b8135a630e85ea9acb1c9c39486bd0e0a0f8c2b285c09ac704041fa4d618992131c01b4d5d87c603cc0a14d5b879e113a6abc207242934be22d8d2e9aab155405c4d51a2f20a926a7c71b0d7535263b58219230209b26a0c21904d934fe037806d1a6934ee3898d378e0a170269ac4c10a5934be1e084409a4b07b48db460b8b6a182a644c47920ea09cc6444d2181ba10dc0044d1f8bd20e0268ac46b08a5344e646924905a6413218cc3190c6b18d40324d0d8082015405f807b0bde192e891864a9a1711cc0a14d09807e0cac18c8d058c6a018a67ecef909ce3bc224bc49719f70f3c2264cf78542176a67ac231020d33c61e78467091211323bac1b10ee933be01e806499d733ac1c8839b203133ae80f838f20350b760e185ea85b70b7416d858c99cf11c41c04435846210d48758186868b0d147f64ce385ae0c1a66fc10319bb11dc09f4cd984ea084a66ac7250e2610ea668c5530c05333e1e0843a9997056c65490e1030d332619a832499870e443694cbf856217aa65dc55d0bd532de1568292989b075c0af806d00ae45648cd8c4c99671c94658c4590d5932b63098604994b05241494c9f88ea17aa64ec5cf085132160a48c84992f09d40e44c9385ae0c2a643c4630bad32160fa9052867f0cfc0914c7d8432099a63cc90900c10abe157825e98eb18042ab4909921218fa637c22b04ad31ae3228c678d16054a631c6d321f9317e8c491f50245316607b87690cc530e661c829298ab180414a4c51835e023a626c18704560a4a623c2652069310e8c88064987f0b441924c3983ea180a61ac5b50c0530ce020807a98630b4419a830a981f41748c44c0d8c0207d414d4b578e1e10ea48dc4a708512426891923491ab0b4418548b98c9e1dee89991888eef438c0304775839e05748ba81a08ee7175c36882a485af0b5c16a858c8ee3018487186988edf0e4c1dc476d8c2216d424786028ed3448c8c447678dbe1c8425747518182010c0dc87508ebf1a6c3aed16f00f51d5e34f905d02191d5608a8698849316f41254241848215fc124475381ba0432004c06f00111d460349138833f01a40cf474d80ae32123a5c1df216d1d2602e905a82430e54090463180b218c23a3c39124051d1623d90e68e83074c90b473b83ba30d239cc06923b51cd60fc90c48e6701a4912472d81324112395c0a322310196029806480c3014c030406380a6018a0c3c057030d01fe034807e834301b40d0412380d6048a18cc059063101ee034807a868701bc1a1431780b20c5a18fc059063d0c7602c831c831b015c0c6418980ae06220c5c0570315043602a810c82170154085434180de0d0203ec06900f908a62cb822887cb16541f243e98b2a0fa21f3c59507cd0f8e2ca83e287c316541f044d98b261362392c75f0ea119de3af86768e471d7c39946d78ede1b5a377c76f0ddd1a4e3ab86928da71d9c90246218ece1882368c6d30da11b1e36986c68d6f1b4c35b47218e5a1caa38bc72d0e2d1c2e396870a8dcb1cb4372471b8e961d02380c74b0e711bc63a586f08dc71d2c37146ff8e961cd2350c77b0d411b263bd873a88cb1b2423243c58d920f1237ec6c90e911bb636487248dcf1b2437e46e18e461d1a34bc7230d2d18ce3a286328d171d1434546258ed2189236ac7690da91a463b486908baf1ddc2eb46df8eea175a36bc76d0bad1aee3b985d68d5b1dc42eb456f8eaa15ba351c7530add1a863a6856e88cb1c6c23243c58e020f12319c6ff0789005e31980168c5718ac00b46258c4a005a310c621002d176e06280530bb51a760f681ac8d330374083c055020d) (ReplayFast.packedGroup 6 0xc2c2cd8307213e017402d91d51cee395c71184790bd6475c74087890b7a092c2c58404a3af02bc05682a985520a628ead18700520064185859b060e427c05880af015a129423585eb23aa09cc14c51d58852043c8ea805b00a2393470c878b1cda46fc1189034a3ab02c405684a507ee10a40148019060e046c8e984491baa04e28e9c46b1a2a04c41c251cf815e02b48e74deba13e37aa8e7c2a905351e26028823103ba1e2481a509f816202b42e885d3094a19726f5c3ef1bd6427c8c391c9881a097a35ac6b50b8d37ae194832d1cde0fcc6f54e738c3a41ca6f5c3b1076a3bfc02d8e4d237e38646ff80d723811e2e034806f0f1637ac1be8e72a38341242068784a37f077c0e88e790ab639828dec5cf004a006420c87a91dfe45c41968329217639ba18cd1b31ce1005600a80050631109e2138102a377040c77f51b780ba46dc8dcc32d065e3cc28dbc05d1c0738141948e02820b041431351b3865a0cbc7fa51ad8c7e440418b51a981ea0fa23e0c2310f81468e654863f030a1b4a8d0c45f07c134261608d08a33f017470e8e2509ce1f7a8ccc7bd01ea1f3a8c3d187021e102c2e78f0ba32a3bfe77f8f0b1bfe044470c4f0b9c7a3bfe7858115022e3bfa785cf0b02263d1a3abc7570319465e71081111c11465601280190205463e71182311d01461e20c8794a30b0a0484582a30da21e0a80cc2752031460e439879f029e215a8bec0d7209145ee08a81171e0545e623b8479060d45d623685eaa2e7450484e517180ba3d7473881151f5145ae7b08e75022a3eaa36ec5e70391001e32286dd065a0c5c0038062a2d3438c085516183a21d32318c6310311457e2c3858b02e1455e07680e90279452e2368142a28f056c0ef8188a28b0ea41924cd18c1e334263ac0a5014631d289cc37d222f0b4c1a950618b6e1812223c44721511bae1a185470dc21baa75fc05508fd365e1e882e10b193606235834b092d236e06e811118bd22fe0a788bd9aa2171a45ac275027e342c459c0e72151226e1d282e106a9226635d871b0a4d00b602d8197005a02e2449c75b0e6213622d9c54d0b66180a446c3c7110b16f42c648018a6e200243ac61f20c121c6176886d89821362428c5bd082e207a426c5650ace451241fc473097520f62db82892271207e1e7844d1bba1012400c2eb09b11ff629390d30be90de635d86f106f11fe622c847d08751fd613a808d038d094e8988023a052008c12987ee8ce316cc338438384ee18121a2c45f0b2a086c14190e084a7094c038802f00360d14205883d082a0e0c18387f5113621d4456888b08b60f0417483e11dd61c0c387843b06ca3fda3fac2530c3210541a2840b005e006c1c18307107a09cc2cc914b0ffa1fe440f87fb111a1fd444447f98ff221c440087f587821fd23fec7fd10da226444288010766116425787271b2e1b5a400d03b21fd1fd622f859500e201cc36f870b027203cc1f14345907a213423c847708ae09cc12986190b5e11ec41f87f50a1a0d14301855b05790d1605480a700ee0a741a288511126200445e9117113222cc2ca90b091270cf4445847d1125214645f88b508fa236a426c2730c3216648a585ea908f01dc039884588da1142421c8431d8a0d7c75f484386ca0dac7b6438388f20e0a41fc0a9005a06521c1c07700e220fc19c8382907f01dc038802f0036144418583868feb008c129885120521fd4422883d88da44423fac40b0fe9201683884b08feb1fd44218273108e00bc00d8415107a201423c883f060e207e1d982e91fed20162ca8459109a01c4039814101e63602011d14b100a207c0114c8988e24532011d029108e3224011456f8ade1c2c1f0502380e200ac00d80730206050240fc8052296207c644c47704e6457a40fc023204502ae23c83848047086c2c880ab0152029c011807100e609cc09f81391912115c23680f3103e08a435b85d721ff14ec44650238b2201c4039884d04e6408c421845f0dbe1c2c09f813908da03cc8a3502384e63376038807319b920163fa90230ffa1694139902922ae2012811c7f508ee1644038807304e6050407990230fe61ad63ad86b12139094e12987ef0d6a44c487f515f8b3a35a28add0f3045143fe3fa85a504e640a487f88050ffa455e22f85c10eb61af40388073027e04e423680f3229220028a8c5331015453e10b8228a1ff01c40398477028203fc12d502984e643fa35ac2530d6a1fba3eec591050640a23dfc7bf02ee1f728a6c07700e20e128a5c0a9014e01dc2e8829d0135223629a888c8d6b09cc05580a9014e008c038807304b604e409f8c8901e603fc22b846d103e427435a86b70e16452c44291491111452e2c8914a903f164440d881f104a14ec6c0425384a609cc66f514b8a76175a8a4c3c107c5451e1f183c1108914ae0ce852aa27f01dc0398469227d3f6623086ac9eab067419e8f551fb13eee07981389eab3d541188fbaa28b0f8c8a1c22922831adc3864cdf80e200ac00d807319be04e289fc3c908a544f60388073027d44ee01c8060a273184c303513184e244be0388075039144ae29a819d04da14a4893c71b0d85446635d86ff09b1445e45e82831089353e6a7852888ab01dc03983cf09321152416c7f30a6a20b231dc5a50c7543ce35b90f2a22b0b1c825463b846a170431d8764909b)) (q (ReplayFast.packedGroup 6 0x74402891e908fe458431290d909d2138c06f80e1030e1a8408287590b821ec234dc05b1caa074471080ad00a2009404b8315072a0624749869b0c4a0374719844921510d460c08327230e0d443c9827b023635941958dc5199e3db26e2d18704f63eca6b2c11b1aca01747da4d9184e6097a6b2c05d1ede333e08a879498f309c46b44c0d897e1362458c1dd24191e4e0c0805d1e6e060402d8f171e06461c3c98f1f0f0e1fac2e3855b0ec63cfc390839d03be44842594793807a3cf48c38793053e1fac2e387630e4212cc8bd85da8f27016c78b81d1018e056c78180ad1e1e45ec8878ca9241a08ac31f8f2f220e30340c484e71e7d0d460c08f27064e461c1a8810f22e20cac21483f30c5b3d6c08a8fa686a3461c1a8862c876b3fec1d8c32b1fed0d462068181230e1fac6b287ce83030c9c84f918700ba00a40128019004e0ed40c083511b1e39c47ae8ffd23660ec479283f308520c2c08783fd07ee136c2c68ca90c7e448c3c9810a87630d44079811d030201741a88e711eba044c3ca435186a20cbc0c08327230e01741d888b104f630ee7b481151f6123462cd85ea91630ec41a88181100e045c08a8f04900f01747a481131e191b6644985c687630d44197818107620ed4193805d0052006436c8795081a201c18588b0900f201c197805d116346dc7b480d71f62218691a905d10b319146544807a13e017402d88071e9e3e6478a803b01ae31e2403c4db0b3601740128027100e3dc41fe83f71952163431f88591ece08e4112485980a207743c386d2900f134440381af195218fc32091230d224624001801102f5201e403884b8c7e32a2403c05d00a2009c89191890216002c06b82310da63cb40eb81a51e311e4e11582248f1b0f1c23a8dc48db3461c079811b0c5b1ec42e3875b0d6242743cc41c38386084a28cc23103ba40d21a8c18100ba3a3c28c83b1076a0d44087811b1c0a017470e80d700b6394405780ad2092077c0ee81d11d2239f47328601055a0a6228cc05d00de01ac7458e3108921c0a1a8c05d0302390c0c0805d1c3a461c193842900b639441d883b3076a0d4470280d7022247040ef81d11d22156c732435180ba31a484f83f307e20d443d0814f1ce621621a8d09f230e0e2402d805d1ca238746348135025a17ac718861d0ab201ac06e82591d2208ac0ef9128855302341c4427b82360fcc2144181876a0ecc1d8832d030218742ac855d064e178430782a90c5a0d4428c827a86a310ac02d80511cae3964725844903aa0d447294519879e10ac3c684490a32389436c8e1e8f1b02bc056805d1d3a101427385bd0b720a6c8c7884a8a3310ac8c3802900321464206830706160e14283879309ce02343c6479380a239ac74b81d106a301bc163835106811466215918708520fcc28c8e491c8a1b6616390cd0db20d0228cc4ad0a321e743d887b30f1f171c3ac90270dd709f484b4519829e044443088631876383470385a103be139c16386eb0a32170a13dc329065a0ec41d983b5230e39bc743827b089210341c087a110b2053c720462d864e0ed41d8832d065206042f085e30c1e15642ae82a90856427c8c380b1015a016c6ad82bb0c5a393c70d8e891c5e077c458462d885601443c783f30f26201c0ef88d11bea383c06c806b0c5923464588e271bee035c08891c09163014403580dd0c59201e7128e371c1a236c724479380b6384c7148dfb11b638e23c7c05b0052006418584291baa141c08781cb0f1a1e3c7098e291cb2392c03581d521f11e3e8cf84e71cd637cc71b81d100d243e23c6c8d1113e234c403859508be171c29a90c6855302c4056805b00a200a42528e571d3a077c3818e3500d619848f89249219a3a520c0c329065a0ec41d983b5230e02c40568025030239bc743827b055212943c685ed1c36016c727805100d61cec73d86011d12077c92142a998ca3a1c70d805b1c9e427c05780ad079211a41fa84990f1e38bc39d8e7b055217aa3c7cc651b2109ee194832d1c360c9c214810f023639048db80d7231219b4698827b0856236c71784491d060b1c1a0427b9c36016c72780b1015a0094252827b0f1b42a4717427b80d61cec87c8e7b03be18047444181865a0ec41d983b5064e461c02d8deb0852043c74081811c9a39dc70c878b237e126438190f91c5906066f58327230e0ed41d983b1065a3a042da8429021e00a400c830b0a0e136c2cd909f00b6046c71183f70932163410a870304f606046fd8df51bee1e3439d90f91c02077c3008e0c84f7016c71c8e111c4e1e3439d90f91c7e077c3008e48830308540148019064e0c2c2838329065a0ec41da805b095a0604709878d008a056c70780d904f6077c0e88e250ab6385a381c0ad004a42a213dc05123d2198431291f106261e3a0c0c32700b6014406b91890cea44cc8f8878f0626060413d915900d201bc6f38dd51ca509ee02280d7231244cc344905d042a02b402d8051004a0254315815d0f9e09ec46d90a91c5109ee1e083e10e0646040a8827b04cd060606b918920ba08543c6818120911e3e44f88d3063e171c16387590e1e333c458418180a20c4c0c080450c551e36037806b0f261e343c78d2f09c613a42ca83c120f1388e02d80510c06395c7118e0b0ab6035c734918903a21e1c89a4e81a30e10a408780290032) (q (ReplayFast.packedGroup 6 0x70e057809f038536e608b90c2987702bc04f82b30425218602e80e11c86218474684a700ba387406b8111231244cc34480cd02a5218602e8e1d01c2390c06b8111231244cc3448e8d019a054c0c0c4ab03011ca602080bf00f911be2f6829a862b00a400c846f0629188e2c383f482c711d408cc3c707e9038608c816300ba38140b181191b72218408d85cf064e30ec070847b00ba1ca421483ed080a15e43114e2f80ba390472383291c8538b61948e549c1b37c41948dec9c0f398c1948e668e5304640b1805d0e5238167388e6f065239d26fcce1b1be70ca4710472982c604643948db9a36e3822430c025003216744308c3c8787031465f422f88f20fd208cc3c3065e08bc04c816300ba3fec79b8e0b02313316118910e997f04546e24c3b87e2231e23984288233173c08d80250032046408147a98b6a1eca1e1c22f02c6038402e8ff51e621ea47d8805d1fea403c1c88f3102363da408a83c28f530174807811b1ed2333c25581150f511e4e37187b10f131d842e346239ce616f412c43c3894e104420387b10f46171c3ad86bd07ca0f0c1e083b5a31212043768674845f0cb4195816300ba3ccc117811b076908be070847b065a0cac1cd8163064e017402d8ff71eda36e47e785cf1be610a41f684050b7a16d47d98051018a04543c287b10f1238343d94163864e00a400c8163060e103400c83270052058c11785cf060e0fac070847b00ba10142de825a82c708bc01280191876058a271c05b1caa033471c41838da20a8a0b1c1630c460384271839b045e0c9c119805b1c12173c7818f17198a1e4c75a837f06fa3cec16382dd1e3e01bc0e880c700a238948ac810f00be454c06f831f0022060c89442dd815e027c15982130aba0b723c9c623064e08cc1ae8039017a1e4c78f8479118e0ace1598cbe918f016c78b80af013e0144109855b035e3cfc0ef819e8f2702f401c805b1e2e014403f43bb84ea23420b1c4e3065a03841ae839b0f26058c05880511bf203341dd86f30e3a430436984811c0e01a421591391bbd1e4e271832d01c212ac6fc44e381c201743c98f3709c612ac78644e380ba381446383911e023c3408a8e2d09c61e448904e2d80ba3c047028115118e0324028835d1c5a3ac41be8f352182212a716c05d1c0a231c1c880c900a201a433086e70775316e0ad8186918f016c02e8f1503a2077c78e855b1e711e4e3c9822e8f17067481046398c72171a39dc05d0bfb161c2bd8404845f017411783f3090b37fc792832d1e4d08be070805b00a21cec1cd822f1cea3d847e3916b1f5600f406280610c7e4404891810b246a002c00991a3063d08be070873b064e00647178025065a37fc71e80cd095608bc2098102845f10e470c802900320c1c1ae878b18b6016c726839b046601442fe85eb232a04bc08784191c5a146446080dd045e462485986750dda12122fece1918b6016c72680510b9610a4460810f045e146473c90b31cda17f4463473b81c201747fd8fa90956017473891710e763ea2717c327005200648bc4e298b16389e2bf84049c4b031c0e88e238da6412431f800300c1383611790b29c17371c1978db49bef057c3a64dc598d601826c8c1d722c51de63bc908e862b11c4183407f83a2056c0dc819f00fe0c543278c71a336062225ccdfb06c112ce879914e846700a400c859d0b360c2a070c0e1046637142598e991cee0ca408d8c711d0d12ce11984b301c23714057809f00b612dc25c8df706523644087811b083a10e47268e1918ba38f42f5812f1c5a037470581d703ba074472d8e6d1cc206f415582129c170ca4737832700520064183835d0f16033470c838f209136466c88c711cdd36460128019217636423dac7b50c99364670086530bd6173c6c84e01804a00642ce81029bf702c402d802924c2098613086589bef038411984b30e5239d21b5ce9306d637c26e2c0e1096637141194df588b645226e2c05d1ce21ca608d8df281c312cc11980e1080e0cbc172805d004a006443083b481c308cc07087290e7637126f9c407232937ae879909c9b8b017466787931acb3eac1968fa8999f3ec41968fb298e30fcc8ca479387e61e4a61dc3f310c3046c08147938236465239dc0c509d11ca60128019021e42ec02e8729065a30ea394cf6d022a3eca381c50706151b9613a88028d37159c11446778eb61ac48a74233846601747028f3701923c040708f0d022a13a66358ca889c746dc193802900320c1c20e8794896703843eb423381c21f5c119832d1e7a122478187031e1e3c1c062917b01ba2182165c703027108ce0708e0b00b637ec6fa8c3d1bfe188c3eb848f091212dc25c8df91c1203341c781630e0617ac6fb806b01ba1cec8948e010456473a0b1c05b1bf6077c0e88e0d0ab637f20b0c16302c21a82117c4e703be45648a9831f00260b2c1649129046608bc1a8c5c10d421d62070c4a703020d4470484a7213e461c1a8832700ba03846348e71023610a408cc3f11ce6097a070c3510302461c07084b30e521c1433b811909c6046c71e44e38b8e1ec2070c35101c104162e383310dca1d8a070c1811d3239d46398327213e461c13d811b1d0a10a4160804907e203840828e6708ff15742f582b104bd0416710805b1caa056c63880cb0d36037a070c06900d637c40968e3281bf) (ReplayFast.packedGroup 6 0x38402081110302033434b407f82b64582020c1b5065a0c9c119817f01c219a4020862f1bca173c1bf82dd1c76033c03f837d1c8a01bc16381b5065a016c71c80cf0cd2173c624838f02fe0384022815b01bd01fe02d8e3903a2027c01480190612023c26881af008a056c0bd868f0d26441c354818703fe08ac14f8258808306d40bf80e101ae19a4020807f05960fbc1938029003218bc2e7831f03860c2218fc07907090b2e07081b50cd205fc03f83ef018601041968327046602c402d802924c20b2c1ae8e390b9e11fc71d81d10d4d0b2e19380290162498407081b50cd205fc03f83ef0082035c00c83090816070e2688069065a0c9c119805b1c7211fc71d815b03a206e40bd868f220e4344189818880ff030c0208079065a0c9c11980b100b601440148019060e0d740e1926106f60c7c71c82cb0bc632ec03f8e3a85970dec07984bb09120b2a18fc3271939070e193802900320c1c23c831e82ff0c9c0148019038645e440181c302fe01e4193840d063f00a400c8385060d05fe0da80e10cd224240e1880302fe016c18f84e31c72060402d8e39021e1a5a18fc413036a038433489090386200c0bf838f063e043c06b805108321884066818123121e4446091330a32412434481d102ae1bf631b85c68c430c9c1c7823301ae39146f2806f06fe0b7471d80cf03a241220bfc10f01ae0c9c02d80510052006437e806900823a4c72a8e47072a0b1c05f88b906ba0c1c1ec80f722fa198c891862102fe17ba6e2d07109691bf618f83270466391c6f8837f0dfa0b7473346fd9d260e54037805b1caa043c37e480383860c9c01480191006336620683069007070c01480b124c20dec4018327038608cc33482b3015e027c66c8cba90071e1c0e1837d06ba24240da80e11006391c71d8de5071e033c020805b1c72074402881b9033d200e0e1837d06ba242408780e101ae06d402d8dc51be2379c6f4838f1005371608780e11173035c45c872898df15d42b884048dfb035c40141c18382069a237c479070d0c7e05780ad234a026a0e1c1b51212043c07081c3015e009c18f806d035a397a18fce85008e0b0470580d700a237143369188838706d448481c31c0e38bc065810f01c2060434b42b1845640ca0e1c9090cd206d40708e2f0b9e0c7c6fd85e70bd20ac40e18c3b18de383218fc1b512120384334855b1c5a0e7470584e71c5e37ec08780d700320c7c7428c65019a060465d846f00da01a43c88e5d1bda11c485f446f83be02bc0568051225a198411582310dfa39ec2a582ad08dd0c7e0da890901c2156c716839d1c16139c08780d70582462482f831e9c5b3a6c1948e889c17016c7168e4e9c0b09d461d4dc582b6189234bc0d70d2d24260da80e10cd2043c6e289090bb531be0d78c6e8bb70c9c195832d100e035c02e8ccf0bb6381476e45db80b63e6c01d809900a2056c2ed837d05ba3edc7d1806f058e412c2924e05817a32a43b4c7690c7d371607081b5065a0cac01d810f01ae0c9c02e805b00a200a400c8dc5199e3e6c1f7837f060e3b741bd8069017a32a40ad91151f6d371648480e090c31af41f04807846636ea401c1d1019641223bdc60f0bd519a607080f31dfe19a473a80e11c32035c71e80cd03021a5e3bd868902a519a640380c500ba35922edc09f00520064184808f0bb613440d786690d2e05ea1bfc02900320dfc401480781c200ec403806090b3401c7ff85231fa9201e070863f224606d41968f610ccb035c8c445db805200642ed830685cf06e403d411988ee04620dac86101c201740da8fa910b23e84173866500ba34b432b82dd0f9a11cc3eb83b31f69199602e8d2d0cae11e416e42e780ba3d2406b805b1f3203cc403803b064e014401480191db201a405e8dc50c9e01f41ae8ca902b61904312866505ce03dc7d883d9060d371602e8ed9017a03cc40391911951216607081b510c201747a480d701e6201c02d8f990a4a19043488665007603dc1ec8fb500b601747cc8327015e00a400c8027065e333c18584d102b605ec0d781b1034e3e7a0dac1b510c2038408b805d00b621647e88f6f1fce32fe06b8e0490b321840708117018a00ec0c08dc48bb70f6407b41b590c20314070803b00ba38cc0c081b5197e3d720dace330302218419781b501c2045c062832700a238dc2ed82ad02a61a2489985ef0456095412b84252379060625381808bb706d44308e33065e03841938e3701ae045c062803b0bb60f6407b810910b1176e19380e110c238cc19781b51c6a38dc06b85db053e045c062805d0cae03cc057809f00a200a400c82130ab6157480c83071c16402480985eb03ba08c41c98473225a06043c84e3580ba195c193805b005200646a68e351f9938de02e8657005200646768f691c6b45e465d45db822e00ec2ed4e3390c2038402e8f6f1c63045c484d0c301ae2422702c9090a49200e1f78306836b21840708117036a129c062803b1b8906d60da886101c20f0c08b80c5007602bc056805d00b63f447b78f950bb61dc414f822b04620a4c80641b580ba04c40da8ef3078706043eb41b581c204c40da886100760f0c0c0805b00ba3f44057809f004e09d413981a71fb6200c1098fe69007045c062803b211906d602e8f6f1d820604057805d004e09d40d38803036a3d4a637cc6f1a19)))) (q (q (ReplayFast.packedGroup 6 0xd52740c95f12ca258429f90bc9ce32c648128c149cd70f047064e69808221ca730c4c10a62226272fc2a10be6219272ec5d10b6a16326b1c03324910bfe23a82ff1ac539661388d029caf1cfc391886c95b716442c98ada98b309e462c4e538c1a224a725c041110121fe020887e9c93010442b4e458502316243dc04110f5390e2c88597105d39060188033035a02dc9244dfb816602d46fd4e3f828a0a6271cc11f1a8138de0198021020538d62cd808d04ea11e42f58e338aba072a717c0f3045138b617d82a89c4303d41144e1f81ea171269ac5311a6938566ae85c69c2716a414085f69abb11e43ad86bd1ab9384630986029c1f16e42824e0d8986168c1a84c498986169c6244e0b84fa423c83d8c7c8e6f41fc697470b8e161cda703d09d212a423a702c3a503de37ea334c53d0cd137ee0d68035249122362e0875b0d621af44464d378b4234dc39f46b38eb6171a34dc6d70d5a1d6c359869b0b8137e66cb92489be3173c71e4d3b898636ba3fcc3c10ff2168469d4de987a616326f3c3c11a5e41f41f04de584ee1de26f0c3d31b79361e6e6875a9aa30f4c0784d4b8c3612ea68bc5710bd5344601380af0359343e10581ca9a07166477c4d01a0da171a624cc49197f130c29f852e995b139c067807e8cef19dc8124c9d8e361dfc2fb4c599aa24092628cf211e5617cc7944c498e4a1cfa61dc5910b2a2b02484c20d06fd230618083889173015481a48158082205245ac04110d5224e2d68606911b0f8c2b6822890e316842e14861a18e171a403c5a10b4a2a0a401c4b91ce51e4e23988b48f2316a480d40078192001a3c2c0cf040918d60648634886b077421a412181920482040c04301011d7629888708e8f1674446474188b2361a39cc0cd0e8d1cce06587408e5700e439c437b871a0dea173c14705cd0aa623c82a88e27187487e47038502422a376c45b0e2517be02a85ee8dcb02f4399467581a21caa32cc06b0ba601bc68890691a1e01b468191e11a02471468b85810af219d225cc027015e06b401280ad21564494314834701ba017432b80290ba602c49248659072a12e402d864303a2174404d911b231a0a72337c6130cdd03be0a380ee830313cc0c046e38a7645422d9c60f0b651a9e30690808d27139c00a468f80d601b46a0467589ce14143f0466f85124182334c27720c118c60f28198801f352c000800f1a09189e2da8cac8c43003c18b45db8b16091a292d0e300c5146608b803b19ed120e0d88482802b005431844b78756052430084a488ff12646ad444785de0bb44c8431f80720c7a077c0ef088d0fbe0ad81dd030d0f0e1e4844e833f030c1c9819e876b133401b40df8b42037a1bfc61d0abd0dee161835f06810dd627a91448663059c337431f817a1d74030431381de112c85442e78746112425242dd88e609d46d1423384e606d630982b6830315ec2b985810b0e428c0f2819682ff14dc26c40e18b4612fc44985c0808f11841ba4041808206d40238e11065a3d2a023c181008219a40da80e101e605fc17381c105ce0c9c119837f008d08ce193832b0466045c062832d0c52016c02880471ea20df416e8f731eae01bc1ca81d1223a1492173c327065608cc08b80c5065a00ec314809f00b600a400c80471ea20c1c18483ef09a232ec7ab815b195219048b7869105ce05ec6288ec4838311e40a1417f808205fc1e18e20830301040da818105ca0cac6fc41818cd205fc02081b501c20c4c7088e1b1c42010402d8e130cd206d4070838f019a01140ad831f1c2e07440c08de104ea07020c0c18103721b9218fc5e90bce18a470243138bd2179c31480f300760cb47a5917b018a32a431f864122de0c4c7ab82dd18763b140d7807a8627441c02d8f5102b607440c4831305ce3b140988f4300d6036486843158c7e0b2e8839146846708cc67441c18382027c02880190262023c707837d01b2387c1638626838302bc013806d00d238540e08de082ff03842098795080e4662023cdf906560cb47b64041836a017402080470656333c18a8669036a011c195832d0082173c193880700b63f3c0708113013205fc65f82cb1fca405c25b847e862b19a402385cf01c2044c01d817f06f50b2e25380e1008e044c0da832b02fe035c1cd9189080e19d420887a30dda1ec424081ff0b8d011e0708041008e0444717416186523a62023c04102fe19a40708327008e32740798118820b11dc1fa404782fe011c20887b0808f05fc02080e101ae06d420387a30b8e1d6c35e804706520e3c27184a70f4a12241da8e86808f05fc2e387610dc61d6407084070f4616443c280d7036a016c02883310582011c1ee81050f66168472a8161181e18aa082c17f080e1e8c17687ad0082123c39d84dc808305fc33480e105ca01042e782cb02221ec408286690b9e05fc07082cb0222035c193803b063e129c16580c501c219a42e7817f0222035c8c491330d12055c14f825e85970c9c0148019062a1c0c33485cf02fe038402082cb05ca14643c983308a33038401d840701c219a40bf80410596173c1bdc32706f50c5633485cf00820b940bf81b501c20c9c16587b10f5e168c2e087610dc60cc401d837b062a176a271c45b07820f821bdc0d7063f10a41ec8c588597044c72341ff8eb6070e22d83c110c1037e84985f48083) (ReplayFast.packedGroup 6 0x2c765ad847d16c903ae5d980ea960b2c5c5828b0f15ee421c58e40eb81be48bc5b240e981d203ac2c6523b8446090a91cc4631a9148de8548138a46711b422642e387a20b8a918c55b038948be5a18b5b169e421c59a522da45a48bc06f8aa515822ad48438acca45f2a9c5678ab7210e2b0a916cad701be2b627eac3fd0b193e3e7f88f8f04c63f52915ca8d150a2a2c5438a8908fa421a90dc5a316e1368e2398da2a33302e404187929f470f5c22741c78106071a798cf311f450d268288d13069241527b6c2ed1e853da61e0845b2331386e7b68e1b065a3da2565c4c110012ace565921b156548a655b845d159d489e02087f6a43f066c90f4015865a0052912c32d001d487e19d852c8a4f1304293521da22a170290dc45d0b8548660f3829aa42f0a04151520f85de483a90ac48f0b6546668cc876aa427484c22d845d1779484e5f38463178d484623d8d4aa41f0bb45c1520d85de4832304c4930c1148361768b7aa417184441f520788fa12c2902c4c30a51480e30e82b89627116c58947e588fa1f92841c2f52105435e8d290d6a403187483b82bca3ff0e4c0ed835aa3f347e452650c188ba43021dac4cb0769425e2c991fe8fcb18743ac9027212e09dc3f251ff8a7221c28fdc45f136147e652c83c10b2227ec1a88a0ea3ef117c2c98860a3eb0f041a851f38c1e181a8f6c60f0c091e2637f8788a0c3183c8304e579cae475a1a8c5a506a145062988a54949314e42988a4887cf45041f34b5796ae1cba78fcf1f17e147ae4d3845d137d479e04581c09c43085c71051e382ee25325f4c45f08b22fa28efc4bf0e9d2e661d98b98a3bb117c7cd4c9d993a475a8edc53f1439475e2608528a3ab117c22c8ab8a39f0bb42714a3da1121b3e3678228947328e451e51c5827a04fc8e0c04b020546fe07a8f18a37b14f423d8f068c4f07bc31351b78b2221c28d2c3a3191910b62168d36a3470cec1728380a33f141c5fc51998e1e10f2402c14f1009421e17483b3210e138a8a1c0f5228637d26e2c3b31b8940b619e902d087e15a48cac47b0a4e14f4783518f88da375a8c6c2e91ba545f60fe81fb06b545e623c8dd6a2e3118422f8aa8a2c71b5c3be85faa2c30e8c1aa5151823e04f2879c0f51be9434684a8870946f1c4451b506f849a367a6c4c47b0c0d2f060a782a697672f045d9437387820ba41d9837309c60cf435e90f31b111bc61e0833d06e70ba41d983e106e61bc43844bdf8b4a2f7a6c2c47b0b652c0e581853b0a66282a581cb030a6a27fa5efcd8509c52f4e83785c0946728cc29d8533149128ce5dd8535146527de5e990d113ed2ed61e0902c97672ed4230845917652ed65da845d17bd070e0e19094a22715946e95095a12a14cc29a8a34946f0f0488948c1918214cc29a8a3691832f3429d8a5e8c7311e404588c087cb18e41f2513588be116c6025125980a0f045f74f0d88b62d4a56acad515b22b5c78680de8f3f01043cf511d810a37541d680b89bcf116c6f351158b4216942d18b26a1fb131c26e50f395c211f456550df991a434e1d183a51e0d434629d8ab2a19b01bc83350c788ba28da861c0f721be054a860c76b0e1e40b285fc59b0ef542ee17e909f85a60d52520d09f0a6614d4520509f94e614ec5ed509ba13614cc29a8a3ea13729c429d8bd8a12b295429d8bc49c5f0efc2b68e2e885b423c4388759204e10b479550938a7621c2717ce2f07e942362d28e8a94d70384535508185a60d62783c60d1e0d41fe0798162a0fb168c87a501d8a6e1b7a80bc53721e93a6680b901d06563a6283cc53901c141c62308459178541b60bb8942a0bf16ec266858ca0af05dc4a5504b8b22218281ac61d107d1a6e2c8869aa037406c22c8461179140c658d84591629406e5e8845d180d404e1d984aea01f403c59d845d16a5403e22c846116713ffe5e5845d18013fd60bb89409fb714d45284a1b8a62286a498c40d12613ede14090251c8a1d64254902721153ece60d846117ad2ee65f1845d17713ec629f8f0121a642f27d1cbe908ba2efa7d0c5330a622eda7cfc2e106b12c1e583845916113e6e521845914893e662cb86d68c6f18dc2e04f718b46170a7b3c53d03f2157a7abc531206221b27a9c5390dad3d460bb89389e9f11e484d4f4988b6118c5e14f43a0ae21b279fc45b08c62aaa79ec1950a090f8e07a83e29e77132426e4f398a6e0bbc6e94f3585da0f82798c45b08c62f2269bcd371e013cbe2d18e8a9e5714fc2d385f49e530f046e94351842e0d426e6c2ef1b992b1622d845f15892f0622d846308be2f0278fc45b08be301a78ec0f51119286e29a8a1a9e33450c1f44f178a6214d44f94a7f8b4629fa78ac5a11d1537160a78dc49d3716ec1234dd38b2a374a54bce9b152d27d64fa89fa9e1b2b6429f8ad29e0f16b430148998a7a2262782c2e11dba0d52781c53d0abd28e62988a389dbb02dc0528edc9e03130c29f852697a714d429989ea8e471ab4391817e947b2f4c29c853714792f4e533853b17a528e629a853314713be6079888c9de715f42274edd84263a4276ccd170a090b861708ec585a61372760c4dd0a260c1a74ec1f903892236426888c9d3714fc5484e978a6614c45e54e958a6614c45ea4e939b9a3742748c3a50abd3a3629b80e09d17165c2e14d3b8a6634ea744c2d90742)) (q (ReplayFast.packedGroup 6 0x30b404784791b560bdc6568d4b075632142ab81f31a2200dc0b8822119b1344620983fd04be48ec66cc93712961f744a64cada28a0134616808f08f214f466c80b7016a0eac14c809b0bd604c409a84511a220b9465681990b7a428c1df8c23143335242d080df0b8242cc3ad86bd1b5e09f450c4dafa3ba11f41f08a429a9329c453689f914c2292c26185a70432165c8ee856e9a23451431a8cac99b345140268c2d011e11e42ab80b303e607d404d85eb026204d415d8cada44e01340388cad006e457c713817095cf2c645738a14997729d45398a6f098647e2656cde104ae314608e8428985b028c0528556968b136c00a804d0352028c0f7808f1b56157c2f1861b035202dc664859b0352028c0f681ef016e02cc0d583311689308e53a8a7313f629bc10c8c1f8b2238325a2c04d011e11e40188b4516ce42a4214810f23560eb45ccd24f073e39dc4a64b67879e48ca5a2c09b094a0f3c1fe816e918f298423e8a568f8b0c1c1688dbc8f03088c01b46ef80821f2a31ac1f3032d1466853809a89c33e447eb82631fe50dde2fa85fb0b4e09f45b7436380ae38920d1c7810e42409c23084af07660d8c5c785950ed5011e5a2921b16ed00560468275009a0b9403880790b36138400a833b1bba3754169847721760d6405880b7016a0e2c1d185d307920a642278da30bd6047c0968129006e15740e2819b21de05bc2cf840d04be33140238e770a323142023c1a30b821d6c35f86ef0e7a3f7c0238c23183e130c299852c808f11841bb8046834730bc5ee8c2d184a2b8c261853308c2165c6d7415184be10e200ac1a302a2005413a84770b36097c21c8cba879b053c2308634834709d40e28d1121de066c0a882f908ee0054026808d09c201c42cd84db0f8a02dc0d181ed064a0f3401b809b07e6455c3a3825f0b1a0ff466286cb200a31441c88f628f8b09d40e2855f0f8a17640d6816d21de1d1c1e3829504ba231c86e4b6185062bc2463c3f307fe0ff462883ad200a0e4446385f3195a01bc7f648c7a49e39e40898f648f8b06b42ec816d03361d1c365d24d0d8248b231ac3b309690eb67e48ffd0c6a401a0a8c015009a023413a859b060e00d446380eb038a10a40d68da303da026a075c2070aba065c13085ea802b103413a8015038a081c0fc804d011a13842cd8307006a065c2ae82611b4617ac099846d08ae0134046830705aa0b44014808300e203ac23d83ad179202e2075c2e5021e2e643658b1d01d648ac84787790eb61d8c0f086bf0e422d7425784b10d1e0e4c06681510d0a1f143694b5d96c614fc5b046cb97321e3c13e82a30d9a1b2c35e902716b90056026808d002a02dc0d6803519b12b5656a8a9301be086454a4a9384322a4a5a2cb77168a2d9c5ba87078b22118429985c285af09f42fc91cd04d5005620690ef037e066c026808d09c209d4172859b060e41ac01a82d105aa06b405981cd03da026c6d1855f0bc2352400a84532466047c23d83fd05ae08543838ad497f3037c3bc8283164b2bbc29f8aec95ab2a5c5b98a9516ca2dbc5a185971e56118429990ac952f423c592875a95272a5c5494707833609be10a826f15aa48f47058c1d0a7e3082137c26f22e2117c2308e0b177909be3c7827d04de1b0436387070f062d762fc85650b4e0f845fc4b258d7e09b200ad0a9094a2c947388dbd04ae2d7480285f3073e00547f54e7181d646ac7384b25964a3f82802d0050be63fba592cdbd164a095c2f9839f1fd63fbc00acfdd1f7e00547364fe19b7a46ac5928e719f923ff431ac4e70c69005627380149a9302340cd80791ce2114c919811f08f62b625e8c3b306f12b6656c8bd117e3117c2308bbe97a33f845e885c7185e2ffc5ee8ae30a6616546a44bd18eb61d8c35f86ef0e423f7c257837786ee0ecc2998bae95b3308c5f88bd115b214cc2ca92389fc33f846178bff17ba2b8c2998ff18b2a117c6a44fe18b22171c3ad87630d7e1c847ef8461095e0d8c1d98d49154d3f7e6a08ab69ce312940ff8dbd1ce1005606380149ce32ecc588875b243a39c46178bb117fe2f7461286f18a661bc27b1ce770a3339e47f08ff30a323eba73bc5f31fd63fbc7ee8fbf1cda3e9406681d509ce0052662cf631f923f7c73b8ff1198a3eb2927cfcb1cf23d947f08ff3018e22c2656c5f31fd63fbc7ee8cad1f7d4936382921d13c5492e8108d41150548fe13e88bea4630fcc09e44e184ea48c42cd81ef09c206b405a83a5006a35d404d923f060d17164f189bd13ba271c4b288f901ea168c2e252478b7a0f4c111858ca47f11dc09d522da47e263a58ecbb3163a2d92809cad7159a11f49164c078b7a091a5e4c14b1b7a0a525cccb990b8e2ec460a8bff17ba421c6124b998eb61d8c35e87211732138c5c88bbf20262fc25cccc0717922e642575245811a02aa5aecb2516b948be2cb8d48964b2c642fb877d0d7e48bc8108b0e8bef384c2fb85a7164948be35f86bd09c6408458b45f784fa17da58cc27d21652c4635f86bd1632138c8108b109633408458c4b1d963a48ba5aec0eb163a2b965728ae7a11e1d6c35e84e30fba2b9a0ffcb7716e22d445ae81ff2131490e13e826689d303342745241844a0b5a007c059001d48fe810897aa007013c08146359cee3ff4801803d0c692b963ee8ae4a47b09f413391cd0bf5) (q (ReplayFast.packedGroup 6 0x37c0138c2d0aae023c05781f303ea0bdc5738257075a0a0c4bc402788e600540d78d4b0756013403881ab03de009c0ff423f802a06bc0a5861b0abe11cc026859b1a960eac28c84db00e2392c11f8c2d0aae023c64281f305ee2b9c12b83ad10af25ec13c898e847f392c2398015035e01346a583ab00e206ac0f781ff806a101c1838085092202e20ddcac309c62b3a0a5c4db002a06bc172807902963754169837d21d2029443992610376095c0ff885703fe066c206823f11ee273c4b1898d133e26b42cb853b14e311846e2423fa11e1d6c35f823f12ce25441418c7c847f4084705894e837706bc5e4414b802a0b9403c814b052a095c0dd82fd03fe08fc42bc3ad0d970a0c13e8966847f00540dd82fd035e43a405181a883ff27444b289a1135e165c29d823e8377052c12b8295002a0b940dd81ff075a0fde1fb827d0cfa2bc45b2834516e50fde537847b0be62d9c1fb43ad9fa606c47ee41ff83fe2cac5ff8b7715c6309461782790b2a117c10b90e083ff10a40d78257009a0b941d6830708f207fc884812d023907fe88a85c10eb616445f481ff0b8606dc58843ada22a17043ad859105ee29044de89d108be1b5a0ddc14b04ae0a5426d801505ca066c36583ad12f226ec4e789630506165422f8c7d1fba1b1c0dd85d6875b06bc0d5816d006a095c877819b0d960a5404d859b075a2d9c1e78fd4875b0a541fb853d035202cc05b8325094a0eb41cf8e7687ef2c64572414b829601c40268015035e0bf4874809f09b60be4439809b16890f9610c90e086ef0f24919423f88c22f420a5c4db002a06bc02682e500e2166c42b805b06622e64183878108f2052c13b823d047e2b640f8858d1c7e0a641df80b50292155c228855f0bc604f40798a9707ca308c5fd8bef06ee2f9a1f2c77907ca2d4c5f1847d1365052e04d80150296215a0c7c5a104fa382c0d88636829701c4026805b035e2e643c0830709b60b942cd85bd14e2163401b83bf07ee0f3c1fc818f095e052c611919f17f62fbc5608be70b4e130c29a8597043232ca611d13517cb374c29a89de8cfb09f45a7414b85ca01c42e3875b0d7e1af43888b530a7a44740a5811f18461de45f289b309c619f41354be588fa46845f1cbe50a7e2f8a611c5f3184609f45ae4c23a056308a5a9c5c70eb61af485980df195a26cc271827d16a532b623e8c23a34209f45a344af97d2308c61784af17fd308e2c885c718461d6a5f4cbe91e3d308e35e83e10dae14d45fe4b99806a0bdc0cb80a321d1215e42b8015035e2b640268873011e0bdc26d80710b361f148678ae695b31764853855e952f2a5c2e389e2952f1d6c35e89bd09c6271a439c0a301420a6242bc26f00291f1645a8e4b1c86010442b887910e621ec22f827d216112be29a8dd284df0134038824904de0bdc377878084df08542c581af009a0b9403c90e90f8a0284052847b094a11b4229811f095e2164506826f15a928360ce89de90b3164406f878f16ba2a5c0db887108c225fa257c47b05ca2b640fb8183033a2eba0fbc19d185d060e2e387630e4227445f884af076626ba00ac015009a07dc068808f06fa084c0f2826103c607a405b80b3015e0bdc17e847903f20b94038859b09b615742f5813110b2352c573847b19e232ec0c18a21230a2832573c78102e200dc538c5bd1bd12166192837d08f20aec228804d05ca01c45cc803702e2088412b8cbb030629c45308a5706ef11f442c418389c2423c573876506ee17cc0c14b99973210a25fcc5911cd507de00a81f71baa0df487480a521752f26874809f009a01c45a2c7810e8d138627080de94df1e3c5fc4a6da22a170a3c0c2210f0128662ac85190bd507de656855f0bc6186c0fb47fd9bc242443a341f7995a00545a284db0b3629b46d582f70abe17640fb44e18f1e0dda0fbd227009a0b9403884290ffa2d9c0fb811f025a13841df811d04ae16f42c680ed212113866118a191a920ddc2d085c10eb61afc35e827d0ef209a46d7821913e107de5b38429021e11e4913804d00e246ac0fb832507f20ffc05b80b50716163414c8f8f14de08842708cbb0be640147ee8fed1fa63e2c7ac81cf019e01bc87c4a6f806e035411184e1197617cc8028fdd1fda39b47e98f59039e43320fbc479085246ac5b3810f244e0134172807114de44745cc803703ee0a540f88221180d07de0e681f7031e32ec7c7900507222f242f98fd71eca400473c8f9100da03748334bc99fba39b47f580cf00a648925ccc0f907a6389c0784a6f827a2f2407983bf184635241f28e0713d91ff603883fd07ee16343fe812d01da047401b822104ad1ff623d84791a2a46ac5cc82bb016e0a64537803704461ff25ccc47b0292455c01b8a6f84421ff627087fd197529b6656801509b6166c87480a50abe33242ec85e114da43a405180a105320fcc1f5813d14de48cc854803122ae065c2c6859f17324724662894308fa25025ccca751482406c87a4a6f88f624e44a5878f129929b687480a301420a64026830720d600d416a819714da48cc854813d20d64714087827b1732068a536c47b0347298c0d187fd86ee1e3c538853f14d90dde8ed8a1e8347037c5388a3f14da0ddc530909b0986169c0d187fc94c7298c53a8a6f14822fc483e4cad802a489c5a284db009a01c42cd853d0ab2) (ReplayFast.packedGroup 6 0x50c039856f01ce46bc027809b04070b4c01b40eb88f211b422b801504e619d4283861d07ee0adc13b808b95aa09ec56a80eb118221c46108a6101162b5a075cad51432426c075820307ca0dca045d125179e3074602819d0432022a1fbc01507ee09cc33a846d08f22b5422b827b948221845ff827b18490fde1fb868c86e72b0455a8acd06e62a9250cc77908fa4342463c01f006a3b02346c01504e619d423c8ad508ae141c50c845708da11e43468ad5118e21c408f8a3313ee3be409c4a19890e273a463cad50d1a423c438875b146628dc84a468d95aa03ac3468203159a0f961f28c108d1b1a3423e828316091a361418b168ceb08340e54519872e33aa13dcc2f17622f743788c1481170cf46244015802a1874139859b011611dc2f585810ba613746d5804d1f3e026c13d847704e60ab41b087b50a3215bc918427b8e2619d4047412b825608b2101d09b01d611f48b385670b4e4384615408b802a09cc283820308da11cc23c813704f6013418380350a32022a343c6bf18f9022e04590e884f7141c26e84c70992146413d8c508a33187410681c50d3a0ae213dc35908ae06ac13d82ad0c3a157c14b81f5016a0a741fbc24d085109ee25e861d057206042148ad5049a09ec28c83f714e914665208a6c84f72b5413d8519139d03ae51f8a571496231c0754519937614644ef427b90e228cc84a827b13ed121e460887084f747d458142038a0e1874139829f00e2166c2f58581097210e426e8dd501360ab41b0862f2236286409e83470c52037413d84a702aa1a1c34691050d56048c39687b5035e020c0e28203190a43bc24347b5a19e1ed250ccdd5013643c42b7906b011a06ac3da456f806a00c42e990a921e202d4930809a81170344616837e802b022c00a847700e213742c384c709920fd408080fb0dde00da2acc5590ab628642f58e9124c103ae8438a3081172b54045847301d60054283859b09ba12f42c08589098e368c0988aa715ca2b9c577909b24262c442b7876b204e09f42fc85a713b515be9098ad516862d6c59a8a9516de2d3c17482190b4e0f042b74b118c362c3e23d883e95e3295429f8a5295df352c23d841314de1de412f82771b3d2b9e68f90551a952b966a590550702278c5208f3110c22b562cb8c3a8bfb423c3b286d105461d6481381b10bf92a9e2c384731b5117160f88196852f07d42ab41f79526068a045c0150a0e03ac3e282970b8a01c426e84c9011607da3e2c7c5244d07de0fb857b0b0e11b440f846d08f6458422981a3023e2a9c549cad510b206745b9485981be2a4c42c4aa78f1e426c50689bb12c63fc44e741f78af6161c0388e4b03ee022e0458037025216242c3842901f203c20fbc46d03ee0d541d1881e83ef298c236844d08a611ec08f8aa71482309457181f717e248ba553c183004d0496092813c83ef07dc53a45fd9c163a022d4c5a91b610eb613c8b2a852f03ac2838ae7052e12bc23c83ac895f2ecc58e85a1095e068c87a85f78a7625fa14bcae7002a137426485c501d6141c5778297075b005426e85c50a0e15ec5724297802a141c07585c509ba15ec2c38aa7002a141c07585c509ba13245738aef0b1217dc2af85e3052e21cc047804b0bfa38fc09e429795e2162414b83ac8bfb028c05985fc95e3029405a85fd811e007402590a902790eb619285fc852f06ac23d81a304fa0eb412f8257235609240a38297032d17de5d985f695df15ec2c485870bc2115c23c8aef154f0344553821295df157c2fbc53d0c6a2bbc05b80b5053217da577c53d0aae07d42fbcb192136404c2cb876b204e09242fb4ae7802a13742e280eb0a0e15ec56c847915cb161c1c08ddd20aa101256ccbe91482412c4f14acf84fa0a92295c46d211e29bc3ad847b0d7e48cc227833b023e14ac8d88b248a57423c3ad873d0fba2c0c577852b13f9242e29a8d36916b399c7f2832b1fcd21ee6b28e3c81d700542cd827501d6368c2c084dc81d7242c26485c50112023403880eb07ae00dc725887b116a2054020887f10ce39a4299845f1e2903ae04685c512160d64264857b0b0e022413a85070b362b3c0e280eb026e04cc2c4858700e22b94573887f15b12b9e2c4858715ce392456c4ae78b12161c3c7847b0e762b62572c0711c962b660788036959f06b4553c0b3016e1294192840487af11b41eb4a9788f61e3a485c01509b90f5e1eb812912162a068b08452921711b4919844f06aa04a482c45c5802a43f22e1c127089d15867488c8c8a3327144cf86f1135913a64cf89cf076626b2257c98508fa260a00ac50700290fde5958c2f17ba3d5460a426f8b761e042c6423f84fa2d82013cb91175e2eac5d08aa708be14d47978bb0802b00540d7804d00e2166c26d802703f203442ae808f042611e41be82fd05ee02bc05980b703c607940f382610bd604c409a823f1a9611ec5738257082633c42e28a6f131a461413e8a81161e242c07a8f20847f0aec22882e503fe0fdc137823f04ae28347e943f784de10a411f825714de043c7f78e6d1f4a12ac274423f85ca09bc1fb41ff97d212bc2b0856503fe2ffc1e08c1483ff171c2e1875b0a6a1af45fe84e31825052e13c819d1651009e0a5861b004e375474890ba804f00540d7814b0c36157c29e847309b60134038859b0a32352c23d83ab047e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48a4430419f833e11744e3419f9e5e2772045c0eb004e186c782808b2136252c678819f04fa26b44ed89df138a0cf47d8419f96e62a545b78b4316b606742cb853f067a11746e0408b81d6009c30d8f05011600540cf8cf1090e1fe44bf8983067a262a0cfd08f0eb61afc2d0859109c211ec1bb819f0b22287450b8a1f142614cc216408b804e186c075808b1e0a33c2045c2bb01d600540ff808b07ed07fe56a82e1090e07fa170c5a10b821d6c35f8ad505c2067e13e90b3033e27dc4fa8ab285c3285450882e914250aee07582bb1296022e909808b13190aee01380eb002a186c7828cf10b42164415d89f710e22acc79f8bb9085a2ae215dc5a10b821d94368859105c20aec0ff42e18b4217043ad86bd0d7e0b840cfce070432067c4fe43f7949628fc1748a3085c328542718a16857709f4705820383620a8a0ffc2031302118c4bf402783fe12bc00a802707120aea013c1ff004e0bf415dc9e3129a26bc4e885910a76118443041ff8a0e009c257801503fe0bf41c441ff81d60fdc0ff802701d612bc8478759204e0aec89f83c907ea03ec08082e10a560ddc23d86ea8a571bbc2fe42e18c7212bc0ff802701d60aec1e483f5020203ec89f85d30dde19f41708e8922c200dc29584c90ff919f61e4837708a611ec08f8a928c7312bc0ff802701d60aec1e483f5020203ec89f86ef09c211ec1bb85fd85c23cec01b41ff81d607fc1fbc94b131a273c04584611359022e4b185970432022a0ffc02701d612bc0ff82bb07920ddc229847b023e1e3c42c893885770aec24383f68ab306c463e448784fa17f21fbc59109c209f48598af108fa431c24342bb8b22403c49c82038bee21c20ffc0eb004e12bc00a90bb06e63a442f183f3028507de29e847b0bf5068e0808142808f066c63e4027804e278c02384af002a0e2401380eb05ca252c4e781a30377117c4dd41a3931a2b54045856d17ca19f45fd90b1233d022e4ef827d21c1011e01389e3008e009c0758507095e022c0d1858703fe13720d1c1a321362b540dd876b230248cc229847b023e07dc5068dc883ff03ac0138507008e022c257859b09b6174c84d8ad503761dac8c083cf16ce442423d83fd023e16340fb821513f906ee0dd8bef08c22ef20ddc45f08c62f3a0d1c8c10345011e1708359095e45842838559002a03ac2578acd074a0dcc2af85e309b6011c0a1419f823e3eea023c4dd009e011a0a5c0770405011e7628ec0804f12bc00a8027070a141c07585c70eb61ac435e8711004e067c0dd873d0d7e1f1402384af002a0cec15d814b03fd0b9e22f89bc82970b8403b8639052a095c51b898f029648b20ffca4d1446427410c80f501e6240c52b8d5b10a2047c507827904d106ee257801503760e1c17281ff07ed06ee257801506760e2417281bb03fe047c346419f85ce2a5c0cf46398ba6166c1c4863909b62b620cfc90b16ce242c28384af033e156626e857b103d067e013890b0a0e377417084af108e174c17380eb0f8a011c00a859b0602136c0cf8ad9052a095c13e8a36833f067c2f1855f0a7a2c620cfc5d306ba156456c84e1052a095c802827d0b8e1d9436890b305463ba47f581d5008601640cf490b804e12bc00a890b070927f613e82689217009c02384af002a0b8492480b51d22178c09f8345a152039c0e042e7804e12bc00a838501d6141c19d834508f60b9a1a2c7f909c10b9e2838ddd002a03ac257802705ce171c3ad83cf1ab6047c6de86bf06891fe64c5890b13110d163fc898b130a26041a289668ff346c44fe42e785ce0cec1c247b586c21ed404d42e7930a26043fc8982804f03ac283808b05ce009c17380eb01162b94075850705ce12bc0459109023e23040fb42e781d6022c02384af002a0b845668e910bc645841738aa709ba132482c814301fa10a2173c2e7060d06ee0dd8fbb21390fde52684e314b10b9e0278142830702740548212808f141c02384af002a060c1c242bb95be2b844fd84c3033a35ea0c1c0eb06e60b84930924900ee1f140c1804714de07e425780150b36171c1c486390eb61d9426d86b10d7e1b441518a6d05762b6431842bba49201dc15d82e7027203cc1fb803702e20854110822904f22a0a1fbc0f908510aee55382bb006e047c0b8822104f2492c0a58a0e85772a9c227915f006d060e0c185d307ee011a0c1c2bb008f011c0758373159a141c0458ae5004f298c0138b6708f6060a572c78f118311ec5b343f7857603ac25780150b36141c2ad8385071218e417084db131e377403b8e4911820fdc56cc78111092a9e0948fa294df078c0d44885879e22121fbca6f04ae18c480283f709562d743ee8ae887ef21ec7d48faf1f2e139c59842bb81d60dcc257801507ee0e12023c0eb06e62864257808b0ba62b3402382bb08a1011e0758507008e2a9c0454acd85c20d521b9c0b706e52a9e08f81f708f62a9c1e792331d1236f2553c3cf0a55022e5d9808a94db423c3b286d123a1295e1738138946f3f740dc8ee8943302cc87d48c190e64282257c47701d611cc23c846d08ae022e2838ad9095e09f4045468d949a34bc52c4373814a084a075c0150c3a03ac239837281d70054075861d08ee0dca1fbc2e124910dce2cd827306e50f960a290a881d7187413980150b3603ac1b9c5eb0b02137413dc4b9027e) (ReplayFast.packedGroup 6 0x8642444ae58cfe048a053c0a9014e008c1494ae184ea07fa56dc0350066089256cc47704e6224a2eec5d10bb92ace24c8c34954f0bbc4364a97a3b21b92549ccf319da33a40648d088dbb01d403886dd004529be06480c71b0529b683689c8878b16744d94017858a0f1400b4a6386fa0c3252bc4bf2231292e0648188948314c47a14a3789423342506c59b0b3a23524fac0b9028e21ba32ac5e50bce19523c2c0cf0f0927762dd824a91bb1014204914491a708640ce826c914f09e481082a303363a72451c59d04ea421244fc0f30d690e0e29e8382912b16d4251860691030ba423185371d251d4602987508b9b031c44042af8b9a0aba440c0cb019e391a3a8c05500b23872150c2a103a61d4243fc59d0ba611a42f5487d81ae430a43cc45b07821304177817f067a2d5a43bc2830436099a437c5e70bca04f2435cb7105062bb2349c39d0d25219e0f781ac90c7184c257860690a7275482b8962909f148c43e484181ba048a41dc273027d20ce0b781a6905f00e40314815867611321e1c21b04d10d661e183591bf9203e036806b1d911e160ea90c90f0901f601a80332481010e021807c8f83059c0f58194846f015402b82368f5b119c245844e8f5307cc0cc447f88d211fa1a8c59706a11e761c683b88beb168c29f85f48e53174c8c746238e36188a325c271041a480a2dcc49916cd12d6613853717b1109e16180490c5509fe029827e883f13f466443fd8e52192c2f743c3822e045477e42a7909e1b3214dc46907850966144825a82c709dc6c440b189ba1eb2057c461202d02b60128019083e109a014c0290b5e16f42dc85b510fe234c204882e8053058c01280190b7e00a4056879d1c9216f42048259237502b60b18029082e3922014c3fd0fae010401480ad016202bc20b886e81631e9423e87a8815b16f42cf87d70b821d9436885bf02c6016c087814f211209647cb87c11e8d00a6236859f0fae02b42e0875b0d7e0ff423d857d089e047c014814f016209e48e140b1808216f441d84170f3500a61fe87d7015a0104014845f016216f44208409107502c61fe87d7015a00a422f80411c8a16d44408409114d02be2da88668053167c3eb85c10eca1b4415387630e4212d40678051054a074c1c8857d08f61d6c35f868f089a01040588029045a0d741aa40ad8b7e058c2de8815015a16d441940ad901e1f5c05780ad0bda0a0414d84170f3209640a78fa4906f118436b43fd82c616f42da83fd106e1e4443143fd8b7a0ff42da886b04f209f4429486b80821de4433c41711010ff62de816310ce01042df80250032096477f810307fa10248c143fd87fa3eb2433c86702c61e743bc82810b7a1e6a433c5bf02c616f412c88671dfe1ea2433c5b501e6167c2e0875b0d624274419484f8d7e470a3fbc11f23611f9623b907282c71f940b185af081221fa0b1c7e50b7201040b1840910f1058e2de87e5109e01042cf84091076085c43587f702c603cc8ad47f78fca16bc2da8e430082102444087d70ae212e4433846121261fdc138861d121217ac29e846901be21be23e886e90d716d420485af0ae221ac0148019002a0c22435c2e5008212e417e847510ee038429c8c790fed213e20488148fcb16d42dc85bd0b5e1f94469882f905e228c012801910fe105c3d8810301ea213c46e80af015a017402d829d213a0a0c3578f131e5a409c27390bc8fcb1ef43eb85bd00821f9441d8841082e117c78e879a8fcb167c3eb85c10eb601042d78e430b6a16e42de8217113e09cc4ee88950fca105c43580150782477c43b47e58eb61af43f288a721e61eca44ac59f0b821d6c3588041112a21bc20b87a501ea42724eec2730ae212e42368d68913f17043ad86b10082227c43c84171c421eba4c7c5b500ba0f3c24c84049273016c2bdc5890af6091a485c2190d41240e35882190d421b5c22b8e2e8c47231c0cd81c487df188c26e417d82b605f41f7478583aa1e12332c1110cc9146623d851888df023423745278a62149a463c53123ad224e2e890be90db14c4436408181820202438c0bf186518e6306863890b311b455347fd8b2e2b6a3fcc05522591a7e1cb8d2083130cbc01f8062800b1a7c3228061000a0622003c115000e0cb482e92350026000c68247c580d643e2367c5931ea51a362398611091e12ea33ec45d0d5918e62d6860303ea224a2fec495097514ae2a98d5489c30d2c22644c989263342257c28d051602e2244c6cf159d121e0418d0e870f01c403b8386885b162c6cf408b81162ce42318b46804f11b401343d788b63ca21acc1170222385a170c46d07ad0aee1398d0a83871d6c0e18a3284f7052414c4027a466114c24b8147017100560138275002a09ec15d82fd05c10aee283802704ea0054170802704ea09ec00a847705f2166c71981c9039617ac87785d306b2098213dc015004e09ec15d43d7a2220f5c01b43ad875a2dda13dc47904ea166c0e582e10aba09ec2f543f78992231a15dc015004e09d415d82e18392072c26e8207099206b215dc02704ea005415d803503fd0aee0138275002a0c1c00f81ff8392072c10381ac833f06746e440eb9e7e2ae422e8aa88117116c22e8b36804f141c013861b095e03ac00a808b20a23b7468984891a95022e013808b1482186c0758f0513c633c42c889af033e)) (q (ReplayFast.packedGroup 6 0x62401a838b082e0c920c5c5710aee083401589f5162e046c122810f188231cc03d805b041e31a41c7818900f6179c8f081c88313033403881bf025a314c622806d01ba1a643fc913303b61a2463d8153190a12ac63b407b8056313c03d802b0b3208340d7818904be310461b8d0d023630f203dc07b031300ac2b88577041a091c4fa407b80f606fc2ad834300561664106825f021e31046298c7300da03341c988b880f7156c63d802b8b32083403d81bf0316097c12b810f045600ac11e8189018a156c0d08ccb0687075c0ef8d72834303140298d3d0342354c6ac806d20ba47fa0d0ccd70bde1d54655812d19fd06260c5820d0b32095c015823d0456097c087807b037e347468c81d719960324699402b83161664106825f0056334c08d8ca701ae349c1a182570456043c2ad8d330df234e41c9830c80570d0c036818b0b32083412f810f00f600f402980c5005633940ec855b19e633e41c991592322018c0c48327065a33a45068cec805703141a1815d041a16640c5825f0236043c03d81af005632e40ec806d00a6156c6638ccd072647a48ac9165232206840c48523197a0b2c660402b818a0d0c0ae806d0aee15c410685990316095c12f824b00b608ac087807b00e200f4029802b0b36035c2f7866d20ba189432282bf00c60c9c28b855b032213f401b804d075e36b46ec8dc7073a0c321d7c189065a36d21a1c5770ae208342cc818b04ae097c125811b0456043c03d81bf007a166c66d8caf1a3a17bc062905d0c8a018c193851709fa35b41968d66861b01b4576410982121a520c5c07b0316129c1a1810f1a4603146cc808d02a6464c18643438b3a00ac03d91c1041a348c339886f0316129c2f285df0976051c1a18041091a03e21a1c117018a31ac8e5418b80f600ac2ce820d1a46062c8e086730686448c3328ce0868700f431f80c50b321674214832700c60c5608a8ce0861b166c2ce91cb03120c9c1828d8c8317043c69180c500f606fc6af815d007a06bc03086410c921a44373817b062a00f40878d23018a018432486e70b3216742c7818b1b1a135c18682ef078a26ec6cc84ad10c1062e2cd859d03150c561ae830d1b1a0b2c6c98d99071a0ee4193832d141a363a186c55b1b323684197876e80f700f4106830d062a032403d80630c7e448c1a18c910b32095c115810b19050d0e186843500f70c54064830d007a08340d7810f068601ec621864e862b16641068315021e097c6cc4315861a06bc3958c9a861b179c0e4802b0bca166c2cc859d035e0c9c2ad851709be0c3464d8dd9062a354c02d84fd02ce1f046e3822b065636ec182835d070a052c0278cc719e60ff46994315817a00f43af9146861b16642cd83270a2e156c015859d041a0324197832d062a0ebc654810f04be0c34801884a875f0cb419783270b3616740d7863f0c821c748b786e506ba0ecc1d78365060a36dc6da904707f610ac2408dbe862b137c1a18ca1192a043c27e8c8b062a32a2186c599061910d60d7872a8687166412f8c90861b097c6c642c385860c32165c04d0b361674165430d86be049429186f51a620d0a165c2d314c5062e19c8304824b0d7c3ce40f98bce083c6ab8d1b00e20722015c599041a049401580f904bd00ae0c5802b018a348a015c02500560c346ab838b024a33840738d0700d6062c06a80310bca179c103820d1a460454165813f037e357c14c82930aa608ac6d081db0ff10c360c58ce1061a109e08a8d22861b02d409280e71a0e062c02980d50066007401885e50aea081c16581491b3a113c683806b0bca166c2f3859d027e06fc0468d5f061a0d4c0ae8d8d1b26109c21b8ae4859733842b88577048a362c0ca8d4302b610d2092c025005617942f3820f040e0b2c09280b8859721c40c5820d0b321da412f859b1b32032406a8033003a00c42ce8207059521c60c5820d0b321da412f884b8ce6045c69147698ed2179c2f281248ed303542cd818b040e00940158d570df2043c019801d006216743b482cb90e20c2c1c5859b0b32156c28b82cb109616642cd851722460c8c2b985711e7a08ac08342cb89be33e46748a93031213f431f82cb19ad21c60c5803d07160354019801d0062166c2ce8207064e0cdc031863f0c92448c37383b906ba0c342ad850f032e462467c8ced19ae139c54947698316035437c810f19e61da4654818a8df303240628d328ce7166412f8cb4831731cc106801d162e27d4620822b0b36043c06a80330b32167437c83270616145c2ad810718ca137c63d86730652436463484fd189e077c0c546f9841a21c437c49f58b32095c62e487181f22c5a37ccc4b019a166c106820f003a00cc012802b0b3a081c37c855b18f60e4c43886f507720d741868c6506be31b41d189f490e331ec61e80330aee15d40d7916522de21c461b81bf18a6076c0ae81a10a4631b482a844901e11be662580cd162e043c63b87390956319c37c4b1da1de072258bc59904be3172506c04d14192c460098316940b29ec5028177163525464a88f51130d2c1629990c095e314c429c880a915b409483d90209037209440d84591912209a445c47505fa0e1a2eec4730bb92226456888b08b22222456c45d08c222b240dc82508ba206a577c07100ea325a576c1d90ff12ba62c98e6095cf3e9408a8f588913) (ReplayFast.packedGroup 6 0x4941dc8eaf06ba11dc182415f83be377c0ee815e83b308340ac41c98f8207220cac1951d4505661e9855b1d72377c75a832d03ba0dcc1c5805305663a9475582ad1d463ab40ac87c10d323a9c8e5919103b10ace6ef832d0716077c75582ad1d463ab40908eb307463adc39c85f3221a1bea0deceb1190231fc0de82b306e506f66ef8c8118fe156c75c8eb50aba17ac0de81851d4d0ace1598eaa89cb0cb434843d39d6a156c75c83d31d4a139c75884df066e3774759839900de077c6ef805303ba00f426bc79d223d120e75f8e9e85870e6419782c287a73ad426f90ef1d4e156c75c839b1d6206146ef439b83ca05a21cbd0a3032d0cd67588ea5066a3ae42568dde866b07441d28eb30db601bc0ee838b1bbe00f413f423b9d720e9475986db058e01bc02c81dd0716059c75381cf0dd105a60b48198832b3aac0acc22b0476149474f40ed83e613dc01640b385a20cd2049c23b1d55001601980051d62024c75080b307160e6c1ca8eb71d66112492440b39d6a3a8c27280051d620e5c74f40939d3e01ac0028eb1032a13946ef8ea31d6a04541c790f8800b3a7c07680931d4a3aac1188ead000a0f4c26f822b032a000c0598159196e3aa20acc1950eae00141e984df0b863a9c74f80ed04623ab41158159090601ac14f84d689071d5c0ac8205001a31c435440b383ce07b47548ea70eae170a049c4fd07a500166ef8e9f10c2024c1e984df1d3e065406a918920ba001405943d380660f4c19b832487a73a7c0ca80d507160e847598eb500de077482488611bbd03b674f819501aa03b41c583a11d663ad403781dd225103b675a864f03ba00cc19b832509be0f4c74f819501aa320463f8391225201ac3a68ea11d4a03b424145038446354227fd24906aa11ac22744e583ba3ad2241c4ff0a0616320cac661039a00c40ca866109ca3ae40f084828db70cb46ef44e58cc2073401884e48cc33a940eb8ea7039a17be01881ac8a4b045401e86f903ba320463f8063065a3ac40c083ac89030e4c0f0915886eb0edc1ae9047031b10ac2404185865a07741ce805903b601b41ad866120ba47c40c2818d09ce3a94318822b1d3e2c44086418d80da076c1ce805903ba1b6a0c2c05903ba19848f8876e816713f475240039bbe000c1938eb503ba21bc75880b31d4a02d41978eaf19920fec26f84f51d6e3ae474f83750f3a077c0c687c51d5a051475040039d6a000c1c88eb710de002e1fd8eb08007377c7518eb503ba02cc752800300d600040058ea1028a3a7c75681150a4a33d2001c0b31d4a000c75c875f1d6a07740c280b324c63a92001ceb503ba02cc75280570f3a077c8ac919100c6000c8248e9e845b1a4c75441dd819a3a8a0c2cddf09be21bc7588eb501663a9402b80b5030a21c41928ddd05a23acc03790b9045906160598ea503ba0614756879d10d617ba438c86f066e3ac2437ce9f1d6a3a8c1c780cd072f001c6ef437587363ac41cf83971d723acc16c837490d7438c8e5477182de06b23abc0cb1d451d560638ca88bdf051475187551d3d120e2f78eac833313f40cb40b39d3e3a8c6ef80c5022a066475c80b302ce3a9c01e80610c7e191c89186ab0eae120c75641999bbe1b9401e8115033203143b88061001643b23b8c79d00a603140cc8771223e3a840f081451d59218608a8ea290971e746ef4757a312051482940b381661392241c4830ead1e7634c8ea2833308ac3e08ea703b601b405981991bbe44841ce879c8eab1d5475047f98f8201b4753479d89fa3ac20b5c1db1d72073c75484f702d51dbe26f8d288ed31f04753475f83a21d5e2ad8ea88a973ae41c980cf09be073474f8055031a3a940f58ea721b61b842a585f30c9d063602a82310e9a4564894919b002206323a6c00b001a1d5a395c18d21d61d4a372c39d073e3ac4327c3fb1d6d0d0e0e7864e82d7377c7518eb50176028c3728ea502d60d0c0cb46f9a1c648220b5c0bb1bbe3ad475186e51d4a028c37c8eb102d6065a37ccea31bbe3ad405d800682d702ec6ef8eb51d461b94752816982d205ac6408c7f07590d0e6408c7f071e0e4475883431d6d1b96036811503ae332c89088b104560e441c98eab1d5a3adc75c82ad18a91a6608a8e9e8d2b074c36941d980da07648ac46938ab63ae2100cea9019e0754877820103623a9a348c0c900c919ce06783bc8c9f06c410043fd865a0e7418e42df83c6162c8f08ea50b0e15f416f80b5074a0e841d18eb91d62141475b8cd109ce0a6475685f304960ff216fc2df079e49222f7c23d1d55170e0368df68b1f3a9c26bd0331d4112b606781df02bf0cb4349415983a2015c3a6916d02b2057c0d781a51d4d126e6d291c2866b0cd41ba437988c214ec1bc443584ea020c0a144038c1e14ac2af4401878e23721fec86b04f22c9a1e2cb2304f22daa1d7c27d05062baa1d6c3ff07f216321a1c4010806428a11fc23f07590c368128b22840f126c0c541a18f02367a0c5c46d0b850626307889481f311e41c0407b81961dd2015c02b189600ac106807b045627d203dc02b041a06bc03d805b162e27d46398c41021e03340c4811d187a08f468680d718c230dc0df8c53061a098c1c58391188a03e40a38c76831308340158b17021e310463989f500f6016c2b885770bce083c103811b048a062c27e8b1d032e))) (q (q (ReplayFast.packedGroup 6 0x9e41e143c59efa3dd47bc8f41221e38aa1d7c3af078915fe2bf85770b0a162c3b8476f894242d227dc53709f502fe22f8f34808702fc021448784e6121a0f4c61d03d1060625381808ed302f44174521841a14823b3c5b5146d1d7e034880e8eaf11748164027879e009a313c53119390a2e14586268e9b174c442467584e219d237dc4a723b91be62988e568de3116c37846e98442417a2edc57d0bb5197e2f9865e86330c647fd46e5820203ec1da41ef8b220f0436f83d70e2e07bc21d46dba22643d234cc5910d27118429b86d68d2310ec19d80f88cc3361c2e3464f8a9a19ba2e1c49d19a1163e04180d28b0709cc30e887e8a9709d46eb420184e60802187c275061d15260c88170887b0f048a4843d0a4b03cc8a844fb88c63732273c463231913962e7871289af12fc40044ad84fa22f20e4c59d039111c630d84710975120e182830b009a4142070c0e105ca42643ad89030eb112065738e6c888f14c429c8a1e888b164c2ca8b88883f13340d643fd8a2600521fac3f304750f4e036919c87732b6c16d439b8ba645d21b4c531145d09162d8824f0cde0a2428682450482088431a43359f2e3d3408a8e4c82ff12fc0bf431b84361d3a16fc27d236e423c3bc876509521b445674299a0ee09ee30e800a80e70eac0fa86010636052414c827b066a0b7c039907701a50cd60fa81490c020c6c13d827302860a74401805b0aee38041268c0684f707d4300827a800f0e3c003429990760a6218dc46d08e612da16fc601029207d46428073053220ec814846d23150b0e2988f6c856712bc0c4852a830b0e8c0c242b19d0a0d94741423190863daa109c213046226a211dc04f1c6e0c2a118d0e704260ba44cc422d809e324a109c44721cd080612682b683e730e430341ef86be0da43b3404b827e012c09e41eb8a52449c13341e984e221fa0efc5b523d907760a4867083b3186c81741c98c363bc20dec5370a622f120d9c597208505fe177817e834b06044df41958336099a0c0c1950eda06040cac5a1138d06062a68180830f0e241c2818585a649220c0c5a30d1a300a0b5cf611e4e044c73a41698c3e440a0b3c069039e06cc8b6415f879216841fa82e51ead04868b983e881db067443b409385ea041203ac5951ed100b67398212801b0df4840400b84e60ae2002c0cd1985000e002822b001a3a9474f8003001605ac3b4400d800607440ef822c8007000c069800a8007000c3728692800b3a7c00580bb1bbe3a8c08a91691951000e74f8ddf10c2003403a8ea5005a002c002800300da01bc0358ea71d663a840b381a52152111421a40759d3e377c430800b017601d47548093053e160c00580bb1bbe018400080ec8127003404980ed80ea3aa474f83631bbd024e74f800b0176377c036806b1d4e3a8415890e480eb003474f800b0176377c8728eab04560ab4016806d00d6163a016ce9f001602ec6ef80531c4500366ef803d1bbe014c00580bb09ae003474f8ead005a3a9411887c2805b1fe4006c00d1d4a3ad400580d3032a377a006c22b001602ec6ef884b1995002e75a800b01da3ac402e8093005a3a940e88ddf0eae000c0b48ea700ea3abc01f832f02b209fc31f806f001a441c759818707424194090407582d23a9c03a8eb5001603b4758805d012600b475281d11bbe1d5c029800305a2057c8ac806f1d660e8483280b91d5a07bc2a580ed1d6201bc75983a11991057e0b48ea700ea3ad40768eb100ba024c001815f03020c9483280b91d5a07bc2a54181812600b475281d10eae377c029800b01da3ac41d08eb300de45b40d780b702d23a9c6408c7f07f20ffc41941699d6a002c0768eb1012600b475281d11bbe1d5c029800300da170c86d915909be1b848c881591d5e0b440af8ddd228a0c947598eb9016e148c3c28549053e09f46268eac82bf377c75a919102b23abc07683331d61056601f832f0d21002e0058eb707223ad2005c00b01db3ad41888093005a3a940e88ddf0eae000c2568335065a0e3c75c80ed1d4e01d40f780b90f0e0192076c02d1d4a01b41c78ddf065a024c0e8875700cb014c18d402d81261d5c6ef802d03d63a9c75a80ed1d620cb403240ed81da3ad401681eb1d4e07cc75c80b701261d5c6ef841f09fa3abc6ee82c31d6503b6016809303d63a9c3ab8ddf064e019601e80650c8e1aac1a1402d9d6a05a4758802d09be13dc75c80ed1bbe049601e84e481db377c31f910107f900b60b48eb1012607e46ef8003007a139432386ab0402065c11d802c81273aa404980ed07363a92090cead04623a7a076ceb503ba3aa4049805d07a6000c0768d1b07160e841d48eb31d7201bc8a381df21b2120a076ceb503ba3aa4049805d07a6000c753806d03ae36448cd90d9024203b405c838b090503b675380770fc603b475941219d4e01b40ee8ddf00a607a40f38eb909023ab2076c4f51d72148c3f4409381263ac40018eb501da3a9c03a925d024a3a92076c1591d663ac46ef8eb5065a024c00181211d4a079401680ed24ba143c4278eb882430f4c6ef81d702410566049800300ee49747528eb51d6204962ad815f1d71024e75883d31bbe320463f838b037a17a40ac81d90ab63ae475a815f1d4a060458e81c909f6143c28381251d66061475382df01261632092cddf065a077491191530dee) (ReplayFast.packedGroup 6 0x182630489528dcb0f9400546dfa29e1b2607990188d830b94351ce2f06a1195636b81628c1305dc49d41a1823e09dc0d04603953e116454e45e9953e118454c45ab881a016a2cfc27523f91596203805a8153184c24a82b90422184c054452b84220ace3b382b281530da425d860880330064054452380321b921dac01907690a6600c82988567006415944038032100a137c01904dd13b600c8d6089d7006432a44d38032218a257c019095d12ee00c852a85c3006417040278032009a0a5c0190295123e00c8780891700648cc44458032480221dc0191aad0fa600c8c8486d3006483b40b9803202e201bc019006d077e13b81de85f70bbc489405b80b611b42da84990b66207a164c48b2415071e27d8d6e82f309cc8bc405b9326016c2cc81790c1e174482089990592254c0bb82192286106447e405b80b62e2417d8a2702ee2a6a02dc2fb00b60b245c9405b82f20bec0e3844506d208cc02d838f954a05dc518405b88b60f041eb876b0d5a0b94387870521320e3c8fb805a871f2a8c6c2869086d3116c5d38a2d20960cf629a8ba485f705e4158c60f0ba20996820802b061d07b60d6886703da18120e3c179088a071c13282b105932a740bb8a28856308cc22d83c10c1e374c17280f906762c3c81b426597262e9c550845b1e3a104c48b42338a720da20e3c1c702f107be23d84ba838f183c046883f092a1e4a0bec31b09a6138a0bcc4450ba2183c0e3859903de05e45c08b7b16f22df40be8af3049e0a240da85e920e505f622d83c102fa14345bf417d84ca14c4260817d0b5608cc29e86a704ee0b220bcc179132505f6261817c83df26440e3844502f22e145c48b8d05622cb419e853708ba106448a81ef091e2e1c0a786bb0ed634ec3b9871b0e1e098c3ab42b18a1a2e2a0f7c2b11e0d05f610d85ab0e4a335439f919482f3071c22281ef02fa05e45ca417d85de14dc231817d14ae14345d441ef97260f040f785b308f640e45d241ef97260f042318ba3174a130c0f7878f1e0d07be19e85331131071e22281ef038e2de2164c4c10e4a1b04119852318fa2a62132c219153108ce392873f118e066c0ce85211449071e00c8b7b08b62df44348b830a2e16cc338827702922e04298876b230243d42b385a504ce4384579819b144a0a3c3b382751aae071c05c41ef888a07bc5c98b85241a118c5208b9483df111422e82330a6e07bc5c68b8f067a1b7c38b8f71171616cc23d843b0aca43d20f7c2650b6611ec29b88790b6611ec22e8bad03de48545ce4265888a183c13242b18a7a2ba2132c3c105de14dc22e82b1067a130443c886d04fe11ec39786ff0a7a180c38786c90b3e2ed429682650d450ac652b8ba884ff0cf4437423388ba11145c48ba707822e94299833d160a40e423d85b31746168c2618c471a7505f6177833d10f246f4437417985de118c520416b89f61aca04fc271057901765c7920f174d016e0bb8a2a80a312647294041851208ca014c2b11bd900668c38018804b0cac7e7401980821bbc014802500321024081402980821e5477f805d00820144014805b055a05ac04f857723dd05ae02e8571013d017637784090f9e1f5c22f80410f2a1fac78e87bc80a31ef4377851300ba1bbc3f58787005205ac2c880510fb61c8c48485210b46426425f853d03361d6c3b087590d7e1c0427584ed0432350463e86a101ca05e4164817c82d71edc0bb85130fb5017637787eb0b4a17043ad840900ba1f3c3ed81770f6e0c3c27d87cc80bb1bbc20487eb0b4a17043ad86bd04560c9c02e805b004a00643c387cf05f601043ca810304b603d40b58f251e463c6c6ff8f11071e012406781d104fd0bee17282fb0f9a118c1f480f5082e1e523d0c5370cf91e7e30f879b84e60af23a7c61d114512c668084b0887b117c23e843c897304540888c3c85770cac7da409f805212e404f801904e60aec16e874e8f33148434e864a8e9f07640474029805201048e3473b88d2372a391c7df0a1e1bba101c279040640822edc53321e902c629b84bf0e4500a63cf802900821e8c20486ee8083105c377402980521e7c37784170f3100a63cf86ef00821f1c207841700521f5c02e805b0f6202c423d85db0b4216942d187b30f361ebc12089390c02383a2edc45f17a617043ad87590d7a1c4481387cb0f66263c3d283c109c643d4172836f0d221e82058c45f0b2a01742ed84050e761e6c1df83cf0b4a085c81287a50eb62f7c36b874f05ca134c05847cb80b61de4381827704821e6a3cfc6ef0812043c78545db80ba016c2ed8dbc815b0fcc8014041882a010420c879e808301043e580ad1dfd21fe30d855e8aff07b42bf48718436086453d418985220622159c2b3095e077a437c86d1bb6149a435ca6d12b5218613a81c4909f0e4c1cf8399203d212e13a81ca90870a4c708829c906701a40378ece85830b0402c839d22a908c642182311d860dc47b9482f87260ef2407c537245d200e08a81171df51fe61d283548f8b167464f47c3a3c625923cec147074642ac01992608f1f11ec81c45f98b4e11f42fc47858b2629020c3c5e9030d1c9e07a8784854f16d4168876f06490206040913722b9058e39386cd029e058c84442a588fa1e3a0b1c1630961068615382a4815302a43c085bd2216068205ec0bd22751e168b98df48b17)) (q (ReplayFast.packedGroup 6 0x23e2df83db011e1d5e289868d002918c631887a90abd1cbe2cd84d4871f040407d84ec811f023c3ab838e83bf07e42ad81df05450e3e2df85a50b821d6c358825d071e453c0798eff0fca2382047c3db0b7e1cbc3ab83db0b7e144c00a808f0f1a36ac08080fb111613b2047ca572096023c807438f91c60e3c4ad47578b7e0f6c391872f8a2610a2391c2750d8311dc319c513107d0aa6190851682970aa40a5924489ab10e416e43db89aa0f6c40a85a50b821d943688759204e1d6c35f86b10b7e28dc360861b0e5e18cc5238bf68c67485420785168b531d5c5f544d587b620542d285c10eb61afc26a8a310466101c56e87b315a113561ec83db102a16942e087650da21d6435c875b0d62453c02284070c6608cc36f84d5211a14cc74b891f17ae0a0484444d59f6616a47db8e450e46053449543db8b4a17043ad873110da130429888150b221354536904b11f60f6c18d4a6d902a29062d285c10eb61d9436886bf146f09d445344d58b4a17043ad873110da14c440a873d0d6213542048633145e25545658952858b16942e0875b0e6221b439e85310eb21ae435f86b11d162904162481592a216fc12e8a6d146e2d2c53d8b3d0a66205253dc275011a10e471988a2902b29b42038b5f102a2a3a536c5a50b821d6c39889510e7a14c4260886d05ca11bc2d28a6d081226040e3897e94db25fc565897c839310e40e448c7833a14fc4634a6381ea1ad2502c45f1409295e29a8a138a66284a047c5b50b7212640474a49a1ea289c7864a4795ba38844994a418a6240943ac85a5042e1a847454a378b4a17043ad86b112223884547487d8e7a1afc50a887d033a1b3c69a8457067a0cec3ed48fba16e16942e087590d721d6c39e86bf0d621cc443682c50f1627b2319c5a50b821d94368875b0d7e18cc47d4a318f1627ca47dc4070d831b043c588fe8d831f9413c908914b518ce23b85a50b821d6c35f86c111f6101c1c7878b13e118ae3c589ea88630cec2dc42c5809234fc26085a5042e453c0b98351046e0b1406d862b0c6610c42c5435f89460d7a517c531121528b629d846305d21b6a515ca79161605dc50049ff8a6a14cc4ff490b89823d5c351c2e508dd135685b845705ca135435148338b2e242a417c0cf105d001e06280068edf16d43b744958c2212521e5c06b1065024e1e580928d23116434849038b2e240a514c45f1c291ab622f8d5c82cf164c35640c18182059a513c45f21e9289606e8c0e943b00f467b469581961a5247dc78b11f511be2cf921f08dd1b062e3875b0d621cc426086c110d9023e744808e943741c47ff4a199766412a48ec2ed05d62472444c88920951a862c884c11eae0f6c3504a1186421412506cb0b08be2c6a19ec21b0f160674136833d168d282e583845f1625281e0d888c693472c3453c88d31401012e050804a8f5f1ebc4d9846113452766569845f157d272e5fe8b510f16293243ec87d16a126de2518c34934f16942d18b1e931f130c895497584b624e613987670566028422249139e922edc22e8be0920f2d7c22f8b4a91fb081c0f9c49903e523762d28a7e8153180405448bd88c246da45cc59b1ce522c68b88abb08c62ab244cc89915fa118c584489988c2117c57c4893879e101243ec87d1429197e1cf865e910b221450385311415221629a8539164121f60768b4c90f3111c50d8b6890df2924523853517e521a64ec8975128e1f944c44863895e0a5a41fc8930029207e5b6853514392056230908c8fd7258429a89ec8fcb067445647df8b4a085c07a915a8f9f118c22e8a428df71bec7cd845b149d155687787ce851f0a3c2aa90608fb7126467d47d79e0211ec40a47cf832e07940e247cd9396117c4db47cb829212923e3c53312c11ef624787468f6f16fc00a44958b6e0a4424a86068f6748fc48340af8b4202ba233c4670bd510b62168396811f0f1c202404b84e611b4093804b011e20ea103c3cf040d1ec6139914a8f5f117c23189a68f4b3fd44ac47a38b3a174c1e4858c8f3f02e421d858e8f2b0a3c05c4793805628623c7cf1712c11e1e41e83ab0cdd010612680408f0303ec01b475788c2117c5db4287850e02e2397ce131ece485a392c08906111c8e088887c87cf116c1e083e7213905f61e0817c8ddf0e7c8b641698f3e05a47af8149206918f631e86ae827f09d40468479027d180e23d84708bd3187c00545ab88c646da2b2c16f03550b6e2c9911883430b6c3a4405b80b6102c0d044bf8c1e10ce2ce87e483430684307805b0b3a17443f240e1897e168c2c880e08467174430788a2834316ac47385650466016c219860f0ba2228c0d081770c1e16d430185e90b722acc24c834d0a9a10020d0c5b5142227a4515814f08b20684514443380b61594119860f165e2e6c550814f08b22e4c3778af50b6e068624c847f0342181a19ec4331a6908ce2b2860f00b617444518233067a1bbc29c8a1114620e3c51546ef965e2e9c5cd838f829e316219ec2330ba2016c30788a30ffa0cf436b875b204a0e3a19ed0b7174d08ce2e8805b0c1e228c3778233067a28b2377c05b0ffa1bbc2e8860f114616d4392872302ee412c5524725942205dc54247238caa28aa377c60f165e2bd45cd85b70ca90dae0ce8d3486bf128405c402980520dac1af83711bdd029e14480a7095d) (q (ReplayFast.packedGroup 6 0xcfe13f87cb0809009e103833f004d123619b840486ef0fec744837688a712442468368875b13c41d6434f88a60d3c195832f2019114e8058e7b065a40221edd1b91e660cac79b43cd865e0cb47f143bf9c0638220f9c32f03e50ec6019830a869f39f41948e7e867f0d3c05c433d867a3932162ce1b058a37cc70e433d9f860cb47e341619d0e0584747431b8cf2416c15c403b809e0c2a012c0251caa393c1948e50804b0094197832d1f9900960128fd0807300ec01c80028633398c1948e6482af03140ab42c5865e0cac7b742c38cb6194c194865685370c6414d83b11ce90a6e8d983291cdd09fe05b917e846f164c16142358b8a091a0f9c32b1f29078e2ca86bb0dfe0bb426c85691ba507262e9846d11a1071e27687bc832b1cc439e886d2346149a0bdc3c904fe0b4c22940f7a08a0ed413740e5861e167c0f18770811f16dc8f94017802e25dc047841302f6005c0728195038e023c0e48a0b0856171c3ad86bf0d62043c07b817588be25c207bca0114f2268c0ba909d01b203da0e4c5bf0f65071e04780ff0f1906560ca817b002e023c2068a05145503de19f80f6832b05ec0728017011e10342e3875b0e7a1cc42ea8a0d02fb1304351886c82f70f340bd817d2096039400b85bf0a6a28044f2829b0a26178c00a82190a0e147c5048bf9140505f613a817b01ca16fc14d417b879a039400b85910b8e1d6c36b8531110a29f458586c91119039600b808f02f6005c07283cd0b7e412c29989ff15f229dc13a8513107e141c2368b0115f608645fc40e5802e023c072817b881a2262072c017209614c42998afe808b011418d4017802e03942d285c10eb61d9436886bf0392262a0b3c5c10e0a059a084c6bd02f90396520808f0826005c047840d169a217c13a85a516c617043ad86bf01ca2d0404682b10d5a2dd42b683c116b2081c6c0843b0fea0a0c0ca40e58b4a005c2df808f081a2d342e0875b0d7a09d40e38b690a262ccc41f82e908da138c5ac4045897a137200bc17b011e005c084840d0b4a07cc2e087590d721d6c35f810f0b7e104c14d8513008a178c00a851f046a43d413c80e4808b05ec04780170212103420985a503e617043ad86bf09a2043c2df829b0a26178c00a851f046a43d402287ea846b1e2c37d417b802e08dc08440e58d7e169410d858b02f608d407283c118bd08de2df87a88213023c20681f307b616942e087590d721d6c35f86b102121e3c4378217229e09e42c58c5902f608dc11a4109811e07cc1ed8413081a16942e0875b0d7e42dc0848a27058a1e2c52d42c5858a0efa084c08f082610340f983db0b4a17043ad873d0d7e04247db84591396183c28f8a43067a2f821edc01703e6023c2d285c10eb61ac420684130dbe0f6c15885a50b821d648138abd15a22b7451388ad0a36384a1edc5310b821d6c39e890a83e7023c00b83db081a07cc2df851308260a6c00a85e30a0e147c10d85a50b52292429a881f17f2285a2d4ca1516922d1c29a8459216d147e2da88fc87b707cc43c85a5011e103420985c1043643d43ad8759120e1a8443e41f38b7e07cc3d48016853711e431941f3802e023c2d2840d082607cc2e0875b07b62d7c5aa8b4b07820a6a1edc73d145d07ce13a912f040e360421d830e82e7166c2ee840f0029005e00b8413011d04263c58a44802f023c20683db002e40943ad86bf0d62043c2df817309a204243158217229e147c85b8a1908ae081c289883f002a178c2da81f28a3f40943ad86bf146609e42c58c5902f618ec11bc3c111b504262998109216e01144584173947208dc0b943db84ea005c81287650da21d6c35f88a6846f04242d290b7144e22c41628bca82e73e8485b88b1058a16a200bc08f081a005c52b85a50b8205cc11b875a802f023c2068275002e16942df85c10eb6086c0b98513046e14cc41f846d0a0e2ce45fc8b3e846f164436b8a2708c62cea0b9cb490e0e2cda06dcaef0876488405c4017879a169400b89070bb62cf200bc5a50b821d6c39884c10a621364024873d1a7e1d6435c90f5201e22c421582170cee05cc1a882370d42036c00b43cd881a023a0bdc5a50b2222b428f831a821314cc23190b6808b16942e0875b0d62453c02282170eb21ae435f87e504f2162c456823501ba05740bd810901ed0efe2d285c10eb61cf43ac88b1145e086c3f286a113d90a6e13a829a867f0cfc331429b811a28a213fc3c915020a6a057c2ef04fd023e0478977011e23d405783bf0b4a17043b286d10eb61afc04781c984062522057c08f12c20efc2d285c10ec61c843ad86b1011e16fc36f8e21015e097439785130e462fb45c683cd177502be2d285c10eb61ac4710808f0b7e09744dc85a50b821d6c35886df04ea08cc0e489e1139a274c05789aa877f262c047c08f11ca0f6c04783bf0a6a24da1dfc3bf129e298c4b643bf902a259c82585c70eb61afc35887050b2224dc4a78219213a063c46980f312f6047c3c6850712d621a433e8461183e25bc4b883bf0f5920564b9893702ee253a1edc3db011e16fc12e872f0e461ecc40a85330f5229dc78e8af88f5309d423c87a8902b16fc04783db04ba1cbc391904b0f6709d422b88990f5338b441f43db811e171c3ad873d0e6216444b98531098221b417286d708de25ac565846109f625a44b8841b12d9) (ReplayFast.packedGroup 6 0x416a13fc27308f218740f880fd04fd0a76139804b08f218740b880b50b7e0d7481f816903ae03f400582070ab611e40f884d10a1e09fc33c8299806a4924185838084ff0e8428241f18af2345a0b8c273009616fc1ae84790152187481f816903ae03f426880230532433c13f829d088a07d40f8817109a20c0c1bf8dd082e309cc0e185770ae205c428291ab02520c8401b429984e603f430e8479056e002c14c854f1b020e8418d8679006242a48d5431b86363b621d0d069186203e218dc57901360e8428241d784e6096c15b82bd219e09fc7af91a70292051471b84ff238a10e401885eb0636348c6af8d9d1a0e338462e8d931a86075c062869e82d3012c23c85bf09a205a4234c4170a2d0dfe38886bd0d7e1344181863b0c66116c21e86cf128505a630e8273053e096c21c85eb1a4633848f28c5c81fb03f48f340a9a052012c23c827308e211ec1bf80a902d205dc8f18791126d02a62348493015216aa1bfc08d0c9601cc48441698096198c2e0875b0e6211c4814847904e616fc4b08169032a21b412d91ab0a7a0b940a3837f0d0e339a35cd09d0a4a470a356c6ad150504262e0875b0b2643d43678a4d141e042452c43bb87761702356c177141d1a1e1d183688cc7237490a88068cbf09dc04745638a6e0bbc0b3c59102ce158c88c45fda36e25922fbc7c7155d170e8db91e2899b247c49382e9122d0bee48e82fa88d318442fe4027805e009a0bdc46902f512fe2e884be87bb13341ee458b88e604f225dc1e10cbd057e234815e8517154c14c42018b6a3842025c28b09760a243258045051612ec3c38613051208042fb804b0b16170c0c482988b87170c330c1770f75170e3df87f28b17011451c886b20e2412a025c273009611b414c913f204512ee145861309760834898848700160a3420144bb8bee011414586610b1612ec2a68253147216fc49c825b081a2ecc2e188dd21e9162e1458661008a17dc51c854d134e198c25dc54d04a6154c025846d09760a6463a85ff0b161f6a2e1ca3902ee170a331c86b20e243d2330c0450b7e0a2c2fb8661004628e449c825b081a2862330c28b0c262aca315cef31c2117de145876d205209cc05490348b8742dc49b45ab86d20dfa1ddcf570eb61d64172890285170eec14584f18c3a0834290819b0b8e002c3ad82770d0d0eee1dd896489672b0c17784630cc10eee14583bb12c2423c3b082710c3a0834781862287ef14f43ee43cd8a7a48121ddc045155e01141dd8ad10f8e22f21ddc045155e101c02287c70b562af2145c3cd0516478c4b2828b879a0fdc1458177127a011420381770776250a145c3f7079a13c42598539211e1d6c2c8828a8a771b3c3ad44b3879a0fdc4aa908f0eb61cc420d84b312a513c684787050b2227ac29b84f11fb227c2278c9eb211e1d6c398841b13d212ce565896087ef011425943cd808a275c02283f7080e0f321fbc04507ed12ce51c908f0eb60fdc259817712ae13ec4aa44b3927a24d449f84631f310fde4d489b508c614ea145c28b12b50f364e489a90777118429d4303929a275c11cc17712c9077e56d8d96838709cc1cd40458a0e0112078c46d0cc5011628980450f6e174435685bf0c1e070c45183bb07ee077c26e85870b12131c577827503fe0224099813701e200da0efc5d10c1e228c21485d10c1e228c1fb83bb04ea16dc2cd81ed03fe0714044813719c604742ad823920c1070e35681c3060613740ef838e8607070c18182f90f6e1ab402281df091e174431541df89e212ca0e1c3f70d5a0f343db8045051e166c2e181c309ba065c26385890b0e17443b382490e9236f4300860f0b8e28643b285f70da2077c2af41c38b861ab417285c7038628622e1c7b7008a16dc2e18acd0b711ab6346826c8d4707e437e45f78bee284c50f46638932214232bc0b721491526139824d05790e3e2c3838f02090f3628983cc838f0c0c17c81c6879b01143db83cd0ab619ba0d1c477034512ce89f888887bb08842a4416da19e0cc40d5816d13b90f3602285bf0c3a0054144800a836b0a240da428b906e25520b9c25b087101162df8045002e09cc3604045802e16fc1fb80450a420a2c1fe4045808a05cc44c8b03209501162df804504ea1b0400b804507ee1e62022c017008a09cc2df86c0808b195c3318173176616942c885c1209612cc3ad8a330d7a0f3417283dd0089195e0b985a513ee195a331c46d002e174c45c4657916243d2136c5bf07f9086e10d826c82e716fc0b98273002d0fbe23b84dd071e0fba145c28b035902f654b80bc8c7725bc4e189c701da2502319c96d137a24fc07689b888cf186c23343cd879a28cc2718a350a662952315c4db0e8d14ee2d0908f21ea1d6c29d86cf0a6e24f229dc9450a7626a22f1c94308be24fa2eec27720c116a62ad85a88bb717443bd45a981a612ea1c1c19d21c20e0c6a744d989b247aa25ace95096905be2e8816f03d902c617780b089b3116423089a4879b28cc29d853509c62f1218cc8b5079a0c6202ec4d900b9162e74488928a8345ec8cb451b8a82433c302449f893e062a1acc3591e1238ec0898f448577333c19782ba89db118c79c42fb922a0bec48b44919c7a12447d344d989b213b45fa44f1a1fe1b8c3fd44ed85d20bb45ea44d985d60bb45de44678ba6119a248c32b1f51))))) (q (q (q (ReplayFast.packedGroup 6 0x67e38fc90722028c7268f971f8e027405d833500a61bdc3799191000a000403140a3813a3f1c05d83bc813b0cf4052809d09ea038a04ec33d1f8e02ec0528d431a8a3f2c1c981751f9206ec7e08cc905a2137c1d684f91e9a015472680c11f7a034476f8f97066a01a425586971e22013c04e8fbf03c2066204ec0a1014602742478842818301547e48fcb01760284051809d03f2030476f804d091e3e5c42182b51f7e182c72f84ba81833f1c7e58fc900aa0e4c05d806909763efc2bf80c11f7106ee7e3819f865e39320bac3fb067905b67268109866a1da2071ce4d1f8e0cf41978cc91f81023e30685ad1e0e3294302400985c6002411582db002e023a004c1750012111408482cf08560b6c14c81bb07b609f484784ad0ef242cc3ad876509520e7c35f86d10fb21f548e889cd22fa06740cf867f2486038c09141098a220b8a004c00905c6023e28881ba8013111400487cd093216ca004c5a30b821d6c35f82cf088a002416d83db02da09dc24c808e801325842e3875b0eca1cf436386d10f5e0b3c084819d0856098c1ae85d505ea09dc151826704d607ec2b5821f0a5214b41cc81fd00110bd6167819d0baa19c483083cd13b1098e13182db85b60b8e16781af077e21ac22f89b485c3166c81d42db888a174c22b88b8859f0b3c3d741418282066c71c42cf8bc6023413a8457225e0c3c22283850696081c21d42c38d921ad214ec28f01710a36285801482eb05d44b641eb89821754313856703d509be22b85d50fae17d2131ca8908be2a32120c28d112908be28887a8845337ec85541db811a19d20ecc4c108dd075e2cb85d70d8e06cc63e81f90347066c4304199818a318a0c9c51100b506461f5830a80e70fa40388072830b415c4ea416d8ab218da0b1c217050228f20afc45f01ea058c35886bd045215b41f1414b84fa12b4705817721661de431b80cb03b61bba095c51107f9018630e81c2807300e40304129931a09f44f1411983a2316a07fc86b029e254207bc1710b76103400640c3809a07fa013c5050aba47840e2400d801a012c06185bf04be009c2ce84d4804f030c01382e50466003407b85d3001a030c119802705ca03dc0b885bf04be09d423b859d0bd60f1c3748377027615740e281d723c2162470740f78b8e1d6c398886d0ec61c8426c81670a6e06f45a08bcd12422f6c0a79206804f009c08c40c389a2003451c8027018613441d0904b08c2117443587a502be0b243e140c392aa05dc49e402781fe009c13a8273025e05c42df825f02da13440d182b7080e21ac0a788bf1eee098c7ce402787e63374287810102e203fc01385bf001a0fb4025825f087203ec2ce80f7042a1ba401b852301e628440c981990536171c3ad86b10452254a013c171001a16fc02580ff04be1534061802710e613dc12040278a9e154408084cb006a0c840138c8d05c5030e23b913d01f60404247803703223a6a006c59d001a174c1e48583227e0bfc00b80c304de0d3484140c3801a44fc2c1801707920bfc1da85230252140a006c00d0b0e12f40618523045e0b9480c812b0a721b62095c78910da2522061c47719120e1c66e82e504ea2bc417082da801b05c4061800d0136491421c87b5047a0982061c477229a0f1c17f84d102e20f742ce858d04de085411182f50126052c1c480f3026a07642ed85c70eb61ac4114878f053a1e9422c886a801b41a419d835d09be170c8f084f70c9a196c21c866b0cce01b411e8059073a076c167800d058604aa006c33b0cd601640c2800d0cba17c406184ba8b8741a4282850f1c0a153c2ad92490fea0bd4161860887bb167401a86e903220f7492490690a9e14121eec09b248a433c1ee42e18cc20b82044c275011111be29885930f0a1aec172871b08dd16c614a809a8b571b2c42b43b1803a0ec21a9cd9706a513fe7878e4702263d2a270c5e121ed0c6e2e286350d4d05860b08e9880330c6c00c819682c30584196832f20210c6e2de831a894316642e8860d2081127617286908603165c4ae42f785ee0c0424744938b261a4a0ddc1bb139d111622289b308b626fa222c45923f510b613a8728810f021c06941b584e206d21edc98108be26121dfc4d110d6117c2f1817712ad0e864b0817712910dfe2d88599085a09021a4c8e905de23aa15bc2b711c10c6e111824685cf0f6c1df40b18b26118c05842e1904e116441242b782ee238a14ec5c30bf90a6617389d084ff02141a441a389a22542013c02705c1022604481a283af1a748f0824283830bb41758b368317006c017830b070d05ce148824082e3029c00b4169861600ec8f34109958a475455d40fd893a1382054cd632151029e053804b0b7e1034139861d02e61f12053c04b0152029c13984790c2644c4831808d061e082c80c883b01ce05c425780fc814f02a4309804b08f2174413985eb0b7e05a415e825b021205c40538085023607020b8c4a10ede31ba0b4c0a9021208443b380a6821302a4309804b08f209cc15c81f10ab6181207ec1f10c0e051c8548449070902a602580a9011a11e441d820d0c9634943fa40a9809602a430e903c815302a4025861d207e05c414e82770292062c07e853d21661ab45f485a5021103f60b8804b0c3a40fc14e8149031609cc23c80b50b7e0d740b481d701fa1344287827f0532) (ReplayFast.packedGroup 6 0x1c401b8585038e0bcc16885890b7a09d42ce8477004f228c28b813b004d030e1108ae08177088413a80c280eb10ec0e54029857a1d9c014909f0b720624147876701b6183c03a82bd0abe011415e80290a220ad42e8859b09b6491c0e38ad505ca144c4e780bb00f226b44a584e906f102ee0c485a880eb0af415a8029008a0b9413181890ba2166c068851109b6491c0e3923701e60ada01cc009209500a615a82630c1e0a3c28382cf057a0b1c26e851105aa161c1c78dbd0c02157c06887670b6e062423d80450512036c84d84c706aa16e42c48f3b017608ac12381750236043c09c9237023e03540148bc700ea2ef2014c0290462041c82e864500710b5626e8589051e141c12482cf9e76065a163c5070ece183c28982a721fa0c9215ec2b504c6021415a82630ece183c2e8859b05c23d3c26d82f70e9a061a15bc9c513760f9c4b142b58fd211543e982b5056e141c44582bd111600242e8904b1c6a20b215ec7d104320f0460f87e2856f14443f742b58a2201143f7429da2ee0af214cc30b009a072a14bc5930601099e164827e811f156c35381e7011d098e3b38189053906ce1278438808f165c0d985d703f21b1c02381c4846f115c7cc423588b211f48b142298a6246da0b6c0e508160764475846311d205b407285990012185c22d88ed0ba6410406040e583b217540b688f111ee039447c85a1211e1d6c39e822911d6118c47488f512160302114c8f701ca23e4847875b0e7a1cc42d081d90baa05b44788409031a030447a8acb121623a2072c1d902da17440fe859d018208a41e482c911de11842da80e511d108a60fe85d103b223b422c845d04ea23bc47486110f8907f60ec88eb0012116c0fe41d98452102c0ec88e902da23c41148515031a14dc0f188ea845323dc0ec816d11e223a429b91b711f203042e8860f114623ac1a486da83b305b4060816d11e2076447a416d8212144447b822902da238c47b8deb01e61e34022416d8b4623cc262816c845323dc02288f70012238c11788e10a0e23cc797853511e907f616488ec8373174c114419185aa064207ec46b01f9036e13a80da831b06e40c688e6837310640dc418d837210440fe897d031a265c11a827d134108d60fe897d037216bc4a9860d02be08d20fec9530372166430c82730832239c20589930432450c0fe41cd912a0a2a0c6c1b9031a1064473418d837208d44a981cd132e03d422f8237132a11b40c6849908f6268484e884d0c7908de3938952831b254c0c68d5a846b102c4c941fd873626520e6c411037106ee07a8488837306e44c8899d0a66267c022805b1332268426085a1211e3d5c3ad875905ca084c4818952837306e44cb81bb1342042402d41b9894e254c4cf81cd08ea07f428382fd1336168c2e0875b0eb21ac471781b8839b267c004904b039a07f64cc8177058624ea0e6c22f127614d44ce41bb8bda06ec00a89988377267c4a9908f0eb61cf42d08177127628bc4ce41b9906612f40b641b5890e44c4159812a8343093c0da419f8a2a1444568896108162a7c0048237136506662df819903b61344435419980962b5a0c6c11f093505d612f823482db36ac02241598e16135a0a9c40b001105063c28960824b1f040e241098a221d5a073c535236d038e4b0853f15c5030615b88f08167183c2af404fa11e1d6c35f804388f209d404681410b3d00fe144864a805b184c81f849f08f203f41c383691e9e100a000c0011f2d004e1d58601052d00060008f111e9a199482e86451b723932002c7330d2a1a92000cfc71c9a0cd40008fc1149619143458f97019a054c25580051f9100067cb8f4d00020ccc7e180071c9900067268f9700023f040dd803f018a0cd403186490dce3f1c00287391f9100067a680011f863e5c72680071f8d0006009804f11aa0b44183822f01823dec19a83fb1c9a3d347cb8a250c8a1944062805308f201ac1ae83350002350c6a280430eaa02cc76f8fbd1f963754016884f039a0d6a060c013009e2354168830701ce040c23c812f083220fa009c4091f8e004c205840d0181004e7e383f31f82067c1ec83351c9a00fc525863f0c82448c36a82f1002646247a640c187e63f04079833506da0dbc726832f120a1a6c48c40bd837202f2051c40b0a2d00161fd80051f8500067e380011f8639347cb8005800e3d32000c3fb000a000204ec33707fe0fe40d040059f8e3f242558f9680033f240008edf1c9a3f1c1c8809d0176029400286f70e3e0edc1ae836506e23f147e0818d222d001604e9191021100060008fc31f9200147e48fc51f8e028c0928e4c81470b1c7e38391013a46b2002c0d11f7a3f1c1c8809d0176001431f864922021b9c05183b7105e0afc1ae87f91f9500167e38391013a02ec00283bc814702747e38391062d00167cb80591f8e0e4404e86f70de6454c05186210009028e0688fbd014a07540e78fcb1f72028c1aa803510cd028e72680e31f8d00067e38fc9072200040608fc505b2056476f80d11c9a3ef40ea80a31f961bdc3fc919101c70df407141599f92000472680c11f8a3f1c1c8809d0176056431f86490e3a1b9c1ba4159813a0422060cfc70722027406086f7232205647de80d102da3b7a0acc1d51c9a3f2c7e380b301c705647e040c1813a3f1c05d83b706ca3b7c06886731f79)) (q (ReplayFast.packedGroup 6 0x18342d680070a36023404d90d302a6000c22481470151000e869860d0b3201a40368e530c720514149812d1d7a02a41cd812f00063b5c08881d8811b001c30685ad00d601bc036808d0a363e12046c007011a026e30685d10b3204c409985ea811b18342d6806f00d201b428d8ee6800f01bc034806d011a10b4003809b1dce0f2c05a8e530c7217bc1f240b5885a023404d800700de01a477b840b1db63bd4255813b1191026e04d8069011a01b4003875f191e10b413a91790169026e003842d1c0a3c1c04d8d75020e001c783842d011a01ac03780691da63b5476585f30816054204dc42d1bf5001e216808d00d601a404d8147079604fc7638ebb208e3b346f180071da1026e216808d028646942d7859900de01a40368c991dce0f2c854904d01de00c42c6809b094a18340f6409b80d201bc0368ee7016e0eac1d3841f01361f820a1c4a1094a0e8c055412d80d201b41288ee2813733f40cb8ee0811b026c32c808d08da152a046c12d0c1a026c32c808d02ea228c004806b00da06640a18887101e208a0a1c06b00de050c697419980d601b4441880f1039050e2c987170286407440c4175825a183404d865900d601bc28888af10521a3c36288a30e2e34bc44e412d84ea1ca404d86590c2a228c035806f025a054645d88a91a5e1c64363868f106904b613a87290136196430a88a30012023409d812d02a2221c44b85950ed614dc28888ae82a301ac03787410e321b1c0a881638d1e204a0a8c06b00de1d0438c86c700da372209dc06b00de01b442e88ab13661cdc6e4412d80d601b48c0812d10b6372445d412da3021c3c035806f00da35fc22040b5a08e16642d78e29080a0d4c05a8312813704cc04d854a820f37ec72090a8813701bc034806d0ba6196404d8c8f020e326204dc6590ade174c04681190d3a06b404d80b71919046632c806f00da35ac3a2879d1ae1041e72081b8820b041420888d71062041c4668d3f02761d0a083c109020b01bc0358105020e046445b812d114a34bc38c86c70d1e20c2096c105020e04640968105020e046441888b700d601bc0a18740825b12fc46f4119825a054408c845900de01ac0a1843f088215a43a0847b00de01b420588a9040214f434786c30e3614bc450415180d601bc0368d2f0e2a1c6c0a8827302c6206423c8d0312c2174469f8835105232fc28487e082c701bc0358de705d2105440b415180de01ac69781438e3204ee363868e825b106441187a70816225c07a8da50d1d041e08288c31156102c20c819f13661eac07a86ec820b041c082411988162072083c2730c3216641cd41058ba611b441888d70d1e1b0c38d8d3f11722332080c2730c26072207dc2ef0812290a05dc0fb017608e207dc5a10a7243d408080fb02ee030c0cc908f0eb61cf44b08459118e03dc564410181f6160c06140fb818603ec0bb908f0eb61d6439e9027212e256c22c8a8b0792258413780f7152103ee29c817701bb0b7c4ad40c3801203ea05dc1770176171c3ad87650e621afc39e86d101f6115c004846101860404101840d14ee238c5e088bf04ee418429e80dc820305c44b0886d05ca0e0419d8d350a4e06c429e85dd0545030e05d845901862a2c4b0819d086234d207dc53b0b8d037650389608187171c3ad86cf097e002205dc17712b5028e142828680bf017c0c64089a13a256a03cc07908ee09d409e80890466009c051874f0529028e044874f07e6101c204840d01e6102c119802704ba005c11f8fe91cda028c1978fee8147239c59a8bb1173e2bdc0b18aa4811301e41198027078e101c1f985d30af2022419f809b027e435a044c653068e174c18883fb20d219ac314872d10821a0c32d82cd06f501e603c80fb081a009c051808904aa10e42ae88a2811301e4096884a80f301e40448033014707a430e820d0dc9024e2a084fe80f3009c204827500f2022605d9019011101e623b840b002e103412e8407078e0414172809305f212d40a180791dfe239c4918931125a11842c98bd081130f1c082840901120c2203ac2750ece01d2013c40d0812102c1158275004e05440d7829f041a07148f0864306c204640e8911b21a9009e0518027078e1674822827501ba02ec0618c97038a04043928104820309d42ae87c48187028c013874709e60f1c2ce86e908161a742de80c30485028e05d80a281bb040413a912f0b7a0f1c2ce80dd020e04ec8518780827716f4013824b01ba1d1c2bd82750b3a0fc415785ea820f009c06e874704ea167401a84cb07e217ac09d857b0b7a009c13a8106827709d406e80270e8e132c01a855481bb09d41f984070456194c314804900aa04ec01a82bf03fe04b432c83470ea60374336862502b6057432191e10c9904ee21c85d30bb20f1c09d817520aa026c11e801304c2157a0bac4390ba616f41e38405080241a404d8735047a09841b0413b8c5210e42e985bd0456137c09d840520d2026c11e91af0c8609841a3815b06c20744395413b8ba616042de83fb20aa026c11e84b70a09041e2aa82af049502ee204847704ea102c41f4027804e101c01bc0290255009e2058409006e16742c285bd04ea11dc2c48026806f09d42068cdf0442088c1e380bb020a0404154803681ab08842de827504c607b410781c48187192c12f40bb881602ec11082230186) (q (ReplayFast.packedGroup 6 0xf0423e849d09c502362d08106808309f435c402d805a00fc2c880230d1a00242e3875b011a010403486d710f221bc06d80b301e314c41d040b394ce03c4338854d04ee1a8c05940f18432299460f83c101e2294206dc68d017614d44e9408d8dae01a43c740418b8e1d6c3468009007e01a402080090b221b5c4378f1d011a02ec2988900811b23fc29a892e80831e3c825403f851e1d9c0c480da805b005c011c6130482012c0118041011a00b401f408d84e641d404283448083012c011813f11664062016c4bf008219bc14482730c26012c23c90230399008e24c8023023e211c08c40238b6a00b401186130c0e384423680fd108e023207ec3a5092d02362368277095e10d4079849a805b008c41e80a70202184c415802d08d6418c2ba857101fa181c257820b061d00b641e80a7020229f42d282c912b62abc23085f721e9008e1648101107a029c0168a39079e48cc0118119024e047c2d989a7040214f444d83a5051602341aa85ff144e2b6c3d18b0b001242da016c83d02020f3c919834d01fa216423682730046184c2e8843303e2134c04287b1005a00ec20b9002823311b4309844f0c5611442be83d5074a181c1aa9075095d023660b8a5b183221c44c74075853e258c00a860f0a3e005400289bb031a276c4e283c10b6a01d44d6808d09cd01d600281090012183c2cb822f129604644ef4037845e01d40848036811b26b429989de80eb14440da8257008a144c288808d0fde09d400a81cb0c1e156c4db8074811b0114289851104ea20fc09b808c825f0744048412d8b2e1952090c4a3080904662618038822300244d9895b01ea0482014c28f0172100c3c38372800b2b640848029002e14443f78511000a0fcc1f74005821200a456c8257002e0232001c0030009041e001814a820b000c63140fb80060b02077c0030d290196001806480ff000c03f40d580060d8a061c003209102d600186248153000c1ad409d800647a204dc0030da5025e0019158812b000c3a540918006432a046ceff023a23da037c1090a2d01b60df84e080a301443d2406b83ba16ca028c4a100a1019e2e7887a80b7173c14d40518b9e17b4007832709a2102c182876708321044028860d0ba2166413a912f0536035404e40519362003c17680090282003c02882ed001246a438686b71c4225ba028c1fd138d003e4e3800f00a2016c28a89c480a3144c0c98b96807314d410c8382801f06340078513007100fe01182b2807300fc3e98038807f010405389c08073184c01c8289039a19ba01cc5bf12e9003e01f800f008a016a007c00f007206040848bc3181614cc87a8409122500e60078045178630048388c0b0a6643d42d1850f1811003e028895902ee06f40078233007101464ac8177002e06f400785b7051e125457784c9091500fe01f805b08120ac402881711381014602880092096019c52885351815019e061914080a30a3c2db8479229a125490584c904ce02e201fc5130319003e52a8a35001e03ec0b3400f898211843e781a50775001e2ca8c868007003c00180071a7e1cfc38285c6800f00fc3ad8006807f1afc033400f801e00fc09588ca801f00fc001800f0e7e1c1484785c1119e168c04b400f800600fc03587e100da233c6e88051001d01b600185bf051901ae037806d098632fc29688cf0a6a14cc406822f112100fe01f8003001e0a7c00b8069821200a201fc0070eb61afc035400f8122000c007809500d2003c001908f013600fc04688348137000c034908f0122003c467808d8c9e023201fc177000601a4847800f0fe200fc3dc409180d2024400140978a0e1f8204ac0a700d221242d285c100050246283808da1321f82034c00f00d21d6c39e86bf00d634fc033406b8d1e20a2034c75b0d7e01a42cd873d00de01b4084806b0cde193c29e80670fc2130c297406b8eb61afc347895b0c3a1c44035806f106a1d040e1882280d31afc035806d0d1e086c40840678d1e2582007c0070eb61afc0b140078b8e000e3f6810508221f240078007000601ac036806704a21fc46e4827d0d7e1b343ec90890f2d019e035806f00d2365477680671f19003e0018007001e0a542d8806b00de01a4046885504f20f0c7c98eef0d8604c4099871b0c2a23444678d3f11b102360018007001e0a542d8806b00de01a413e8f931dde019e09881331bad003e035806f10ca217441c828323621b1436387170f061d0484588c110b5001e3e4808d000e11ec035806d001d0146035806d0d7e3722007c06705ad001e028800f012204cc00381190262375a048c00f000e023426f800300d201b40488ee5052a05141898dbd082a3772048c27d0f91023600187f0800f003c0038599236a041c22585af0ac9003e003800f035206ac05b80352189003e035806d1f12001c007851110d5003e035806d001e3e1a033c5a700a314343f0400f89563dd2001c0070b3217442d6860d011a434c001800f1ca618e428d805103be4312028c29100ce02e4115806b00da1d7c7bf80d1047a0f12007c0a90006001c046809b00d601b42058f7500da01ac3af90d300a244e47c084191c5601b40358091012e025483490551f0607cc71b8803001d02a60018007011a026c3af90d30b5a17442cc80670292126486f8df920aa02143ca8ada813718342d6851a8007) (ReplayFast.packedGroup 6 0x150c4108104812b00ac13a89c50b8e1d6c35f86b1010e238c4868237008100ae0438a17002227142f68b190a7e294c04a82df051a00aa04aca4f021201663d28a50802327142e387650da21d6481387610e021d6c35f822b0b42021c04a80a9142e1ffc25691d116321bac0ea80cb073e016404e83d3220a00440b2812313f902a64e285c70bda0ff405480b90eb2409c3ad8087017605dc54586cf0dd6180c07540b98172025404380bd142e05dc54540bd938a02e404a85a1017a1ffc08389ee817b271405c80f70b8e1d9436887610e021d6c35f822b0b4205dc05d841d1592238c25691d1163215140a6877503f6016205cc5ed07fa27142e380a9810e2d54563809b8432018a04ac9c50b8e1d943688759204e1d84380875b0d7e08ac2d08095095a474458c86eb019607e40ea839f0346016204ac08716b1016613e924304d615ac10f821d02461a0433f86e1012a02a42a3805909dd003e52a89c50b8e1d6c3988a5110da0b9426086b10bda00b40078801146a41fc84e4097810e27144c0816b1671021e4e2804b012e271404385c70eb61cf401189c70b4228bc4e140978f4a021e4e2802307fa2702021c9c51816423c703875b01e61afc0218bc3143614cc7cc407fa11e1d6c35f8e070a4a234a03dc2eb08360632032c2ed0319018e3b286d10eb61afc56791d100f6490a029c5111629013623d865e8077227c3c6403593de02ec563402b8baa08a47ed4013982e02ec52e40038056177c2af809b006a000c2878012806b00d401d85770b32014c124804c80a700ac01a8d790076351c0e88c61018e000c193829f040a1aa48c88cee806b179c01585df0572014c04d849900c6000c01d8035064e00ac2bb8599049227d412b8a6f1b3235dc6c78d93071a074c0324053807615dc12485e70056177c15c805280c700ac2ef855f0b36179c2cc859d005a38140e2885280a7166c2cc823f02e20eba01dc003013611ec01585e70bbe157c287853d21de07142cd85990b3a214c016803a809b095c6c5403b81be0c0a001c003006a31a40c6803b18ca0ca4639403b8202000c01d84df0056315c2ef82cb0abe31cc63684f7012e0e3403f8c4e807716742cd830506ba000c61b802b18ae179c0e5808103a2073c627833118a500d61fd809a8007026c1fd818d000600ec0c6859b0b3a0c1405c4003831a000c01a803b865e0cac6e3403581720632001c003005635f42ce859b0bca062c2ef85990abe371c01d8429021e33b402983851b8601341c6830b006a140406a8d4c80a700ac2ef855f00a6026a01dc02b0bbe157c2ce859b0bca062c04d803b1b86014e16580d307d2018a01dc09b1a5a129c6e3802b0bbe157c6be80c70b3616742f2818b06ba014c19d838d209e120c37a86f3057e34c407783411b4e10ac13f83e88007166c2ce85e50316063401585df065a02f42af8d330076120c6e78035072a000c08a8cf2800734cc0158d8314de014c04d87550006191c6d686ab07d207d41a18087034e35b201dcd330056360c04d859b0b3a0b4c165803b01a6331c1f48117143a36b205ec59d031a0cb41ae802b0b3210a40878d8319e603246e782cb017a326a064c18d065a00ac6c185df0abe043c1ca810109ee03546a940b99b6a36ec1968c64813700ac2ef855f0b3615c42cc8575091a31bc27a8516812f00ac53780cf18ad018e0158d7d1b4e34b41508c94807b26ec17789ac805700f40158131024d00f6093829f0206137c27b84fd007a043c3a88063055a02e404b8d2d1a72334c693811303c2329c04d8327067234ac69980c901f5026e2cd859d031a08ec15d4097821e16642ce80c5022a33b467c8ce5073a078404b809b22a61a1418e8155064e246a05cc10f020631bc09384df0bca179c2cc859d189631ec6348c6103c2408c05c8453085102e6193833918ca31cc06680fa80c70464670403d8056049c2cd803d00c6317201ec03d0056049c2cd80631a4500f601581270b3600f46708063849a0834060403d818a00f408184fd18de11ec015812709ee19bc115829f0b3615dc2cc859d021644cc82e86890c8a055c03184a7064e0834214885306063794837402b824e040c2cd85730b3200ac10482110dba0acc287855b0266096c209813b1c1e0c8c05c8853014e0c0c2cd859910a6423c3ad82070d7a1c442f2859b0bce167443589b5087a166c4e0413b824e0ab40c6859b0206167433c84fd003e00d4185834f102a0a0c18141338206143c0c68d990266363c1968c5c8267049c2cd802b0b32214c02583fb1b3a348c23884ab10d5049e093802b0f26166412b859b0b3a214c4a88815005a486418182811b15049e3c98577024e079c0f28248824f00ac09384170266060c1b9811b09d504ce0c6859b0bce16746cc8c5d065e0cb46c68d8f060a0b440b441278b3616640934119884e3172081c11902061664015859b024f2c5c12f80c1062a348a081c02b0232049c08181318ae215dc09882ad049504c62b88577048d049e2cc859b0b3a214c40a80c1014e26d43ef895c8233166c2cc8468820700ac0f2859b0b3a065c00f80310202105c08181190182310425c8c4a8233103c20b802b02320cdc637847b0b3a00242cd886b018212c408a811719450466015859b0b32214a080c59b0b32145a07ec5cf0871036e10c86a08167)))) (q (q (ReplayFast.packedGroup 6 0x3413a80b91366171c3ad8699177501ee01a806f031a171c3ad87310eba13ec4d5406f881e00b4004803500de46dc4de8563135d01be01a85370a6226aa030c04b006b0034161803480bb171c3b286d123a23d9c58c40358b8e1d6c39e8731001a2584298817c801b00341d04013817a003a006c0130046134418180130b8e1d6c398886d05ca1cf4025800d00de02ea006c05d001e171c298870509a2164401a8013014e171c3ad8731009621b41728479070e09cc30e81f1019a017481a8ce71e9e065482a83a30f3a028c29f858b0fce251c0068e3680bb0184009402b889a003a009c4d10d66171c3ac802b002601ec046805d0a621e3c04d8a7280bb004c359802b00f6164436b80090b8e1d6404686b10e620174041909d14e629341ef886c811b16442238a2313ce287c4c086d70b42036a03dc0bb0d6605dc015873d0e6201ec4b0886d05ca01be673833b06d5004e2df80f70812004c03780ba8027101c009405d8056032c4fd4013805603dc2e387050d66134400989e713f61e3c06e401389a21644046805d001e32c40708012811b1344298887914e62024046405d8e620174172889f0e7500ae2e387050d661cc42688591005a11dc015913f001e035451c86d70f42206c0bb87fa81ab01c4644838901760b94436880a805705c401586b301e21a3405d802d01ee1cc402e82e51e9e098a044c477013a1cec09a838880bb21b4535402b8b8e1c1435986b109a216fc2c88a390056124c33e800f05920174044402b89a228e401680f7005603844f584070175032e065808313cd01ee06580d501ee036404189e7150e01ec54840d9956e27ec56f807b80f641e206ac0cb12aa12cc041898111020bbc0c68e8d0a1e2a42041c27d0105032e29c85c70eb2409c239861b13ce27ec0f786ea810746dc3bc845724210176164895b01e6165c2158083005a171c1ec873b0eb60b9439886bf0196296c60c853511a61b5c08f80d902460174341835d08c9032e0bb886d14bd020e4ad8a6102ee275202ec17b0e75015e139820d038a47840d7829f06c2190c02b81d122361cd433d809080a71044239805d04e619d406a80832052187c0d7829f04b608342f4829d01460e2c029862f06c2190c1ab80cb025d0356239843900a50176212841d084606d40ed80d50096017206ac1b5084610740ed830501a900f6025803d13a90356329809481a709cc066c61d0085032630e8275012d000e00183b8818f000c1cb40bd8006070a05cc00308cd02a6001816e813b000c2ed409780060e6a04ac00305b9022e001822c80fb000c03e406d800603a202cc0031cb9014e00188748087000c2f54035996221aa010c01f0042133a015ca3b02ee2ac200bc017031a00ac01a804300b2029c0118053164624cc3ef8bf680a7029c1398053124e23fc516891f08f201fc49740538b42029c030800f1c3e2c2c33b80f300a601b44d94053814e2c2c139802300a61d6c35f84730fee04f2030c00300c1016620380a70046160c01a8059164640c444291b680b3029c01580350b06003c01180530eb61c142c88059196201b45348535185101b623e879080b31afc60d8a5b10ee46c43c881b7085e3e62029d08f0619010e2068003009611e413980350056029c011861d0bd60e6c0078439136a205418183c108b6423c1a891b70eb646ac388811f08821474221403589e200ae0538a7d00462b74847875b0d7e00ac4f980ed12c100ae30e8023014e2b7453e820d07ee157a008c16d0b561202007c011130601b4015818d0086003c2058009006a0164288808b17c2014c56382e9042e46fa045c7a509ca003a01ac00f083200d4007840b124900d60368463006a0762043c29b031901b64d2800f01fa05e202cc00f0a222564007802b00b206cc0bc818d043201b45e1808717c2244c17491bf083224a2036c00f00b206cc1278ff50a4219d40368e5880b300444c1405180120f82008c959002200d620c800e802300440bb8043137e00d403c816d029e01440dd89b0806b00d402c4051801e271c0288010810f102c00740438822003a01ac511001d00ae28a800e8023003c28889c0801f27140158011138e00b4002800f162a171c3ad873d0d7e08cc5288ac70086183c605819d0a6a130c63e86690a51003e00889c5138e00b41198005001e101c01a400f802227144e3802d046600140bb800e808700444e389c5005a08cc02180f714a605dc56440438022271c4e2802d046600140438ac716aa294460485c70ce21d6c3b282770d7e1b442ac82a280572714043822b002d00464e28087002e27140158043017600442e3875b0e6221b4172873d01ce0dac19d836719ce2692021c5ed025600ac008819d138a021c5aa8e0b158d00ae045802b04ea27142e3875b0d7e1ac40438095213a03cc80c804516aa010c2398040812b022c0158011138a021c5638a8b045e0424555895b0a660b7a045c02b04ea00444e285c70eb61cf439885a1010e28bc045809515562a2c5658aa7247e063455c841b12b5025600889c50b8e1d6c398886d05ca14c426086bf0d621d642d08f991206115c0208096811700442988095138a16842e3875b0e7a00ac517808720960274045841d201d02764e2904b08ae00ac13a80110b8e1d94368875b0d7e1ac425691d116320b7c02081d50196) (ReplayFast.packedGroup 6 0x9a2002c45b0009007e00e85350a6614c401a807b045e003200dc0030255006603c8034802b000c00a400580f20182001c027000a144400d8a390a2a00643078003054e377407c4003800a14540c6800300b60a3c2d685110032174401080c70636007c0c84021800a173c28a818d004e016c17285110d1a21ac00d878f0b5a008430785d1005e10840148215044e022c242402f8f1e16b4060815f081621ba014c0050b9e009c288801b147211e48a685d122f21e3c00185d5084205cc43780291e32029404280f30b5204e4055818708923c1a00dc003000a1444346860f0ba2006c01789b3114621aa017c01b000a008430785d1005e152c1198457083216b40b6812d12ad00be002801b0a2200bc20589b4805f164c010801b000a14540c68019005e255c49a895f0842238c0a78a7112aa00cc0078459100a01343b940338ba200148bc83c90112474c1728961067630346ed836a805f164c0028021003614540c685ad0032183c0bb893f084205b40a78a71025a24f422c800f01120a9c033401b800a145430785110ba2006c13282750e52003c1ec821307ad006e010868d000a16b4288860f10d6006c0af84190181006e0028515031a1a341ec800903c6006a002c005004f00fc00140218042009c00c80a30c1e1744017803704ca08cc006806f01622602017c0030042009c031804f00d202e2013c003051219bc2ad827a8043008401381a10005009e01082330ba2183c1328515031a009c0e08275012e003c4c083c10a96115c00c868d005e2a44543815900a100be01780bf23521064487402f8e121bfc4c4817f12fd009e01082331302183c13a8097001e144454784190e4e2442010c003048a14444a8401b806214444ae40138b9e3ea2001c0130b5a00642e885150ece00e4001801b031a14442e780270535006e00985ad003600e42e880190a2a1d9c001802107a20634019851104ea095401782990535000e001832480431d9c00985ad0c1e04840108275225e10ec05481c48043004c00d8039004214540c685110d1a173c24880ff02d900860098515006616b428880190ba201f41d8830b003e089401080588073106400940338816004a017c01b011e004a013c3f51dfe030200dc01b0026183c2e7879a8037094c2954013800a0ac400940058062007400d8005014d006e2cb80190146130c346860f001216d401c8032802700ec00d80270036144c0c68005003a1a34307805d00461bc400940278a26006403a802c8037003429b809d0036002c0188027005a09e40eb40198c1e153400c855e80371a3430785d11146002200cc50f0ece0064283850d00d610ec04e4019831a0064346801b005e01dc22a800f0a1a141c041801d011a003418483b32029006630785d104ca19c4022803d0a9a183c00c82ab06e62acc0c340458c1e15342af403d8a9a183c2af80710ce216cc0f380d106bd009608f88448017014c106861d008a027c138803d0a92002c09281b500f2015c13283050192043c0c6855f0b1e01cc28b811b09ea0b9c1628561063200940b080d70b9a074428c80c2808b01e4214803d803a076c484850f04e208340da861d053e06bc29e864b03ea027c02280e504b2155c1c583a903961d4403c8057008604dc0498359019e00f40e78090807b003401e86f8808b192c0fa9131008a0284052879e808b143c3258423041a09dc0da800d0a7a09c405186230efe44c4431855300ba02ec064800f0bf202bc02240bb8812008a05cc177001b00344ea4075801a01d2059c00d01c5029e0068184814700344ed409d801a214a04dc00d02510236006888e81070034462407f801a28fa03dc00d156901be0068b4280c7003454a4061801a2b0202ec00d139d013e0068a208097003453a4045801a2f72020c00d15c500ee00689ac806b00344fc4033801a252a018c00d12c500b6006898c804f00344bc4023801a26ea00ec00d13bd006623c809c802f00c400e80330031003601184a7001a00ec01a8017005a00244da89d7111a423c079875b0d7a1c440138479009e02cc4a2800f031e174c0698986804f00d40068017005a275c01d8023094e00248db908f043226a4025853300c6261a00bc03b001a00d4011801713ae009c4d4846100823e643594041846628e2013c035001a005c4eb803b004616442e382c30eb61c144a286bf13a614d44698cb1023e11fc0074017801a00d401185bf002e103401380e5128a48fc4c3804108b2160c0074041801a00d407389d2802f00d42048016806b00d42df8044807716fc01d8041008b00141fe4041801a257201dc00d12ba00d6016826c8047003401a803b12ba008c4c3800d0b8e1d6c35f89d3008209d44a28219033a490c34689d68083186c239800d013a01744eb4023801a00ec4ae803508e6008c139805313ae251403f89d28077042401ac5c7001a256c4e48035130a01044a18045043200ec016800913a2039c0314045801a01144e44041801a00dc4e440358046003409589c8801b00d403c800c806b01842e3875b0d7a00b401a806f031a01ec00791cf130201044d98083054a2efa041c5c70d321d6a020c0610b8e1d6c35e806f031a01ec00791cf130200b4006803504ea1afc35887050b2211cc3d08aa900822efa03dc06f006a1344109803500f6171c3ad873110da)) (q (ReplayFast.packedGroup 5 0x3fe400e801502da003c00581108023007400f816c801b0074003800d00be05b2006c007002200bc0068013022a3d6c00fc099003a001c00f4013813200740038013003f008477f4011801208ac7ae8fa9018a482408a8776800b002405b803f000900260128008801b00740b64009800e008c008800300360a5c007801f1472005400486d70efa21ac40a80390e06002e006800a803f006c0158439035e228c01d8305042639bc00f81370c5a0c7c775401f9eb639bc7918113023a05b2008c47906ba10e4001802b006200ec01a80190c62004401b801f007a00a2008c001006a00f47ee81d101023ba409a811d002100a67f580291cd9007e6ee8c3f0701004600f80108083007c07f403f803e195a01ec01f0b5500161bf80048077152c0024039803e254201bc01f06e500d600f82948067173c002402b8b96001200cc0050a2a001420c8fab00323c9c73a8e311ec10066002802b1b3645ac0108ff7002a00946ee851101f20062016c325002a38da015cd9b010e008605683f5000a172426d806c802700142e780131be200bc7d3400f8056001400785110a2a275c032802d07ae00842a583028063375c002400f800a11e400789af078213b428889d6805b14c44f0402b802a26f200fc0050b9e007a012c50d0009008e2088004803f001400f843902f1007e0028511002a001c18280030e260c0c0118025003e11f481a886a804b0fec0434023800a186421c8032803f0c141098ff8803b1064002400d88fa0092005c0050b5e11ec23e8405001e377401540078a2a001600a801f000a002c04e4005806200d400e802d000a002400182750136011a002c023000e000c0024007805a2b5400e80370d5e1adc35890270d9a042400680070bae116c0108095007209f48e881f902ee01fc23881f710fd00e6084800d000605dc0254037a13a03d420980e4806b006c04e401d803e0034298801c806709cc0078042802b01e4205809d0812102c00a4005800a042404e401980321332017c32b031900a6196818c804f0cbc0c6400f88da003a012c3cf001d00862e9800e803f000c1fe401989a20bea002c021003a02cc0518005003e04ac3fe86bb0dfe04ac006807900c2143c3ae818c800b00642e98005001d0086005806302561ff40068041003e0084007802512b609f404a8db3003a009c22e81eb00f6066c2ad87f4804f09f436b876b215e2ba43be91810ace17ec21b89fc804b0084007800b00c604ac3fe8041003e09f411a4021803a174c005806302561ff40068041003e09f400c86d70ed62ba4857877d23020cec0104019835e025400c8008804317ec2b3847b004a) (q (ReplayFast.packedGroup 2 0x8c012800b003a001c006800f000210e40024001801208ac0168325057e39bc70c8dff0092015406b810d0cda02d40ad815d000243bc72d400f801a001c043400d8012005c00d800b003a001c00a80ad060a003400780411c79003e00a801b000e4064182400da0320302005c00d000e0064013801107f6) (ReplayFast.packedGroup 0 0x330006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34036 : (runProg 6 (evenMask 217) (s34036,get4 s34036 0) p34036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h15 h18 h20 h28 h29 h30 h64 h68 h75 h78 h80 h84 h90 h93 h104 h107 h108 h116 h117 h118 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u82 := (R u18 Z864 18)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s34036 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4224,(R Z7758 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5212,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u107 Z2226 107),Z5817,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3257,(R Z6739 u68 68),Z3257,Z3257⟩⟩,⟨⟨(R Z273 u14 14),Z4510,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1560,(R Z5325 u90 90),Z1560,Z1560⟩,⟨(R (R Z2423 u15 15) u43 43),Z6032,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3447,(R Z6853 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u78 Z484 78),(R Z4780 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1757,Z5459,Z1757,Z1757⟩,⟨Z2658,Z6244,Z2658,Z2658⟩,⟨Z3706,(R Z7046 u75 75),Z3706,Z3706⟩⟩,⟨⟨Z930,(R (R Z5117 u20 20) u84 84),Z930,Z930⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5659 u117 117),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2958 121),Z6512,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3885,Z7335,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4281 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1276 121),Z5245,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2284 108),(R Z5848 u117 117),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3317,(R (R (R Z6759 u68 68) u75 75) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z320 71),(R Z4575 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1614,(R Z5357 u90 90),Z1614,Z1614⟩,⟨(R u107 Z2444 107),Z6098,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3505,Z6885,Z3505,Z3505⟩⟩,⟨⟨(R u29 Z618 29),(R Z4855 u117 117),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u107 Z1805 107),(R Z5495 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2729,(R Z6308 u80 80),Z2729,Z2729⟩,⟨Z3754,(R Z7128 u28 28),Z3754,Z3754⟩⟩,⟨⟨Z1046,(R (R Z5137 u20 20) u84 84),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z5692,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),(R Z6566 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4006,(R Z7437 u80 80),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4330,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1388 u75 75),Z5267,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2320 u61 61),(R (R Z5962 u68 68) u75 75),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3352,(R (R Z6785 u68 68) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),Z4666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1663 1),(R Z5380 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z6146,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R Z6910 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z5065 u20 20) u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1893,(R Z5604 u117 117),Z1893,Z1893⟩,⟨Z2837,Z6408,Z2837,Z2837⟩,⟨Z3806,(R Z7176 u75 75),Z3806,Z3806⟩⟩,⟨⟨Z1110,(R (R Z5166 u20 20) u84 84),Z1110,Z1110⟩,⟨(R u57 Z2089 57),Z5725,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6628,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨(R (R Z4130 u20 20) u84 84),(R Z7589 u28 28),(R (R Z4130 u20 20) u84 84),(R (R Z4130 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4462,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1458 29),Z5296,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u62 Z2362 62),(R Z5994 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3390,(R (R Z6829 u28 28) u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4751 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u65 Z1704 65),(R (R Z5414 u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2626,(R (R Z6194 u28 28) u75 75),Z2626,Z2626⟩,⟨Z3651,Z6965,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1926,Z5633,Z1926,Z1926⟩,⟨(R u57 Z2936 57),(R Z6456 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3862,(R (R (R Z7252 u28 28) u75 75) u104 104),Z3862,Z3862⟩⟩,⟨⟨(R u7 Z1149 7),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u44 44),Z5762,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3202 126),(R (R Z6714 u68 68) u75 75),(R u126 Z3202 126),(R u126 Z3202 126)⟩,⟨(R (R Z4171 u20 20) u84 84),(R Z7696 u28 28),(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4237 u117 117),Z7769,(R u1 Z11 1)⟩,⟨(R u120 Z1217 120),Z5217,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5823,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3261,(R (R Z6743 u68 68) u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z290 78),Z4524,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1586,(R Z5342 u90 90),Z1586,Z1586⟩,⟨(R u107 Z2428 107),(R Z6044 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3471,(R Z6862 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4801,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1761,Z5466,Z1761,Z1761⟩,⟨(R u116 Z2694 116),(R Z6256 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3712,(R Z7071 u80 80),Z3712,Z3712⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5122 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5666,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2962 121),Z6532,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3915,Z7340,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4291 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5250,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2294 108),(R Z5859 u117 117),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3322,(R Z6766 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z325 71),Z4587,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1633,(R Z5363 u90 90),Z1633,Z1633⟩,⟨Z2458,(R Z6112 u80 80),Z2458,Z2458⟩,⟨Z3547,Z6890,Z3547,Z3547⟩⟩,⟨⟨(R u78 Z632 78),Z4877,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1819,(R Z5505 u117 117),Z1819,Z1819⟩,⟨(R Z2741 u61 61),(R Z6316 u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3760,(R Z7134 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R Z5142 u20 20) u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R Z5698 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z6576,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4022,(R (R Z7446 u28 28) u80 80),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4347,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1392 u75 75),(R Z5273 u117 117),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2336,(R (R Z5969 u68 68) u80 80),Z2336,Z2336⟩,⟨Z3359,(R (R Z6792 u68 68) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z341 7),Z4671,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1674 1),(R Z5392 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2542 121),(R Z6152 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z6920,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1898,Z5610,Z1898,Z1898⟩,⟨(R Z2849 u56 56),Z6416,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3825,(R (R Z7195 u75 75) u80 80),Z3825,Z3825⟩⟩,⟨⟨(R (R Z1127 u82 82) u118 118),(R (R Z5172 u20 20) u84 84),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u121 Z2115 121),Z5731,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R Z6636 u104 104),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,⟨(R (R Z4139 u20 20) u84 84),(R Z7594 u28 28),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4472,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5302,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6002 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3418,(R Z6836 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4757 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1723,Z5436,Z1723,Z1723⟩,⟨Z2633,(R Z6202 u75 75),Z2633,Z2633⟩,⟨Z3666,(R Z6992 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5090 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1930,(R Z5639 u117 117),Z1930,Z1930⟩,⟨(R u57 Z2945 57),Z6468,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3868,(R Z7265 u75 75),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z1165 71),(R Z5196 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u44 44),Z5767,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3209 126),(R Z6720 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩,⟨(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7733 u28 28),(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4255 u90 90),Z7800,(R u1 Z15 1)⟩,⟨(R u120 Z1228 120),Z5235,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5833 u117 117),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3293 126),(R (R (R Z6749 u68 68) u75 75) u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4551,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1598,(R Z5347 u90 90),Z1598,Z1598⟩,⟨(R u107 Z2434 107),(R Z6062 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3489,(R Z6868 u68 68),Z3489,Z3489⟩⟩,⟨⟨Z547,Z4832,Z547,Z547⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6272,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3735,(R Z7097 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z958,(R (R Z5127 u20 20) u84 84),Z958,Z958⟩,⟨(R u7 Z1986 7),Z5671,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6544 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3947,(R Z7361 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4307 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1358,Z5256,Z1358,Z1358⟩,⟨Z2302,(R Z5874 u68 68),Z2302,Z2302⟩,⟨Z3326,(R Z6772 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z329 71),Z4630,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1643,(R Z5368 u90 90),Z1643,Z1643⟩,⟨(R (R Z2477 u44 44) u64 64),Z6124,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3564,Z6894,Z3564,Z3564⟩⟩,⟨⟨(R u78 Z686 78),Z4892,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5593,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u62 Z2777 62),(R Z6328 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3776,Z7145,Z3776,Z3776⟩⟩,⟨⟨(R u18 Z1077 18),(R (R Z5149 u20 20) u84 84),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2035,Z5707,Z2035,Z2035⟩,⟨(R u121 Z3048 121),Z6592,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4042,(R Z7461 u80 80),Z4042,Z4042⟩⟩⟩,⟨⟨⟨Z88,Z4364,Z88,Z88⟩,⟨Z1430,Z5286,Z1430,Z1430⟩,⟨Z2345,(R Z5980 u68 68),Z2345,Z2345⟩,⟨Z3376,(R Z6811 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z363 71),(R Z4694 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1689 65),(R Z5397 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6172 u75 75),Z2560,Z2560⟩,⟨Z3619,(R Z6927 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R Z1918 u117 117),Z5616,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u120 Z2858 120),Z6428,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3837,(R (R Z7222 u75 75) u104 104),Z3837,Z3837⟩⟩,⟨⟨(R u7 Z1135 7),(R (R Z5177 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5737,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6656 u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R (R Z4152 u20 20) u84 84),(R Z7613 u104 104),(R (R Z4152 u20 20) u84 84),(R (R Z4152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4484,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u126 Z1541 126),(R Z5308 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2388 126),(R (R Z6009 u68 68) u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,(R (R Z6841 u28 28) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4762 u20 20) u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1734,Z5441,Z1734,Z1734⟩,⟨(R u116 Z2642 116),(R Z6212 u75 75),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3675,Z7016,Z3675,Z3675⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z5095 u20 20) u84 84),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1937,Z5646,Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z6484,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3876,(R Z7275 u75 75),Z3876,Z3876⟩⟩,⟨⟨(R u71 Z1172 71),(R Z5201 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2175 108),Z5773,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3230,(R (R Z6726 u68 68) u104 104),Z3230,Z3230⟩,⟨(R (R Z4187 u20 20) u84 84),(R Z7738 u28 28),(R (R Z4187 u20 20) u84 84),(R (R Z4187 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4271 u90 90),(R Z7818 u104 104),(R u65 Z19 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z5240,(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5839 u117 117),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3303 126),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4560,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1603 u93 93),(R Z5352 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2439 107),Z6080,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3498,(R (R Z6875 u68 68) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4847,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1788,Z5487,Z1788,Z1788⟩,⟨Z2722,(R Z6298 u80 80),Z2722,Z2722⟩,⟨Z3741,Z7111,Z3741,Z3741⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5132 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),Z5686,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6550 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z3986 u90 90),(R Z7416 u80 80),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4319,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1368,Z5262,Z1368,Z1368⟩,⟨Z2313,(R Z5956 u68 68),Z2313,Z2313⟩,⟨Z3337,(R (R Z6780 u68 68) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z333 71),Z4646,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1656 u80 80),(R Z5374 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2486 108),Z6134,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3572,Z6900,Z3572,Z3572⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z5060 u20 20) u84 84),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5600,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u62 Z2790 62),(R Z6346 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3789,Z7157,Z3789,Z3789⟩⟩,⟨⟨(R u18 Z1088 18),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R Z2053 u56 56),Z5712,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6609 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R (R Z4123 u20 20) u84 84),(R Z7568 u28 28),(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4426,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1443 u90 90),Z5291,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 Z2351 62),(R Z5988 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,(R Z6817 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),(R Z4719 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),(R Z5402 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u52 52),(R Z6184 u75 75),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3644,(R Z6939 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z811,(R (R (R Z5080 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨(R Z1922 u117 117),(R Z5628 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6446,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3858,(R (R Z7248 u28 28) u75 75),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R Z5748 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3195 126),(R Z6686 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨(R (R Z4163 u20 20) u84 84),Z7654,(R (R Z4163 u20 20) u84 84),(R (R Z4163 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z247,Z4494,Z247,Z247⟩,⟨(R u29 Z1554 29),(R Z5317 u90 90),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6020 u68 68),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3441,(R (R Z6847 u28 28) u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4767 u20 20) u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1746,Z5454,Z1746,Z1746⟩,⟨(R u116 Z2647 116),(R Z6230 u75 75),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3692,Z7026,Z3692,Z3692⟩⟩,⟨⟨(R u18 Z884 18),(R (R Z5100 u20 20) u84 84),(R u18 Z884 18),(R u18 Z884 18)⟩,⟨Z1950,Z5653,Z1950,Z1950⟩,⟨(R u121 Z2954 121),Z6498,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3880,Z7320,Z3880,Z3880⟩⟩,⟨⟨Z1182,(R Z5206 u90 90),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5781,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6733 u68 68) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨Z4208,(R Z7745 u28 28),Z4208,Z4208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4226,(R (R Z7760 u28 28) u104 104),(R u1 Z5 1)⟩,⟨(R Z1206 u56 56),Z5214,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2232 107),Z5818,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3258,(R Z6740 u68 68),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z287 78),Z4515,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u29 Z1566 29),(R Z5326 u90 90),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2425 u15 15),(R Z6034 u75 75),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3449,(R Z6857 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R Z490 u90 90),Z4783,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1758,(R Z5460 u117 117),Z1758,Z1758⟩,⟨Z2659,Z6248,Z2659,Z2659⟩,⟨Z3707,(R (R Z7048 u75 75) u104 104),Z3707,Z3707⟩⟩,⟨⟨Z932,(R (R Z5119 u20 20) u84 84),Z932,Z932⟩,⟨(R Z1972 u104 104),Z5661,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2959 121),(R Z6514 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3886,Z7336,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4283 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1277 121),Z5246,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2286 108),(R Z5849 u117 117),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3318,(R (R Z6761 u68 68) u75 75),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z321 71),Z4582,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5358 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),(R Z6102 u75 75),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3519,(R Z6886 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4857,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u107 Z1808 107),Z5498,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2735,(R (R Z6310 u28 28) u80 80),Z2735,Z2735⟩,⟨Z3756,(R Z7129 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z1050,(R (R Z5138 u20 20) u84 84),Z1050,Z1050⟩,⟨(R u71 Z2018 71),Z5693,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z6568 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4010,(R (R Z7439 u80 80) u104 104),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4332,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1389,Z5269,Z1389,Z1389⟩,⟨(R Z2321 u61 61),(R (R Z5964 u68 68) u75 75),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,(R (R Z6786 u68 68) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z338 7),Z4667,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1666 1),(R Z5381 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6148,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z6911 u75 75),Z3594,Z3594⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z5066 u20 20) u84 84),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1894,Z5606,Z1894,Z1894⟩,⟨Z2839,(R Z6410 u28 28),Z2839,Z2839⟩,⟨Z3809,(R (R Z7183 u75 75) u104 104),Z3809,Z3809⟩⟩,⟨⟨Z1116,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1116,Z1116⟩,⟨(R u57 Z2093 57),Z5726,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6630,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4131 u20 20) u84 84),(R Z7590 u28 28),(R (R Z4131 u20 20) u84 84),(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z163,Z4466,Z163,Z163⟩,⟨(R u29 Z1461 29),Z5297,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2365 62),(R Z5996 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3412,(R Z6831 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4752 u20 20) u84 84) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1706,(R Z5417 u90 90),Z1706,Z1706⟩,⟨Z2629,(R (R Z6196 u28 28) u75 75),Z2629,Z2629⟩,⟨Z3656,(R Z6972 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1927,(R Z5634 u117 117),Z1927,Z1927⟩,⟨(R u57 Z2939 57),Z6460,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3863,(R (R Z7254 u28 28) u75 75),Z3863,Z3863⟩⟩,⟨⟨(R u71 Z1158 71),(R (R Z5192 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2159 u44 44),Z5763,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3203 126),(R Z6715 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R (R Z4172 u20 20) u84 84),Z7705,(R (R Z4172 u20 20) u84 84),(R (R Z4172 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4240 u117 117),(R Z7771 u104 104),(R u1 Z12 1)⟩,⟨Z1222,(R Z5218 u117 117),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5824 u117 117),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3263,(R Z6745 u68 68),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z291 78),Z4528,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1588,(R Z5344 u90 90),Z1588,Z1588⟩,⟨Z2430,Z6050,Z2430,Z2430⟩,⟨Z3472,(R Z6863 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R (R Z518 u15 15) u43 43),Z4811,(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1762,Z5467,Z1762,Z1762⟩,⟨(R u116 Z2695 116),Z6260,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3713,(R (R Z7072 u28 28) u80 80),Z3713,Z3713⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1977,Z5667,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z6534 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3931,(R Z7353 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4292 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,Z5251,Z1341,Z1341⟩,⟨Z2295,(R Z5864 u117 117),Z2295,Z2295⟩,⟨Z3323,(R Z6767 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z326 71),Z4623,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1634,(R Z5365 u90 90),Z1634,Z1634⟩,⟨Z2463,Z6118,Z2463,Z2463⟩,⟨Z3550,(R Z6891 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z651 u93 93),Z4883,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1822,Z5508,Z1822,Z1822⟩,⟨(R Z2743 u61 61),(R Z6318 u80 80),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3762,(R Z7136 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5144 u20 20) u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z5701,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6580,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4023,(R (R (R Z7448 u28 28) u80 80) u104 104),Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4350,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1393 u75 75),Z5275,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2339,(R (R Z5970 u68 68) u80 80),Z2339,Z2339⟩,⟨Z3372,(R Z6807 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z342 7),(R Z4679 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1675 1),(R (R Z5393 u90 90) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2547 121),Z6160,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z6923,Z3614,Z3614⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z5071 u20 20) u84 84),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1899,Z5611,Z1899,Z1899⟩,⟨(R Z2850 u56 56),Z6420,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3830,(R (R (R Z7197 u75 75) u80 80) u104 104),Z3830,Z3830⟩⟩,⟨⟨(R (R Z1128 u82 82) u118 118),(R (R Z5173 u20 20) u84 84),(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R u121 Z2117 121),Z5732,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6644,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,⟨(R (R Z4142 u20 20) u84 84),(R Z7596 u28 28),(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4474,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5303 u117 117),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z6004 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3422,(R Z6838 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4758 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1724,Z5437,Z1724,Z1724⟩,⟨(R Z2634 u52 52),(R Z6204 u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3668,(R Z6993 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5091 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z5642,Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z6472,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3873,(R Z7266 u75 75),Z3873,Z3873⟩⟩,⟨⟨(R u71 Z1167 71),(R Z5197 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 Z2164 108),Z5768,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R Z6721 u28 28) u68 68),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,⟨(R (R Z4182 u20 20) u84 84),(R Z7734 u28 28),(R (R Z4182 u20 20) u84 84),(R (R Z4182 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4263 u90 90),Z7802,(R u1 Z16 1)⟩,⟨(R Z1229 u84 84),Z5236,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5834 u117 117),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3294 126),(R (R Z6751 u68 68) u75 75),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4552,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1600 u93 93),(R (R Z5348 u90 90) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2435,Z6068,Z2435,Z2435⟩,⟨Z3491,(R (R Z6869 u68 68) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z548,Z4838,Z548,Z548⟩,⟨Z1768,Z5481,Z1768,Z1768⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6276 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3737,Z7098,Z3737,Z3737⟩⟩,⟨⟨Z961,(R (R Z5128 u20 20) u84 84),Z961,Z961⟩,⟨(R u7 Z1987 7),Z5681,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6546 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z3955,Z7364,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4310 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1361,Z5258,Z1361,Z1361⟩,⟨Z2304,Z5918,Z2304,Z2304⟩,⟨Z3327,(R (R Z6774 u68 68) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z330 71),Z4632,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1650,(R (R Z5369 u90 90) u117 117),Z1650,Z1650⟩,⟨(R (R Z2479 u44 44) u64 64),Z6128,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3566,Z6895,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z687 78),Z4893,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u108 Z1846 108),(R Z5594 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2780 62),(R (R Z6330 u80 80) u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3778,(R Z7147 u104 104),Z3778,Z3778⟩⟩,⟨⟨Z1079,(R (R Z5150 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2041,Z5709,Z2041,Z2041⟩,⟨(R u121 Z3055 121),Z6600,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4046,(R (R Z7463 u80 80) u104 104),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4366,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1439,Z5287,Z1439,Z1439⟩,⟨Z2346,(R Z5982 u68 68),Z2346,Z2346⟩,⟨Z3378,(R Z6812 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u104 104),Z4702,(R (R (R Z386 u68 68) u80 80) u104 104),(R (R (R Z386 u68 68) u80 80) u104 104)⟩,⟨(R u65 Z1692 65),(R Z5398 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2566,(R (R Z6174 u75 75) u80 80),Z2566,Z2566⟩,⟨Z3620,Z6929,Z3620,Z3620⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1919,Z5625,Z1919,Z1919⟩,⟨(R u120 Z2859 120),(R Z6430 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3839,(R Z7231 u75 75),Z3839,Z3839⟩⟩,⟨⟨(R u7 Z1137 7),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5739 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6664,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R (R Z4160 u20 20) u84 84),(R Z7643 u28 28),(R (R Z4160 u20 20) u84 84),(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4486,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5309 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6010 u68 68) u104 104),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3428,(R (R Z6842 u28 28) u68 68),Z3428,Z3428⟩⟩,⟨⟨Z440,(R (R Z4763 u20 20) u84 84),Z440,Z440⟩,⟨Z1740,Z5443,Z1740,Z1740⟩,⟨(R u116 Z2643 116),(R (R Z6214 u75 75) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3689,(R Z7017 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u18 Z873 18),(R (R Z5096 u20 20) u84 84),(R u18 Z873 18),(R u18 Z873 18)⟩,⟨Z1945,(R Z5648 u117 117),Z1945,Z1945⟩,⟨(R u121 Z2951 121),Z6490,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3877,(R (R Z7278 u75 75) u104 104),Z3877,Z3877⟩⟩,⟨⟨(R u71 Z1174 71),(R Z5202 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2177 108),(R Z5775 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3231,(R Z6730 u68 68),Z3231,Z3231⟩,⟨(R Z4192 u90 90),(R Z7740 u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4272 u90 90),Z7820,(R u65 Z20 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5241,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u108 Z2279 108),Z5842,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6756 u68 68) u75 75),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4564,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1604,(R Z5353 u90 90),Z1604,Z1604⟩,⟨(R u107 Z2440 107),(R Z6082 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3500,(R (R Z6877 u68 68) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u108 Z588 108),Z4848,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1789 u43 43),Z5488,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2723,(R Z6300 u80 80),Z2723,Z2723⟩,⟨Z3749,(R Z7118 u28 28),Z3749,Z3749⟩⟩,⟨⟨Z1023,(R (R Z5133 u20 20) u84 84),Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5687,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6552 u28 28) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z3990,(R (R Z7418 u80 80) u104 104),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4322,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,Z5263,Z1369,Z1369⟩,⟨(R Z2316 u61 61),(R Z5957 u68 68),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3339,(R (R Z6782 u68 68) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z334,Z4647,Z334,Z334⟩,⟨(R Z1657 u80 80),(R Z5375 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6136,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3579,(R Z6901 u75 75),Z3579,Z3579⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z5061 u20 20) u84 84),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1871,Z5601,Z1871,Z1871⟩,⟨(R u62 Z2792 62),(R Z6348 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3801,(R Z7158 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u18 Z1089 18),(R (R Z5155 u20 20) u84 84),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R Z2054 u56 56),(R Z5713 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3059 121),(R Z6610 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4124 u20 20) u84 84),Z7572,(R (R Z4124 u20 20) u84 84),(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4439,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5292,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R (R Z5989 u28 28) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,(R (R Z6819 u28 28) u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z396 1),(R Z4720 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u65 Z1700 65),(R Z5406 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2589 116),(R Z6186 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3645,(R Z6940 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u18 (R u1 Z814 1) 18),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R Z1923 u117 117),Z5630,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6448,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3859,(R (R Z7249 u28 28) u75 75),Z3859,Z3859⟩⟩,⟨⟨(R u7 Z1145 7),(R (R Z5185 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2141,(R Z5749 u117 117),Z2141,Z2141⟩,⟨(R u126 Z3198 126),(R Z6688 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R (R Z4166 u20 20) u84 84),(R Z7668 u104 104),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4498 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u29 Z1555 29),(R Z5320 u90 90),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2401,(R Z6026 u68 68),Z2401,Z2401⟩,⟨Z3443,(R Z6848 u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z473 78),(R Z4768 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1750,Z5456,Z1750,Z1750⟩,⟨(R u116 Z2648 116),(R Z6232 u75 75),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3694,(R Z7037 u75 75),Z3694,Z3694⟩⟩,⟨⟨(R (R u18 Z887 18) u20 20),(R (R Z5101 u20 20) u84 84),(R (R u18 Z887 18) u20 20),(R (R u18 Z887 18) u20 20)⟩,⟨Z1955,Z5655,Z1955,Z1955⟩,⟨(R u121 Z2955 121),Z6500,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3881,(R Z7322 u28 28),Z3881,Z3881⟩⟩,⟨⟨Z1184,(R Z5207 u90 90),Z1184,Z1184⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5784 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6735 u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,⟨Z4212,(R (R Z7749 u28 28) u104 104),Z4212,Z4212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4228,(R (R Z7762 u28 28) u104 104),(R u1 Z6 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5215,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5821,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3259,(R Z6741 u68 68),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z288 78),Z4516,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1584,(R Z5340 u90 90),Z1584,Z1584⟩,⟨(R (R Z2426 u15 15) u43 43),(R Z6036 u75 75),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3469,(R (R Z6858 u68 68) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z496,(R Z4787 u90 90),Z496,Z496⟩,⟨Z1759,Z5462,Z1759,Z1759⟩,⟨Z2665,Z6252,Z2665,Z2665⟩,⟨Z3708,(R Z7050 u75 75),Z3708,Z3708⟩⟩,⟨⟨Z935,(R (R Z5120 u20 20) u84 84),Z935,Z935⟩,⟨(R (R Z1974 u104 104) u118 118),Z5664,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2960 121),(R Z6516 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3895,Z7337,Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4284 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5247,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 Z2287 108),Z5852,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3319,(R (R Z6763 u68 68) u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z322 71),Z4583,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5361 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z6104 u75 75),Z2451,Z2451⟩,⟨Z3545,Z6888,Z3545,Z3545⟩⟩,⟨⟨(R u78 Z626 78),Z4860,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1814,Z5501,Z1814,Z1814⟩,⟨Z2738,(R (R Z6312 u28 28) u80 80),Z2738,Z2738⟩,⟨Z3757,(R Z7130 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R Z1070 u93 93),(R (R Z5140 u20 20) u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),(R Z5694 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6572,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4018,(R (R Z7444 u28 28) u80 80),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4340,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1390 u75 75),Z5270,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2330,(R Z5966 u68 68),Z2330,Z2330⟩,⟨Z3355,(R (R Z6787 u68 68) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z339 7),Z4668,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1668 1),(R Z5390 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2535 121),(R Z6149 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R (R Z6912 u75 75) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5067 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1895,Z5607,Z1895,Z1895⟩,⟨Z2842,(R Z6412 u28 28),Z2842,Z2842⟩,⟨Z3823,(R (R Z7191 u75 75) u80 80),Z3823,Z3823⟩⟩,⟨⟨(R (R Z1124 u82 82) u118 118),(R (R Z5170 u20 20) u84 84),(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R Z2105 u43 43),(R Z5728 u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6632,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨(R (R Z4137 u20 20) u84 84),(R Z7591 u28 28),(R (R Z4137 u20 20) u84 84),(R (R Z4137 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4467,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1464 29),Z5298,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R Z2370 u14 14),(R Z5998 u68 68),(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3413,(R Z6832 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4753 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨Z2631,(R Z6198 u75 75),Z2631,Z2631⟩,⟨Z3658,Z6973,Z3658,Z3658⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1928,Z5636,Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z6464,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3864,(R (R Z7256 u28 28) u75 75),Z3864,Z3864⟩⟩,⟨⟨(R u71 Z1161 71),(R Z5193 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2160 u44 44),(R Z5764 u117 117),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u126 Z3205 126),(R (R Z6716 u68 68) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨(R (R (R Z4173 u20 20) u84 84) u117 117),(R Z7707 u104 104),(R (R (R Z4173 u20 20) u84 84) u117 117),(R (R (R Z4173 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4251,(R Z7777 u104 104),(R u1 Z13 1)⟩,⟨(R u120 Z1223 120),Z5220,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5828 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3291 126),(R Z6747 u68 68),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4540 u117 117),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1589,(R Z5345 u90 90),Z1589,Z1589⟩,⟨(R u107 Z2432 107),Z6052,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3473,(R (R Z6864 u68 68) u104 104),Z3473,Z3473⟩⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z4830,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨Z1763,(R Z5469 u117 117),Z1763,Z1763⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6264,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3715,(R Z7075 u80 80),Z3715,Z3715⟩⟩,⟨⟨Z943,(R (R Z5125 u20 20) u84 84),Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z5668 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),(R Z6538 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3935,(R Z7356 u28 28),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4300 u90 90) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1352,Z5252,Z1352,Z1352⟩,⟨Z2297,Z5868,Z2297,Z2297⟩,⟨Z3324,(R (R Z6769 u28 28) u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z327 71),Z4624,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1637,(R Z5366 u90 90),Z1637,Z1637⟩,⟨Z2469,Z6120,Z2469,Z2469⟩,⟨Z3551,Z6892,Z3551,Z3551⟩⟩,⟨⟨(R u78 Z683 78),Z4887,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1825,Z5588,Z1825,Z1825⟩,⟨(R Z2744 u61 61),(R Z6322 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3763,Z7138,Z3763,Z3763⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5146 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),(R Z5703 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3045 121),(R Z6582 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4026,(R (R Z7450 u28 28) u80 80),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4356 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1426,Z5276,Z1426,Z1426⟩,⟨Z2342,(R (R Z5972 u68 68) u80 80),Z2342,Z2342⟩,⟨Z3373,(R (R Z6808 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z343 7),Z4687,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1677 1),(R Z5395 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),Z6166,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,Z6925,Z3615,Z3615⟩⟩,⟨⟨Z775,(R (R Z5072 u20 20) u84 84),Z775,Z775⟩,⟨Z1902,(R Z5613 u117 117),Z1902,Z1902⟩,⟨(R u120 Z2856 120),Z6422,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3833,(R (R Z7217 u28 28) u75 75),Z3833,Z3833⟩⟩,⟨⟨Z1129,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5734 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3116 108),Z6652,(R u108 Z3116 108),(R u108 Z3116 108)⟩,⟨(R (R Z4146 u20 20) u84 84),Z7605,(R (R Z4146 u20 20) u84 84),(R (R Z4146 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4476,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5305,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6006 u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3424,(R (R Z6839 u28 28) u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4760 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1726,Z5438,Z1726,Z1726⟩,⟨(R Z2635 u52 52),(R Z6206 u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R Z6995 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5092 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1935,(R Z5643 u117 117),Z1935,Z1935⟩,⟨(R u57 Z2947 57),(R Z6474 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3874,(R (R Z7267 u75 75) u104 104),Z3874,Z3874⟩⟩,⟨⟨(R u71 Z1169 71),(R Z5198 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 Z2166 108),(R Z5770 u117 117),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3211,(R Z6723 u68 68),Z3211,Z3211⟩,⟨(R (R Z4183 u20 20) u84 84),(R Z7735 u28 28),(R (R Z4183 u20 20) u84 84),(R (R Z4183 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4266 u90 90),(R Z7803 u104 104),(R u1 Z17 1)⟩,⟨Z1235,Z5237,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5837,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6752 u68 68) u75 75),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4558,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1601 u93 93),(R Z5350 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2437,Z6074,Z2437,Z2437⟩,⟨Z3493,(R Z6871 u68 68),Z3493,Z3493⟩⟩,⟨⟨Z551,Z4839,Z551,Z551⟩,⟨Z1771,Z5482,Z1771,Z1771⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6284,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3738,Z7100,Z3738,Z3738⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5130 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5683 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z3978 u20 20) u84 84),(R Z7378 u104 104),(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4311 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),Z5260,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2306,Z5942,Z2306,Z2306⟩,⟨Z3328,(R Z6776 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z331 71),(R Z4636 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1653 u80 80),(R Z5371 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z6130 u28 28),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3569,(R Z6896 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u116 Z1847 116),Z5596,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2781 62),(R (R Z6332 u80 80) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3780,Z7152,Z3780,Z3780⟩⟩,⟨⟨(R u18 Z1082 18),(R (R Z5151 u20 20) u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2048,Z5710,Z2048,Z2048⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6602,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,⟨(R (R Z4121 u20 20) u84 84),(R (R Z7469 u80 80) u104 104),(R (R Z4121 u20 20) u84 84),(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4367,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5288 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2347,(R Z5984 u68 68),Z2347,Z2347⟩,⟨Z3380,(R (R Z6813 u68 68) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z387,Z4707,Z387,Z387⟩,⟨(R u65 Z1694 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u18 Z2570 18),(R (R Z6176 u75 75) u80 80),(R u18 Z2570 18),(R u18 Z2570 18)⟩,⟨Z3633,Z6931,Z3633,Z3633⟩⟩,⟨⟨(R (R Z782 u14 14) u15 15),(R (R (R Z5077 u20 20) u84 84) u90 90),(R (R Z782 u14 14) u15 15),(R (R Z782 u14 14) u15 15)⟩,⟨(R Z1920 u117 117),Z5626,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2860 120),(R Z6432 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3840,(R Z7232 u75 75),Z3840,Z3840⟩⟩,⟨⟨(R u7 Z1139 7),(R (R Z5181 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),Z6672,(R u62 Z3191 62),(R u62 Z3191 62)⟩,⟨(R (R Z4161 u20 20) u84 84),(R Z7649 u28 28),(R (R Z4161 u20 20) u84 84),(R (R Z4161 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4488,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5312,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2391 126),(R (R Z6012 u68 68) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,(R (R (R Z6843 u28 28) u68 68) u104 104),Z3430,Z3430⟩⟩,⟨⟨Z456,(R (R (R Z4764 u20 20) u84 84) u117 117),Z456,Z456⟩,⟨Z1743,Z5448,Z1743,Z1743⟩,⟨(R u116 Z2645 116),(R (R Z6216 u75 75) u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3690,(R Z7022 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u18 Z881 18),(R (R Z5097 u20 20) u84 84),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨Z1946,(R Z5649 u117 117),Z1946,Z1946⟩,⟨(R u121 Z2952 121),Z6492,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3878,(R Z7295 u80 80),Z3878,Z3878⟩⟩,⟨⟨(R u71 Z1175 71),(R Z5203 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2187,Z5777,Z2187,Z2187⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6731 u68 68) u75 75),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨Z4196,(R Z7741 u28 28),Z4196,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4275 u90 90),(R Z7824 u104 104),(R u65 Z21 65)⟩,⟨(R u57 (R u29 Z1253 29) 57),Z5242,(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R u108 Z2281 108),Z5845,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z6757 u68 68) u75 75),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4567,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1605 u93 93),(R Z5355 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2441,(R Z6084 u104 104),Z2441,Z2441⟩,⟨Z3501,(R Z6882 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),Z4849,(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨(R Z1790 u43 43),Z5492,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2725,(R Z6302 u80 80),Z2725,Z2725⟩,⟨Z3750,Z7121,Z3750,Z3750⟩⟩,⟨⟨(R u29 Z1032 29),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u7 Z1996 7),(R Z5689 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6558 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z3998,(R (R Z7424 u28 28) u80 80),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4324,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1372,(R Z5264 u117 117),Z1372,Z1372⟩,⟨(R Z2318 u61 61),(R Z5958 u68 68),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3341,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z335 7),Z4648,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1658 u80 80),(R Z5376 u90 90),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2507,Z6138,Z2507,Z2507⟩,⟨Z3589,(R Z6905 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z5062 u20 20) u84 84),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1879,Z5602,Z1879,Z1879⟩,⟨Z2825,Z6402,Z2825,Z2825⟩,⟨Z3803,(R Z7164 u104 104),Z3803,Z3803⟩⟩,⟨⟨Z1104,(R (R Z5156 u20 20) u84 84),Z1104,Z1104⟩,⟨(R Z2055 u56 56),Z5715,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6612 u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7578 u28 28),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1445 u84 84),Z5293,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 Z2356 62),(R (R Z5990 u28 28) u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3386,(R Z6821 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),Z4730,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1701 65),(R Z5407 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z6188 u75 75),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3647,(R (R Z6941 u80 80) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨Z1924,Z5631,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6452,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z3860,(R (R Z7250 u28 28) u75 75),Z3860,Z3860⟩⟩,⟨⟨(R u7 Z1146 7),(R (R Z5186 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z5752,Z2145,Z2145⟩,⟨(R u126 Z3199 126),Z6708,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R (R Z4168 u20 20) u84 84),(R Z7688 u28 28),(R (R Z4168 u20 20) u84 84),(R (R Z4168 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4500 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u29 Z1557 29),(R Z5321 u90 90),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2404,(R Z6028 u68 68),Z2404,Z2404⟩,⟨Z3445,(R Z6849 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z477 78),Z4772,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1755,Z5457,Z1755,Z1755⟩,⟨(R u116 Z2649 116),(R Z6236 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3696,(R Z7042 u75 75),Z3696,Z3696⟩⟩,⟨⟨Z917,(R (R Z5115 u20 20) u84 84),Z917,Z917⟩,⟨Z1957,Z5657,Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6506,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3882,Z7332,Z3882,Z3882⟩⟩,⟨⟨Z1196,Z5209,Z1196,Z1196⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5785 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3246,(R Z6737 u68 68),Z3246,Z3246⟩,⟨Z4216,(R Z7751 u28 28),Z4216,Z4216⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4234,(R Z7767 u28 28),(R u1 Z7 1)⟩,⟨(R u120 Z1212 120),Z5216,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5822,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3260,(R Z6742 u68 68),Z3260,Z3260⟩⟩,⟨⟨Z289,Z4523,Z289,Z289⟩,⟨Z1585,(R Z5341 u90 90),Z1585,Z1585⟩,⟨(R (R Z2427 u15 15) u43 43),Z6040,(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3470,(R Z6860 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R Z514 u15 15),(R Z4793 u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1760,Z5465,Z1760,Z1760⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6254 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3710,(R Z7063 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5121 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1975 u118 118),Z5665,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2961 121),Z6524,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z3903 u20 20) u84 84),(R Z7338 u104 104),(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4288 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z1296 18),Z5248,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u108 Z2288 108),(R Z5858 u117 117),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3320,(R (R Z6764 u68 68) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z324 71),Z4586,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5362 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6110 u80 80),Z2454,Z2454⟩,⟨Z3546,Z6889,Z3546,Z3546⟩⟩,⟨⟨(R u78 Z629 78),Z4862,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1818,Z5502,Z1818,Z1818⟩,⟨(R Z2740 u61 61),(R Z6314 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3759,(R (R Z7132 u28 28) u104 104),Z3759,Z3759⟩⟩,⟨⟨(R Z1072 u117 117),(R (R Z5141 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),Z5696,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z6574,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4019,(R (R Z7445 u28 28) u80 80),Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4344,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1391 u75 75),Z5271,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2334,(R Z5968 u68 68),Z2334,Z2334⟩,⟨Z3357,(R (R (R Z6788 u68 68) u80 80) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z340 7),Z4670,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u1 Z1672 1),(R Z5391 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),(R Z6150 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R Z6917 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5068 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1897,Z5609,Z1897,Z1897⟩,⟨(R Z2848 u56 56),Z6414,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3824,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3824,Z3824⟩⟩,⟨⟨(R Z1126 u118 118),(R (R Z5171 u20 20) u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5730,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z6634 u104 104),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨(R (R Z4138 u20 20) u84 84),(R (R Z7592 u28 28) u104 104),(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z194,Z4470,Z194,Z194⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5299 u117 117),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z6000 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3417,(R (R Z6834 u68 68) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4756 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1713,Z5435,Z1713,Z1713⟩,⟨Z2632,(R Z6200 u75 75),Z2632,Z2632⟩,⟨Z3663,Z6976,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5089 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1929,Z5637,Z1929,Z1929⟩,⟨(R u57 Z2941 57),Z6466,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3866,(R Z7258 u75 75),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z1163 71),(R Z5195 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2161,Z5766,Z2161,Z2161⟩,⟨(R u126 Z3206 126),(R Z6718 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z7713 u104 104),(R (R (R Z4175 u20 20) u84 84) u117 117),(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4254 u90 90),(R Z7798 u104 104),(R u1 Z14 1)⟩,⟨(R u120 Z1224 120),Z5221,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5831,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z6748 u68 68) u75 75),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z296,Z4548,Z296,Z296⟩,⟨Z1597,(R Z5346 u90 90),Z1597,Z1597⟩,⟨(R u107 Z2433 107),Z6056,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3488,(R Z6866 u68 68),Z3488,Z3488⟩⟩,⟨⟨Z546,Z4831,Z546,Z546⟩,⟨Z1764,Z5471,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6268,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3733,(R (R Z7077 u80 80) u104 104),Z3733,Z3733⟩⟩,⟨⟨Z954,(R (R Z5126 u20 20) u84 84),Z954,Z954⟩,⟨(R u7 Z1984 7),Z5670,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2965,(R Z6542 u28 28),Z2965,Z2965⟩,⟨Z3943,(R Z7359 u28 28),Z3943,Z3943⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4306 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1355,(R Z5254 u117 117),Z1355,Z1355⟩,⟨Z2299,(R Z5871 u117 117),Z2299,Z2299⟩,⟨Z3325,(R Z6771 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z328 71),Z4627,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1639,(R Z5367 u90 90),Z1639,Z1639⟩,⟨(R (R Z2475 u44 44) u64 64),Z6122,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3563,Z6893,Z3563,Z3563⟩⟩,⟨⟨(R u78 Z684 78),(R Z4890 u117 117),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1831,Z5592,Z1831,Z1831⟩,⟨(R Z2745 u61 61),(R Z6324 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3775,(R Z7140 u104 104),Z3775,Z3775⟩⟩,⟨⟨Z1076,(R (R Z5147 u20 20) u84 84),Z1076,Z1076⟩,⟨Z2031,(R Z5704 u117 117),Z2031,Z2031⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6584 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨Z4030,(R (R Z7452 u28 28) u80 80),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4362,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1427,Z5285,Z1427,Z1427⟩,⟨Z2344,(R Z5978 u68 68),Z2344,Z2344⟩,⟨Z3375,(R Z6810 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z344 7),Z4691,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1678 1),(R Z5396 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2556 u117 117),Z6168,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,Z6926,Z3616,Z3616⟩⟩,⟨⟨Z777,(R (R (R Z5073 u20 20) u84 84) u90 90),Z777,Z777⟩,⟨Z1908,Z5615,Z1908,Z1908⟩,⟨(R u120 Z2857 120),Z6424,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3835,(R Z7220 u75 75),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z1132 7),(R (R Z5176 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5736,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6654 u104 104),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,⟨(R (R Z4150 u20 20) u84 84),(R Z7607 u104 104),(R (R Z4150 u20 20) u84 84),(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4482,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u29 Z1473 29) u61 61),Z5306,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u126 Z2386 126),(R Z6008 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,(R (R Z6840 u28 28) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4761 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1729,(R Z5439 u117 117),Z1729,Z1729⟩,⟨(R Z2637 u52 52),(R Z6208 u75 75),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3672,Z7003,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5094 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1936,Z5645,Z1936,Z1936⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6476 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z3875,(R (R Z7273 u75 75) u104 104),Z3875,Z3875⟩⟩,⟨⟨(R u71 Z1171 71),(R Z5200 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2173 108),Z5772,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3228,(R Z6725 u68 68),Z3228,Z3228⟩,⟨(R (R Z4184 u20 20) u84 84),(R (R Z7736 u28 28) u104 104),(R (R Z4184 u20 20) u84 84),(R (R Z4184 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4267 u90 90),(R Z7809 u104 104),(R u1 Z18 1)⟩,⟨(R u57 Z1239 57),Z5239,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5838,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3302 126),(R (R Z6753 u68 68) u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4559,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1602 u93 93),(R Z5351 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2438 107),Z6076,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3495,(R Z6873 u68 68),Z3495,Z3495⟩⟩,⟨⟨Z557,Z4843,Z557,Z557⟩,⟨(R Z1787 u43 43),Z5486,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6292,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3739,(R Z7102 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5131 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z5685,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6549 u28 28) u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z3979 u20 20) u84 84),(R (R Z7413 u28 28) u80 80),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4318,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1365 u28 28),Z5261,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z5954 u68 68),Z2310,Z2310⟩,⟨Z3333,(R Z6778 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z332 71),Z4643,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1655 u80 80),(R Z5372 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u108 Z2481 108),(R Z6132 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3570,Z6898,Z3570,Z3570⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5058 u20 20) u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5598,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u62 Z2789 62),(R Z6340 u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3782,(R Z7153 u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u18 Z1083 18),(R (R Z5152 u20 20) u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2052,Z5711,Z2052,Z2052⟩,⟨(R u121 Z3057 121),Z6606,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4122 u20 20) u84 84),(R (R Z7474 u80 80) u104 104),(R (R Z4122 u20 20) u84 84),(R (R Z4122 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4422,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5290,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2348,(R Z5986 u68 68),Z2348,Z2348⟩,⟨Z3382,(R Z6815 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),(R Z4715 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1695 65),(R Z5401 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u18 Z2579 18),(R Z6182 u75 75),(R u18 Z2579 18),(R u18 Z2579 18)⟩,⟨Z3642,(R Z6934 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R Z783 u15 15),(R (R (R Z5078 u20 20) u84 84) u90 90),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R Z1921 u117 117),Z5627,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2877 u117 117),Z6440,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3854,(R (R Z7243 u75 75) u104 104),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z1141 7),(R (R Z5182 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5742,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6680 u104 104),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,⟨(R (R Z4162 u20 20) u84 84),(R Z7651 u28 28),(R (R Z4162 u20 20) u84 84),(R (R Z4162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4490,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1553,(R Z5316 u90 90),Z1553,Z1553⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6018 u68 68),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3434,(R (R Z6845 u28 28) u68 68),Z3434,Z3434⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4766 u20 20) u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1744,Z5452,Z1744,Z1744⟩,⟨(R u116 Z2646 116),(R Z6224 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3691,Z7024,Z3691,Z3691⟩⟩,⟨⟨(R u18 Z882 18),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1949,Z5652,Z1949,Z1949⟩,⟨(R u121 Z2953 121),(R Z6494 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3879,(R (R Z7297 u28 28) u80 80),Z3879,Z3879⟩⟩,⟨⟨Z1177,(R (R Z5204 u90 90) u117 117),Z1177,Z1177⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5778,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6732 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨Z4206,(R (R Z7743 u28 28) u104 104),Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4276 u90 90),(R Z7834 u104 104),(R u65 Z22 65)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5243 u117 117),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u108 Z2282 108),Z5846,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3306 126),(R (R Z6758 u68 68) u75 75),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1606,(R Z5356 u90 90),Z1606,Z1606⟩,⟨Z2443,Z6092,Z2443,Z2443⟩,⟨Z3503,(R Z6884 u75 75),Z3503,Z3503⟩⟩,⟨⟨Z599,Z4853,Z599,Z599⟩,⟨(R Z1791 u43 43),Z5494,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2726,(R Z6304 u80 80),Z2726,Z2726⟩,⟨Z3753,(R Z7123 u104 104),Z3753,Z3753⟩⟩,⟨⟨(R u29 Z1038 29),(R (R Z5136 u20 20) u84 84),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u7 Z1997 7),Z5691,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z6560 u28 28),Z3018,Z3018⟩,⟨Z4002,(R Z7427 u80 80),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1385,Z5266,Z1385,Z1385⟩,⟨(R Z2319 u61 61),(R Z5960 u68 68),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3351,(R (R Z6784 u68 68) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z336 7),(R Z4660 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1659,(R Z5377 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z6144,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z6909 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R Z5063 u20 20) u84 84),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1885,Z5603,Z1885,Z1885⟩,⟨Z2836,Z6404,Z2836,Z2836⟩,⟨Z3805,(R Z7166 u104 104),Z3805,Z3805⟩⟩,⟨⟨Z1105,(R (R Z5165 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2083,Z5716,Z2083,Z2083⟩,⟨Z3071,Z6618,Z3071,Z3071⟩,⟨(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7588 u28 28),(R (R (R Z4128 u20 20) u84 84) u90 90),(R (R (R Z4128 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z156,(R Z4456 u117 117),Z156,Z156⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5294 u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2360 62),(R (R Z5992 u28 28) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R (R Z6824 u68 68) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z401 1),Z4731,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u65 Z1703 65),(R Z5411 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6192 u75 75),Z2613,Z2613⟩,⟨Z3649,(R Z6961 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z5632,Z1925,Z1925⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6454 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,⟨Z3861,(R (R Z7251 u28 28) u75 75),Z3861,Z3861⟩⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2154,Z5761,Z2154,Z2154⟩,⟨(R u126 Z3200 126),(R Z6713 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R (R Z4170 u20 20) u84 84),(R Z7694 u28 28),(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z270,Z4506,Z270,Z270⟩,⟨Z1558,(R Z5322 u90 90),Z1558,Z1558⟩,⟨Z2415,Z6030,Z2415,Z2415⟩,⟨Z3446,(R (R Z6851 u68 68) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z479 78),Z4778,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1756,Z5458,Z1756,Z1756⟩,⟨Z2655,Z6242,Z2655,Z2655⟩,⟨Z3703,(R (R Z7043 u28 28) u75 75),Z3703,Z3703⟩⟩,⟨⟨Z928,(R (R Z5116 u20 20) u84 84),Z928,Z928⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z6508,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3884,(R Z7333 u28 28),Z3884,Z3884⟩⟩,⟨⟨(R Z1203 u20 20),Z5211,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5788,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3255,(R (R Z6738 u28 28) u68 68),Z3255,Z3255⟩,⟨Z4221,(R Z7756 u28 28),Z4221,Z4221⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34036 ok34036)
