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
private def s22478 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (node (lf 1107986675685277862) (lf 9150593979034708475980) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 134155788370116) (lf 882796790993436680) (lf 134155788370116) (lf 134155788370116)) (lf 3424627)) (node (node (lf 13758505101) (lf 8412670155297269645356) (lf 13758505101) (lf 13758505101)) (node (lf 1613893) (lf 138001460477960) (lf 1613893) (lf 1613893)) (node (lf 1859763) (lf 765693303332192276) (lf 1859763) (lf 1859763)) (lf 16644137080)) (node (node (lf 1253401) (lf 119853881704500) (lf 1253401) (lf 1253401)) (node (lf 7449862223) (lf 1130525562596212762) (lf 7449862223) (lf 7449862223)) (node (lf 3416479) (lf 891813891624452122) (lf 3416479) (lf 3416479)) (lf 1026937272333533268)) (node (node (lf 1400875) (lf 8043735284817523802176) (lf 1400875) (lf 1400875)) (node (lf 121510733373595) (lf 1130525565414785092) (lf 121510733373595) (lf 121510733373595)) (lf 3473723) (lf 136350985551916))) (node (node (node (lf 1204359) (lf 94562832252972) (lf 1204359) (lf 1204359)) (node (lf 172627486720042) (lf 1026937270387376212) (lf 172627486720042) (lf 172627486720042)) (node (lf 16644882660) (lf 122058139484168) (lf 16644882660) (lf 16644882660)) (lf 3441021)) (node (node (lf 1433739) (lf 1026915280154820652) (lf 1433739) (lf 1433739)) (node (lf 1026937276964839618) (lf 1103490769752735756) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7986798647) (lf 747678905225494548) (lf 7986798647) (lf 7986798647)) (lf 1116987274648551468)) (node (node (lf 14832328845) (lf 9150449851752004452406) (lf 14832328845) (lf 14832328845)) (node (lf 14698586323) (lf 16845226016) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 891820483057057824) (lf 3244303) (lf 3244303)) (lf 10200973336)) (node (node (lf 12617883818) (lf 1035933474525855808) (lf 12617883818) (lf 12617883818)) (node (lf 12839366271999406669900) (lf 76967961526280) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3457353) (lf 112162400469046))) (node (node (node (lf 172037) (lf 8412535047308448284716) (lf 172037) (lf 172037)) (node (lf 140200686117039) (lf 1026943867457142880) (lf 140200686117039) (lf 140200686117039)) (node (lf 7315693645) (lf 76967961608204) (lf 7315693645) (lf 7315693645)) (lf 954846692946640920)) (node (node (lf 1187981) (lf 954868679756480564) (lf 1187981) (lf 1187981)) (node (lf 1663051) (lf 1130512368053829652) (lf 1663051) (lf 1663051)) (node (lf 2089211) (lf 891813891221798932) (lf 2089211) (lf 2089211)) (lf 136348502523956)) (node (node (lf 1297089471455625232) (lf 9150503894947532996662) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14295802005) (lf 1130512369530224682) (lf 14295802005) (lf 14295802005)) (node (lf 3195163) (lf 104465953177648) (lf 3195163) (lf 3195163)) (lf 819738699897421848)) (node (node (lf 11745452199) (lf 116555346772040) (lf 11745452199) (lf 11745452199)) (node (lf 1576329145255452750) (lf 891794094777597960) (lf 1576329145255452750) (lf 1576329145255452750)) (lf 3539285) (lf 12885770304))) (node (node (node (lf 79791760533807327459983364) (lf 981879282807144492) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12953567420) (lf 137998104625160) (lf 12953567420) (lf 12953567420)) (node (lf 811091) (lf 7305658327697637818380) (lf 811091) (lf 811091)) (lf 1105992)) (node (node (lf 1220629) (lf 954875276826345524) (lf 1220629) (lf 1220629)) (node (lf 12249124504285601153092) (lf 134703462531094) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1720444884563640382) (lf 108856349032470) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 116557292929096)) (node (node (lf 3557138437) (lf 1144014369366818870) (lf 3557138437) (lf 3557138437)) (node (lf 16711950489) (lf 134703329247300) (lf 16711950489) (lf 16711950489)) (node (lf 3195179) (lf 108864000081990) (lf 3195179) (lf 3195179)) (lf 8412724187497681911832)) (node (node (lf 12282388643) (lf 139646433312840) (lf 12282388643) (lf 12282388643)) (node (lf 1843423) (lf 101165404733448) (lf 1843423) (lf 1843423)) (lf 3375461) (lf 13691076684)))) (node (node (node (node (lf 155659) (lf 139653010145376) (lf 155659) (lf 155659)) (node (lf 136901614297241) (lf 1117004865827848268) (lf 136901614297241) (lf 136901614297241)) (node (lf 61029808136231) (lf 93461709930504) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 7527046280383705464964) (lf 8265123224305089069100) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 55530505183301) (lf 138001997414408) (lf 55530505183301) (lf 55530505183301)) (node (lf 958565) (lf 909808493555531796) (lf 958565) (lf 958565)) (lf 94567060275244)) (node (node (lf 18143619751945) (lf 1117015860944044084) (lf 18143619751945) (lf 18143619751945)) (node (lf 13893198023) (lf 16442064928) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 91262686642208) (lf 3178761) (lf 3178761)) (lf 1008926169741606923)) (node (node (lf 95669055742090) (lf 9150539929242110165056) (lf 95669055742090) (lf 95669055742090)) (node (lf 9224371956933029675210) (lf 1103503967784779846) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375425) (lf 589876))) (node (node (node (lf 1335443) (lf 1008900880973856812) (lf 1335443) (lf 1335443)) (node (lf 12953559213) (lf 1117009263874359380) (lf 12953559213) (lf 12953559213)) (node (lf 59930564976683) (lf 891820483057057800) (lf 59930564976683) (lf 59930564976683)) (lf 3359103)) (node (node (lf 1695879) (lf 9371981911925203976236) (lf 1695879) (lf 1695879)) (node (lf 1026937276964839556) (lf 1103503963892465676) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2089207) (lf 7453232284685629177876) (lf 2089207) (lf 2089207)) (lf 4832264203)) (node (node (lf 120956615032972) (lf 981884780365283382) (lf 120956615032972) (lf 120956615032972)) (node (lf 1728659) (lf 134702523793446) (lf 1728659) (lf 1728659)) (node (lf 3178773) (lf 101166210220070) (lf 3178773) (lf 3178773)) (lf 116558433779736)) (node (node (lf 12617883788) (lf 9372062987713613070400) (lf 12617883788) (lf 12617883788)) (node (lf 1810651) (lf 101164465094664) (lf 1810651) (lf 1810651)) (lf 3260747) (lf 125356540198966))) (node (node (node (lf 13221601413) (lf 864785691287486508) (lf 13221601413) (lf 13221601413)) (node (lf 864796144030826654) (lf 9372063005305799114848) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076833871) (lf 909804095509020684) (lf 61030076833871) (lf 61030076833871)) (lf 1008889885857349643)) (node (node (lf 5570207763) (lf 1035933474257109044) (lf 5570207763) (lf 5570207763)) (node (lf 99740291179273090748661770) (lf 137999044263958) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056413) (lf 7453367392674450538516) (lf 2056413) (lf 2056413)) (lf 954863185889493046)) (node (node (lf 319523) (lf 8412670160794827784246) (lf 319523) (lf 319523)) (node (lf 2023647) (lf 16443179056) (lf 2023647) (lf 2023647)) (node (lf 3326235) (lf 12348932144) (lf 3326235) (lf 3326235)) (lf 8412580072309605793816)) (node (node (lf 35737416605713) (lf 119853881704520) (lf 35737416605713) (lf 35737416605713)) (node (lf 17114603743) (lf 84664140349448) (lf 17114603743) (lf 17114603743)) (lf 3473755) (lf 14227767368))) (node (node (node (lf 352267) (lf 1116987273641525292) (lf 352267) (lf 352267)) (node (lf 5033730115) (lf 16844505096) (lf 5033730115) (lf 5033730115)) (node (lf 2023669) (lf 7453250294686092181516) (lf 2023669) (lf 2023669)) (lf 14630871130)) (node (node (lf 10182981059645284720644) (lf 1035940071326974004) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 13758980237) (lf 138003608223766) (lf 13758980237) (lf 13758980237)) (node (lf 140204511772862) (lf 107756703318038) (lf 140204511772862) (lf 140204511772862)) (lf 9060565064)) (node (node (lf 1368103) (lf 1008911876090298432) (lf 1368103) (lf 1368103)) (node (lf 52233044189211) (lf 138003608961118) (lf 52233044189211) (lf 52233044189211)) (lf 3244337) (lf 9371972893730832941080)) (node (node (lf 1499191) (lf 8412670172889455689804) (lf 1499191) (lf 1499191)) (node (lf 7181475939) (lf 3221487624) (lf 7181475939) (lf 7181475939)) (lf 3506533) (lf 123159530176596)))) (node (node (node (node (lf 548883) (lf 15435907174) (lf 548883) (lf 548883)) (node (lf 1116998273120780440) (lf 8412697198885266473044) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15504007335) (lf 12348424200) (lf 15504007335) (lf 15504007335)) (lf 3473785)) (node (node (lf 647179) (lf 9150566939844758159404) (lf 647179) (lf 647179)) (node (lf 97926681079912863791333380) (lf 138003608223752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2007269) (lf 765693303332274196) (lf 2007269) (lf 2007269)) (lf 981879282806915079)) (node (node (lf 1269787) (lf 1144040757645852724) (lf 1269787) (lf 1269787)) (node (lf 1843407) (lf 138001460477984) (lf 1843407) (lf 1843407)) (node (lf 3293449) (lf 101166478606368) (lf 3293449) (lf 3293449)) (lf 1144034160575987723)) (node (node (lf 3288703019) (lf 981890278997311552) (lf 3288703019) (lf 3288703019)) (node (lf 9224371956382669815962) (lf 1103503968053215306) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3547567) (lf 15033172020))) (node (node (node (lf 1089541) (lf 1116987273641361452) (lf 1089541) (lf 1089541)) (node (lf 4362592311) (lf 9150593986731289870426) (lf 4362592311) (lf 4362592311)) (node (lf 13355938164705535475786) (lf 111058056986632) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3539327)) (node (node (lf 7600842271574581133446) (lf 100060390408244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 98531217785703672605851654) (lf 137998641659924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023607) (lf 828755799856988180) (lf 2023607) (lf 2023607)) (lf 116553870114823)) (node (node (lf 120958896734348) (lf 1116992771199664182) (lf 120958896734348) (lf 120958896734348)) (node (lf 46734814781461) (lf 1130512369261789222) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162391) (lf 909828290939273254) (lf 3162391) (lf 3162391)) (lf 126454038577176)) (node (node (lf 4228259887) (lf 1035940071326974024) (lf 4228259887) (lf 4228259887)) (node (lf 14832804045) (lf 999876089398525960) (lf 14832804045) (lf 14832804045)) (lf 3490125) (lf 139650191573046))) (node (node (node (lf 73735) (lf 8265006130714777223212) (lf 73735) (lf 73735)) (node (lf 9371810785588483047582) (lf 1144050653250650218) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69826438291503) (lf 7453178237092054122508) (lf 69826438291503) (lf 69826438291503)) (lf 1143997877296545816)) (node (node (lf 3422773267) (lf 112155286896692) (lf 3422773267) (lf 3422773267)) (node (lf 927853687049044106) (lf 138000118136854) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1810621) (lf 8191246162823429537812) (lf 1810621) (lf 1810621)) (lf 100064887128118)) (node (node (lf 11476983971) (lf 8412697182392592056374) (lf 11476983971) (lf 11476983971)) (node (lf 2040021) (lf 134703462531120) (lf 2040021) (lf 2040021)) (node (lf 3277089) (lf 891817192172601406) (lf 3277089) (lf 3277089)) (lf 1026904284635660312)) (node (node (lf 1369129474381430800) (lf 1144037459110920264) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 17114587295) (lf 3221405704) (lf 17114587295) (lf 17114587295)) (lf 3211615) (lf 15435874376))) (node (node (node (lf 1400971) (lf 8265060173910305767468) (lf 1400971) (lf 1400971)) (node (lf 13624713411) (lf 16844587016) (lf 13624713411) (lf 13624713411)) (node (lf 2007219) (lf 882806691430170636) (lf 2007219) (lf 2007219)) (lf 15301927012)) (node (node (lf 14295441557) (lf 981901273039798324) (lf 14295441557) (lf 14295441557)) (node (lf 14832738445) (lf 1130494776270176282) (lf 14832738445) (lf 14832738445)) (node (lf 3195139) (lf 107764488110102) (lf 3195139) (lf 3195139)) (lf 954875276826345483)) (node (node (lf 10847144907794593103878) (lf 1144019866924679232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 52232909905947) (lf 1130512370872401982) (lf 52232909905947) (lf 52232909905947)) (lf 3424565) (lf 11543314476)) (node (node (lf 65425170161687) (lf 9371900864724097204300) (lf 65425170161687) (lf 65425170161687)) (node (lf 15369789603) (lf 108856349032456) (lf 15369789603) (lf 15369789603)) (lf 3441003) (lf 136353669906516)))) (node (node (node (node (lf 1204357) (lf 17046683754) (lf 1204357) (lf 1204357)) (node (lf 4228276267) (lf 8412724220483030745172) (lf 4228276267) (lf 4228276267)) (node (lf 1892581) (lf 104465953177608) (lf 1892581) (lf 1892581)) (lf 3219847)) (node (node (lf 1187975) (lf 1008900881645305900) (lf 1187975) (lf 1187975)) (node (lf 125908377247941) (lf 1130494775330652172) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121147495) (lf 909808493555613716) (lf 8121147495) (lf 8121147495)) (lf 1026915282369413164)) (node (node (lf 981871590588432522) (lf 7822284278442500816950) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1728595) (lf 138002265882656) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 104465953177632) (lf 3260685) (lf 3260685)) (lf 136347495776267)) (node (node (lf 7315234859) (lf 8486511185782886891584) (lf 7315234859) (lf 7315234859)) (node (lf 6241869901) (lf 138003608354910) (lf 6241869901) (lf 6241869901)) (lf 3227975) (lf 16643981364))) (node (node (node (lf 4630585349) (lf 7527091331768779194412) (lf 4630585349) (lf 4630585349)) (node (lf 8523341879) (lf 1117012562409242714) (lf 8523341879) (lf 8523341879)) (node (lf 13355938164155175485482) (lf 7231790286609372577804) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 116557292929035)) (node (node (lf 3288473613) (lf 1026920777309929524) (lf 3288473613) (lf 3288473613)) (node (lf 40136939708425) (lf 137998641790996) (lf 40136939708425) (lf 40136939708425)) (node (lf 206716307161204) (lf 891794094777827348) (lf 206716307161204) (lf 206716307161204)) (lf 119856096297012)) (node (node (lf 122058542669978) (lf 8265060179407863906358) (lf 122058542669978) (lf 122058542669978)) (node (lf 12544308438262509764628) (lf 137999850258470) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3293463) (lf 101166478655530) (lf 3293463) (lf 3293463)) (lf 774702702281457688)) (node (node (lf 7449468971) (lf 981901273039798344) (lf 7449468971) (lf 7449468971)) (node (lf 53332690034767) (lf 747678904554258440) (lf 53332690034767) (lf 53332690034767)) (lf 3391829) (lf 119859653066816))) (node (node (node (lf 1368199) (lf 9150449846254446313516) (lf 1368199) (lf 1368199)) (node (lf 175926223028272) (lf 16845283376) (lf 175926223028272) (lf 175926223028272)) (node (lf 958547) (lf 76969035431948) (lf 958547) (lf 958547)) (lf 11543863340)) (node (node (lf 14161191059) (lf 125351037042740) (lf 14161191059) (lf 14161191059)) (node (lf 1679437) (lf 16845832214) (lf 1679437) (lf 1679437)) (node (lf 69826975227967) (lf 91262015504406) (lf 69826975227967) (lf 69826975227967)) (lf 1008911876090232843)) (node (node (lf 15235113123) (lf 9150593966940080570422) (lf 15235113123) (lf 15235113123)) (node (lf 2039961) (lf 138003608223792) (lf 2039961) (lf 2039961)) (node (lf 3162407) (lf 909834889216999492) (lf 3162407) (lf 3162407)) (lf 9150503878454858579992)) (node (node (lf 3557187619) (lf 1144039658134208584) (lf 3557187619) (lf 3557187619)) (node (lf 193520556818524) (lf 111055640641544) (lf 193520556818524) (lf 193520556818524)) (lf 3408225) (lf 116561923440716))) (node (node (node (lf 9887797105876965343236) (lf 9150503889449974857772) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 14161600707) (lf 16442064904) (lf 14161600707) (lf 14161600707)) (node (lf 2056419) (lf 7453340366678639755276) (lf 2056419) (lf 2056419)) (lf 868363)) (node (node (lf 10256632912558071889926) (lf 1144030862041055284) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 6375989323) (lf 1130507970409906202) (lf 6375989323) (lf 6375989323)) (node (lf 3260675) (lf 107759522054166) (lf 3260675) (lf 3260675)) (lf 1026932874287022156)) (node (node (lf 819750800901554310) (lf 8412634137495366893632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12765570287955625000986) (lf 1103490773510832196) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522871) (lf 123156845821996)) (node (node (lf 105015777091751) (lf 9150566957436944203852) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876069) (lf 765703198936973320) (lf 1876069) (lf 1876069)) (lf 3309935) (lf 126458467762266))))) (node (node (node (node (node (lf 286725) (lf 126458870415456) (lf 286725) (lf 286725)) (node (lf 1107989974220161190) (lf 1026932872340865100) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892455) (lf 891803990382395400) (lf 1892455) (lf 1892455)) (lf 3473779)) (node (node (lf 11610988677) (lf 954857686116761644) (lf 11610988677) (lf 11610988677)) (node (lf 46734143692867) (lf 134703328296968) (lf 46734143692867) (lf 46734143692867)) (node (lf 1728691) (lf 101165002047508) (lf 1728691) (lf 1728691)) (lf 17046683659)) (node (node (lf 18143619768341) (lf 1117012562409111604) (lf 18143619768341) (lf 18143619768341)) (node (lf 1695947) (lf 137999044952090) (lf 1695947) (lf 1695947)) (node (lf 3449251) (lf 909828290133966874) (lf 3449251) (lf 3449251)) (lf 1026937269984591883)) (node (node (lf 7181017131) (lf 8265096213702441074752) (lf 7181017131) (lf 7181017131)) (node (lf 122610245066907) (lf 134703328641092) (lf 122610245066907) (lf 122610245066907)) (lf 3506491) (lf 139649520484396))) (node (node (node (lf 1335431) (lf 918828887084269612) (lf 1335431) (lf 1335431)) (node (lf 172627486720026) (lf 9150611997831264501844) (lf 172627486720026) (lf 172627486720026)) (node (lf 61030211084363) (lf 12348932104) (lf 61030211084363) (lf 61030211084363)) (lf 3473789)) (node (node (lf 1695883) (lf 9371972904725949218860) (lf 1695883) (lf 1695883)) (node (lf 954875284410613892) (lf 1130512367516958732) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 17114800375) (lf 828753600833699860) (lf 17114800375) (lf 17114800375)) (lf 100059182432267)) (node (node (lf 12684796045) (lf 9371810780636921724982) (lf 12684796045) (lf 12684796045)) (node (lf 14295916739) (lf 1130496976098770982) (lf 14295916739) (lf 14295916739)) (node (lf 3260687) (lf 999906875724562464) (lf 3260687) (lf 3260687)) (lf 100065759117336)) (node (node (lf 11611226252) (lf 9150620994035402981440) (lf 11611226252) (lf 11611226252)) (node (lf 15101305051) (lf 747674506507681800) (lf 15101305051) (lf 15101305051)) (lf 3490121) (lf 116560447045686))) (node (node (node (lf 4630683653) (lf 8486322023603420708908) (lf 4630683653) (lf 4630683653)) (node (lf 140200686117023) (lf 9371972933313251541088) (lf 140200686117023) (lf 140200686117023)) (node (lf 7315693613) (lf 747674506507763724) (lf 7315693613) (lf 7315693613)) (lf 981868290710913048)) (node (node (lf 1204243) (lf 981890277923356724) (lf 1204243) (lf 1204243)) (node (lf 58829979623499) (lf 1130514567077117972) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056411) (lf 909828289731313684) (lf 2056411) (lf 2056411)) (lf 136347495333899)) (node (node (lf 1297089473536073744) (lf 9371864823832450269238) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 9003002017000365523092) (lf 1130514568553513002) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244315) (lf 107764488110128) (lf 3244315) (lf 3244315)) (lf 8264961083723387158552)) (node (node (lf 12819226795) (lf 1117009263874179144) (lf 12819226795) (lf 12819226795)) (node (lf 1576329145188302926) (lf 909808493555515400) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3359067) (lf 136352327729216))) (node (node (node (lf 9740205138888510980100) (lf 1008900880974020652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953551032) (lf 134700106678280) (lf 12953551032) (lf 12953551032)) (node (lf 811059) (lf 7453232280287582666764) (lf 811059) (lf 811059)) (lf 14228185172)) (node (node (lf 46732801155093) (lf 981896874993221684) (lf 46732801155093) (lf 46732801155093)) (node (lf 12249124504285601103884) (lf 138001997414422) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1720444884563509310) (lf 101166210138134) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 123154362794056)) (node (node (lf 6778429485) (lf 9372062982216054931510) (lf 6778429485) (lf 6778429485)) (node (lf 136354475966616) (lf 138001864130628) (lf 136354475966616) (lf 136354475966616)) (node (lf 3244331) (lf 999910180299456586) (lf 3244331) (lf 3244331)) (lf 9150593950447406153752)) (node (node (lf 12282388627) (lf 1144050653250650184) (lf 12282388627) (lf 12282388627)) (node (lf 1843421) (lf 882790193923571720) (lf 1843421) (lf 1843421)) (lf 3391845) (lf 136353133035596)))) (node (node (node (node (lf 286731) (lf 15301689444) (lf 286731) (lf 286731)) (node (lf 136902151184537) (lf 1144026463994724428) (lf 136902151184537) (lf 136902151184537)) (node (lf 13208400242012121219110) (lf 101166478606344) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408249)) (node (node (lf 139271) (lf 8412697176895033917484) (lf 139271) (lf 139271)) (node (lf 55531042054213) (lf 134703730999304) (lf 55531042054213) (lf 55531042054213)) (node (lf 958549) (lf 999880487445118996) (lf 958549) (lf 958549)) (lf 918828891312324652)) (node (node (lf 1261025489527668744) (lf 1144037459110920244) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14966972619) (lf 16844718112) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 101166210138144) (lf 3211529) (lf 3211529)) (lf 1008926172627337306)) (node (node (lf 94569476931722) (lf 9371900858127027437632) (lf 94569476931722) (lf 94569476931722)) (node (lf 9224371956933029675162) (lf 1130525565549002822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408193) (lf 13690830900))) (node (node (node (lf 1597587) (lf 1026915279751774252) (lf 1597587) (lf 1597587)) (node (lf 1581245) (lf 1144030862041235540) (lf 1581245) (lf 1581245)) (node (lf 61030076801099) (lf 909834881834975240) (lf 61030076801099) (lf 61030076801099)) (lf 3383707)) (node (node (lf 1433759) (lf 1116987273641803820) (lf 1433759) (lf 1433759)) (node (lf 1630279) (lf 1130525561656688652) (lf 1630279) (lf 1630279)) (node (lf 17114783927) (lf 8191102047635353419796) (lf 17114783927) (lf 17114783927)) (lf 112155286732807)) (node (node (lf 120958896783508) (lf 1008906378532159542) (lf 120958896783508) (lf 120958896783508)) (node (lf 14698569875) (lf 138001058676774) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 891803990382477350) (lf 3195157) (lf 3195157)) (lf 119856968712216)) (node (node (lf 1433647) (lf 954875276826345544) (lf 1433647) (lf 1433647)) (node (lf 15101305045) (lf 882782497342062600) (lf 15101305045) (lf 15101305045)) (lf 3293515) (lf 126456051843126))) (node (node (node (lf 13221666949) (lf 7527136367765052981292) (lf 13221666949) (lf 13221666949)) (node (lf 1144019871287656622) (lf 1117018059967381604) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 61030076833839) (lf 76973196099596) (lf 61030076833839) (lf 61030076833839)) (lf 1026904286984699928)) (node (node (lf 1812127763) (lf 105560230330420) (lf 1812127763) (lf 1812127763)) (node (lf 99740291233317385788735498) (lf 16441933846) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056381) (lf 8191237155624174780436) (lf 2056381) (lf 2056381)) (lf 981884783653765174)) (node (node (lf 352291) (lf 954863183674900534) (lf 352291) (lf 352291)) (node (lf 2023623) (lf 16845832240) (lf 2023623) (lf 2023623)) (node (lf 3178785) (lf 891820483057057840) (lf 3178785) (lf 3178785)) (lf 954846689523990552)) (node (node (lf 11215908654132681342992) (lf 1144034160575987784) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 17114587355) (lf 2147663880) (lf 17114587355) (lf 17114587355)) (lf 3490139) (lf 14630469704))) (node (node (node (lf 614411) (lf 1144008871808401452) (lf 614411) (lf 614411)) (node (lf 5570601027) (lf 134700509380616) (lf 5570601027) (lf 5570601027)) (node (lf 2056437) (lf 101164465389580) (lf 2056437) (lf 2056437)) (lf 15033171975)) (node (node (lf 10268876947) (lf 112157300195380) (lf 10268876947) (lf 10268876947)) (node (lf 112713566560397) (lf 16442572822) (lf 112713566560397) (lf 112713566560397)) (node (lf 1148555360443547838) (lf 108856349163542) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 136348502523976)) (node (node (lf 30239724199971) (lf 1026926274868215872) (lf 30239724199971) (lf 30239724199971)) (node (lf 51133398278171) (lf 16443179118) (lf 51133398278171) (lf 51133398278171)) (lf 3309873) (lf 11543150636)) (node (node (lf 34638307680295) (lf 8486457149184428113996) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181492323) (lf 12348293128) (lf 7181492323) (lf 7181492323)) (lf 3457383) (lf 125358553464916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136354877866086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 136351858475160) (lf 8486484175180238897236) (lf 136351858475160) (lf 136351858475160)) (node (lf 16577781959) (lf 104457765781512) (lf 16577781959) (lf 16577781959)) (lf 3506553)) (node (node (lf 647215) (lf 9371927868729675431980) (lf 647215) (lf 647215)) (node (lf 117111747289283) (lf 16442572808) (lf 117111747289283) (lf 117111747289283)) (node (lf 2007253) (lf 101165002129428) (lf 2007253) (lf 2007253)) (lf 981879286095626284)) (node (node (lf 6107127827) (lf 139646433312820) (lf 6107127827) (lf 6107127827)) (node (lf 1843405) (lf 134703328296992) (lf 1843405) (lf 1843405)) (node (lf 3178765) (lf 12348424224) (lf 3178765) (lf 3178765)) (lf 1117015860944044043)) (node (node (lf 26941055131661) (lf 9150566950839874437184) (lf 26941055131661) (lf 26941055131661)) (node (lf 1810525) (lf 1130525565817438282) (lf 1810525) (lf 1810525)) (lf 3195205) (lf 15301640244))) (node (node (node (lf 872488965) (lf 1144008871808237612) (lf 872488965) (lf 872488965)) (node (lf 4362592303) (lf 9371954915616207143002) (lf 4362592303) (lf 4362592303)) (node (lf 13355938164705535475754) (lf 6124985642184786214924) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 83571943604235)) (node (node (lf 1187857) (lf 918834384642424884) (lf 1187857) (lf 1187857)) (node (lf 12027736546106338197510) (lf 1130494775867523092) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2039929) (lf 7231889370199221420052) (lf 2039929) (lf 2039929)) (lf 116553870114827)) (node (node (lf 12819095707) (lf 1144014369366540342) (lf 12819095707) (lf 12819095707)) (node (lf 12544308438262509879364) (lf 1130514568285077542) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3211543) (lf 999900283486847014) (lf 3211543) (lf 3211543)) (lf 10201415704)) (node (node (lf 7449485359) (lf 112157300195400) (lf 7449485359) (lf 7449485359)) (node (lf 1810645) (lf 76973196017672) (lf 1810645) (lf 1810645)) (lf 3277139) (lf 12885491776))) (node (node (node (lf 188423) (lf 8412580083304722071596) (lf 188423) (lf 188423)) (node (lf 1144019320927797406) (lf 16845283336) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13503516619794991923246) (lf 8191048000041778364428) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 11543085063)) (node (node (lf 5570256915) (lf 116553870278708) (lf 5570256915) (lf 5570256915)) (node (lf 981897982156300426) (lf 16442064918) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 137455329837244) (lf 891794097462362132) (lf 137455329837244) (lf 137455329837244)) (lf 1144014369366392843)) (node (node (lf 12013854883) (lf 9150566945342316298294) (lf 12013854883) (lf 12013854883)) (node (lf 1745049) (lf 138001997414448) (lf 1745049) (lf 1745049)) (node (lf 3293473) (lf 909831590682116158) (lf 3293473) (lf 3293473)) (lf 1143997876692123672)) (node (node (lf 1466419) (lf 1035953265466703944) (lf 1466419) (lf 1466419)) (node (lf 9371954918371161129118) (lf 12348211208) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277151) (lf 868424))) (node (node (node (lf 1663115) (lf 8412634126500250615852) (lf 1663115) (lf 1663115)) (node (lf 14161584323) (lf 134701314785288) (lf 14161584323) (lf 14161584323)) (node (lf 2056439) (lf 891813890684928012) (lf 2056439) (lf 2056439)) (lf 15435874315)) (node (node (lf 14295408773) (lf 1008922871206674484) (lf 14295408773) (lf 14295408773)) (node (lf 990904631520952460) (lf 1130496975293464602) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3219847) (lf 108863999754262) (lf 3219847) (lf 3219847)) (lf 981896874993221643)) (node (node (lf 10847144912193109417990) (lf 7822338327135587500096) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 52232909840411) (lf 1130514569895690302) (lf 52232909840411) (lf 52232909840411)) (lf 3522869) (lf 112161729380396)) (node (node (lf 11437512784544503578662) (lf 8265123241897275113548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007363) (lf 111055640723464) (lf 15504007363) (lf 15504007363)) (lf 3457387) (lf 139652204838996)))) (node (node (node (node (lf 1335429) (lf 139654620758136) (lf 1335429) (lf 1335429)) (node (lf 4228276251) (lf 1008922871877861460) (lf 4228276251) (lf 4228276251)) (node (lf 16711999717) (lf 107764488110088) (lf 16711999717) (lf 16711999717)) (lf 3375485)) (node (node (lf 1302673) (lf 9150593961442522431532) (lf 1302673) (lf 1302673)) (node (lf 117111747289221) (lf 1130496974353940492) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121147447) (lf 999880487445200916) (lf 8121147447) (lf 8121147447)) (lf 94565113888775)) (node (node (lf 10403094669) (lf 8043645207327418089526) (lf 10403094669) (lf 10403094669)) (node (lf 6107603027) (lf 134705073340448) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 107764488110112) (lf 3293453) (lf 3293453)) (lf 139646433312779)) (node (node (lf 3288702989) (lf 1008911876761583680) (lf 3288702989) (lf 3288702989)) (node (lf 6510321749) (lf 666609712007053320) (lf 6510321749) (lf 6510321749)) (lf 3260743) (lf 17046683700))) (node (node (node (lf 1409392645) (lf 7822239236948668891180) (lf 1409392645) (lf 1409392645)) (node (lf 106115691372719) (lf 1144034160576118874) (lf 106115691372719) (lf 106115691372719)) (node (lf 7315742821) (lf 7305577262904345001996) (lf 7315742821) (lf 7315742821)) (lf 10201653272)) (node (node (lf 2214731785) (lf 1144014369366392884) (lf 2214731785) (lf 2214731785)) (node (lf 180324806475844) (lf 138001058529300) (lf 180324806475844) (lf 180324806475844)) (node (lf 25233924212) (lf 909808493555744788) (lf 25233924212) (lf 25233924212)) (lf 123154631229492)) (node (node (lf 35736342700049) (lf 8412634131997808754742) (lf 35736342700049) (lf 35736342700049)) (node (lf 14295916741) (lf 138000118186026) (lf 14295916741) (lf 14295916741)) (node (lf 3326231) (lf 855785095679164458) (lf 3326231) (lf 3326231)) (lf 774702703623634968)) (node (node (lf 4228243495) (lf 1008922871206674504) (lf 4228243495) (lf 4228243495)) (node (lf 69825498701915) (lf 81367081844744) (lf 69825498701915) (lf 69825498701915)) (lf 3424597) (lf 123158187999296))) (node (node (node (lf 1630343) (lf 9371810775139363586092) (lf 1630343) (lf 1630343)) (node (lf 175926223028256) (lf 138001460928574) (lf 175926223028256) (lf 175926223028256)) (node (lf 974947) (lf 891789696731185164) (lf 974947) (lf 974947)) (lf 1105972)) (node (node (lf 12013756563) (lf 126450682888244) (lf 12013756563) (lf 12013756563)) (node (lf 51132458688581) (lf 138001460477974) (lf 51132458688581) (lf 51132458688581)) (node (lf 69826975096895) (lf 3221487638) (lf 69826975096895) (lf 69826975096895)) (lf 1144019866924613643)) (node (node (lf 1017911383730471075) (lf 1026920777712959542) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 16711950549) (lf 16845226032) (lf 16711950549) (lf 16711950549)) (node (lf 3227943) (lf 107764488454212) (lf 3227943) (lf 3227943)) (lf 8043735262827291246616)) (node (node (lf 450611) (lf 126450951569480) (lf 450611) (lf 450611)) (node (lf 1585320401457348640) (lf 122052099096584) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3440993) (lf 119860458373196))) (node (node (node (lf 81000834017446539126980612) (lf 9371864818334892130348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15235342531) (lf 16844718088) (lf 15235342531) (lf 15235342531)) (node (lf 2056403) (lf 7453376395475658784780) (lf 2056403) (lf 2056403)) (lf 1138794)) (node (node (lf 1252013892092182534) (lf 1008926169741606964) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 7449731147) (lf 1130511268944838682) (lf 7449731147) (lf 7449731147)) (node (lf 3285391) (lf 101165404782618) (lf 3285391) (lf 3285391)) (lf 112159515033676)) (node (node (lf 1035923583015338118) (lf 8486421113790339317824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12765570287955624935450) (lf 1103492972534120516) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3359035) (lf 125355869110316)) (node (node (lf 105015642841255) (lf 9371927886321861476428) (lf 105015642841255) (lf 105015642841255)) (node (lf 6778806341) (lf 91262686642184) (lf 6778806341) (lf 6778806341)) (lf 3482023) (lf 14630600794))))) (node (node (node (node (node (lf 548869) (lf 15033253984) (lf 548869) (lf 548869)) (node (lf 106115288719513) (lf 9150611993433217990732) (lf 106115288719513) (lf 106115288719513)) (node (lf 61029808365607) (lf 909818389160312840) (lf 61029808365607) (lf 61029808365607)) (lf 3506547)) (node (node (lf 13758472325) (lf 9150539918246993887276) (lf 13758472325) (lf 13758472325)) (node (lf 55530236715075) (lf 138001863180296) (lf 55530236715075) (lf 55530236715075)) (node (lf 9224480056518695862450) (lf 882786895388655636) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94567328546860)) (node (node (lf 13745439023113) (lf 1144034160575987764) (lf 13745439023113) (lf 13745439023113)) (node (lf 1695943) (lf 137999849668640) (lf 1695943) (lf 1695943)) (node (lf 3547567) (lf 999900282681540634) (lf 3547567) (lf 3547567)) (lf 1117009263874179083)) (node (node (lf 90068884478223274941366282) (lf 8412670166292385923136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122610245001371) (lf 1103492972668338246) (lf 122610245001371) (lf 122610245001371)) (lf 3522875) (lf 12214255668))) (node (node (node (lf 1597575) (lf 954857684640104492) (lf 1597575) (lf 1597575)) (node (lf 172627486654490) (lf 9371972926716181774420) (lf 172627486654490) (lf 172627486654490)) (node (lf 59930565173323) (lf 882809985133166600) (lf 59930565173323) (lf 59930565173323)) (lf 3506557)) (node (node (lf 1302663) (lf 1035922479409578028) (lf 1302663) (lf 1302663)) (node (lf 1026932878448541828) (lf 909804098395127820) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2040055) (lf 7231871355800711905300) (lf 2040055) (lf 2040055)) (lf 105557411659787)) (node (node (lf 14832279693) (lf 918834384642572342) (lf 14832279693) (lf 14832279693)) (node (lf 1794259) (lf 137999849750566) (lf 1794259) (lf 1794259)) (node (lf 3293455) (lf 909835981346619424) (lf 3293455) (lf 3293455)) (lf 10201137176)) (node (node (lf 103365704237196) (lf 1116998268758081600) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832853205) (lf 765688905285599240) (lf 14832853205) (lf 14832853205)) (lf 3162443) (lf 119858981978166))) (node (node (node (lf 565253) (lf 819749697295401004) (lf 565253) (lf 565253)) (node (lf 140200551833775) (lf 9150621011627589025888) (lf 140200551833775) (lf 140200551833775)) (node (lf 7315497005) (lf 101164465176588) (lf 7315497005) (lf 7315497005)) (lf 981868287690473483)) (node (node (lf 1543675923) (lf 1008911876090232884) (lf 1543675923) (lf 1543675923)) (node (lf 58829979639883) (lf 134700107415572) (lf 58829979639883) (lf 58829979639883)) (node (lf 893021) (lf 101165002768404) (lf 893021) (lf 893021)) (lf 139646432870411)) (node (node (lf 10625756967207516176400) (lf 8043735279319965663286) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1827027) (lf 1130525563669954602) (lf 1827027) (lf 1827027)) (node (lf 3277083) (lf 111063023042608) (lf 3277083) (lf 3277083)) (lf 864774696171208728)) (node (node (lf 12819226791) (lf 1144030862041055304) (lf 12819226791) (lf 12819226791)) (node (lf 15101321435) (lf 999880487445102600) (lf 15101321435) (lf 15101321435)) (lf 3391835) (lf 139650862661696))) (node (node (node (lf 106507) (lf 1026915279751938092) (lf 106507) (lf 106507)) (node (lf 1597507) (lf 137998641561608) (lf 1597507) (lf 1597507)) (node (lf 679987) (lf 828755799320117260) (lf 679987) (lf 679987)) (lf 14228217940)) (node (node (lf 10182836929063844724740) (lf 1008918473160097844) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13758980293) (lf 138002265882646) (lf 13758980293) (lf 13758980293)) (node (lf 1720444884026638398) (lf 882796790993436694) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 125353386082376)) (node (node (lf 6778363909) (lf 954868679756546112) (lf 6778363909) (lf 6778363909)) (node (lf 1794139) (lf 138002266783818) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 122058139615326) (lf 3178801) (lf 3178801)) (lf 1026904285038542872)) (node (node (lf 100067571941522) (lf 8043735291414593568844) (lf 100067571941522) (lf 100067571941522)) (node (lf 1859683) (lf 909811792090447880) (lf 1859683) (lf 1859683)) (lf 3424613) (lf 139651667968076)))) (node (node (node (node (lf 548875) (lf 136354743648356) (lf 548875) (lf 548875)) (node (lf 105565532897432) (lf 9372062994310682837068) (lf 105565532897432) (lf 105565532897432)) (node (lf 13208400238163494748198) (lf 882798990016725000) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424633)) (node (node (lf 647185) (lf 8486484153190006341676) (lf 647185) (lf 647185)) (node (lf 55531042086981) (lf 138002265882632) (lf 55531042086981) (lf 55531042086981)) (node (lf 958517) (lf 81371242610708) (lf 958517) (lf 958517)) (lf 954857688062918700)) (node (node (lf 12416393365) (lf 1117018059967332404) (lf 12416393365) (lf 12416393365)) (node (lf 14966972615) (lf 16443179040) (lf 14966972615) (lf 14966972615)) (node (lf 3227913) (lf 882796790993436704) (lf 3227913) (lf 3227913)) (lf 1026940568519524363)) (node (node (lf 95668988559498) (lf 8265123235300205346880) (lf 95668988559498) (lf 95668988559498)) (node (lf 9224371956933029609626) (lf 134703462858822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440961) (lf 14227767348))) (node (node (node (lf 1597603) (lf 1035922479140732972) (lf 1597603) (lf 1597603)) (node (lf 1548461) (lf 9372062998708729348180) (lf 1548461) (lf 1548461)) (node (lf 61030076604459) (lf 999906875724562440) (lf 61030076604459) (lf 61030076604459)) (lf 3408255)) (node (node (lf 1695903) (lf 1144008871808679980) (lf 1695903) (lf 1695903)) (node (lf 56630151028807) (lf 137998641578004) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023655) (lf 747678909386244116) (lf 2023655) (lf 2023655)) (lf 112155286732811)) (node (node (lf 120958896783500) (lf 1026920777310076982) (lf 120958896783500) (lf 120958896783500)) (node (lf 1744981) (lf 1130507971215212582) (lf 1744981) (lf 1744981)) (node (lf 3227925) (lf 882806693175001126) (lf 3227925) (lf 3227925)) (lf 123155503644696)) (node (node (lf 3288719403) (lf 981896874993221704) (lf 3288719403) (lf 3288719403)) (node (lf 15101305037) (lf 891789696731021320) (lf 15101305037) (lf 15101305037)) (lf 3391821) (lf 12214681654))) (node (node (node (lf 107762072780933) (lf 7822284272944942678060) (lf 107762072780933) (lf 107762072780933)) (node (lf 1144019871287656606) (lf 1144039658134257764) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69826438324303) (lf 6272586616372495335436) (lf 69826438324303) (lf 69826438324303)) (lf 1035911486239457304)) (node (node (lf 3422740499) (lf 1116998268757737524) (lf 3422740499) (lf 3422740499)) (node (lf 120410282221763) (lf 16844587030) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007261) (lf 882786898207604756) (lf 2007261) (lf 2007261)) (lf 1008906381418037302)) (node (node (lf 2886000675) (lf 9150539923744552026166) (lf 2886000675) (lf 2886000675)) (node (lf 135254830104774) (lf 138001460478000) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211553) (lf 909835981346619440) (lf 3211553) (lf 3211553)) (lf 981868287690866712)) (node (node (lf 1369121227842879504) (lf 1026943867054456904) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 140202699612367) (lf 91262015422472) (lf 140202699612367) (lf 140202699612367)) (lf 3539291) (lf 15033172040))) (node (node (node (lf 1155211) (lf 7822338316140471222316) (lf 1155211) (lf 1155211)) (node (lf 5033746499) (lf 137999044263944) (lf 5033746499) (lf 5033746499)) (node (lf 2007267) (lf 891789696731316236) (lf 2007267) (lf 2007267)) (lf 15033491552)) (node (node (lf 14295408787) (lf 1117004865827602484) (lf 14295408787) (lf 14295408787)) (node (lf 14832738501) (lf 16845226006) (lf 14832738501) (lf 14832738501)) (node (lf 3162371) (lf 7382368278) (lf 3162371) (lf 3162371)) (lf 139647037456456)) (node (node (lf 56628540137507) (lf 105560230395968) (lf 56628540137507) (lf 56628540137507)) (node (lf 51133398212635) (lf 16845832302) (lf 51133398212635) (lf 51133398212635)) (lf 3375413) (lf 100067101294636)) (node (node (lf 34638307680279) (lf 954875278302806092) (lf 34638307680279) (lf 34638307680279)) (node (lf 15504023779) (lf 104457765650440) (lf 15504023779) (lf 15504023779)) (lf 3359083) (lf 126458065109076)))) (node (node (node (node (lf 1106053) (lf 139653412798566) (lf 1106053) (lf 1106053)) (node (lf 1116998273120780440) (lf 9150566961834990714964) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15503777959) (lf 107756703318024) (lf 15503777959) (lf 15503777959)) (lf 3539321)) (node (node (lf 9961593105863934033926) (lf 8412724198492798189612) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 125907840311491) (lf 16845225992) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023543) (lf 882786895388737556) (lf 2023543) (lf 2023543)) (lf 1008900883859898412)) (node (node (lf 1270064574753816586) (lf 1144050653250650164) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1679505) (lf 134703462531104) (lf 1679505) (lf 1679505)) (node (lf 3195149) (lf 107756703318048) (lf 3195149) (lf 3195149)) (lf 1117018059967332363)) (node (node (lf 59926672416811) (lf 9371927879724791709760) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510321755) (lf 138002266177610) (lf 6510321755) (lf 6510321755)) (lf 3162439) (lf 15435874356))) (node (node (node (lf 1409359877) (lf 7084369473998944649260) (lf 1409359877) (lf 1409359877)) (node (lf 8523358271) (lf 1026940568922259546) (lf 8523358271) (lf 8523358271)) (node (lf 13355938164705535279146) (lf 6272559594774731063308) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1105931)) (node (node (lf 1140957193) (lf 954863182198259764) (lf 1140957193) (lf 1140957193)) (node (lf 15503777987) (lf 1130496974890811412) (lf 15503777987) (lf 15503777987)) (node (lf 206716307161204) (lf 101165002260500) (lf 206716307161204) (lf 206716307161204)) (lf 116557561364532)) (node (node (lf 14966579355) (lf 7822338321638029361206) (lf 14966579355) (lf 14966579355)) (node (lf 12544308438262509879316) (lf 1103503965637296166) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3227927) (lf 101166210727974) (lf 3227927) (lf 3227927)) (lf 136349643374616)) (node (node (lf 3154468903) (lf 1117004865827602504) (lf 3154468903) (lf 3154468903)) (node (lf 1810637) (lf 81365337014280) (lf 1810637) (lf 1810637)) (lf 3342675) (lf 112163071557696))) (node (node (node (lf 319495) (lf 8486367059599694495788) (lf 319495) (lf 319495)) (node (lf 1581121) (lf 16845283360) (lf 1581121) (lf 1581121)) (node (lf 13503584176538449985582) (lf 693631315811188748) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 11543830572)) (node (node (lf 10403094675) (lf 119852807815220) (lf 10403094675) (lf 10403094675)) (node (lf 981896882577490058) (lf 16844718102) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2089087) (lf 8191264177221939052564) (lf 2089087) (lf 2089087)) (lf 105562176553024)) (node (node (lf 15235080355) (lf 9371927874227233570870) (lf 15235080355) (lf 15235080355)) (node (lf 2040033) (lf 138002265882672) (lf 2040033) (lf 2040033)) (node (lf 3227941) (lf 999903583229689918) (lf 3227941) (lf 3227941)) (lf 8412634115505134338072)) (node (node (lf 3691421747) (lf 125351439925320) (lf 3691421747) (lf 3691421747)) (node (lf 1843297) (lf 107756703105032) (lf 1843297) (lf 1843297)) (lf 3318163) (lf 16643981384))) (node (node (node (lf 1155085) (lf 8486421102795223040044) (lf 1155085) (lf 1155085)) (node (lf 15235326147) (lf 137999849668616) (lf 15235326147) (lf 15235326147)) (node (lf 2023651) (lf 909828289194442764) (lf 2023651) (lf 2023651)) (lf 15436177510)) (node (node (lf 954846693886673028) (lf 1026937269984591924) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1695823) (lf 137999044444186) (lf 1695823) (lf 1695823)) (node (lf 3227907) (lf 891820483057057814) (lf 3227907) (lf 3227907)) (lf 981896878281670732)) (node (node (lf 88859811120685952352403462) (lf 8043699256020504772672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50033349713947) (lf 1130525565012131902) (lf 50033349713947) (lf 50033349713947)) (lf 3359031) (lf 116559775957036)) (node (node (lf 11437512784544503578646) (lf 8412697194487219961932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 122052099178504) (lf 15504007331) (lf 15504007331)) (lf 3539307) (lf 123159932829786)))) (node (node (node (node (lf 1597573) (lf 819749693805723692) (lf 1597573) (lf 1597573)) (node (lf 4228210715) (lf 9150593983432754987092) (lf 4228210715) (lf 4228210715)) (node (lf 2040039) (lf 108863999754248) (lf 2040039) (lf 2040039)) (lf 3391869)) (node (node (lf 1433745) (lf 9371954890327439704108) (lf 1433745) (lf 1433745)) (node (lf 125907840311429) (lf 1130507969470382092) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523800679) (lf 81371242692628) (lf 8523800679) (lf 8523800679)) (lf 94567060553772)) (node (node (lf 12684845205) (lf 8486367065097252634678) (lf 12684845205) (lf 12684845205)) (node (lf 12470404363979179180050) (lf 138003608223776) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3162383) (lf 108863999754272) (lf 3162383) (lf 3162383)) (lf 1144050653250650123)) (node (node (lf 7315267629) (lf 9150593972437638709312) (lf 7315267629) (lf 7315267629)) (node (lf 6510321741) (lf 76967290437640) (lf 6510321741) (lf 6510321741)) (lf 3293511) (lf 105565330604086))) (node (node (node (lf 106501) (lf 8043600165833586163756) (lf 106501) (lf 106501)) (node (lf 106115691372703) (lf 9372063002007264231514) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315742797) (lf 7453151215494289850380) (lf 7315742797) (lf 7315742797)) (lf 10200743947)) (node (node (lf 3288473609) (lf 105557948629044) (lf 3288473609) (lf 3288473609)) (node (lf 180324806475784) (lf 1130507970007253012) (lf 180324806475784) (lf 180324806475784)) (node (lf 2040055) (lf 81371242823700) (lf 2040055) (lf 2040055)) (lf 125351036878859)) (node (node (lf 53330676293657) (lf 8486421108292781178934) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295916693) (lf 138001058709546) (lf 14295916693) (lf 14295916693)) (node (lf 3424537) (lf 882806693443436586) (lf 3424537) (lf 3424537)) (lf 8412490000317058220056)) (node (node (lf 7449468967) (lf 1026937269984591944) (lf 7449468967) (lf 7449468967)) (node (lf 69825364451407) (lf 101165002031112) (lf 69825364451407) (lf 69825364451407)) (lf 3473749) (lf 125357211287616))) (node (node (node (lf 40133852209157) (lf 918828887084433452) (lf 40133852209157) (lf 40133852209157)) (node (lf 106115691421881) (lf 138003608412254) (lf 106115691421881) (lf 106115691421881)) (node (lf 974931) (lf 909804095509102604) (lf 974931) (lf 974931)) (lf 1138740)) (node (node (lf 14161240211) (lf 136347495497780) (lf 14161240211) (lf 14161240211)) (node (lf 59928551710789) (lf 134703328296982) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438225983) (lf 12348293142) (lf 69826438225983) (lf 69826438225983)) (lf 112159246352456)) (node (node (lf 6778363939) (lf 9371972910223507357750) (lf 6778363939) (lf 6778363939)) (node (lf 15101239449) (lf 134702926594110) (lf 15101239449) (lf 15101239449)) (node (lf 3260711) (lf 909835988728627270) (lf 3260711) (lf 3260711)) (lf 8412670144302153367576)) (node (node (lf 417827) (lf 1117019159478976584) (lf 417827) (lf 417827)) (node (lf 193520556818464) (lf 7382155272) (lf 193520556818464) (lf 193520556818464)) (lf 3490145) (lf 123158993305676))) (node (node (node (lf 9887797121270329483268) (lf 8043735273822407524396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 15235375299) (lf 16443179016) (lf 15235375299) (lf 15235375299)) (node (lf 2056371) (lf 8191264172823892541452) (lf 2056371) (lf 2056371)) (lf 16644104312)) (node (node (lf 1252030384833748998) (lf 1026940568519524404) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 6375989319) (lf 1130512368456482842) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163)) (lf 1144026463994478603)) (node (node (lf 1035927981061849222) (lf 918839884214009920) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12765561280206010400794) (lf 1130514570298343492) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3391803) (lf 126455380754476)) (node (node (lf 9076653869361651925158) (lf 8412724216084984234060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13134604257418382426180) (lf 101166210138120) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359091) (lf 136354072559706))))) (node (node (node (node (node (lf 548871) (lf 136354475212896) (lf 548871) (lf 548871)) (node (lf 136902151184567) (lf 9371972922318135263308) (lf 136902151184567) (lf 136902151184567)) (node (lf 65428391780391) (lf 91266847391752) (lf 65428391780391) (lf 65428391780391)) (lf 3252619)) (node (node (lf 13758734477) (lf 9371900847131911159852) (lf 13758734477) (lf 13758734477)) (node (lf 46734412161093) (lf 134703462531080) (lf 46734412161093) (lf 46734412161093)) (node (lf 991349) (lf 891794094777614356) (lf 991349) (lf 991349)) (lf 819749699509993516)) (node (node (lf 18143619768329) (lf 1026943867054456884) (lf 18143619768329) (lf 18143619768329)) (node (lf 1827023) (lf 138000118136864) (lf 1827023) (lf 1827023)) (node (lf 3383707) (lf 7453340374375221149722) (lf 3383707) (lf 3383707)) (lf 1144030862041055243)) (node (node (lf 783720904639398026) (lf 954868681233039424) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410684874907) (lf 1130514570432561222) (lf 120410684874907) (lf 120410684874907)) (lf 3350935) (lf 12885426228))) (node (node (node (lf 1597579) (lf 981879282806980652) (lf 1597579) (lf 1597579)) (node (lf 172626681348122) (lf 9150621005030519259220) (lf 172626681348122) (lf 172626681348122)) (node (lf 59930565173291) (lf 909831583300042760) (lf 59930565173291) (lf 59930565173291)) (lf 3539325)) (node (node (lf 1433735) (lf 9150620983040286703660) (lf 1433735) (lf 1433735)) (node (lf 1026937276495052932) (lf 1130514566540247052) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 17114783975) (lf 7305658332095684329492) (lf 17114783975) (lf 17114783975)) (lf 9060286516)) (node (node (lf 103364428988556) (lf 954863182198407222) (lf 103364428988556) (lf 103364428988556)) (node (lf 1728707) (lf 101166210785318) (lf 1728707) (lf 1728707)) (node (lf 3326223) (lf 7305676356389798494246) (lf 3326223) (lf 3326223)) (lf 112160387203096)) (node (node (lf 103365704237196) (lf 1144019866924957760) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832853197) (lf 76969035268104) (lf 14832853197) (lf 14832853197)) (lf 3195211) (lf 123157516910646))) (node (node (node (lf 10000375941) (lf 9371765739143089799212) (lf 10000375941) (lf 10000375941)) (node (lf 140200551833759) (lf 1117015860944126048) (lf 140200551833759) (lf 140200551833759)) (node (lf 69826438324327) (lf 891789696731103244) (lf 69826438324327) (lf 69826438324327)) (lf 1008889888475185176)) (node (node (lf 1812111379) (lf 1026926274868150324) (lf 1812111379) (lf 1812111379)) (node (lf 99739700883462732043010058) (lf 137998642298900) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 208914994790492) (lf 7305793440084505690132) (lf 208914994790492) (lf 208914994790492)) (lf 864791188308672523)) (node (node (lf 1335331) (lf 8265096208204882935862) (lf 1335331) (lf 1335331)) (node (lf 1827015) (lf 138000118693930) (lf 1827015) (lf 1827015)) (node (lf 3293467) (lf 122058139484208) (lf 3293467) (lf 3293467)) (lf 8265006119719660945432)) (node (node (lf 35737416622125) (lf 1026940568519524424) (lf 35737416622125) (lf 35737416622125)) (node (lf 140202833862875) (lf 81371242594312) (lf 140202833862875) (lf 140202833862875)) (lf 3440987) (lf 13690830920))) (node (node (node (lf 221195) (lf 94565114118188) (lf 221195) (lf 221195)) (node (lf 4765294659) (lf 16441851912) (lf 4765294659) (lf 4765294659)) (node (lf 13651122103079349665842) (lf 7010528436916257636364) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 14630838362)) (node (node (lf 10182981044251920580612) (lf 1026932871938015284) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14832738507) (lf 134705073340438) (lf 14832738507) (lf 14832738507)) (node (lf 140204511772894) (lf 891803990382395414) (lf 140204511772894) (lf 140204511772894)) (lf 126452897726536)) (node (node (lf 1315106069726642180) (lf 981890277923422272) (lf 1315106069726642180) (lf 1315106069726642180)) (node (lf 52233044189259) (lf 134705074077790) (lf 52233044189259) (lf 52233044189259)) (lf 3211569) (lf 9150611964845915668504)) (node (node (lf 1387172460461703188) (lf 8265096220299510841420) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6913040483) (lf 91262015504392) (lf 6913040483) (lf 6913040483)) (lf 3457381) (lf 119860995244116)))) (node (node (node (node (lf 286739) (lf 139653278580836) (lf 286739) (lf 286739)) (node (lf 136352328261814) (lf 8265123246295321624660) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007367) (lf 891806189405683720) (lf 15504007367) (lf 15504007367)) (lf 3449251)) (node (node (lf 385035) (lf 981879283881033772) (lf 385035) (lf 385035)) (node (lf 97926090784102505085681668) (lf 134705073340424) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040053) (lf 8191048004439824875540) (lf 2040053) (lf 2040053)) (lf 954857688331354156)) (node (node (lf 12349284500) (lf 1144039658134208564) (lf 12349284500) (lf 12349284500)) (node (lf 1695949) (lf 16845832224) (lf 1695949) (lf 1695949)) (node (lf 3260681) (lf 891803990382395424) (lf 3260681) (lf 3260681)) (lf 1117012562409111563)) (node (node (lf 1417261) (lf 8412697187890150195264) (lf 1417261) (lf 1417261)) (node (lf 9224362949183415074970) (lf 138001997742150) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522881) (lf 14630469684))) (node (node (node (lf 7158066364012550996100) (lf 94565113954348) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (node (lf 58830516477995) (lf 909835981346619400) (lf 58830516477995) (lf 58830516477995)) (lf 3506559)) (node (node (lf 1695919) (lf 9372062976718496792620) (lf 1695919) (lf 1695919)) (node (lf 12027628456416746422278) (lf 134700106776596) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16577781943) (lf 765693303735009300) (lf 16577781943) (lf 16577781943)) (lf 112159514787892)) (node (node (lf 990895282450497676) (lf 100062672257078) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 51132995625029) (lf 1130511269750145062) (lf 51132995625029) (lf 51132995625029)) (node (lf 3277077) (lf 891813892429758502) (lf 3277077) (lf 3277077)) (lf 125354526933016)) (node (node (lf 3288719399) (lf 1026932871938015304) (lf 3288719399) (lf 3288719399)) (node (lf 1843421) (lf 909804095508938760) (lf 1843421) (lf 1843421)) (lf 3457357) (lf 136351656640566))) (node (node (node (lf 1105927) (lf 8043645201829859950636) (lf 1105927) (lf 1105927)) (node (lf 1144019871287591070) (lf 1117019159479009382) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69826438291535) (lf 7010456379322219577356) (lf 69826438291535) (lf 69826438291535)) (lf 1116976279532273688)) (node (node (lf 5570224147) (lf 1144019866924613684) (lf 5570224147) (lf 5570224147)) (node (lf 8043708269824413548682) (lf 137999849668630) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007229) (lf 7453376399873705295892) (lf 2007229) (lf 2007229)) (lf 1026920777309929483)) (node (node (lf 3422904355) (lf 8265123229802647207990) (lf 3422904355) (lf 3422904355)) (node (lf 1843413) (lf 134703328297008) (lf 1843413) (lf 1843413)) (node (lf 3244321) (lf 882809992917844030) (lf 3244321) (lf 3244321)) (lf 1008889885857742872)) (node (node (lf 11215908654132681342992) (lf 123152416637000) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 17114587343) (lf 93461307113480) (lf 17114587343) (lf 17114587343)) (lf 3342685) (lf 15301640264))) (node (node (node (lf 1269899) (lf 8043699245025388494892) (lf 1269899) (lf 1269899)) (node (lf 13356277955) (lf 16441933832) (lf 13356277955) (lf 13356277955)) (node (lf 2007251) (lf 855785093665898508) (lf 2007251) (lf 2007251)) (lf 15033171979)) (node (node (lf 10268876933) (lf 1144026463994478644) (lf 10268876933) (lf 10268876933)) (node (lf 13758931085) (lf 137999044313114) (lf 13758931085) (lf 13758931085)) (node (lf 3187075) (lf 104465953177622) (lf 3187075) (lf 3187075)) (lf 954875280248963148)) (node (node (lf 10846928735012479320070) (lf 1116998268757803072) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 52232909905995) (lf 1130511271360757822) (lf 52232909905995) (lf 52232909905995)) (lf 3391797) (lf 105564659515436)) (node (node (lf 34638307581975) (lf 9150539935839179931724) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 107756703186952) (lf 15369789635) (lf 15369789635)) (lf 3391851) (lf 14227947604)))) (node (node (node (node (lf 1138821) (lf 16643981418) (lf 1138821) (lf 1138821)) (node (lf 136352328261784) (lf 9371927890719907987540) (lf 136352328261784) (lf 136352328261784)) (node (lf 1108012517094375590) (lf 111055640854536) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3187075)) (node (node (lf 1187979) (lf 8486511174787770613804) (lf 1187979) (lf 1187979)) (node (lf 125908377182403) (lf 137998104789004) (lf 125908377182403) (lf 125908377182403)) (node (lf 8523817079) (lf 891794094777696276) (lf 8523817079) (lf 8523817079)) (lf 1026915282100977708)) (node (node (lf 14698111123) (lf 864791188845625398) (lf 14698111123) (lf 14698111123)) (node (lf 123159128408208) (lf 138001997414432) (lf 123159128408208) (lf 123159128408208)) (node (lf 3244301) (lf 108856349163552) (lf 3244301) (lf 3244301)) (lf 1144039658134208523)) (node (node (lf 3020251149) (lf 8412724209487914467392) (lf 3020251149) (lf 3020251149)) (node (lf 6241869909) (lf 134705073471582) (lf 6241869909) (lf 6241869909)) (lf 3211591) (lf 868404))) (node (node (node (lf 73733) (lf 819749695013699628) (lf 73733) (lf 73733)) (node (lf 69823350956087) (lf 9371981937213971415130) (lf 69823350956087) (lf 69823350956087)) (node (lf 13355929156955920744490) (lf 828743704692031500) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 112159246352395)) (node (node (lf 2214731789) (lf 1008906378532012084) (lf 2214731789) (lf 2214731789)) (node (lf 1035941177349128326) (lf 134700106907668) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 206716307161204) (lf 882786895388868628) (lf 206716307161204) (lf 206716307161204)) (lf 119852807651339)) (node (node (lf 14966841503) (lf 8043699250522946633782) (lf 14966841503) (lf 14966841503)) (node (lf 102762974726246480931749908) (lf 1130525563401519142) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3277079) (lf 7305766428382346068006) (lf 3277079) (lf 3277079)) (lf 139648178307096)) (node (node (lf 4228243499) (lf 1144026463994478664) (lf 4228243499) (lf 4228243499)) (node (lf 1826911) (lf 81366008102920) (lf 1826911) (lf 1826911)) (lf 3375445) (lf 116561118134336))) (node (node (node (lf 581639) (lf 864785693569187884) (lf 581639) (lf 581639)) (node (lf 35738356162593) (lf 137999850315814) (lf 35738356162593) (lf 35738356162593)) (node (lf 13503584176538181550126) (lf 747674506507845644) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 11543085067)) (node (node (lf 12013707411) (lf 123151745351732) (lf 12013707411) (lf 12013707411)) (node (lf 981897982089117834) (lf 16443179030) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826975227999) (lf 909808495971876884) (lf 69826975227999) (lf 69826975227999)) (lf 981890277923356683)) (node (node (lf 12013887651) (lf 8412724203990356328502) (lf 12013887651) (lf 12013887651)) (node (lf 1843353) (lf 134705073340464) (lf 1843353) (lf 1843353)) (node (lf 3260709) (lf 891820490707484740) (lf 3260709) (lf 3260709)) (lf 918817893981454360)) (node (node (lf 434227) (lf 1117018059967332424) (lf 434227) (lf 434227)) (node (lf 53332690051105) (lf 108856348950536) (lf 53332690051105) (lf 53332690051105)) (lf 3342687) (lf 17046683720))) (node (node (node (lf 9887652990688889487364) (lf 918828889097732140) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 13624729795) (lf 138000118136840) (lf 13624729795) (lf 13624729795)) (node (lf 2023603) (lf 7305766414088694906892) (lf 2023603) (lf 2023603)) (lf 868359)) (node (node (lf 30238247673875) (lf 1117009263874179124) (lf 30238247673875) (lf 30238247673875)) (node (lf 5302214727) (lf 138001058578458) (lf 5302214727) (lf 5302214727)) (node (lf 3252619) (lf 999906875724562454) (lf 3252619) (lf 3252619)) (lf 1008918476045942860)) (node (node (lf 127005875298467) (lf 8265060184905422045248) (lf 127005875298467) (lf 127005875298467)) (node (lf 12765570287955625001034) (lf 138001460871230) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3408183) (lf 119858310889516)) (node (node (lf 11437512780695877238806) (lf 981896876067078220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1035953273856082082) (lf 7382237192) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3285391) (lf 125358956118106)))) (node (node (node (node (lf 1138823) (lf 864785690750517292) (lf 1138823) (lf 1138823)) (node (lf 3422904347) (lf 9371954912317672259668) (lf 3422904347) (lf 3422904347)) (node (lf 2040037) (lf 111063023042568) (lf 2040037) (lf 2040037)) (lf 3416479)) (node (node (lf 1302667) (lf 8486529189186280128556) (lf 1302667) (lf 1302667)) (node (lf 125908377182341) (lf 1103489670241091596) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523800631) (lf 6272640663966070390804) (lf 8523800631) (lf 8523800631)) (lf 94567328989228)) (node (node (lf 12684845197) (lf 864791191127326774) (lf 12684845197) (lf 12684845197)) (node (lf 1745107) (lf 16442572832) (lf 1745107) (lf 1745107)) (node (lf 3211535) (lf 122058139484192) (lf 3211535) (lf 3211535)) (lf 94568200896536)) (node (node (lf 103915460059277) (lf 1026926275271098432) (lf 103915460059277) (lf 103915460059277)) (node (lf 6241820749) (lf 693631310173929480) (lf 6241820749) (lf 6241820749)) (lf 3342663) (lf 12214403126))) (node (node (node (lf 4630618117) (lf 8264961094718503436332) (lf 4630618117) (lf 4630618117)) (node (lf 140200686117047) (lf 8486529217773582450784) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315742765) (lf 666609718046916620) (lf 7315742765) (lf 7315742765)) (lf 83571943833624)) (node (node (lf 3288604689) (lf 918839882200645684) (lf 3288604689) (lf 3288604689)) (node (lf 180324806459400) (lf 1103489670777962516) (lf 180324806459400) (lf 180324806459400)) (node (lf 2039993) (lf 882806691967041556) (lf 2039993) (lf 2039993)) (lf 9329000500)) (node (node (lf 1297071879269580816) (lf 918834386655871030) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 14832803989) (lf 1130507971483648042) (lf 14832803989) (lf 14832803989)) (node (lf 3162395) (lf 909828291207708714) (lf 3162395) (lf 3162395)) (lf 1026904284635496472)) (node (node (lf 7449600047) (lf 1035944469373550664) (lf 7449600047) (lf 7449600047)) (node (lf 1576312652513886286) (lf 882786895388639240) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3490133) (lf 126456722931776))) (node (node (node (lf 9739988966106397196292) (lf 954857684640268332) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 106115624304824) (lf 134699569741832) (lf 106115624304824) (lf 106115624304824)) (node (lf 974899) (lf 828753600296828940) (lf 974899) (lf 974899)) (lf 12885426187)) (node (node (lf 945853788618653843) (lf 139646433034292) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 42336231399437) (lf 138001863180310) (lf 42336231399437) (lf 42336231399437)) (node (lf 1720444884563640414) (lf 107756703186966) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 112159514787912)) (node (node (lf 6778429475) (lf 9150620988537844842550) (lf 6778429475) (lf 6778429475)) (node (lf 16711852185) (lf 138001461477438) (lf 16711852185) (lf 16711852185)) (node (lf 3309863) (lf 999907981276201030) (lf 3309863) (lf 3309863)) (lf 8412697165899917639704)) (node (node (lf 417811) (lf 136347495776328) (lf 417811) (lf 417811)) (node (lf 193520556802080) (lf 84664543035400) (lf 193520556802080) (lf 193520556802080)) (lf 3514795) (lf 125358016593996))) (node (node (node (lf 11611021453) (lf 8265096202707324796972) (lf 11611021453) (lf 11611021453)) (node (lf 8338874188302428700867) (lf 16845832200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859795) (lf 909804097925365772) (lf 1859795) (lf 1859795)) (lf 16643981323)) (node (node (lf 1252030384766599174) (lf 1035947767908483124) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 7449731143) (lf 1130514567479771162) (lf 7449731143) (lf 7449731143)) (node (lf 3326211) (lf 7453250302382673575962) (lf 3326211) (lf 3326211)) (lf 981901273039798283)) (node (node (lf 1035927981531652230) (lf 9150503900445091135552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12765570287405265141786) (lf 1103503967650562116) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440955) (lf 11543593004)) (node (node (lf 1107989974287311026) (lf 1008918473831350348) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15369789637) (lf 855775192826560520) (lf 15369789637) (lf 15369789637)) (lf 3391859) (lf 139652607492186))))))
set_option maxRecDepth 524288 in
private def p22478 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a8e26182d315460b6401980789cab01546eb817308122d02729c6070ab53946065882c9c9f2b4455a8a771c9b041407c4e4b8a9e3926303850c9c8f130c5468d97151138be02a8e2e9c8b07a44164e4380a603ea720c107027d38fe26182fb05fe38f65998d97166120b6029882c9c7718ac2bd4e39817a02e46f38a609c6f02b41294aa3898601cc6cb82d305d22a8a71ac0bf017a29c2719cdb7096d159e2b385149c6315842b3c567039938be01a805e9c5b2ccc2048b869c57186428a4dd39ba60732714c4c315e22bfc2048d9715f935e623384c71af217f2713cdc109c5141e283862909c513ce03580550a3e148427984f70a82156c0b8800f0229389602a8e149b2b2ccc5468e15017a3652711c09500f2388628e86170a25387e05c819b0399379e1818de689fb0bec17f8b86800b15642af84ef09fa14242ce80049c3b148404a4e1b812a147429084ef09ee14242cc8005800a018a70cc6070b31385e0a3818c9c2b05340b84e138812384a6f3c06d0986379a709c26d056537f6014818c9697070c0c64b3d89860bec17f8ad996aa365c5a9408b811637fc6ec8dfd15b22cf2587c0c3019637cc5794ad996da022c6fe81c5099613040348b4b04c6092c12781e9026e04cc5878ad89c23017c00080f89c0f14542b3c6190acd2d2e0458dfd169538160398303016137f60e284cb099213040fc8e0704a537466e880949bf7181c29a4b698a6a181c2904b0f94fe014c0d980bd161e2bdc5b4810701963746291841301f120b604a852109ee14d407f456b89fa15aa002c005056107ce033806915e5022e0e284cb0982022c0f94545888e20b20bbc6170a61022e5b681c500da37f40bb8545037201a409b808b16162b545ac83010aee29ea6e4c0531bf515de02980370176041c235c05f012a3744284408b96da07140368dfd02ee15140a58133026e02b426581a100b206442bb8dc900da130c04580bf08d6379c58c4dc9837201a46e4856509de14745b4cad916d2014c18080949b9306e40e6457783f205e22a2c1c500b205e40fc8b3c8a0317dc2a2446b837201a426182fb085a223c0c2856109e6147c04a80bf15de0dcc58e41f3849e094c0fc826282ef132c0e2806d1bfa06845b681f303f205dc280846b03062cf2235c501003601b423c846b0f2e030404482ef0802058c405450189821dfc3c184470ef907ce0148df3005a006c26581c500da37f40d0816909861304117824b1b92094c12a8089015a04dc16c82d703e62b545688acd15d22b2457281b300d202fc180837303221a446ea41f3899606840298e050a0210b40f987ac8a0306e40348b5516322e4c0c880bf060237520f9c4c3098210b43bf87fb1032076c24f81f30aee14042be822306e606445ac4e05960e2cec5798b45168602fc0d9806701960c041b9800696db132c5b68e0500da377c0e281a11bfb05440c64d939b26072a6efcb5b16720524702806d16da063c26581a1038606340148df31606019c6fe8ddf1c1d37f60e18e0500da06340118dfd05ea372c05881371731383e0d78055098202546ea852104aa13dc125855b03d205ba6f5cdeb0ab138360e282009c17072c6c9816e9c13185c2ac4e07826604b2702cdff16d9380e30c85409c03040409f4dff899606a26fecb6d099616a606081a88b2b185c2ca44fb8c32147a003c1150a82151427984fb0a3e16a404a8007058d37966f285249bf7032c6fcc0951bef14846fac4f70a6a03ea6f9c1331add2db65b68dd9168e06445ad4df18a6e17dc2ae4def81f2017c6f6c5311bd7185c2844de98a9a14ae30c852a9bb301c46ec4de785d20b4a6f2c16f1bc713f42af4de19b2e0d326efc0bf1641377631685ef8c3e17ba6edc55f012a13f42924dd9838606226ebc14d02dd37560e58dd3812a15946e8c6170a39373e1e98dcd87aa050a6e5c4c305fa0be45c78d9717293726260809b013a094a6e3c34101e92db66e384bf16d9371e3c0822f1b8a13043c14dc5892e36d42704dc3893a13846e0c6290a0e36f630d84c69adf130c2bcc06f0231093624b8d6e84970934055824a8a0b14142bc4155844636f42bd415382a605542424da184560ed46d04dbf9b5e36d631485071b6936f62838609097136ee24c84b49b73125c2714da39b4615ea6dbc60b0adf187c2b745038c1a140c2c682589b6b182425a4db383c200ba6d8c497097136be24f84e29b5b04f412d45758c5615d26d5c3d90b72187c2ec4da98766134a13fc2b504fd180630084668b77183c2dd4da78982128c2744da58b6e170e31585c29b4718ac30445718c1e15c26d0c081025935f623c846d1af9367e11584d29b3b07040c34d9b87b2183430785da9b33006401582a29b1709dc6c54d9780e60c2413b82d69b2b07346c9c5590c2e15926c8c22909a5104e2fb8536881f0adc20784130909363e05180a9005d363626385e50c1e18826c5c07306120b3a6c4ca8d06e62a426c2c07304e236126c3c30500b609bc15b4d8585ca0c0c1674d83898e096430e861f0b1536061da8d7f845a134a6bec22b076a134a6bdc399058610f41bb84c70b8635e6315861a9aef182c2f1c61f0bc535d61d684d29ae70e64161837c9ae30e541bc4d6f896e13843048d6d8c5618a225dc487097535ae2438d69893612e26b3c1db0462088225ac4870969) (ReplayFast.packedGroup 6 0x1dc54c4a97826a39d471e8ab11b962a5a558c4c308e611ec034806b1bc22d0a54bce750266014454b8b3f160e02ec6fa8ab1012937d673a8e169563375c73a8b07020e2ac254bcdd7026601445808e8b1bea041c5888a97036e00cc04a851d0c2e144c0cb80769d172c040998e4100a22ac404a4e41836e06b45a64ab182fe375c0288e410a412a5e54b811b15613906303853501f938f673a8dd7026a04cc0288b75163a2d1405d8069036e38f404a851d0c2e152c720825716b138f609a84c31c7a2e4c6cb8b8b05fe2e6271ec2fb173105fe0bf813503d205a459b8e75168a04440aa80ad0156029404f84c302f200b416b8b99085a2e4a0bfc169026602b4055809f00a2130c0bf8e7b165a2c1471e8e651646399c0c6818f005a0b5c599806b164a095c0d88dd49ccb05a471e8133165a39ec088815500a201a40db80950a42181c2cc8e65166610b459c4e87806600d454c811b156539960b48e3d015a027c02884c31b2e0b5c598826504e20abc15c8b2e9c7b130c71e4e17837e2d1a25cc25703a105fe0f4813501560294239847b097205fa6ebc13515d22a8c0998adb02d22b3c73a8ad1036e2b3405d805100d2025429285d50bf204440aa80ad0156029404f84c315da10b457282d7005a375c201817a9baf137422b451b810e069a28ac0ab013e375c0b78e1715a105a6099851b15b606ec56680bb0a2a11f4239816904060144265826115aa095c3638e868a37146c580c0bb1c6a2c2a28dc515026a02b404f8051160206ec6f78df5020e2ac458e811b152e0194708851b0abd3846055809f1bae05bc70b8b069bdf014470885d50abe05bc00780031bdd384602885110a7238426e5c3011b952c0628a813300a2399458880bb020e2c0402f49558986130411a8954962f2c646cb8b169d13014408380fc8a2b14540998051099613045668adb017606ec1308e8304ae3a1c11c86da9d0f2b340998adb04ae04d45748aa31d0b025428e86170aca0742551c4c305f20bf45728d9715c51456099805103de399458880bb020e017c284850b0c2e186428e85310a2a2a8c0d78b4c954704cc588810700a22a8c55e80c501f52a8e0998b11017604d45ba80ad013e014408d8a9d00ca025417c82fd15462dca741cb4d03de2b52740cdfb0a8539fe10e8b468b3f161c2cf4e219c42025273ec51f012939ee05d8b049cf303145674e77967608745a64e7580e219e26fac1051be9392e725813e9ce7041c7194e71819603e26d8c4871b61398611a82588a371754292851b012a0be417e8aa31631397e316857d8c3e15f2719c051017604fc07c8dfb0a9d2ab66b780d51cc22ab46fac10915992c0628486170a6203f257bc5d50a352aee105858c94b707e4130467982a207040c6460d85722bea25bc4b70b8b131c305861f0c3916e609f85899bea153a25cc41506990ef624384b886ff187c2e2420b8c1e18320cac52501290556260881909960554117823504721f043d6825f040e081440b8797090e125c0eb83bd041606542c487328417081c40b8487040a1ccc3cb837f1b6e082a1dec4c11032055411c87ad099608bc11a87c104be1e5c0eb8207102e125c2438205159a0ef40cace3303cd05560ca815515de39645668ab115ee0ef6399810514e105567388155032a0ef42c4c10914d10ef65648e591559055626187fb098220640aa83bd0e6604f4081880506aa0d3c40b87ef090e125c25cc4b906360e5c30583350af7187c2dc43bd832a13040aa8255049607a440c84c30ff619e423e847314b6093c0d581c50402082472f88170f2e15ec2c28487092e075c31585910ada162431881e704b2138c06280bf0779296e26187fb09822064099813714b62c020aac1950f82055455d8e718e662bde738862d0c3e15f472f4abb82062bdc72c8aba9ce3130c3fd84c110320d6440b8db914b70eec1ab88048417123408181e682ab397c2bd81550c56205c2b6820b0e661e5c0818677891a075c0f34155890e05543cb461b83ae088a0aac4c1103215ec315860906fe1eb424f815486ff081c6d88816832b2c4457c8a5b09861fec5a6837f031e399c59f81951cbe15ec315861b098e0e541cc880506261f821bfcb4d017e2be456d84c30ff6130440c867909961dfc33b8b3f034a06b408d8abd018a397c2c2837f0b2218c427084e5093e0ef61de882c8cef06041128b7706ff16142c886310b9a130c3fd84c1103219dc18082fb09c611741bf4677836619e433b8dd29cdf09544d34e6d898222b411a8856934f130473682310472269a736c4c112c208d448f4e6b96e60bec5bb4e6780de399a734c13304a5399e0c58189005202ac6b74e65806600d454e811b1579398e0ed82390445398608381051561397e11181d70f2d18a631586291b71194e2608b6d03661e0c3bf86570ca6113472f4155890e075c0aa4e5f9c6a374a72ecaf3085a2bfa6c4cd8914d9396e0d681af16452c3e0298b0f01fd38f617e82f91c79396606a8df29caf04340954b41826604aa2b0c4c10ac1082e260820b0412092a2b0c253040a093a2aec4171b2e36520bac0550a46157404a844f02e913ee0c2809509f6158227bc4c31686365c5a044ef80aa06cc04a852109ee156c28e84ef0aca395a707c071038606240c6818f028e383a72bc4c11bae07a4125825503a1)) (q (ReplayFast.packedGroup 6 0x51c0c78e0a9b0b396c0da8b24961f0c145b844c984da0b2a169c1110996132458784fc80c701cc169400380a2025428e86170a12018c0018ade971f02c4036812c97170d3c1514b8189862df603982d696ef06cc0de8b24965f0d1c5c7419d80ce0672587cde70259044e0898ab3860e2aae09c84c3098229761f083d28c1b01c428f861909e2147430b850900ce01440c6801b0052051c01b801300be018c063810105722acc6e38b2e83d709b402880950a42181c2cc81ea880f06c40dd8b24833b032c0f7882c8227130c089819d1b2e2e2c203860d043a2dd45cc8a5d03720bfc0338051029a102456f460d816a2aaa203c1131732130c0ce8d9717160bfc0398067168a19e459b81bd0812183408984068c1b2c3c2618d970c1a2e2a587c4c31b2e2e2c15c8d8517010676089819d080f02f45ac419d82262e645c982fb033a2dd42038a5d81162cda203c1131732101c5a2806709de2d62203c0670272014426080710cf2070c59b818d04a606f40a381e91bc90676089819d1cea37d20cec1131bea044c59b8b9905f6019c028836d06ea06745ac4405812a148430385991c2507ae20482b2833b01c40df80950a42181c2ad8a5d1ba6063c0c5814715be05bc203840503d606746bc4ae98326376c0b641138986044c6cb81688ad32db45bb45258a6a04e4260825303d22c3c568416d806601ea089c3731b96019c5ca856902262d0c0b68b73038a39e4738416d86e6044c10e8b428227372c0338569035601441b98b55017a025428f861909e2028433c8b33172a070c5b984dd015e029c0898457080638b46c38b7d00720adc132801302da20b45744457812a14942ea85f908ad15a61b98b951cba2d0c0dc8dcb00ce01442b48e79012915a61b98e5d168604e402884c10ad139761b98b951b96019c73c8e5d1cc939e605e8b549ce32ccc2778b548ad314843038535043a2dcc12981e915d215a458c4e6580a201c433c818d1666008c0168147037a2b7c20182b71c5939760518373172a372c033813900a2130433c818d1666051c0de80950a42181c2ad816f03d2094c57481ef16e538f6038818d0046132c03881890b5202c270dc1910ca537966f280949557379c5554139960204e2293c52701292ba6574837315c9385e0db8b3e9c2313dc17d8b46878713741e14ddb85b20b4a58ec10501f52c5e028810701f52c460aa8e5d16050b2e21682ca836f06dc70b450d855605a6239847b069904e609c850d02d2022c5a6416982d2143457a81391cea087459d460d80a2386a286c50d164201440b481390a1a022c73a8a97162207cc056809f09862c5c583842d0abe025429086070b32087457f8d9705ae2bf40f8c26504e2183415741ed83e207b46bc4b1783960552585ce5115a1143609c8e750996022c1308a97034214322b4c1071ce113f627e8b8f05ee2e52286c169027239d40f980510a1a041c56d8ad1032215a2286c1391cea14322b4c4c104ae08747368dd510b61134581450d80a200dc02f850d0c0e15a40e684b903222cfa551c51d01292a5e72081b1167d15660f98af3029a2b7a28ac515037a06fc5964515967206ec5bb42b1885a2a5a0e5c21d160d04e60e5813902d202ac04f805115922b3c57480670a2a2a8c1588ad1031a00b457681bd1616156456f4b0b815a02942018409056e2b8a56fcddb02e10ac609c8aed02722b3c0da81cb15d22a8c0b48ac900ce01441588ae506e610b456680bb012a147c30c85410b4e2a5e165801102290ac60b48ac900ce02b404f80510986365c16b8ae304ca09c42048adf05720ac42cc86070a4202542acc0bb1599072e09c813715b62b340e5825715a9072e09c8acf0a2a04dc56d81bb08fa11cc1018051039605c456a81691592019c56d84cb04c2269c576844916391456055809f028e05340c68ad08397014409c813715b605a45648acf159a02ec0e581bb0ab2185c2b281d11d05072e0dd80ab013e14542ac86170aca08745688189031e072c56a455f89860bec17f8b16827304e454b8b0b037607bc2af816915dd2c2e09c8b0b16212c760de8051017a3a12585c1391c222c7454b816915de019c58580bd16422c2c1808e0f09de2c1a708c137162117fe30f85ff08cd157e02880cb1c22157c2ea853901fd2bde57b855e9c67130411a87b09beb08745a24a9782722c124aac23112a9162626184c1123608e44ca41398272041c05d80510b12153c303850d0a6a017c0838051000203ea2c4c107017604fa0bfce490ad104e612a817f152e05a426081e9049607bc57c80cb020e02ec02881390b12050209cc4cb099205a409684c103d2092c0f78af9019604e408380ad013601441ea80fb0a62185c2848df5068e2dc415c8b6f05de0c5a6fac1070176014401b8060952f0954260817f03d2092c1188b2c82ff05fc0288107152e39c429886170a12041c6ebc0bb1533014401b805e952f041c05d81691bde150e0d78af482ff132c2648169025a041c05d805115e2019c0658e710a6e14d42fb86070a46150c08a817f1bce2cca0bfc06708fa11cc1b98b37026e080c5968e6f04660b1404a4169815a02ac04f84c3026604d40b48dd702fe2a5c5968b37160a39945918e67031a063c01682d7166601ac54c825716492a660838e871cf604fc71985511cf217dc55985190236) (q (ReplayFast.packedGroup 6 0xac417f82fb089213dc0c18d94828f001400180fb0386051c034806b1685051e04981550006001407d81c305622db402880950a3a185c284855d085a13bc59940fb898601bc09c8119018600a400180510982093c129818d04aa07a4556852500d2025428e85210c2e181c2a58535027e03e45664005800608bc0498af515fe2bc400282fb0ad100160498aff00d6000c70785408007024c09c84c300062be40378119005600145b9830305ad0016049800302aa00145968e75167e10b42b440058006024c56d8af9098601bc09c811901aa2af40828b011c5e142430b85310186014407d4003828e000c73a855f0986365c0398093027211cc23d81b7000a2bf20dbc4c31b2e01cc09c847308f60014049805115ea07cc58180bd05fe025429086070b320c0c0f88b808007101c26181471b2e01cc16080930272000c56c8afd166202f408c80d50b11000e0a384c31b2e01cc09c847308f6000c002c11900560b5c185834c8007101c160809300a22c0c57a8af11c520bfc05e8303170209c457d82b9000600140058170828f051c73a8541098601bc09c811901aa030c58081b703d601441658b8715ca2b0c5a1810500d20b4c04a8dcb068e2e4a169c0511bed0b2e0a38e750a82130c0378139023203540618b01036e014403582cb012a13f417c82fb068e2e62165c09302aa39d41e180510a42181c29a82cb085a19e2165c5210c0e14d40288954828f14540a384c300de04e408c80d51602169c28a81eb028e024c0aa84f305a60b2c17d82c509910b4e733806b098601bc09c811901aa030c5808051012a1484303853505a601ac0288a3685a7014456a8ab905a62c92279c537165e13ca0a3c0931606150457a8aff15e201ac17d80bd00e2024c02880950a42181c2ad8ac903de051c0b741eb83d639d458081b70a82130c03781390232035406182ab09fa024c0aa80510a1a01ac04a85210c0e14d41e187f9085a255658e8ac68ff3014433ccb1d15690f0e1e18aec8a1b01445a18ae5158601a40828df885632d5459d842d16b507ae28a81eb098601bc09c811901aa030c0148b0109820ac452e850c856302bc0c682b083d70aac27e809316062bfc578806b01262bd405e81ea8c1b07bc07f458995c6162456045d386de0d9c6bc45a796662b94561858983de04146f7455d898601bc09c811901aa2ad4568855d1645157e7208e168abb04147174537898601bc09c811901aa030c049815500a201ac17d842d16462ad4568810503de03e429b85f70a46025405d8b0689e7130c0378139023203540618051168e2e6427980691b9614dc2fb8523012a02ec590454181262c42292cad11ce62c1a158c2f50126055402882b100d2025429086070a6a13cc2168b3315ca0b4c56144f380a22bb456382d316710ac617a80af014601441588b2315a201ac0f7809516d2393a1e1c42d15a10b4e0f78e4c822701bc08942b1812604e42618aff1686044e6fe811881272c04089813905620bd404982d316da022c16582ff1bbe0f0c70842d389e6087415884c31cd6365c169451f92aa1622279c2b10226132c261847d08e60b2c26482ff05f63844038867905a609842af8d9704062dcc12b85888993132c261856904c22c8412b87b885972cf45ad42b182262acc1588b6d01162ddc16583c380a2130c23c847309821ffc3fd8447030610b42ae87f885970ac40458b7716da044c033813900a2130c23c847309820b2c6ef8b230ffe1fec22387f9082e0aac27b84f301290b2e158808b16ee019c02880950272130415880af04a607a4127825515660c140458b770a42181c29282cb0c1a2cc2165c0511bb50ac6559811300ce014426182cb1cea2a5c04a851f0c3215042d383c3099208742b48b711b2e0ac45b944c98786019c0288ab3059639d454b80950a3e18642d3851d0c2e144c08984c30ba615a42648b7300e6379c1818ae91539174e10e83c3859639d459f8ab3152e044c26583c312aa09842c443c39cea019c0f48b0a8597044c03380510986145404a851f0a42186430385a70ab60f0c2e9821d16e22cb42b48d9716e63854165840304d2361c5b745d38786019c0288515012a148c2fb85d30a3e18642d38ab3022604e42618b3716e22c3c5968b3f1b2e38f45b9809d1556361c5b78269058e0b6418b834707aa0efc5ba4aab80e2100c5554b3780ce014428a80950a3a185c2b28ab30226130c26087ff046a07421e1c06700a2145404a85210c0e156c1e1821d165a15a42048e1487871454559806700a20f0c5968b3f0ad201c42048aab95be051e0a3818b146f063c6e943c38226019c0288515012a148c2fb85d3146e2ce4591860d15560f0c59b460d815e0c0c306826d166528de089847308f20aac20b806700a2145404a85210c0e156c28e86170aca2acc51b80711ba607440c78955031607a40a3816e946f0aac26184c1168e39542048239146d2ace089813909862acc5ad8b4d16a62b641828ddf167610b43fd4ddf838638f25a6c08b164a2d6c261847908e60aac20484170ff12ace0338051169a2d6c0df80950a4617dc2e98ab316a62d345ad8113068e0f0c5ac4ab382262acc73a8e7695672acc6ef4ad989862b626efc2ab08e611e420b84c309822d345928b5b16b213742048a3696ef14545bb8dde9bb702bc051818d0312) (ReplayFast.packedGroup 6 0xe8c1e283888b0f06442c341bb80ce01540dd8de48c0f00cc03c427b89560f0a13cc27b04f21212182c305056d18161d9812c8c0715442e383768c03052454c8deb02dd17f625483c9072117ee1ca84da8bf302bc18b45f78762134a29fc4bf06c506160a581850a7e059a2f9c267055d17b611681a68bd7050403c854d9c5615322f3c39f098d1796296851682e737c40b94095812a04522efc1d70441177618283168baf04942eac12309a5174e0f4841f041d16862d085088b9f07a410745cb8a1e13bc0a045bf9c863a0408a445589e211522dcc0e70ac614a22dac1e9049116ce10f8d788b63092c2d7c4a9078516b60658e428b4f104c72145a58b860dda2d1c255049116860bb8b168b33030417780888b2709bc15345918a2e163e6fd8e428b1337b402f4587835a052c71881848b0b131c298825a84eb09d413984848ae712a41e483c28ac705dc721453f8a7e158a2b4c4eb0acb148c1ec455f9c5601da2aec4b10405001e035800681270194049455b80aa2b7a0bac1bd02e9156605b8e22881f016c2074555876e2ac225cc1b1097105b6032816c80bf014402f406180a201820b7c05502dd01ee032807a830b01a40c2411580ce045203bc06500ed0b2603582c8855f015c15742b380ae0aca0b8c05502e105ce02a817281ff014c07f40fd80a603f2163c06b058d01e6032807883cf12340f3433989160ce219bc48b066d0cd624583348667122c19943fd89120ff22a8c60f0c0114f6307853c8a87183c2f244e98c3e13a22a0c61f0b59112630384488a7f181c2aa452d8c0e14b229bc617154510ae30b842a8a6b185c2d245318b22163a297c5910b0914962c885728a47177c2ee45218bbe172a28fc5df0b7d14762ef85b08a2b177c2d1450d8bf617ca27fc5fb0bd513f62fd85ae89f317ec2d044f78bf6179a264c62b099113d631585ec8743161c1d0431d8b0e0c72279c5870bad13c62ea85f888f717dc23d44ef8bee1542217c619085d13b630c8592898f189c26344eb8c4a131a274c61d098d139e31184c689b7188426344678c0a119a26cc60308cd13262fe84668743173c1d0431d8b6a0c7223dc5b30639004e27f8012889b13e4009444989ea004a217c4f1002510ae2768012833b02ec028819c8853070c0c64423819603e602980f8880f01c46ce42cf80e60b3a044c06d011105e602c817885a301cc16842d580e60b520bec05902f905ee02c817a831b01c40c6418780e2061a0c4c0710311062e038818a8803130427443c38982139a1c8c4c109d50e2e261838a871b130c1c6438f89860e3a1c4c4c307110ade02d82b686eb1244200434389260d0a16bc4c307210b4e0018e468597000c54a42c580062a42158c0031519086e0018a888433000c542420d800629da0fcc00314e907c60018a7083db000c53441eb800629920e5c00314c10676725805e825302f4717412784520682061c12909a2049a04ac6170a7d022e08c80031502000c54680951cea132c13080c3000629ec71a8a6914e2095c0458a65018a040c0018a6900a616e2045c00314ee29ec52984cb0986130408d80d514c206946b781931cda213c09a885b085210bc0458a90812b000c5408003151a030c23e84730406132c130851f02220554162806b080e03ec0018a7b1c6a29c412b80950a3a185c2a58e010419051e062810301f104660018a7e81f7014c02a8ace8187030c73a8b110232030c73a80fa8187030c578805515fe01ac57c840715ea2bbc05f8b0305f6025428e86170aca12e2061c0c3023101f60cd807c8187101c03384cb08fa11cc260826103f2027c05580c316662d545ca8b1900aa095c05f820315ca269c0f78923043a113410c8b42818707e4055809f0996098423e8473028e0edc101819d031207ac0e58b0514aa2c8456681ef1c66030a0e5c18f08fa11cc101851f06da0dd420380670396095c05f89a7058a086c215842303e2295c56781ed0185086e59c81f180aa37520e5c47d08e6080c28f8375164a29645ad8e83018639bc6bd84c1046a021c4a140c38a3e0db41ba84c10186269a0cec47d08e6080c2658261080e39dc0e5851f017e269c16283c31cfe10b40ce8b22828f132c13081f1028e2d620fcc003151a000c07d81b703e207e453840c38856108c061892283f3101c03384c30982095c05f81f9167238fc18383d31b9a15442fb8523012a014c56741f9817e095c03384c3098201540fc82fb012a147430b854b1b9e015403880af043306240c78dd483f3015405f82570986130418383d31b9a153c303853515da032c30641f18996098400184c309822a545388d891522095c26e899483d701c426581a90311051e23e8473028d06de0018a7a8357148c04a414786e6080c28f4139800629b208cc003150103ee001821d14ed030e10d84d91af1024e710807a8117136c10c85d2800b17dc297400380062c04045800500e604e42618093023200ac16b80af05ea2ddc07d4093800a130c6cb80030126014423c847315e22bf457a81af16da105c17f84090ab219cc70740058006001409c84c1038a094c0fc824f0996098a002cb01000604e426184c1000a06ac127825304aa07a40a3806f023200a4061818d1b0a14920a3c0930a862bc2002c0030272130c002806f023200a45a581470006024c0aa805116da)))) (q (q (ReplayFast.packedGroup 6 0x2bdc0b6461d85b20b9417782ed09a61a74116861c8d3b01646508c33045a01646568ca9014e008c0c38c9f032610b434e461d809e18746468cbd193a335c61f80bd035e041c03582f7186b00cc235461d809e0bfc61a861d1932322465d8c3d020e01940198cc2986b10240de82ff014e013c011806b04da16ac2168187190230d46578c91006602d40838cc380be39245a9463f8152029c04c805b00b2008c31f8cc119460c5c15c82d9197e0b946618cc505ee09b40de84090b5610b40c68cb08c7f2dcc31f810116b60ae41b1834114ab33c40838d1a8c7f2dcc52a863e98e70b6402d8059009e0ae401c8d2f1a3a06f405d805f0a12142c3128e2b1aba0ba403c8c7294ab0d4c5b9867d14aa198a005c00b001a0aca6dfc5171b73392402f4d9d8922134a6cac05b19c2041464b4d89967212ea1d3c3a70b6d2a2618f83b1151118fe32784bb0c1615bc33b863e9b0b04341a083629af312ec3048d6d1aef08d46dc45b7814a00842bc423386360ccc2db8e3b027e08cc1104251814e029412e82509ad308ac07882109ab702a405284c109860f4c1624b3b967612ea6a6c1ef1ba1179603c85e501cd31ee0de8c2298cb08dc6aa42af8a12165415746218c4201e25ccc0e306712e561cd83328cb7196c071866296e72dcc0808351097e2e3c5c9cb93172a2ef40818bd2972b2fac5c9cb93020e04246414b939926041466e4b8f8042005407a4b87820a041c64d4b7597b62fd40818bc496e70d6431d4ab5845a2ad25b8c0c515812dbe1d983b505452db61d484d296d3170433b4b5b80b633cc60e81071a390e06054802505ce0e04167400b835e002a2adc1af0ab52d660a481bd02e12d56255840096a706cc05c8e1c87070e0c2bc45ab8592114c27885aa864f0c9c13e8484969b032c08185be969704f45a3c99509752cfe06a8578967b044411146718ce2058c32d4b398c16178c1fe4b25894e0f0a37dc31f0da312c4242469388821a4a366c28b0d970fa41fe46c989621a5235ac45d08be2c9234ac32507122ab41a6469385120ff2171c4e709fa0b8a28dc22d0a351a1e6ad8c230572358204bcbfd1a5a0ae4697401f960a007c04b86808d0b129c2004623845e10022ddc39b0916076c11c8ae88147066c63240978146025c1a88317076a01cc0368027002e107c15382f2803f1bec34285bb160a1b34311801e88cf119c28f83328b771a1437d85bb0c470ecc1158b388b771a1c00fc1db090e028c050809f003e01b4037822b025a030c3118393075203842dd81e70a4a131c347c4450d691a1e243806d00de1b4411586870d920e6c275851f025a030c1d480e10d951a1e115860580da01bc30246858d0e1a14347849b04562c1434986948d0b1a1c1d9848700da01bc115812f01c235a43428b3b8c1615bc33b4b398926134a59bcaf503cd1a4e1cd84b50c1615ec036806f025a030c1d480e1165e1a4a599c43d0d3d2cc60ea81e6960b08ac582445785f6115a126c4870472093237dc0a1013e01cc260825301151ad621f86fa8b77121c35786b50d7211142dd4b2f86360cd2365c33506361b2a21ac18308692c86039806f074a2c82596c0e101852c9619a8b2383ce170629285c096430c841c74b1d8066017a0d3c22900da01c40d34b1989ce13dc1fe42d780e601bc19283cb05ad1afe342843f0d7d2c4624d8b108a0b14140fa4af58a4a2bd2588c1f5096a141628286148da310fc3684b0f87760de2585c07300de2c1e192838e960b01b403783af02592c0611482628b770c6c2dd84da953b2a741994afb89a2098a57cc487096d2bd630a84b4838307040a8817a95df1fac3ec82890f912bb621f84471b852ba621f81831b7a38ec110415982ae05642424ae5845a2aaa215c055029210aa571c2fb04da2b7e20482b295b70b445be83a7134d2b6603582f90a6d2b5605c80bf17412b4624e84e08c5318a430446f99aee12d2372c6e50dba0a2c37c46e5851a0a1c3724acf890e17146b54acd835e06cc6564ac99c5601e2563c52309d52b0e03881c30161036e06d85788abf157c2854ac180a637e255ec3c904952aee13482671a99159e0cd856700f52ab61848aac94ab0e6c52a83d88ae315c42c64ab9847236fa55ac3b5010e04c2559c3ab09a52ac624784d2955b09dc15b42a9810e06a2150c2a1003a0aa2555c0c101112a8e02482eb04e20a8a54ec51f09d52a5e3058db08ff310ec3fc4a958af6178c1fe846106652a461908342951b08d41124a8985320d0a542c43f1b7a13d421a4a8189620d3253fc1d5046e07d253dc4e70a1a10da53bc29906e929d61e2838a94e315fc2b8867694db12c40ff4a69876e0e2a532c5d907b129861dd837a8b8f019c03586270636171c2ddc5bb0669297621f843694b3070c1274a578c1612d252ac5d90bb615ec105833508ba12d2529c0f3068528de1f883ef005d269e192838a8c4f0e5c31349959576096a4aac20b1ad5250e6de81d71c76089a491c1d7044d1fe603580690c5519e610584b48c570fa421b462786360df22cec1c31cd1002e02a859d1c32378c70e800b02e1189603582fb0a6d188e1da8da104562e3a205c40b09fe1362310ce2b0b2d187e63f840918f5187630e8bf3016a317230ec0bb016e2eba30cc3250711153603b854d0281185e12b819c8c1f07bc07c460d864a) (q (ReplayFast.packedGroup 6 0x308a19fc00b00b60f7419f8bc100b6086c176433f875e042c0f5800b07ba05a415d833f09a505a61db805b02d10f76010801509262e1c531433f876e0bf400a833f071b0c4c572433f897e0e340538023182a2e9c116833f030e10121c6c4d1099602fc57a838d177e04343808be2871b08b419fc35b069e0dd4346828b0d2d0aee005805917fa2b345dc400b857600e4005838d07aa0f742d5805b19e602ec19f45ab81760f8c1ea805b0b560cfc64345ab897e000c08686ef0d410f76001805b192e347458a82ec871b002c001810b076e0e341ee805b067a325a29ec3b506850f76005805b1a390e360548099062e0aec01c800b0216016c1c68b5b18e635821c6c0bb0152026418b805b009e0e3464381070c4a334c180805f0a122b6429b8ccf00ca30f21c6c003076e0cf6086833c867f041c2e542ed897e0434010801507ba03d215dc1eb0016016c67a8d21020e355c663810d057612fc175c4f90c9e024e30884ba8017002c15c81eb012632140838c948127024c00581011901024e00581010572000c0f5810b076e295419e82ec8017024c15c810b05fa07ac02d8059009e0bac19f8d2d0d0e350c20480bd0016000219fc2b9067e04341ab82ec867f042c15c8093076e0c4c1768003067b1bbc02d84bf06c60cf419f834d1b3e12c410842ed80061a72175c00319e2321408684bf15ba0c4c29e4093857207ac08580a90132024c1758357062d024e17e800300b2013c30e8c85194a16ac1f18093192a32dc61c810700ca0002175c0a90132320418b41eb804a00540f582a306a6005401281eb071a12fc151833b02160edc02d834d0962084a0f5c38d004200545e2831303d6042c17682c5050216ac17e82eb05ca0bbc5e18b9b00b22ee40278bc717762b8c70c8b5285d701940358b9b05d62f0a0b7c14902dd189602c805b194e06bc65c455b8306359a1adc05b08fe11d41a642ed871a0bb41f1805b04360b142698025002a0c4c151835d06b61892176c05b071a042c1db80a901320c5c17682e51866333c17c855b06760e241a9805b190e2f041db8c97069a041c25486430c8e0eec328455b80b602a404c831718660bbc61d84bf00b62f040328c8700b2329c02783630202000465c438d858a042c02d8025002a04645b78be105460b942ad8cc1071a176e08e84d2871b016c6ae83b71a020e341b986668ab7176c2ad8bea8bb73024012801517c20a9c1408b8f083e198c33e866d09760e6c2ed4b8f86ae2e3a604c025002a2f8415182ef05b201640278ca3186e00cc05a807b19692f86085805b0682330417e8c9300b2328c6418bbd009e041c0878633000232d25b7c025002a2dba23bc48308ee0d32000c0bd035e14dc56085090002017a314c40916b1172e2e5805e82db066c6df816c875b18a46d84171875a0a8a049c01515ca134a03dc1af0292066c049807b055a145c729817095eb029c011818f030e066c0c88ba48b372bd45984405832e3022162c025002a124c24882a68217166c202810b07c20f8c61082c5151e367c25f8be0981b386c10646ef804200543774be3814e008c5c78341045a061c6064701836a01a4010801501ea124c1a084d317aa04746b48be303d23942377c49301e91b9637286ef05121c025dac397165d2b360868c808217166c202810b069e0ae402d83e1176a357a085c59b080a042c1f08acc99030d3c5c74c3f95ea19da566cacd1a4630fc1a08b8e987f043468f4c3386822ed25e2c341170f043407a4acd970e2b325dac10d171d2b3605d8acc970f008400a81011b8e0f8467b81071a452dce20c82a695ef182c2b78b30959b172c54c45db8c1615ec19c440580b6101466883e10b37042c3364405821619b420282b900b2013c012801507c232ac6458ccb06ae2e2c64d8b8705ca02ec54c86330c1a335401b81490a1616dc1368c8f019610ba202c10b178a0f8433641bd896a1324304410b87aa06f45b9810b080a2edc080800d976a01645dc805b1782013c5dd8bc7159a02fc17f84090b360acc00680111581166e2cd8e19082638740048e42880b02a404c831700b22ee402d8bc1009e0d8c1d8831f06862edc17282ef17862e6c03582f7016e2eec5e38acd0809042e1ea8d5b16e606f402d810b150e3074086853d86c60f7619f86a0821706f45b98af707ba176c105853d021630cc0868bea986712ec3274be1821a085a57bc0a9013206f418b82d91ab62dcc2ad8d85021a0d8c249833f15ee134a2adc05917fa308c608814905fe102405f86350ab52bde08e81230456085c02c804f17fa31ec6118c1b17c22ea417f8045186518fe25d82bf0a2b145430941bd8c7e2bdc0de4c3380ce156257bcb73021a0d8c19f84931ab62dcc350c4d30c4b08ac10b41bd96e602a404c805b15ee0c5c669805b197202f40de8c3309a20bc461d81a903361a820dec03700b2016c65381bd05b2321c02784bb0c26148c1ee81071532142428586251c56333c03c8c3d85d230ea619c67d0976184430984f90a460aec1ec828107360e543318a910ccd2bde6ad82b90d3b16ac30ec025002a124c24882a7157d16ae0548099062e187402c8ca5199a10240de82ff05b2029c011869d199209b42d5842d031a32ca34ec059194a32dc05e8ccd037a0b64053802305ce0ba42698c39045a061c65981931c4a) (ReplayFast.packedGroup 6 0x2e9a07cc0a901320c5c16c8059009e02dc07c8b7117f606cc60341b188de11a41a6408d82020e040cf80c507aa0f8412e8267008606c416c82e9067e023417e85eb17610cfe02c804f067e2fec07c8ba6867f031402c80bf0bd60eac5d1425d80b2300460a8c2d035e02fc17e8ac0836302a401282d0833f031402c801514de2f9c5f481af033e06c41f08bf505fa2b0456a82e915c906c60548099062e0ba45fb82ff0ac1067e01280a91702026415d831705ce134a0a3c13f02da0e04080800b018a01640278147033e0bdc13681b118022fbc60a8c25035e02fc6a641b1818a0164027804303622f9c12e8bec8363010c0628059009e06c46098bfb04bb183c29d85328363031402c81eb17fe06c419e41eb818a0eaa0cfc059009e2fcc6028c17184e02fc0d781ef1ba20bfc6184147827e05b41c081010016031402c804f028e3014615826700860cfa0a3c16b027e05b41c081010016031405380a5009e0bdc13681eb04ba132c08f858f008609240f4819f0a66051c2118bde833f013c217819f029601640a48bf8833f029c0118187833e061a2c7c2f7018a01642c744cb89a20e0408080c50152026402c82f3062e0f841ae84cb0b1f300460a81af067a2fba265c4d105e61b9459685b7071211fc1ba41eb827e05ac215816d0702040400580a9013207ac26583170ac70ed4179456180b22f9c5f48ad5035e2dc2265c42b07c60d74269849115060bcc37241eb85ee031402c84cb03d60aec5378a73075629e20f5c0a901320c5c17885630b1e158405f8a7903d5163e02c84d314e606bc53c456394de07aa2b0c2f71581132e07080a90132132c18b82f10255132e02c82bb14de29cc53c8a6b017e06bc6e4442b814e02942b0808a870302a4012806b07022e041584381870210ac03584cb05e20ba454584d2899710ac0548099062e18dc1ae82bb0c720a1c54143818856019c035806514be072c5cf8baf0702134a215c06500d2029c011842b174a08b40c3442b80ce01ac00a811f15ca0ba45f2433f8a76095e2998e4282db040409f800b00060ae412b816d001a345402c8003001a343406284ca82db095c09f82b9001600d40808059067e343462b8511016a0b640b68d08867f095c09f800b0ac60cfc05a80bd18b10cfe28882e505b2040419f842a8a2302a404c8025002a0c5c1ae82a2885703142888c58867f00d406281290a120cfc62e806b04da10aa19fc129067e142a2b1c257027e0ae40058101018a3454265c4cb0251095e005810104ad14ee0a4842e839b03140e6400d858a0032293c06500d6318a288c0b51532132e2b18508897315ec19943ab835e0cf605f8ac082d7002c0708b9302d507362c7854f028105ae0e6816b067a14ec2cf813f1836099c02c8bfd00b61a1c17f8ade867b073400583a717a505ae00581cd17a601645fe8a7d023204fc027800d17520cf416c82e5183e0bdc1368beb01f300ec03280c5021602dc28b85131bf6112429b816b01f10cf60548099004a005419e400d8152026400a82ef062e2b9400684d2839b073405d80bd1a250736005803500be0734005850b1c5600d4054809909720c5c16c82ef075633740858c448973143c27783d50756050466e43ab801614240bb83a7818a390a0e6c13f0572016469685110ad6142470480a700b6008c3438d43081206cc0e68e25031e061c69e433f806a2b2219ecb8b062d0a0e0cd8076829b0ecc19f413f80b604fc68b800b027e053402d8ce1018a03846ca80591a1e04a4284850b0a5638ac05e803501ce0cb419e8d21050e0a0c03c8c5b085601ac31b82e91a490cf602d8025002a0a8c16c82ef00f2316a134c10904af375c06285a083d70e9c269417185e2134a09fc0a9013205c418b82d9029a002c08480bb006a029c052805b00b2013c0f58269067a339c6308d2b021604fc28b825504ae37ec69b85b5028d0cf608480bb006a029c052805b009e017c284850b0a2205dc715856b0216311c6368147097206bc0e881e90b4631da0f5c0a9013205c418b814d0016042405d803500be143c277813f04aa00d405d810900be142417782e901c2029c02d8059004618d431d8ab5021e19540c381eb038e0cf40c88d26867b042405d86710ba618020f5c05b00b234ac6758d4b018a2aec2154171829a002c0f5817085db04246eb42bb87c6134a134c14d001607ae08480bb006a36e42a7417187aa05340058109017605020a6c05b0436002c00a8a8717ae03145f881031c8637ec2a7814d07c605c405b8bad071a134a0b8c3d500b62f5c0818140829b016c5eb800b17e203140818e430a6602a404c831705b238ac02d8bd717e2031402c8c0301c2029c0278023156a05a45d682ef05d230a4617804304d205340c38c0e829b01a40a6842e82d300ec085c0b700f100360128015075605c2005c10b03d6002c15d82ed02d202a404c8317076e12fc19e8bb7001a04041b183dd87620cfe18f834285db002c0f5810b00b60164027811914fa2ef460e8bfd18360bf4133868718221024159859f080a175c5d442bb8016042c15d833f176e05a41ee82ec880b01940d780b90a4d0cfe15d800b17d50aee15d800b03d6042c02d833f023229f45de8c1d18360bf413383e3080a132c2ea8ba88997013c03280b718f6149a202c05b183a0bf42cf82b30812))) (q (ReplayFast.packedGroup 6 0x12641c04635888e127426f4633863617920dec1d5037918ae1468a948c530e5c1cd88fa8c4b0e5c1cf839b13e518761cb839b1465185e071821a8c1f10fc429433996460ce2300c43b087e20aa2f5c4970701051e09e81468bcb122c54e45b78b6e233a2a2c5451065175e25183c28bab09f42d045c78876171a218c3eb088e10c22e9c43f087a208a2a1c4db0a8600322e5c5cb0886110443b45cb9142111450145c7887e10f443945c581c2086a13ec27d04e20dd22dcc2a306e9086e35a821a8b6f111c46445b5887a10ec4fe45ab887a10ec50245a3952a2a5a2d0c30305a10e0624684b6861310f41c0427784ee0c24168459f8f2a1e6c3cb844715a1165e18d84228b23000437145678982159a2c7c30f16f9159e25484848ac300ac5be429b87620a6c5294283850615fa2afc2291561156624384891219153611882b08a7f0004376453b80021baa296c2370561146600086e88a27121c24686c08a2300a4015818d015e2df21f1c0ab015a0f8a27cc111124513ce015801d01e9132e2488d80897303840f3445781c6079a224c0e3077910e621d862a8857127c11b84e088470fac24c81bc84cf0fac24e8266881308d46d88da30bbd101e28f85e8880b19dc6db8db087c706340168b7c843712d4305856f0af6086a1e0c4970cf217c21d5c60b09750e3625f8bea8707111c343438187d629ea1b9c31b0c4e3694199433f86522a02175ca950c150b1e19480de84cf099c162c3eb088e10e2053c0a7005d0afe57b8d6a856326546b54283841636c2133c5510be10976243848b11ed095e00086a684a30004370421b866a11940f341f3892e12da0f6c5c50975073624f8ab880fb02dc2a6403d807a01f209cc43b0d9902a624986fa80b70e545304043826a010a02cc2371b5d00961cb85c68047019c261806b15fe365c57e806915e639d45788b0308f211cc0e640218046029c0c68021014a35bc0f981ed0272032c02d821b004a130c0548b7d05620bdc0db805903f206bc260808b1c6a391412940dd826a03720f5c4451665076603380691245073620484170ce506d611f8b54830f08bc5aa416b8952100201ac109006a185a0a8c3cb134d04fe146828b0f8d0266019809881bb03741c1412986420e2a085c3f5005d03e624b80f881cb05442034099816a157c02f408d81ba0e1c2bc407b849e09ec124404386160e141e94015875e35fa006c44107f9002e24c83e7167212d2000c00d002a000409f800b01c2010c03d804f00f60bc415c816b03da134a03dc0a901320c5a021c0150152026418b800b00860034070804f876a04c2021c001001a005453381ed015202640b88316801b0054000813f001602a4052809900b2013c00682b900862f345e5807b062e0b645e88bdd017e06bc17f8409011a047c1748bc917b2031c003837308ae0d945ed84d507a502365e88bcb017e01ec0468b9c801b005400081ed027e002c05480a701320164027802301ca2f345e5807b17aa0c5c00682d905ca2e745ec803b05ee15640da818d179d039601a81ed0152026402c831705b204a4006810b19b2310405a80e519b5042e0f6800d0152026418b82d9021202ec01a805900be14242858e091c56042c6218629189504a602c8cdf19ca04246748cf9025210242848e0916b105ae1628adc811b01645e6804f17a206bc73e8e2b050501ee053802300d201945e781871739005600583570c760d3c32d4001811a002c03d816b01c202a404c8001062e0f7429f4001811a002c00a81050c6604fc15c807b07aa0f8400080bb0399000602c804f1a46343417e80011a29005603d808d001603140b5813f01c200540f5810303e209441f18a6f17d2134c1c68a6f17422b540ec41eb80f602340b5800b03d6094629f80e1029907be1d9834283d702340f583550c9d07ae046807b0976184427c834f0c820afc145864b07c20d6c1ba407b811a05ac0058281097e01ec081864f0c7e05ac25f808d001601ec08180c5006a07ac1ea807b0176002c0b584bf011a040c0628e431bf6153c0a28255042d01ee012801504a22dcc0b584bf011a002c09f807b050207bc17582be83df002c01a834f001604fc0b5808d00f612fc0f7425182d612fc140808d027e002c012801500f6193c3268499096a182c308857b09f20afc01a81ef069e2e2c32082e50c1a190c119c39706360cca0f7c0c503d70d8c19685b880f707c416280c501c202a404c8059009e04145f3800d17422fa401d8ad503b20c5c16c807a83b301645f381af00ca07c402783d505760f845ba82fd080a20b427981e903de0f045f684d504a105b61cb831b097103e66da84de81cb06bc2b3408d801604fc0b5816d01f202340f582810202144416c80e4828f2b1c1ef40e5807601940628059009e051c5f38bfb180a02dc08582f704da17ac2f285170a2614641cd852d089214d429b84ef01ca076416381ad0465051e01d8075028e2fa45f98ad51592165c5718bf683d710ac08080c500b200345d78ba1174601ac17b83ab174d067e1a982a281f303e40464147818a07aa07cc2e50a2102360b681010016031409f80a901320e040a3819f011a0c5c16c82e901f22eac0f5c59102d103e60548099062e0ba416c80c504ce010c07c82ff04ae38ac0858bb281f302a404c831705d2016407c8ba303d6) (q (ReplayFast.packedGroup 6 0x1b9e5ca823513011b8e30e86e314a22ea451646e3890e12ec371860a8c3b285c30e46e38af60ccc274843f14551b5604e809b049d144e128853f0a26000436a86e70dc614641cd823515d92ea621f85e49747060c40b48cb890e03e46bc8999119606640f9839d0f692e3e0c18a5095eb12ec3098523101229ac1ec4597890e165a317c62f01f122ae6bc8b8e914f07845d1407b80f61662429c33f1b6602a2417c545105d166602485988c5f35e43174851975221445d5862f092e12d4305857d0af608d41d68223175a075c41444e590a613943178d791156111c453462f95ea215a272c0f910f21394317889a90a7227445788a9119e29ac42948519756125c07c84b51b8a182c2bd8bad046a21425d6caf707760ccc43e4bab9156229c418889b110a0fac24e81d7091a2bdc2334ba9915e22b441988a903ae108e2438422974f0c945c34ba591360eec4484ba383c600ba486c307062d1986000866089cb137c272849d046a268a317c62f0a460e741ec407b80f62a8c0cfc303121901ee1168491033e01ec15d8ba1842e04624cdc13d073a0f7a03dc99b010e01fc24885f9045a0ecc03f808709a60c5c04580ad060e01ea0a4cd631aca0bec0a44b9b847224824cdc19f0092021c1168491054600b40d08363031a0aec0e1808a833f08b40cf81a09333266c2238998833f01240438b9b015e0634016819e8c6b18d42db80f903ae23322dbc1d70b6d2e7e243839d087a12da5cec23509c6397c1124b9b86a60124043807f045a1244151802d031a070c04582bb062d2e3e07c83ad0472247648f8447123918d646589a5119a26744d1897f091a18d41ce843d1b81232e6d88b8f0c1516de2db88ca971f15f41134a6b87360e744f8494389160e6c4a14923887a29aa45dcd67124622ea5bac2351695257e1a0812a92b312c419481e3090925064a087c49237189448d899c9217242448183bb121513862468942885710ac270849d12bd138611a84e0926308d46e2491b92622dd248cc9191b62182c2bd8233049a246a4a6c235044109d60f28274829331940a449419ace1ec20ddc04b01e905266108d551a6634146a380bd029206ea48cc24d123124c64c983bb133903664a98941129a24c4566895881af035c06c8484971715e40614b8787520e225bac97f13262624566896e9217242c5ba80f911ba23dc4768acd12052dd646f890511de2b3447c490b921203e44854b73846a2b425b8c07f0259069603f81a48cfb08dc6e246398c7219f25a9c28b0c8d24061f4869291d724045a988ea96df23bc1cc89048d1300043444b5b83020b0421b4b599aba307c6a28d591a7e0ae40c8886896a70e6425b4b39851a2ce250ac3c9164927e64fc8397073227ba4fcca15073e27e259cc28b13692cce146828b13592c8e1dd83da929f0e5c4a7427f852609fa4a2cad51bc10fce1cc894482170fcc0854b0f8912110c0f94a1f87361f9a441c39b091207b2049c4f7012506f624d81bc8b83110c21d8882866f170419b45a58b4a178230ec61d143d2c0e3ee83990fe92bfe042804e88af075422b4afd82c61e0a50bc39b072a285a57bc39b0ccd2bd6223885495e70fa42194af187360e544784ae5851608ca2b8c57103cd2b8e16182e08b97171c2e5433981c60ce256fc0ad062d2b6624381f295ab0c2c031436786ce0f02513c419144d2b361438dab04652b260718b2317692b1e161837b15830edc2eb4abb87522ac255cc2870bc92a760e481c703552a561da8ab095170e741cd88e094f70c2c1684a73876e0f62532c111025528ce45081f293f70dfc51949e5876e0e42312c62513c913f618d828709fa08cc161857b13f62992535c31b058613f6143833305c213f42de4a61876e2c9249fc93f088a10f4422493f927e10fc41c4a5f9b3612d24f9c9f3088a10f444149f393da10fc43645d38ba627cc4174a0f863635ca4f2ca0f073a0e544f24a0f93ce0e64507416d82da2282529c45d0bc92286450843d087e21ba519c31b161d21c6519843d087e21c2519c9ff088a2262517ca3106362872509c39713190dce1cb837294070fbc1ba49fb92260eec480435b8616175a052c0a507a60d6a4f9c44511d5163e2c782f293d70e64438499581ce37a40a049459b7a170c6b9490d853223ee13882d0919f233c21e843f10f5233e456844514152296452843d087e21e2452c8ab088a2822450c88f088a27da25cc31908ca12e21b3cdb103e618246b683670c6912e625c834290ef126c1c04873801622921eec0e107b9214e24c8af8905b1104275479588822be23b3c44300151c061ce839513e91bee0b187788ddf12bc1fa84848ddb058c3c046eb890e07b2374c957072a2542372c6e512ee0e644c646e5872a0e744ba46e193fa0e6451746cd82c61dda360c43f1115183e21d860e8d4f0d4c3b346a1846e35ac296860907ae35b46d7469d94860e74503469794260e644f5468d888e10c46ee8ad08cfb285c1cc89f08cf310f421d89e88ce309f416a466d928a0e544a3466790fa0e5443f4663891a13a2281c5030969196e24c84b68cab366c6d8465188761be4365464f888613a2326c1630edd192e1cb839f13e9191e6c686ca8c870e5c1cf88e2866b038c19a464187e20dd231fc441051a179231dc28b066518e61cb839f13f50f061e084308c6f) (ReplayFast.packedGroup 6 0x1e7223cce6310690b5620c84bb0c26148c5cd80f981f226641ec839b0f6d0b460db82d50115099e01080310baa0b442ea80210062099c01084190baa06140188b070222095c0424467920a2cb433b4383910e08cc44943719222244c41983eb03062972168cba7076e2bd2133cd7904af0edc5d3420d914e0c94368420584fa0b42018c6250061030e0c182208087010c06141cf81362b7a0c9cd41033631ba0c2c3b300420ebc1da83a9072600c620c8257030a08d40184049910e189c4494021800201241d780208093000402483b30041050e6ec865303260832010c4910456008206cc10d018501be0998578809308ac000849100920086269847906ea0084096813100de01ec06a8e590096022c138802e80930ed41d48393000208ac0d4841901b2097c117803184ba073c12e803110e207cc523889b00922422018c25d06e22294018814304ce0e0a024ca2f14022914518818303ae012206cc00101b208ac0d483a9076a09741c981cf919e07b41028a2c81b3073c06c438391ee23b448184fd11b90dc61d683bb14650aee00d802d0b710366000822b03520ed412e839308320dc41c983a9076a036412e82bb03e604444f985d30b8a030a1b8c1c1100d0aee12e80d91b6207cc30589f313f6228206cc25d006203640a1890304cf2ebc51c40d984ce0eec11c80d884cf08e44a9420594a2278c506892314790126161826680030004115849100920ecc269847909860dd453b867101160ecc11581b705aa0aec03d895e8287229401883bb1c4e117c24e8ae9149d0126000822b02860ebc1da820500920a8c01682bb0b310dbe2be85de840b08141ba42bb834210a4130420584c211fc0608317121a177405780ad1502094a0e7c20506c500c643c8891110a2e9401841c190e207ca0a1c4190456095424884d308f204641ba8aa3011606dc0f88e35057604ac6c283d50286154c2b582d5031e06840e781c116ed0b566ec8c0c85772a8c0458df300f63664043818b181901ee0168029098615e46f980ad1702022a000c00100f60ecc03680eb86ea11fc1f783f1068603cc07680358cc200ba018cacd10d1000612e8031000201ec20c849106ea0f9423c83ef07e20aec0c5811f024603ac24f8313006a22944fc82d506de36f46b6823509c61274409436f93f209744bf899312de23344d18989050e075c24e831b08cd0b5616a830506ae085c1c1821713f2229412e8235098e36f42978d6d0f322d641b884d703ae177c2648ba306de22421b8cad10d0e277201ac25d092e36c43058305006a0eb407c82350b6e17fc5d5831b0f7100d66d8860b092e09741ab82170a2600d46e285b706e21ee201ac4dd006a1a1c6a481911091144e6d8860b092e08d46e2832b096e0dc40eb882e86e315f42ff8371044512de44784471119127e189881b119e18e40f6825d891a0972195cdb10c2a14c412c86091ada064419540eb88fe0ebc53a4085886a1392018c07b083200041e08031176601b41ba83f1010a03aa1e0c5130d1103ae075847508fe0ea434a83a9076e29ec1c784e502220f0421ac6350856060c4d2442b81f216dc46543c19af222945d187f10f32250c40340eb88ea11fc036853f07820216042802f01bf045c240847f06c603ac06f43c187520f04168830b0d290f061d48389071e0edc0888af5119e292448a83c114d613821e0cb8f115d0cae204859e849f127c53f40a58462258a018c00108320cac0188185076a02920c2c6251236125c5cd84e515f2052622287b480630cac03d837507e22ecc000841907f2052401880a5892201ec1ba8479010a0fc45d9806d09a6047c091848108fe037c05240318c4a0fe403d841900022ecc1ba83f106560524240847908fe1244269811f00610526240847f07260ed4090803185aa062c0608aab062e24341828031015e02b4127817b078206140a48a81041d061626e84b71aa634ec5d8842d037206121e0c931114a242c2468dbd1ada1574215432b80f60dd41f88bb30002124423c848108fe14fc0368257010a00bc1da84d3023e048c06f42578c3a233c375881a84a308d412d424d875236c4455860b076e15f45c3838b058204441268e63123909366d8860b0bde093449f891f086a20d2055c43f0781000603d8491045a000415d847906e900065db83f11766020c043806d01560cac017853f0a32094412b80010a761b742c8843d073617aa052cd8f014a00ba055cbb3176e0fc423a847f045a10640d0818d015602bc1e982b706990cae1d4832a97770edc6bc4bb780f60dd2195c32b022e2edc5dcca7b071d2ede1d48b8707160b4408b8d8e976701ec501438392de26941c189a28a0b125c2828db097371eec1dd87b8947712bc45384848dc708d45cd44b78aba083a22cc61d0dc6116422e84b7145a0c6c51e44b7897612dc305843f0af628ac1198a3a92c308c40c18960806b34e46058d11006a32c24cec7b104621f12482c8f9046624120a3c39d028d248611c82350f39246648c8235142e24844ce85bb1349246645583b709ba2e9c48c4bb19a7606446a04919926224625d7c1d715d12eb61908b86975708d43db4ba9892e08d420481910a052e562f2843f102d285e11a89888dcf1374373823513311b9e6b886e6931b12ec305857b1b8a03e450b87e9046608d44c64a178776))))) (q (q (q (ReplayFast.packedGroup 6 0x9222d1c02d005607922cfc3b3045609f22ccc4c109a516461e585ae8ae30a3405c431d8df62002009c26b063a004a2b5c3e71631157621d86468ab30f3c1e14203895e080a2a9c1d70306089a179c2f31acd1516249822d1b5107ee0708b3a82f3121420b8153038a07ec0bc453f89520f441c8453b850e0e7c22085a28a33124c26183a509a501de01d80b700ee11140b44513818a265227ec39706360fa4146800d05861692272c6f90271138e11c81db0441137e40686ed0f310ab602b82ad0a6d135e115812c896f00cc0304303860623ea24fc2c10711088e0ed822284eb01a40338c4c83ef00b4015827480ab014c02a81f687170e8c1e3838a82a30e940a841bd891a06f2241c499088e137a23cc4c315750efe1df81151c06174223ac22904c1119e1e58ba688b3292c2208a0887830f042c54129874a04a221ac22f13c910ae1ce879487e3076c59e43c18afa186a1c1c1111cc50d9e1d98d9e8693075c264432b8ade075c26484e9072612e2179c18103410aee08183a6853b021c2b1429588762bca13ec4c11b3902e621d86ca807b02e401e4267891a1562126c0671b9107ce244864e83db0e6426d41c18486090405841858ae209420b6c3bb1b5d01ce036807305e5050e1cb8632814f028405340f98c1605b44f940d986060c5a052c0a5135102ae1f882ba804308b40d44001804208b400081a88063060c546402f8c8623c41cc88e0804310640178313005e008446785d51036183424387e500622dbc0f6403180620e643ff40318c6e2052010c021005e175401888a50f02183405582350fc6204c40b87fd05861a32055c9a5119a268c4bf89930306123422382c307322a12018c021005e1754018800101b218340e080ab0f6a1ee416187c081b336c4305857d092e121c31783b7175a03642438855109e215c425843d06cd00c601780310baa1832042c1b70286072a018c0f9004200040188085030900c612e81f3038200c20f9c497096a182c2be825d03e6036611a8dc501b2174c2a288ea83e721344248287109503e601080f90f0202164fc80850f8503e601780210002175430680f88293075c0ff40f9892e121c07c85d303e623ac321869706ce23c207cc497096a18542988487029203e40184149892e12d4305857b0afa052406cc40503ae03640ff419f86ae085a0c2c88510f20a1c4344149909a08cc42740f9846a102406fc19104b100c607c87b7073e1ed2017c02f0a7e00c40c280010292037c179807304fa163c1908343053603b41334149805e00c414c80df90361e0c3f28809090e11141ce81ec805f10640188185000200bc14c82f300e609f42c7832106860a6c076866104cd00be010819f01be00c401081851b6218246b6814916420c841a180ed01e600bc1268bad076e35da126c661052900be14e818501be00c4010814906420d0c07980ed1642130c330832b04fa09dc53d802f049a0fc4429432b86422eb41c783b7022210d214ec18501be00c4010814906420d0c07980ed1642198431783b7175a0a5613e82678c8200ba06fc02101be067e3c087c3100e02141ce87e2810b1e6424681d70109037e0188021030a037c0a48321175a0e3c1db81111af210ac3b74149829207040cf420d8322177a0e0c2350655067e243862f046a371425b83bb13d607020a4c4870dca1dbc07cc14903e5037e0cf8030809303cc09840438302177a018c049103600c4024853b030a000420c80f905e609f42c7807306ea11d41f880df005e0d8c07780430d2903e6024802105021e0440380f903270e6c3f840f98f8609740428465172a285c5148aed144d021640b823515d100c6024881b0baa01240108419030a00c4042847f041a0dd2042c0f9114a09740c98dbd1c762e1c1c783b7022202145d18a8c841b008402484190baa00c40c2849107fe130c452825d032636f471d8325174e2c1c1db83490222121404281d303fd064e0c98a1d073a27ba0c9c39b073e280207cc25709c903660888b2c8147028c69c4049804206140008491083212ec1e0860b0c2615bc2be857b06fe148c13380d9009203e41798295053a0ffc1c18b0b041a064a1c1c887113a0e6c5398ba681f312ec06c86130a4603e41db880907b20dc61cd87f28327092c107845903250836261820c81f3008425d860b0ade03642f7841905820dc400081850afa15ec1bf8267009203e43e28aad070511663e2896112810e0e19289a715020444125820f117625840c940f990b619dc0eb80e10086269c3648111108e08c41114049830a000402482f3050211641c14049830a0004160827d0b1e0a0423384590222012206cc0f9177603645d380d90832061423c837508ea1a5223cc2e504cd036607c8267004210640c2800108f20bcc1408d87093e120c08880d90655127e25d86091ada182c2bd862f093e223425b8b72893f08cc1dd887e890712ec305857d093e120c25d860b06fe15ec4c686e70655127e25d860b0afa2144241c46503ff08d411140d9845e246425883631502120c06c81fe88f309f41818b7c85ab15e406a804e81f3008425d86130a46106416a8479174e0edc07c447980421064160849f076e11e224fc0ab0c5d11e620c8aad0042061416a84bb0c160c944d38111150215f423c40ab8f8202ac3df447988f21f043dd87b70b76) (q (ReplayFast.packedGroup 6 0x96c430445f843e1764184896b139a236409e8395138e1bdc49684ab04b70f2c0a8825b07210db61b684388613176410f84c10a8a0c2422f86f70886212443484eb10c51bde4b589d7139a13ae09e854c88bf0c24260821f0a8a099c22f84e90c1635ac275445f959e275a184c4c1043e151437b830908be219237bc21f04ce1bdc26085450952217442981630dd6237242ec84902c622f2429c60310c51bde4b5892d139a12ac30143cf830610e20e0c3cf0161027e11f809f03811b8e03782608dbf2cc4330c0e11569196e1408647897206f2301c4e90771096e088822f04b517f646b839511a917861a9821e8bb30d3c10f45b1913a16c2050c6610141170e33088528b671984433410b8cc2042a2d8c661119d16163308e048ad71984323455d8cc228ea2a8c661146d070633081c089fb198445344f58cc22b0a058c6610161087e2c8821e89b30f1c2d744958b6217f222ec2c10c190dde3158a5685bb08ac54a421f8f920b74247821f098236043e783770f12058c0eb8ac906b21cea16ec2dd137a117442f816311a50b7622e82dd06ee271a16ec45d05ba1b8c24a830909b213ae46e816310d113661cb84db09d6082c2918dbb09b2220c48d44d991ae236c53083d8892b0e5c4eb88650dd6117e21f89d488bb0aa410f442d831a070c200437791aa058c430430988861bda16ec313043f1b8c260821f091e0c2416e89b3135a26ac4d78377124a081c11f825f09a2367a1bbc39706360ddc20e89b086ef117421684a11b4e08bc1bb42dd85ba1f22216c3eb08590c263e3821f0dc60b744dc89bd1382117c4b282c308820e641ac874b0bae0f244dd813d1b7a0c242c285c3043a224a22fc41d137d10b60ed84a11582180a16ec21f0dc60b742168923139110b61468441073e25042b5841d13b50b764e3831b13aa17642eb421f8dc6087c16e89aa86ef0fa42a8857f06ee10b42ef88d088bb075c46843778aa217c414a81810306049c42e42dd8cc226b41cb89af0dbe26d42108b250d0a08bc09b89b3087636f471d8af908be126c1108ae9124a060442e8245113a08b40d280b0843f1b8c10f89c713722ccc1cf855d1391087e37183990b66110410f89c113860b0c27585210cb626fc59283b706ee117457c421f843e2c941db844109fa2c941db839913be0b7450a89ce843f1b8c18d828d08820e644a182c307d213f405c83b70bc213dc1e185c309ea12545078437043e13624a1c56b13b516ce1cc86e3137a275c18d89d5087a0b0c1f98d7b076e2c944e9849907d616cc1844941958213f2491c28d073e157248fc62b075524764e18b3913ad246e0b18862923311040f649158456098a489c0e3187d0de61cd83bb06f1242e093842908e924161d28a9081bf08c406f8d66920710f457c454388820f9c2a148f1868206ea475c2470a7d233e0e0816a863b0c743c848cb845a068245dc06500d63142455c3af0d19138622084e08bef124c2fb463595fa1e6a185c135061635bc0158b808bb30edc6bd45598912157221ac0e311550f6e254826f0ab20ada01ec03d1c0e387a1dcc5d90b1604f41dc8dac87830eec6bc43b9886a0f6a12dc3c104b50ac611881db1ad60ac4588860b0c2a040c06282bb0afa14c46fd8d67044609642a78069035a2d3405f833d07720502050c0a1114e18d22d8cabd0b6118d62588e0d0c6922be05a8b1c91572da45da42838462088a0a4c283029118ae220862a8c770e6c31d48a1845616a2042cdff010912de05a84b6913b12a42ac427580ca09d2449c399158d2246120816a911b08a40d446ef87aa2bda0f0c1e10ddd221605b814090cf04cc561485381e603b408542dd890e0c6c27581430a420b741bb485194a62be2423c487107f0e7422084e885d70bac25d43cd879a0f0a28cc22b0a3120d61168ab0855308b4154437986362cbc1bc882f81c22992315c39f0c5520561cf8ab88f8b12fc580479587ce1a4a3c3c235168d1dbe2498ab28017002c1408dbb0c160cac304424984923062385c06500a202d461a46fb8876110c42b46e38912122c4de43f587ea06322d1c3410dc513ee03484fa84f3168c13c46f989862db237bc43b10cd1bd66858ce3020e2ff2006c3e7001917fe0ed85fe8dcf08d456c8db1075a18541eb853104a11b4621d8b52827f04fc36887de8dc7012c27982a68dbb2364468828d11a51b46577813f050e1f3a09fc13f15dd1b2e118823912e10b7616e85688d9308a428c46af826e1a1234bc441087627da34ac48d1b050036146800c8d1b08b40954415882a2ab21a1c321092e0d0c14086508d13060c27146879cc608e40888a6907590a4e14981ee8ca702fc329426184560982338c2e9155600742d0403780a200dc235465383663872163c1e3058d193e05e8a9882e705cc07e430385ca0c0a326ca710c35191e2ac80b08c87110c220887a814b1b8c05246399ad6257231ac8a714d918ce05f85868aaf105c2104005800a155a317c48f042e2d8230ec107161917b645b883f02c6255a2f5c7870c9a1ef22eac67711ad0fce21e83f28ba310ec221869e8b8b35ac6d18d668b6f1ae42db839506261aea2ddc3b1053201ca2ccc3af0b3116e62dc86f7072a1bd22dcc399073a1c2a2dbc6b907321aba2d2c06d00e217b2124cd19020e33ba0c2c1d70309027e050809f003e) (ReplayFast.packedGroup 6 0x1d5450382371b59040e34e824f0d4214b4081813b0ec10cbe24d84b50c16178c05c83e90876199c24383fb10921bac306832f0bfd21263338845893612d4305857d102308b417943fb893612d430585e3017210ec33385ef0ade0fec22688030f1624043c4426b893612d430585e3017217bc21d86090aea15f42b78381102209aa333c5eb096608544228667130a04642a24845893612d430585e30bd617bc21d83e901720a0432d87b512021eca420c1190edd0a560c18447052920e60718b3a8bdb0e6c2f64837887e10f442543f18952119c1e583f090532be439c8a128cfb227c33e88a2902310ec6b586090936075426483808ccf126c25a860b0ade1d2422b88c6893f17bc2be884d0cce060c0f9843907260db4160849e8c1b2b3c24d84b50c1215d430585ef0afa15bc2f180b904d6156c412444d893612d430a85310c1615f4226860c8e03156c415460d869e11ee23d855b0e7911ee2f082311b5a2252226c3b3093612d4305857d0c1a1c041a784eb0ab620a21e8c55b10450dae160846684d701143fc83e909360754598815f037a015413580c9089a11ec1b5828283830f440e0480388761eaa3f6c445073e0a1c42847dd916a25240b1883a8fb310fc21e88388f570fa432886478502196a1fdcacf07260a041fd8646869312341a4477d84522dc2191c06711750a4e191829287b30e541ec432b891a0caa3a5c48909b511ae028846a8e730e6c57c45a78196169a380c55b0e71196e28d8b5b0539183625d860b0ade178c1f4865b01710f16306827707890fc613b83f08dc31c0437047458c4a1baa2dcc5b90dd5132624383e90ca20cbc264474392920e6c4ab436d83b6156c0c1822706da2602336c66d0736253a3a0c94b116a154c41d46178e8622dc30b8946877f0efc3f4839d0fb11a36515898b0ab6221a33ec4470cf90f161e2868c8ccf199c4c5464b8c9627a41cc8a108e77265c1cd89848def0e7456c46ef8922367a36eca8b11e60e7c47246cb8d9624e41cf89468d970e741cd89348d1b0c941a646678cce2132343c687108210ec4224687887e110c4ad46678d12261a307c6fb0c1e267a2e0c5c1110210fc510461990221eac3be85e10f7d09f613e80008c03268421f88548bfb1e5c21f88248bc3060c2e245d5893607540718b368adb1bbc3338397111109161228b54893f0f2c30c443188620edc24f454190060e6c3f64137826e0f4a289c43d0f2d141e27e80a88a0b12cc000445f862a0c3c058445d96ea1cfa215c49708550e8e1d184d287e30c7c1a643bf87360e7c3ee43bd8d9a1e3a19bc6010f2d0b8624b8395077d08461ce839b13d106b611e80b08207040c28940f781ee1f520b6c39706360cdc33b41498602374a07bc14901ee06b411582111b6218246b683f104720b843e6816d0bfa08e46d8860b0afa23540b185df077a21821f8cdb10c1624b449583f109861b242fb8837124a0e740f943f19256125c49486f7077f0eec52f4211843e276449989d113c210ec46f816310ee21ac1ca86c9139506b607b8211035a36c43048d6d04721f340b687cb075236c43048d6d04721f340b687cb0c1615f4192868685c307341db82391b6218246b6860b0afa27340b689c70752269c088861b11b1084607b8149043e24cc4968927125636c41cd860b042208bc0f98475106d084610f89331b62182c2be892b075a0edc1dd89290752269c088861b116103de1a781490f3e06b41ab82110472076c1ea8487039a36c46e285050c16082c18083130afa0b843a589ab11a603dc220861b03da0efa170cdb10c1615ec2a0857d0472126c170891302c6177c39d83bd8302049a170c6dd11a208cc220839f11aa11741704211937a0d5c24d8751122623620d6c21f0fad052610f845f0d96052410883bd035a25a46d881cd0c120eec2fe8966835b076c6b58787035a2c44305810316ea15bc2ea43bd869e0522158c5070ad9084610f89d912e20d3c4e883b31ad61534305813d0afa1d4c11180f102221a34435816311bd0526365849b043e117c3a08149042225a40e684b5076e0eec30589670afa0ea41f889a684230ac410889ba8563076c24d8d6b039a19f43c38b11035a182c180810316ea03dc2be83bd077e07fa108cb750359052610f824b08be1b2c3a0849b029208444b288bd12260d5c3a2421185621784469821116ba2d7c00a816310bd178608081ad83b635ac0e6867d0f0e2c443058615060215f429884e303fe39840d685e085630f540ed8d6b039a19f4588860b060215f42bd81ff0562032c5da83be829325ac46c849b1ad6052461f860b0c2a0444070857d0a6222ac06f88648e83126c10f89d9138a1d044e88d6b0736182c57c857d03e61104111886b136e0444410c22d010e0ed4096474191be126c48983570ea51b2e10f8933125a245c365882112562dd41a98740904324cc1a786cb922e1b2c458849706ae249c48987408d9724ac373843b125d17f611c8d6d1c7636bc1db8223022204a22f0c0bf049917661cf8ad888bf117c365891688bf08c411a893287cf05640c5425b89122c6210fc21f06a2096c10f8367892613041b3400b87ce1264243800a861313042a2425b8bc21c942ec8309043e117c260854504b6058c2fe46f792560e5449445fd8b2217f212dc4a910922084431813d072a))) (q (ReplayFast.packedGroup 6 0x1fec3ff86890eed0c663d187f30eea1a243f74233863227cc119886f087a223a1e8c3ff01510f2622a85388747125c6d88af90c160e8c0f984410ee50e8e3bd84450fbd0e460d281c0871f1de41cd87748717188c574432f865e2c0a1bbc5ab08b10566260815908590db61468542865f0e541ce87da863327cc222843f046627da179c27112390b9e6ec84008507190c5038445114509ee1cf863e826f2fac09b8d1a84e309c413d8a2283d71a3c0f5868a84f70a1c1458a0484e30a2414589ee84d7130c1d1413785723472094c129026e0d32108ca19050e27f20fac289051621b20e8c2890516279a0bfc74d0ea60eec3a7416180560a9a0a5c2e701b1017e0e8817f00bd051605d8144825302bc71b410389121b42079c48b09ce13dc14583fd08c21792073c3c904f5032e2a88506812b0c840818271071d01062558390800b00143d680f306ae032c002804101ce04a4079814b0cda0d9425d860b0afa15bc080809502bf0e6c3d34095907622d43a081610cee031c04a414b89660fea094c0f301e22a22073c1290196001407983530bda1f7204ac09501cd04a60658041000a03cc1a984bb0c1617bc2f184c50e86034e1f486470171032e0a580cb01a61bac00284b3087e20ec40e800103ae10642c888430b2e20f2069c22d01960104259815e8197052c0208005090e12ec30584e908761a1c45c89490cc2086a020c00501e6032c0028041029612cc375843d0fb224d4459822d04fa10641d4893d126e075c2cb4041800a03cc02080cb86a61b2a020c0050dd610ec21e893a8027004c2ff4005800a010424d84b50c161854298857d065e1f02064c4b504161d2a020c845000a0104154897c8083126c00284b301e60d4c4c384b50c1615ec1168377133e25b413e8287075208cc4c8401387ca0dd2002c01301e601041a9849b042212d430485750c1615f408084b306ae0014000859101962be411880c8800b004c079804106a60d5c24d8211096a182c2be83f9020212cc000859101962be400285fc8197156c2b640c98afa126c0ed8283019607d4069831b0b7d010607983530422004c24d84b50c1215d4305857d0ade010419b85c103aa2cc411882830a9a032c06481f4808303cc108801306ae0d4c24d84b50c1615f456780410e7204a42ad8894825309ac094404181e60d5c1a982110026126c25a860b0bde15f402086a1072a1a342c8887d06da2842108c0f304220d4c00984b306ae000420c859103b6126c1798829087e18042cb884e85e721344c18981087e0e5456742118026183c24d80f306a60d5c25a81db15f2182c304873b0992127a0b3c22d02bf0ed413e40138552004a02ac4910b320002009c01306ae03ca020c55b10fd004e079835302be004c6b5860b0afa15bc08084b300aa0fe402083d103aa2cc40b387450b2200020b3cd6b0c1615f44f98231050615340658b1101930c6c5a64041887a010456780050db901562e580c900a9057e11680131ad6182c2be82f28193010424d8acf0e721b7413589fc80ab19e456786dd04d60842009c0f306a6004c41b849b096a0154064860a802703cc1a9822d0026126c25984b50c16076c02a80c9087a09f41d4841912ea165c4bd40c9890e13a439c839f12ed01564c18b9f12e501162d285a90161004e0a5849b00261cec48189788027126c25a860b0bc60fa421d83fd008a17bc3fc86090aea2be437286dd06ca075415f815f037a015426480c90025052e1a980f28197126c24385c5084e17fa020c43d073e2b3a002c49b096a182c2b78b310082075430485750afa178411882830b8a07d4065814b02ce00140734129893612d430585ef0c121b7440181db0bc213244124095812a14a2081c321177204a2079c1030f5a040c39980f30632126c25a86150a62182c2be8103065f037c3bf40f3820603cc3cb424f84962d7a079c319093612d430985230c1615bc08184b30dbe115c197821501e6093c50d899b13d90cbe24d84b50c1615bc22b8103096608543f7849b096a182c2b786df045a0c244208819100a202c21587e086331f04081c1030e460cbc0818319087e1db218cc3190f0a20e43d1431987be1e7437584bb0c1615f42b7820b090e1db43c281d70cee2ea42a980e10f62044454484190f4218640f6839d08461e943d3831907150f7e3d4876d02c61e12197c3f1065e12ec3098523020612cc10a80f3049e0fec30b813d07bd0fee116839304f90fc608184bb0c1617bc2f187a908760fa405c82810cb61e84480879e865f1e74081c4b302060cbc1e2c573000103ce248838081db03cc0768550865f0fc419784b3093612d4305856f042a0f1459880e11726178438f43f189660d8c1978103096600041f88a8914ee03cc07685bb0aa10fc641b86eb07e21b921e2c72109d61e42197c4b302060d8c127c22d046f0ecc13e4103865e199c24d84b50c1615f408182370e021cfc259821509d6241c154824e8703046400a424f91b223d447382a1050e2d8c3178014846f040c1978667093612d430a85310c1615f4408847b0626126c2e383810c9612541e285e1095a19f2108c2111431040e1978667093612d4305857d02061c04184834f121e11744834103865a0cbc333849b096a185429886090aea182c2b78b3100820d3c22683090dbe040c43b843d0b6a) (q (ReplayFast.packedGroup 6 0x6041b68007040a0cc408b822f07960102003c7970976182c30a85ef0a5e14c41df818100aa060c1b281d305b213145aa822f04b2088411281c708c6077c219843705f6072400341d383a60816102820d8302063c18c831d07361faa102c36d09860e4c3774181840a0efa097c12f030213e2102c2a9071d080e3308b3a81630914058415f82be1e8a0f3c393098a10c424141d391820e6c46241d1848614fa0b3c41f02cd072e1f18d6e8373021c446417987d20f1a0b7c48d098e14bc2ef815b8302232a0a6c33b054d0526376880c822f0834281410b8736038c1dc856f0af6079c232833481e308d43c3840902c637141d68503017e06e40a440e5883e0002064c7c3046a206a049c1af02dd021618e813d0bd501c604f84af06a601c40e180930966085c042849307010216049808505020c2403880c90986151404940c98976182c2f180b90c26148c19780c908821a5c4be89ff0eae282c09e8b22810b02140a6409387f201c42e5808501260fe418886eb073a0e6418e83bd03a2080c31a40938f16058c3b9408581e20214116822b023a027c259821701ca0fe40ad8253069e0c7409e8b4b19f60874688408581e212cc03881c3042e04642498da880e3124c03884c306421464590829b000a02142ae82cd04fd02160388b210a320014190829b0216170c08b82c680e301c423f83e5010a170c29e8281156a024c2218d888127024c05c877e810b0ecc18980730c0a0a0411685d1040a096a038c3b308060c7c189808502f209fc0e5807100e60a0428d829e83970a6c249855d013d05e618f8403010a0c4c1818d9703de03841548493090a074c1fc81790d0a08f2042c30f05b20b2c0db808505820c0c6f38b7d1c720b4c10c81cb04ca0bfc01f8621056502160458085010e0b4211ec4bb0c1615bc0f38337047a0ef41ca831c853f17440648205840a0a7a024c22d00910f1e21d84890ab2139c140850d0cb50e96125808a874724844ce4327864e16820b0c01902c10b3e19382ce813b02742fc41e39a5e0bf469940a183c602840bd41e38962078a1bcc48f098236021b8c48d0f250dbe244883e8327064c403436d86da1fa41cb87f486db0e5450f4343845a11e2113c229044d0cc63db839b0f750c661fc831d07360e3c0b1878c86231e5c0b1877e851b1c9c146872884a7094c38f41e383c6080215ac489073e0db214fc6bb072a1ae2129c1630e4108f611e829e848f0dc4404415b87f217aa041c24708bd0126041804881df0a2c1448972802f005c01382a700e5027e01a800480ab18a457888f2809f15842bc4035806a070c2598353045601542fb403583860aa401a81c3045612cc131821304c2227404f8081021a013a01ac1c3006a021c1da84d708ea167428d4035838635f401a81c304c208ac1da8b4109660cc4115810d04c500d611581c309660ed41758319066203bc00f82611bb2094c13181c5006a0fe40ab8311152d00d611580ab08e211a40ad84171cae045c15a8034866308ac1098262863312cc1fc842086230dfc2bd857d07f2055c1f88319072e0de40f9877881df03bc57f42eb8626070a161c677105e186a064c4870192116c58c429f95b21e6a12fc51311cd08f656c8afc84671d543ae82870ea102561d2809483a30e941a141c3838606d40e8420582c619620e8c013038612cc0e881a71142098412182410ad6129c21041d1802612cc0e882050b96245410983530e8908162c881c283a315cc0e1c1c303a2049e093818109760984305822f06dd070e0e1879a83d723e4146839f05d5070e0e882051b62182c2f1849703861e5c11981eb11c2139446841eb920215c446941c3824e08a40f58261038608f41888044846736c430585ef0bc6049c3648181087208cc47282e111c508ce48082c311a9081600988e70026081448385130ded081600988e7069e004c28985d911e907ae1d782290966049c23a8b010b3a395c10941d183d6074457e879b03a307ac102823302c61dcc009834f02c607443bc423783e6182a119c1eb0f1608466d8860b0bc61e244808796840b004c10841eb8026203c0098205069e07aa102c013040908462e58db10c16081410881630f1a18ac3c542118ee61dac3ba839f0cc508163ef87eb073e0e8a0f5c8010fbe07461ce83a282af1e0c40780f982c61e6a076c1d1042102ae11586f88027004c28280ed09821514055822d095610b40d040ed846603e40f5837502ae03b20f5c0f9053e0a5c28282330026055c27e84c107a1055e0f5815681f308cc28280130922081407c837507de120423f84c1113a103c54083b70c4a12ec3a286130aca21c207cc20504660a0425d80f90e890816282801309560f3410284668467004c073850484070f1c1e140ed88fe03b40f740cb853e0a5c0654049876601220abcb210b7103966ec80e50316055c1014227847e097a02ac2130231004e2598013000a08ac11b4013800a12cc0558013024e0ff4000401380260154365893f0dd5004e2598013045a08dc00280130156242a009c005002608ac25982368027089c20080550c4a126c24384b50dd6166c30589f30af608cc14083310025089e02a849b0ba6089a200c3a9000a130c37742278dba2be20edc1db044d0156259805504560012075c3b301d50ff6448818c87f713440d443f18f4a) (ReplayFast.packedGroup 6 0x1b24371406f808208b40378049819e2ad4024406f87660d440028353042a0d3c18f81ef05020a4c14b8377026201d45c987590d4e1d8c1ce848905c5012618f81ef00920a92020c35306a207a411680411742063c12a81a11cea07e40db8093035e38d46c94041845a0684020806f0152104418f849303c20d4421484b1016207f2020c041019f0ecc116835104f9032e02680e4816311d410b406f88fa1512026c16d113a013447d846702da0134140814d016223ac26084910182004c20f83ff12b2032c5c580e102bd01361228419009a19040bd404d96aa05340b6817902fe12ac24884c103020c9c122804d00de0ca419f80d5076e107c06781ef000e097400988a50ad2201a037c46700dd01362558181047e080420f804d042e0434163404d829a02c406084ab083e0f0c10b8185009a15420c2c18109220d142b3418189020dd20bfc4ab0c8210b20bcc419113a0f6c50182b682db0534023415f8ffa1fc40b68798829b19ec16b8669029a057c20c85bb02f216ec00384c10dd6132c35f41798cca075c18d84230ce9057e20f8680829b107c0098680825f296c131411d89120dc208bc3010ca502c644e88eb0161040e103811880871234263852f0086068207ec43b15b101f607a835101ee1ca41cf872700fa03d424783970e56130c6c0804a81eb1cd407a87371b62182c2f785e3092e03dc262807d0e5e020c025873312021eac39340f581ee01f402580f509b21cb41ce82a90e4d03d607a84c101ee1cac1cc822d0bee1c9a07ac0f70e52001c1cb80f481ef03f41a880f70e4e01f43978083088203cc39440fd8e6a03dc03e872f0e4e110456c8737009613042a28729051a214207bc07d009601f439781790e6501f6030841f0e6a03dc03e87210e6a30fc0708a89002501f624c873107da01f207bc73500261cd4003872102ce1c7c20c87310c6e10fc39940f589b21caa06cc4c303950346139814c816b0e6405a40cf845a0e42022c22d008902d621e8ae2810702d40418724816b0d6405a4083816a0d5406787b301061f3406882350fad034606787b3016a12943c4810b01b1033e3c480b5091e08ac1ac872506a21f240eb8ac901a1020e05a808306b21c92041c0b501b21e2406787cd01c60e6c07a87cb0752020c1e583b70fae19dc35a82b081eb10d43c440838f12020c4d340d986a21f22068c6f90f95033e1aa80b4819b038c0c240b5816a1f1c3e9843d0faa004c10f87cf0fae0fa424b8db10ca2182c3048281027e0cac3c440b5816a1f3406687d700c2087a05ac3d50f121f5406783b101a2106414c87d1093212d430586090ade12e405a40cf8faa001c37580cf01a31f3c0b182030ee1033e0b38771087e1f4a066c4d5019a00043e740cd8faa1e246d8860b0bde125c0b1877110061f4a05ac34907ca01f2059c8a1034e16c4072409d840e089a04bc41f120e1e5c1a888d7000e040c3f44089896602240dc83f9063902260e1890881070444326407d94ee004a03cc4070f29018620f83c480ab10fc56c404d821a0132025c2530e5d011e122808316a900fe6d8860b0afa00ce1da822d010e04bc28d4031847e11d2008cd0b0022328c67182bb0826143c1768bfc80232cac59480110066317c0188047007e00cc62f801102462ca45958d74807f00540444033802200cc696803f19fa03541ab88f0807f342c00883d50dea22142a78dfb0dea16b46714033802200fc1ea86f51a1601f40cd8d288023342c0088b2b17fa02ec0198123024a2ac2019c0331a5a2ff401c80110dea00c462f804b00f2145c72484b7012e10742ee8aad0ac5012e01882d905be073c04e85851a6100460198d2d0dea342c5fe8ce3017600e4008804b00c214240bb8e8903d203da025cd0b19c62ff405d80330dea00c45948b2b012e0d1c2ee8d331a6a34a418081b3049a33f41da85da8023338c5fe8d0b006634b41fc8011012e0d2c1a383c30001004601c80bb0dea00c403085090a1616540bb84ed162e004414882d90bba243469781e30be500ce02a803100660a840258359062e2274000404b80aa03440dd4033809634bc6718d0b17fa1bd41778c5f05ca34c405982f704da02d429382d9164e00cc15988af0a120ab40bb8535162e03f416480cd019e12841f5844b081500ce5fe80b500660b6431040d199c6035467e86f50b5a14cc71580551b320b646858bfd01760bbc3038c5e8097012c67e86f517fa338c2d3850f0dea193c694404b80aa012c2c9826f0546035407a83b5023a0d6413e40558dea00c402a834101a2177418b890d1a662eb404b8353113a05fa068c0550062036202ac3b105b20cb41a08d2d17fa1bd45948b2b1a1602ec02a809709a634d469481b3068e34cc180811d19fa093467140b384da0bdc15784b680ab02ec01c86f500c21424285817709da0a3c0088b1719c501061a88420806334d40188d2f05fe34a40d98bfd0182317c019806501661bd423540319a5206cc5fe80c118be00cc03280b3068e34cc37a830108d5001e106800703d208140028040800f057c003836d00aa06041b28205048e064c19882351b621e1c1d68dc50c1618541eb83010afa14c4337866b1cc2201454e8183006214044a680d10229015620f820c800f001c1068041883e064a003c36d000e15041e58b24800f126425a860b0afa)))) (q (q (ReplayFast.packedGroup 6 0x1f8c21e881680d7107c059820f0042004c20f822d04fa04940354077835e01da054c48d0c0501362cf8061009a001420f8681083e02a41a080ea81530184026859f041e00140354009801203c201bc009006d029e004865281370024235409780120cf2049c009085d024600481aa811f002473e408d801214da045c0091c3902260048194810f00240ba407b801215da03bc0091ba901ae5c9810f0e6901a6030842080cf029c0bd406380c60ef2032c6af1649018e1bc84a3091e175c1f08307062e08b41a281590349013e0eb838a803f007c2d8403b832e028a012c109004a02640cd826919d9009600480b705da143c27781410a1638ac0b4839d00ee14ac01d819d1c92014418081170e1606fc12c85310d2a03a4011c48b0bcd0026012800900461fe42f88031841612ea011c0310c16008a018c57d009d0096004803100c61c5c54b80870049018e2828008806300c4004802504aa001402dc061009900c6011860b0afa018a012c06500120094033805b004a00246d88069006206d436240698012016c6d88065004a06d438b403182c6002402d8db1004a1a0c018865680cb016c032800880cf00d402d86cf093612d40044065883236ec339405b804a016c30585ef0afa018c3fc804e80c7076435e405b8c16018c2488061036a182c2be81d90f220dfc033806b0d8a016c05586b680c715f4033806903b2076c351404f83b21e5a012c0230c1615f404540238976002633f802506aa197c02780090046019c034806304121a0c54682350afa162c3378dad0c79018e033806b00ca2d9463a80631a05013e0118009009e092c1d2806700d6019403d86d30462088c6838c790b02047c090850d1b3a1c5c3fc871a80f7008c004804f04960e94033806b00ca08d4683806318f1013e033806b0db61b6436382391cc6160c29785210c62016c6d782570dad002632f807b00120edc0338069009d021e03380690afa2a32027c087173900260278089011a04840048093023e2ac2046c089001201ec201802300ca01a40478c67049604cc0468aad1501023e11a865e80f7008c3414009811200242478e6700f60e1c25283e6811300240448189031602bc0168ada811309d40048670810f1274027c41d0ce5008e02780090046021c3388274810f128c173404f80460d6c2eb8385026a013a011c0090946019c035806900460b9c67f40238012008c2608063891e047c09084d28047128c035806500d20b9c634400980c6175c0448023010e0c8c032806b00d231a40048c790daa16ca004c06b010e01940118c7f012e0d0c624806318fa2a940048091011e019c26e83510db61c4437e870704620c6c07f83f30791025e035808700ca008c553809681130d0c0118087064601ac032806918d202bc0568112810f021c0444097845a2a52044c065004601a4031827515360d0c1168a950111021e03183430bae021c52c807b00c6175c1a1802300ce01ac0328c5318aa313c26e8351012d021e1a183e280c7008c1168063013604d4191814b0259018e1a18023010e2b54252848f00d601940348aa718d20c8c2bc80db01ba00a42428063085a0f4a031c06500d601a463480af061a0fd40318672810f0de418383d280c7187c0bd8c628047018c0118087075220d2043c0630046021c0548545000e019c03480cf01621bcc27086b68163019c03580b10c4d033e03380690de2138435940b189121484058882d0d5902a6031802300ce01ac20f870d0d7a07642c185450a42189c38140978e221c1c31385cd0a5e0764362408b83b21a92044cd8b091e129423b834d059e02b404640638242018c41a407b87c614442bc406380d6019403484c30046018c54d8089154d018e011807b0986021c0498429031a022c05780628127008c0358069168615541858b448113144406c4025804a0d5438c86c301121c543fc80970be90226030802580d6019c044802501261c3c05487050c4e173429781d90d8502a60448025012602a4044802501261b0c387806700d602c402d40a986ce1c72049c093019e02a41ca806b00ce02c41bd805b076e0d442d78706819f019c03580690c4e172428680cf0456035435683b515621e5c26087f90d8a1af4162841b0ce50356035806706e60a1c35440cf80d6019c31380b18b9a025e29781d881270d6435b864506a21bfc0718a7103b1009604487130e120d441ac80970fd2192407180248113024c04440a986a21aca049c22b08f1022626183a90d861c640ec85810a1a1fe4377871480e7022403980f88113125c2218af9016202a40b18093011236c430585ef0f2e0e5414a807111fd02c60548519012502a604980a902c636c430586090bde35b45878791072a230c190879703ce01c446440a98886058c052c6e70f21024e00380a880e7058c04984bb0c1618542f1857d0bde14c40548393000e0e74052807301be0d4c4598721030e2d2a039c09f0f2e02e41408073008d02960498395014a230c3cb818306d610e2054c2370975029625d860b03e60d9c003409382c61e4203ac23b0359017602e808280df19dc3c8404980920ecc116812b0a8a0d44024835307660c24020831f069e0d040378215000a0294127406f898611cc3be806f0252022c410894480df130c6cb829d0bb90126024811b0041012603780490056) (q (ReplayFast.packedGroup 6 0x7c4878db10c1615f401c882b0d121e5a01cc025003e00d44878db1041608a413580090626121c473825f03d900be3c8801f121e009411582e10df20022007c07d07460922004c00f0f72015c041803900120d44003802f00a2107c0318a1100be23f414381d50671018e1de87c5001100be0048359005e00241a8875a805f015c1cf802f01ed015e3ed800901aa0b72028c009083e1e3c004805702060b7404181d700c627d40288a110c960a1c19c83590ebd018e00480570206081c3668afb0abd015e00787b88067001c199400f8f1e003c017c3590011003e017816300721fd4007804900fa04f402b80cd0fcd003e019800e80af00243ff8063005d01461a8800880730d540044033883e0022017c009083e1fda004c7fd005e00243ff80a3009a00cc4a884bb0c1615f4184888b11fa28d40c181870bbd00ce00487fd0ffe028c184804d00660d3c028403380121ff43ff80a3061201340b180a6805f1ff404b81e9000900263fe8097000a1ff4017803300e6002425d860b0bc602e42f78055079e0b6c18987da80671354072802f0012060c3fe8097131e102447e402f807200bc11687fd0976182c2be856f012e015c33b80e1156a004c4c78033075e02ba02bc039005e00243fe809711fa230c0b3806111c61e4421e86e6807300bc11680090ffa12ec30585ef0bc6125c401803911c62404041403980121ff425d860b0bc602e4140843b07d215f42b78609092e198c1958393015e026a017c097109e00243fe84d5005e1b9c0008038805f2224030800f877a222a004c7fd0976185429886091ada184427f860b0afa07a424b8097010e002442786910f0e39844988d77036602fc1808057011e13ec701800f029e04540ff40098ffa12ec26a800101620024305807302c607cc189802e801302f404380970012213c0b188c280131ff405e8087092e03143488009104d03163fe80bd00e212ec30a85310c2213fc305857d03d2125c0b1807306ba23fc39087871cc224c4227813b0b0e071c02b40bd89aa00043fe84bb0163025c4c788fd0123075c03d40878ffa12ec30a85310c1235b430884ff0c1615f40f48497010e1e1c73089311aee02fc0d9830102b6015a043c0971321015e11a894d044a118c0ef81dd022a151c28084f1010e024422980570819029e44787fd0976182c2f1888b01720a041f4856f0146020c349886f07ba19da04dc0970ffa1edc48f8974812f1ff40e1809b0ffa025c25d860b0bde007c3ff849710061fea04dc3bd012f1ff400f80010fed00ce3fe8a351b62101430580e10afa00cc4fa86e1087a198a046cdb10c1615f4202882f0aa5022e144808281030a2c041407b8c2a14c4305857d04a23984319894c80bf107c4a8405383f62a22028c82700e623f201cc4c501fa1b0201bca3f00e6225a012c03714fa00dc0128493091e00e454383e114ce2a4c17f8a7903660d8c080810d14de02045314039868e009201bc025068e020c01283b70922123c2498037007209c41f08007016203b201cc49109260a84012848f169e2de41f08b1306c62e0c08081b305fe2b7404b8b61018a043455f403781060b6401b803905722d445c681b315c200f455082e9170a0bec03d8b1480732de45c182ff15ba2d3c5c181b300f62c4a01bc313062a009424784930922133400b846d08d200dc0b581c1038a155a01bc2ef004a0edc24980070922133c24781a909be0c7432a8156804b036c2668491099e123c249802505420bbc1898d850261009606d803900a6009401b83130922124c09f403780a6036c01c848f09260d8c080810d006e01445848acb155e02f41d38b1f1bf606cc180808a806f036c247849306c604340808053007202ec02f8ab7158a06cc180803680bf00e4247849306c60404029805105da14247248177074e2b4c0748aea804b123c2498b4f1626009418983630202043456e8abf0576104c287864e804b2c4c234848f092611bc02f834d06c6177408680c1157e009454f405f80be023417c827716f502365898b8315ba041c1ea8b4f017a014424781b3011a152c0a28255033d017e5898b4f00a22de417e8b83014e37ec56e80df020e04341d38abe8073036c0298ae71636041c5ab8b97036602f4041848f01b22dfc01c82b90136017c5c482fb04aa2e44556841508062cd42e7817281b32d5c0d9849109260a8417282ef17220364554405f817a017a06dc05316ce2d245b581b30602036c0288b49017a0234284864e80a72a3c248848f092606c4155808300a60c4c1508a8305e612ec28a82bc80a7299c247849306c629f4080805314f204345378a63074e37ec54980e98602029a06fc48f09260d8c1f081b081b7036c56b40dd87be08e40ab40db8c3a29f206cc2fb0e15035625f8118819f075c26440cb87760f6205bc497001102be11a82c28147028c0228487015e001c25d860b00b613a42e580b7019610ec18840cb8d32011a05bc0af00e610fc4054045848a22744758044815f039c051c01f000900ee051803b032231aa040c0c5012d007e0e881c30b2202bc04081b5003d02061158da101020b52058cd9b097502be0e1859110422cfc55a40ad8f3200042c88001009a1fc404187fd063612a405787e3015a2052057c04d00c2001c24681670f02013c40b406b82ce01ac03080ca815b) (ReplayFast.packedGroup 6 0xaa400c401f8056002c00f804d00e9007e2468573000e12a4027802e803300d403b8001088201c403280690056006400f823102dd00e601c841900762c942b9890d01820082032c57309821514003403b883a01c201cc41d00ca00ec01c845e80771074032830f0d0a0c5427a806d04820914107803b034600ba036c4c10832107400082f100a200ac0b1822d005d01a61548049016601b406280090106000400580b90bd2147428f80b515ca01a203dc163000300044064077800202b203ac001029101ce000881280e3000426f406f80020322036c00105e501a600089ee80bf000443c4055800223b2029c00112fd010600088cc807f000447b403980021a0201bc00110b100d600087e280630004418402f80021e02015c0010f31007e00087c2803300043d7401380021fc2005c001102d0016014801900560282000c00507aa002c00f80010026028c00387eb101e086c6d880e10c26148c01783b5007e032c3bd80091752130c06687bc805f000400580130146203c00f800507aa001c56c8db103ae1f7c0e1843d00f61ef2009c01f001600040028013101e00bc3ef839d0062198c1d540318612172a017c0010016004c407801f000a121c25d82030c16082c3bd857d101610fc2a985fb0222054400440138016000400284b300260d4c02080f50ef62dd43de802f072a1464004402f8016000402a880a802700bc000c0130966000200fc4b3003e00c4000c04d000100c60058792803f002c3c9801381461412002c0050016004c0188793003e1ef400584bb0c1615f44058035045a1dec0eb8183129a039c40740358016202c25d820b090e0c4c3ef843d09b607b41cf80090fd6130c3b7401f801600c43c98013075e007c115805f101e1dec046880a80630184009c4bb00161e4440080310f7600d43bc801303ae014c05180071012015403d40138016004c4004035801601ac4004031803e002c0728800800b001400f8031006a1e443bc87a71012075c11c89550afe030c402403580c200ba018c0050016017c0598800801700c4024800a806300d425d860b0af6028c0188083006e002457287b700721fa403483c113e101a625d88470c1500e601a84bb0c1615ec041803700122b943db80a3001600c4116857d0ade082c24383af1232238405789f0806f00c41fc813f006200dc25d860b0bc602e4005822d017a1fa425d860b108e27b201bc031010612ec30585e3027218ac3f04035838600c600582030976182c2f785e300161e5c21d80d280170c440188009097610ec10583f9090e00e4175800a8063021c005402787120022005c3f9075612ec3048027001600d401b803108760cdc04888ac8063002c1d5848709d2001c1d584bb0c12009c0058035006e178c1898083006207d405c8076806f121c37d885b103e215c3db84e9092e033a01ac07302c6009c1898030801712cc038800b00d201ca005c34f004e01c425d820b07560fe4005881f10660cdc052400b87f2121c0368035001217ec005803680db0fe421d860f115a1a6c05b40358bc601bc14081fb1209009e25d820b0756178c1fc848701460ecc01a8b210012009c2e584e9123216dc0b1868a804f01b401383130b1e01cc14080b90d3d00d604f8047006901be05c8872806b12ec10583ab0ade0fe425984870b9600d41b781ed0012136403a806e806b0fe42e580a300e200d40058823069e01ca03bc3f9090e075c03d828300ee002c03888a880ef0a0c03b84e8806300c41a980710e42022c03f881f117e0224464408b91de20cc488808981161d9a03fc21110461aac47482351b761d9c3c383ad1b8a05940ae813b0602111c228808300f6023c14281df012500c603f878b03d600c43db853b010500c604480310b1902260448ad9073e2092044c4bb15b2182c304839f0bc635b43588d771cc224c418081c9038e022404184f10f2a2404229407f8882110c189882280ef21ec1cf888680eb13643c880e1091a0d9403b80a309760cb4482860b0502178c2be807f112a290421f855309d20444063811500ea152416c83a080ff058c05c889880ef1e4444d8163101901d604a890480bf0d541d780d50456223406b807f160a063c12a821304c204bc03a82f500be07c40db81f901f602fc03b40d7875e046402f40d586c20d7405981b901aa070c17940d581660d740dc82a104320052066c22b00a1031611680aa804b009413c40bd804a09aa058c02502b102ae01286f8802b009400a40a7804a05c204dc02503ed025e01280d680c700942b3405f804a364202bc02502a5014601284d2807317ec18e401d803600741fb403590ea058c474402f800a020c017803900a2017c01a801f00ae25743b485d51449015e01a822b00ae1d7439e87ed0eaa0ed4046876480af125c01a8087001211244a482bf01c2015c03187e880af00d44a4822b003e015c305857d075e0e0c0954087804a02aa02fc34f006a007c28c803900be2574374868715b1017e01a802f00721464004801f00ae182c105848700be17ec03188a3087e2932031c3bb0399017e2be8a43112a138c73181cd03320da433140579b6218e2028c353004a070c1da822b007200bc01a801f09a61be400481190fd60f7c0ab831b072e36c40de8ad90c16395c1bf811106fa10940aa4039824e00be01a88b9005e))) (q (ReplayFast.packedGroup 5 0x440928a55013231c2008ccf1183632fc082810f00f9003e1da82d902320144000800d005e007c08c800f02fa006c014802d0072009c18280d101ba0092007c00d002200bc01f8d41035e00f46378123021e003a012c0371831003e012800e80830094042403f804a0e8a000c835000100ee01285ea80731294000402f804a092a015c4bf0001009e02b8066803b23c42d18001097a0ffc04b4019800212fc00e838d0062346a004c0270002002420f880f010200ac0a18019106a055a004c001076a00243f2831b04f6107c407402b88762062013c0350fe50096017800080471074000401786aa000200ac3590001004e1dd80248017000425283b707760d340048aad004d000601a8077000201a40384001805600e40058001000e0034116806f008500060098001001a005a000c25d001600ec29280610002008c2638397003200540b1831300bd00ee33b80e306ae03d201cc01f00e1002e03b80010876002a01bcd4f0062354201ac04906a201c41a88076802f005c030807080670a3411940318572020a004c3a90011009619280088033130c00440178016005c01280e504ce139c27b80e50002012401f81390105005e00c84c3002e002200cc18f002a00640034017872e005a012c00b087e10f421d803100aa059c000401f801a039200cc0490061005e024803e801b00cc00c800d003e107c2e583b5008e0d4400b400d8032007c20f85730982009400687e90a8a0c72006c025003e00342608035106a0c241c98359094601f4054878c806b007c012841f006a0d443f5403589120034012801f006a1e3432e835f0e42051c023878a806b122400f800d004a058c3ba865906be01f40a380470ee5009600f841f004a0aa4116847900120cb409f8142804b00342b9801f0946107c18e802502160d640254025810615cc196800701e6009200fc01f0067011400c400d801a00cc01c8073006a01ac15483090002014c15a87b6806b00640068033008200dc02d807a806706d400c400d806a003404e8018801b00d418484c10552020c01d80ef045a02ac00487b7063620d41c980390ae6003446488bf00f200ca006c00d0c762e641ac8746801b16f427b87bf001a1ed201dc03506121edc11680ab0012107c4638359086a1d2201ac019036a107c2f540258056107c3c9401d897e347200cc019094600e4260889d004a00741a283c2804b009415b401d8032128c00e822d0162068200ec019006a013400e8083083e15cc25f8137010a01f200ec0190076128c20f80390982026c0b082a70036079400e8062809b0d6400c403b86a2006201ac019005f12fc48a4019803e) (q (ReplayFast.packedGroup 3 0x8c000801f00060054002804b003e005401a822d0232306c0288033014e0fea002c001003e000c01a8005027e306a002c003003e04645f58041045a029c01040018002001400f8003002a00d447882a1000e00240208bea801300d400f8ab50541001e55a804a8007005401a8003060a13cc5c9807c80070054001805d00f9000e0048031000e00340838cf100060054005400d8006005400c800b803a2e4a004c00103d233cc68e80bb1d12041c2c4400180460002003c01500f9000600b800f001a007c08e80090002172c01a800709d218b418e83df00760164009800a8003007c08c818f0a8a0004150813f1836) (ReplayFast.packedGroup 0 0x2b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22478 : (runProg 6 (evenMask 217) (s22478,get4 s22478 0) p22478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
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
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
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
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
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
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s22478 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5172 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1391 u75 75),Z5736,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z6810 u68 68),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,Z3837⟩,⟨⟨(R u78 Z288 78),Z5271,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1712,(R Z5996 u68 68),Z1712,Z1712⟩,⟨(R u121 Z2962 121),(R Z7041 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z546,(R (R Z5393 u90 90) u117 117),Z546,Z546⟩,⟨(R u7 Z1997 7),Z6284,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3331,(R Z7355 u28 28),Z3331,Z3331⟩,Z4566⟩,⟨⟨Z1023,Z5609,Z1023,Z1023⟩,⟨Z2330,Z6620,Z2330,Z2330⟩,Z3594,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5196 u90 90) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5775 u117 117),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z6845 u28 28) u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3876⟩,⟨⟨(R u71 Z325 71),(R Z5299 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1759 u100 100),Z6074,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z3033 57),(R Z7096 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4246⟩,⟨⟨(R u78 Z687 78),Z5441,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u121 Z2115 121),(R (R Z6348 u80 80) u119 119),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,(R Z7461 u80 80),Z3385,Z3385⟩,(R (R (R Z4752 u20 20) u84 84) u90 90)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z5643 u117 117),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R Z2370 u14 14),(R (R Z6716 u68 68) u80 80),(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3656,(R (R Z5091 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5216,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1588,(R Z5839 u117 117),Z1588,Z1588⟩,⟨(R u62 Z2789 62),(R (R Z6902 u75 75) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4010⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5342 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1871,Z6144,Z1871,Z1871⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7130 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4306 u90 90)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5462,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u108 Z2177 108),Z6468,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3443,(R (R Z7688 u28 28) u88 88),Z3443,Z3443⟩,(R Z4801 u100 100)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5668 u100 100) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2426 u15 15) u43 43),(R Z6741 u68 68),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,Z3715,(R (R (R Z5123 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z163,(R Z5250 u100 100),Z163,Z163⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5956 u68 68),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2945 57),Z6964,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨Z440,(R Z5363 u90 90),Z440,Z440⟩,⟨(R Z1945 u40 40),(R Z6206 u75 75),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7195 u75 75) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4474 u100 100)⟩,⟨⟨(R u18 Z881 18),(R Z5505 u117 117),(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u108 Z2287 108),(R Z6538 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3519,(R (R Z7753 u28 28) u119 119),Z3519,Z3519⟩,Z4883⟩,⟨⟨(R u121 Z1276 121),(R (R Z5704 u100 100) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R (R Z6769 u28 28) u68 68),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z3775,(R (R (R Z5144 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5177 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1430,(R Z5748 u117 117),Z1430,Z1430⟩,⟨Z2632,(R (R Z6818 u68 68) u88 88),Z2632,Z2632⟩,Z3858⟩,⟨⟨Z296,Z5285,Z296,Z296⟩,⟨Z1724,(R Z6004 u68 68),Z1724,Z1724⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7047 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4206 u100 100)⟩,⟨⟨Z557,(R Z5401 u90 90),Z557,Z557⟩,⟨(R u71 Z2016 71),(R (R Z6306 u80 80) u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,(R (R Z7412 u80 80) u88 88),Z3351,Z3351⟩,Z4623⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5615,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2342,Z6642,Z2342,Z2342⟩,Z3614,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5201 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u126 Z1541 126),(R Z5784 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2729,(R Z6856 u68 68),Z2729,Z2729⟩,Z3880⟩,⟨⟨(R u71 Z329 71),Z5306,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1764 u100 100),Z6090,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7101,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5446 u100 100),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3412,(R (R Z7578 u28 28) u88 88),Z3412,Z3412⟩,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5652,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6721 u28 28) u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3666,(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5235 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1600 u93 93),Z5852,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2837,(R Z6911 u75 75),Z2837,Z2837⟩,Z4023⟩,⟨⟨(R u1 Z396 1),(R Z5347 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1894,(R Z6172 u75 75),Z1894,Z1894⟩,⟨(R u126 Z3198 126),Z7146,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4332⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z5467,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z6494 u28 28) u88 88),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3449,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3449,Z3449⟩,Z4832⟩,⟨⟨Z1196,(R (R Z5683 u100 100) u117 117),Z1196,Z1196⟩,⟨(R u107 Z2433 107),(R (R Z6748 u68 68) u75 75),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3738,(R (R (R Z5128 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5256 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1666 1),(R (R Z5964 u68 68) u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2949 121),Z6976,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R Z466 u14 14),(R Z5368 u90 90),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u104 Z1954 104),(R Z6224 u75 75),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3259 u119 119) u128 128),(R (R Z7240 u75 75) u88 88),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,(R (R Z4498 u100 100) u117 117)⟩,⟨⟨Z917,(R Z5591 u100 100),Z917,Z917⟩,⟨Z2299,(R Z6560 u28 28),Z2299,Z2299⟩,Z3547,Z4893⟩,⟨⟨Z1341,Z5711,Z1341,Z1341⟩,⟨(R u57 Z2512 57),(R (R (R Z6782 u68 68) u80 80) u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3782,(R (R Z5150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1443 u90 90),Z5762,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u116 Z2643 116),(R (R (R Z6829 u28 28) u68 68) u88 88),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3862⟩,⟨⟨(R u7 Z310 7),Z5290,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1735,(R Z6020 u68 68),Z1735,Z1735⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7070 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4221⟩,⟨⟨Z599,(R Z5411 u90 90),Z599,Z599⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6316 u80 80),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3357,(R (R Z7424 u28 28) u80 80),Z3357,Z3357⟩,Z4647⟩,⟨⟨(R u18 Z1077 18),(R Z5628 u117 117),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z2347,Z6662,Z2347,Z2347⟩,Z3620,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5206 u90 90),Z35,Z35⟩,⟨(R u29 Z1554 29),Z5821,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2740 u61 61),(R (R Z6873 u68 68) u119 119),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3886⟩,⟨⟨(R u71 Z333 71),(R (R Z5315 u90 90) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1788,(R Z6112 u80 80),Z1788,Z1788⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7108 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4273 u90 90)⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R Z5452 u100 100),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z2145,Z6424,Z2145,Z2145⟩,⟨Z3422,(R Z7591 u28 28),Z3422,Z3422⟩,(R (R Z4763 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z5658 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2391 126),(R Z6728 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3677,(R (R Z5101 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5240,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1604,(R Z5871 u117 117),Z1604,Z1604⟩,⟨Z2843,Z6926,Z2843,Z2843⟩,Z4046⟩,⟨⟨(R u1 Z404 1),(R (R Z5352 u90 90) u100 100),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1920 u117 117),(R Z6188 u75 75),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3209 126),Z7155,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4356 u117 117)⟩,⟨⟨(R u65 Z849 65),Z5482,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6506 u88 88),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3472,(R Z7734 u28 28),Z3472,Z3472⟩,(R Z4843 u100 100)⟩,⟨⟨(R (R Z1207 u20 20) u56 56),(R Z5692 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u107 Z2446 107),(R (R (R Z6753 u68 68) u75 75) u88 88),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3752,(R (R (R Z5133 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5261,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1692 65),(R (R Z5972 u68 68) u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2953 121),(R Z6993 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u78 Z479 78),(R Z5374 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u104 Z1965 104),Z6244,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3319,(R (R Z7249 u28 28) u75 75),Z3319,Z3319⟩,Z4515⟩,⟨⟨(R Z940 u20 20),(R Z5597 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2308,Z6576,Z2308,Z2308⟩,Z3566,(R (R (R Z5061 u20 20) u84 84) u100 100)⟩,⟨⟨Z1360,Z5716,Z1360,Z1360⟩,⟨(R u121 Z2542 121),(R (R Z6786 u68 68) u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3805,(R (R Z5155 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1458 29),Z5768,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6839 u28 28) u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3868⟩,⟨⟨(R u71 Z319 71),(R Z5294 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1755,Z6052,Z1755,Z1755⟩,⟨(R u57 Z3020 57),(R Z7076 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4232⟩,⟨⟨(R Z651 u93 93),Z5433,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z2083,(R Z6328 u80 80),Z2083,Z2083⟩,⟨Z3376,(R (R Z7444 u28 28) u80 80),Z3376,Z3376⟩,(R Z4715 u117 117)⟩,⟨⟨(R u18 Z1083 18),Z5633,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u62 Z2356 62),(R Z6708 u119 119),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3645,(R (R (R Z5086 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5211,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1566 29),(R Z5833 u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2745 u61 61),Z6893,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3935⟩,⟨⟨(R u7 Z337 7),(R Z5321 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1822,(R Z6128 u88 88),Z1822,Z1822⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7121 u88 88),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4284 u90 90)⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5457,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨(R Z2162 u44 44),(R Z6448 u119 119),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3428,(R (R Z7633 u28 28) u88 88),Z3428,Z3428⟩,(R Z4768 u90 90)⟩,⟨⟨(R u7 Z1145 7),(R Z5664 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2403,(R Z6735 u68 68),Z2403,Z2403⟩,Z3708,(R (R Z5119 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5245,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5910 u88 88),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2936 57),(R (R Z6935 u80 80) u88 88),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u65 Z422 65),(R (R Z5357 u90 90) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1924,(R (R Z6196 u28 28) u75 75),Z1924,Z1924⟩,⟨Z3229,(R (R Z7189 u75 75) u80 80),Z3229,Z3229⟩,Z4443⟩,⟨⟨(R u65 Z856 65),Z5492,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6524 u88 88),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3498,(R Z7742 u28 28),Z3498,Z3498⟩,Z4857⟩,⟨⟨(R u57 Z1244 57),(R Z5697 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R Z6758 u68 68) u75 75),(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,Z3759,(R (R Z5138 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z5266,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u65 Z1700 65),(R (R Z5986 u68 68) u88 88),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2958 121),Z7003,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z514 u15 15),(R Z5381 u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u7 Z1992 7),Z6260,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3323,(R (R Z7271 u75 75) u119 119),Z3323,Z3323⟩,Z4530⟩,⟨⟨(R Z964 u84 84),Z5602,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2318 u61 61),Z6602,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3579,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨Z1372,Z5730,Z1372,Z1372⟩,⟨Z2560,(R Z6806 u68 68),Z2560,Z2560⟩,Z3824,(R (R Z5167 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5173 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1393 u75 75),(R Z5739 u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2613,(R Z6811 u68 68),Z2613,Z2613⟩,Z3839⟩,⟨⟨(R u78 Z290 78),(R Z5273 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1714,(R Z5998 u68 68),Z1714,Z1714⟩,⟨(R u121 Z2963 121),(R (R Z7043 u28 28) u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4187 u20 20) u84 84)⟩,⟨⟨Z547,(R Z5395 u90 90),Z547,Z547⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6292 u119 119),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3333,(R Z7356 u28 28),Z3333,Z3333⟩,Z4567⟩,⟨⟨(R u29 Z1032 29),Z5610,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z2334,(R Z6626 u119 119),Z2334,Z2334⟩,Z3595,(R (R Z5072 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5197 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5777,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2722,(R (R (R Z6847 u28 28) u68 68) u119 119),Z2722,Z2722⟩,Z3877⟩,⟨⟨(R u71 Z326 71),Z5302,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1760 u100 100),Z6076,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z3045 121),(R Z7097 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4255 u90 90)⟩,⟨⟨(R u78 Z695 78),Z5442,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u121 Z2117 121),Z6404,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3386,(R Z7465 u80 80),Z3386,Z3386⟩,(R (R Z4753 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5645,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u126 Z2377 126),(R Z6718 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3658,(R (R Z5092 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5217,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1589,Z5842,Z1589,Z1589⟩,⟨(R u62 Z2790 62),(R Z6904 u75 75),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4018⟩,⟨⟨Z387,(R Z5344 u90 90),Z387,Z387⟩,⟨Z1879,Z6148,Z1879,Z1879⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7131 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4307 u90 90)⟩,⟨⟨(R (R Z782 u14 14) u15 15),Z5463,(R (R Z782 u14 14) u15 15),(R (R Z782 u14 14) u15 15)⟩,⟨Z2187,Z6472,Z2187,Z2187⟩,⟨Z3445,(R (R Z7689 u28 28) u88 88),Z3445,Z3445⟩,Z4806⟩,⟨⟨(R u71 Z1169 71),(R Z5670 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2427 u15 15) u43 43),(R Z6742 u68 68),(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,Z3733,(R (R Z5125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5251 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5958 u68 68),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2946 57),Z6965,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z456,(R Z5365 u90 90),Z456,Z456⟩,⟨(R Z1950 u40 40),(R Z6208 u75 75),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7217 u28 28) u75 75),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4486 u100 100)⟩,⟨⟨(R u18 Z882 18),Z5508,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6540 u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3521,(R Z7756 u28 28),Z3521,Z3521⟩,Z4887⟩,⟨⟨(R u121 Z1277 121),(R Z5707 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6771 u68 68),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3776,(R (R Z5146 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1439,(R Z5749 u117 117),Z1439,Z1439⟩,⟨(R Z2635 u52 52),(R (R Z6819 u28 28) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3859⟩,⟨⟨(R u7 Z303 7),Z5286,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1726,(R Z6006 u68 68),Z1726,Z1726⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7050 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4212⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5402 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u71 Z2018 71),(R (R Z6308 u80 80) u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,(R (R Z7413 u28 28) u80 80),Z3352,Z3352⟩,Z4624⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5616,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2344,Z6644,Z2344,Z2344⟩,Z3615,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5202 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5785 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2731,(R Z6857 u68 68),Z2731,Z2731⟩,Z3881⟩,⟨⟨(R u71 Z330 71),(R Z5308 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1765,Z6092,Z1765,Z1765⟩,⟨(R u121 Z3057 121),Z7104,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4269 u90 90)⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5447 u100 100),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u121 Z2128 121),(R Z6412 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,(R Z7581 u88 88),Z3413,Z3413⟩,(R (R Z4760 u20 20) u84 84)⟩,⟨⟨Z1129,(R Z5653 u100 100),Z1129,Z1129⟩,⟨(R u126 Z2386 126),(R Z6723 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3668,(R (R Z5097 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1601 u93 93),(R Z5858 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2838,(R (R Z6916 u75 75) u119 119),Z2838,Z2838⟩,Z4026⟩,⟨⟨(R u1 Z398 1),(R (R Z5348 u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1897,(R (R Z6174 u75 75) u80 80),Z1897,Z1897⟩,⟨(R u126 Z3199 126),Z7149,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4340⟩,⟨⟨(R u18 (R u1 Z817 1) 18),(R Z5469 u117 117),(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z6496 u28 28) u88 88),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3469,(R Z7705 u88 88),Z3469,Z3469⟩,(R Z4839 u100 100)⟩,⟨⟨(R Z1203 u20 20),(R Z5686 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2439 107),(R (R (R Z6749 u68 68) u75 75) u80 80),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3739,(R (R (R Z5130 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5257 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1668 1),(R Z5966 u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2950 121),(R (R Z6982 u28 28) u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4161 u20 20) u84 84)⟩,⟨⟨(R u78 Z467 78),(R (R Z5369 u90 90) u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1957,(R (R Z6230 u75 75) u119 119),Z1957,Z1957⟩,⟨(R Z3260 u128 128),(R (R Z7241 u75 75) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4506 u100 100)⟩,⟨⟨Z928,(R Z5592 u100 100),Z928,Z928⟩,⟨Z2302,(R (R Z6566 u28 28) u119 119),Z2302,Z2302⟩,Z3550,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩,⟨⟨Z1352,Z5712,Z1352,Z1352⟩,⟨(R u57 Z2518 57),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789,(R (R Z5151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5185 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5763,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u116 Z2647 116),(R (R Z6830 u68 68) u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3863⟩,⟨⟨(R u7 Z316 7),Z5291,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1743,(R (R Z6026 u68 68) u119 119),Z1743,Z1743⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7072 u28 28) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4224⟩,⟨⟨(R u29 Z618 29),(R (R Z5414 u90 90) u117 117),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6318 u80 80),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3372,(R (R (R Z7434 u28 28) u80 80) u88 88),Z3372,Z3372⟩,Z4667⟩,⟨⟨Z1079,Z5630,Z1079,Z1079⟩,⟨Z2348,Z6664,Z2348,Z2348⟩,Z3633,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5207 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1555 29),Z5822,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2741 u61 61),Z6888,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3895⟩,⟨⟨Z334,(R Z5316 u90 90),Z334,Z334⟩,⟨(R Z1791 u43 43),Z6120,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z3071,Z7110,Z3071,Z3071⟩,(R Z4275 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5453 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2157 u44 44),Z6428,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3424,(R Z7594 u28 28),Z3424,Z3424⟩,(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5659 u100 100) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z6730 u68 68) u119 119),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3703,(R (R (R Z5115 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5241,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1605 u93 93),(R Z5874 u68 68),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2848 u56 56),Z6929,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨(R u1 Z405 1),(R (R Z5353 u90 90) u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1921 u117 117),(R (R Z6190 u75 75) u88 88),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z7157 u119 119),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,Z4367⟩,⟨⟨(R u65 Z851 65),Z5486,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6508 u88 88),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3473,(R Z7735 u28 28),Z3473,Z3473⟩,(R Z4848 u100 100)⟩,⟨⟨Z1235,(R Z5693 u100 100),Z1235,Z1235⟩,⟨Z2451,(R (R (R Z6754 u28 28) u68 68) u75 75),Z2451,Z2451⟩,Z3754,(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5262,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1694 65),(R Z5978 u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2954 121),(R Z6994 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R u78 Z484 78),(R Z5375 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1975 u118 118),Z6248,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3320,(R (R Z7250 u28 28) u75 75),Z3320,Z3320⟩,Z4523⟩,⟨⟨(R Z942 u20 20),Z5598,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2310,Z6580,Z2310,Z2310⟩,Z3570,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R Z1363 u28 28),Z5725,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2547 121),(R (R Z6787 u68 68) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806,(R (R Z5156 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5192 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1459 29),(R Z5770 u117 117),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u116 Z2694 116),(R (R Z6840 u28 28) u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3873⟩,⟨⟨(R u71 Z320 71),Z5296,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1756,Z6056,Z1756,Z1756⟩,⟨(R u57 Z3022 57),(R Z7079 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4237 u117 117)⟩,⟨⟨(R u78 Z683 78),Z5435,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u57 Z2089 57),(R Z6338 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,(R (R Z7445 u28 28) u80 80),Z3378,Z3378⟩,(R Z4719 u117 117)⟩,⟨⟨(R u18 Z1088 18),(R Z5634 u117 117),(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u62 Z2360 62),(R Z6713 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3647,(R (R (R Z5087 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5212,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1584,(R Z5834 u117 117),Z1584,Z1584⟩,⟨(R u62 Z2777 62),Z6894,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u7 Z339 7),(R Z5326 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),(R Z6132 u28 28),(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7122 u88 88),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R Z4288 u90 90)⟩,⟨⟨Z775,Z5458,Z775,Z775⟩,⟨(R u108 Z2164 108),(R Z6452 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3430,(R Z7643 u28 28),Z3430,Z3430⟩,(R Z4772 u100 100)⟩,⟨⟨(R u7 Z1146 7),(R Z5665 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2404,(R (R Z6737 u68 68) u88 88),Z2404,Z2404⟩,Z3710,(R (R Z5120 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5246,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5918,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2939 57),(R Z6939 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z430 65),(R (R Z5358 u90 90) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1929,(R Z6200 u75 75),Z1929,Z1929⟩,⟨Z3230,(R (R (R Z7191 u75 75) u80 80) u88 88),Z3230,Z3230⟩,Z4467⟩,⟨⟨(R Z859 u82 82),(R Z5495 u117 117),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u108 Z2280 108),(R (R Z6532 u88 88) u119 119),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3501,(R (R Z7747 u28 28) u119 119),Z3501,Z3501⟩,Z4860⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5698 u100 100) u117 117),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z6761 u68 68) u75 75),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3760,(R (R Z5140 u20 20) u84 84)⟩⟩,⟨⟨⟨Z270,Z5267,Z270,Z270⟩,⟨(R u65 Z1701 65),(R (R Z5988 u68 68) u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2959 121),Z7016,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z5390 u90 90),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u7 Z1993 7),Z6264,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3324,(R (R Z7297 u28 28) u80 80),Z3324,Z3324⟩,(R Z4540 u117 117)⟩,⟨⟨(R Z966 u84 84),Z5603,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2319 u61 61),Z6606,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3589,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z1378,Z5731,Z1378,Z1378⟩,⟨(R u18 Z2570 18),(R (R Z6807 u68 68) u88 88),(R u18 Z2570 18),(R u18 Z2570 18)⟩,Z3830,(R (R (R Z5168 u20 20) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1426,Z5741,Z1426,Z1426⟩,⟨Z2626,(R Z6812 u68 68),Z2626,Z2626⟩,Z3840⟩,⟨⟨(R u78 Z291 78),Z5275,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1715,(R Z6000 u68 68),Z1715,Z1715⟩,⟨(R u121 Z2964 121),(R Z7045 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4192 u90 90)⟩,⟨⟨Z548,(R Z5396 u90 90),Z548,Z548⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6300 u80 80),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3339,(R Z7359 u28 28),Z3339,Z3339⟩,Z4583⟩,⟨⟨Z1046,Z5611,Z1046,Z1046⟩,⟨Z2336,Z6630,Z2336,Z2336⟩,Z3596,(R (R (R Z5073 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5198 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5778,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2725,(R Z6848 u68 68),Z2725,Z2725⟩,Z3878⟩,⟨⟨(R u71 Z327 71),(R Z5303 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1761 u100 100),Z6077,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7099,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4263 u90 90)⟩,⟨⟨(R u78 Z696 78),(R Z5443 u100 100),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6408 u88 88),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3388,(R Z7468 u80 80),Z3388,Z3388⟩,(R (R (R Z4756 u20 20) u84 84) u100 100)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),(R Z5648 u117 117),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u126 Z2380 126),(R Z6719 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3661,(R (R Z5094 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5218 u117 117),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1597,Z5845,Z1597,Z1597⟩,⟨(R u62 Z2792 62),(R (R Z6907 u28 28) u75 75),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4019⟩,⟨⟨(R u1 Z389 1),(R Z5345 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1885,(R Z6166 u119 119),Z1885,Z1885⟩,⟨(R u62 Z3191 62),(R (R Z7136 u28 28) u119 119),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4311 u90 90)⟩,⟨⟨(R Z783 u15 15),Z5465,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6484,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3446,(R (R Z7691 u28 28) u88 88),Z3446,Z3446⟩,(R Z4826 u100 100)⟩,⟨⟨(R u71 Z1172 71),(R Z5671 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2428 107),(R Z6745 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3735,(R (R Z5126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5252 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1659,(R Z5960 u68 68),Z1659,Z1659⟩,⟨(R u57 Z2947 57),(R Z6972 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨(R Z461 u14 14),(R Z5366 u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u104 Z1951 104),(R Z6212 u75 75),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7219 u75 75),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u18 Z883 18),(R Z5588 u100 100),(R u18 Z883 18),(R u18 Z883 18)⟩,⟨Z2295,(R Z6548 u28 28),Z2295,Z2295⟩,⟨Z3545,(R (R Z7767 u28 28) u119 119),Z3545,Z3545⟩,(R Z4890 u117 117)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z5709,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2507,(R Z6773 u68 68),Z2507,Z2507⟩,Z3778,(R (R Z5147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5181 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5752,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2637 u52 52),(R Z6821 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3860⟩,⟨⟨(R u7 Z306 7),Z5287,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1729,(R Z6008 u68 68),Z1729,Z1729⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7052 u75 75) u119 119),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4214⟩,⟨⟨(R u108 Z588 108),(R Z5406 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u71 Z2021 71),(R (R Z6310 u28 28) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3353,(R Z7415 u80 80),Z3353,Z3353⟩,Z4627⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5625,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2345,(R Z6650 u119 119),Z2345,Z2345⟩,Z3616,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5203 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5788,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2735,(R Z6860 u68 68),Z2735,Z2735⟩,Z3882⟩,⟨⟨(R u71 Z331 71),(R Z5309 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1771,(R Z6104 u75 75),Z1771,Z1771⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7106 u119 119),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4271 u90 90)⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z5448 u100 100),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨Z3415,(R Z7589 u28 28),Z3415,Z3415⟩,(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z5655 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2388 126),(R Z6724 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3672,(R (R (R Z5098 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z5237,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1602 u93 93),(R Z5859 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2839,Z6920,Z2839,Z2839⟩,Z4030⟩,⟨⟨(R u1 Z401 1),(R Z5350 u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1902,(R (R Z6176 u75 75) u80 80),Z1902,Z1902⟩,⟨(R u126 Z3205 126),(R Z7151 u119 119),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4344⟩,⟨⟨(R u1 Z823 1),Z5471,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6500 u88 88),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3470,(R Z7712 u88 88),Z3470,Z3470⟩,(R Z4841 u100 100)⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z5687 u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2441,(R (R Z6751 u68 68) u75 75),Z2441,Z2441⟩,Z3741,(R (R (R Z5131 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5258,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z1672 1),(R Z5968 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2951 121),(R Z6985 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨(R u78 Z473 78),(R Z5371 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u104 Z1961 104),(R (R Z6232 u75 75) u119 119),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3317,(R (R (R Z7247 u75 75) u88 88) u119 119),Z3317,Z3317⟩,(R Z4510 u100 100)⟩,⟨⟨Z932,(R (R Z5594 u100 100) u117 117),Z932,Z932⟩,⟨Z2304,(R (R Z6568 u28 28) u119 119),Z2304,Z2304⟩,Z3563,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z1353,(R Z5713 u117 117),Z1353,Z1353⟩,⟨(R u121 Z2535 121),(R (R Z6784 u68 68) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3801,(R (R Z5152 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5186 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1445 u84 84),Z5766,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u116 Z2649 116),(R (R Z6831 u68 68) u88 88),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3864⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5292,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1744,(R (R Z6028 u68 68) u119 119),Z1744,Z1744⟩,⟨Z3018,(R Z7074 u80 80),Z3018,Z3018⟩,Z4228⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5417 u90 90),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z6322 u80 80),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3373,(R (R Z7436 u80 80) u88 88),Z3373,Z3373⟩,Z4687⟩,⟨⟨Z1080,Z5631,Z1080,Z1080⟩,⟨(R u62 Z2351 62),(R Z6672 u119 119),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3642,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5209,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1557 29),(R Z5824 u117 117),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2743 u61 61),Z6889,(R Z2743 u61 61),(R Z2743 u61 61)⟩,(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u7 Z335 7),(R Z5317 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u107 Z1805 107),Z6124,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7118 u28 28) u88 88),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R Z4276 u90 90)⟩,⟨⟨(R u71 Z746 71),Z5454,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2159 u44 44),Z6438,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3425,(R (R Z7596 u28 28) u119 119),Z3425,Z3425⟩,(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),(R Z5661 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z6731 u68 68) u75 75),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3706,(R (R Z5116 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5242,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1606,(R Z5894 u80 80),Z1606,Z1606⟩,⟨(R Z2849 u56 56),(R Z6931 u119 119),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u65 Z418 65),(R (R Z5355 u90 90) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1922 u117 117),(R (R Z6192 u75 75) u88 88),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3211,Z7160,Z3211,Z3211⟩,(R Z4422 u100 100)⟩,⟨⟨(R u65 Z853 65),Z5487,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6512 u88 88),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3491,(R Z7738 u28 28),Z3491,Z3491⟩,Z4853⟩,⟨⟨(R u57 Z1239 57),(R (R Z5694 u100 100) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2454,(R (R Z6756 u68 68) u75 75),Z2454,Z2454⟩,Z3756,(R (R (R Z5136 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨Z247,Z5263,Z247,Z247⟩,⟨(R u65 Z1695 65),(R Z5980 u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2955 121),(R Z6995 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R Z490 u90 90),(R Z5376 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1977,(R Z6252 u88 88),Z1977,Z1977⟩,⟨Z3321,(R Z7265 u75 75),Z3321,Z3321⟩,Z4524⟩,⟨⟨Z943,Z5600,Z943,Z943⟩,⟨Z2313,Z6592,Z2313,Z2313⟩,Z3572,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R Z1364 u28 28),Z5726,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),(R (R Z6790 u68 68) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3809,(R (R Z5165 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5193 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1461 29),Z5772,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6841 u28 28) u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3874⟩,⟨⟨(R u71 Z321 71),Z5297,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1757,Z6068,Z1757,Z1757⟩,⟨(R u57 Z3029 57),(R (R Z7081 u80 80) u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4238 u117 117)⟩,⟨⟨(R u78 Z684 78),Z5438,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z2105 u43 43),(R Z6340 u80 80),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3382,(R (R Z7446 u28 28) u80 80),Z3382,Z3382⟩,Z4731⟩,⟨⟨(R u18 Z1089 18),Z5636,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u62 Z2362 62),(R (R Z6714 u68 68) u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3649,(R (R Z5089 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5214,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1585,Z5837,Z1585,Z1585⟩,⟨(R u62 Z2780 62),Z6895,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z3979 u20 20) u84 84)⟩,⟨⟨(R u7 Z340 7),(R (R Z5340 u90 90) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6136,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z7127 u88 88) u119 119),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩,(R Z4291 u90 90)⟩,⟨⟨Z777,Z5459,Z777,Z777⟩,⟨(R u108 Z2166 108),(R Z6456 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3434,(R Z7644 u28 28),Z3434,Z3434⟩,Z4778⟩,⟨⟨(R u7 Z1148 7),(R Z5666 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2415,(R (R Z6738 u28 28) u68 68),Z2415,Z2415⟩,Z3712,(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨Z156,(R Z5247 u100 100),Z156,Z156⟩,⟨Z1633,Z5942,Z1633,Z1633⟩,⟨(R u57 Z2940 57),(R Z6940 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R u65 Z431 65),(R (R Z5361 u90 90) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1930,(R Z6202 u75 75),Z1930,Z1930⟩,⟨Z3231,(R (R (R Z7192 u28 28) u75 75) u80 80),Z3231,Z3231⟩,(R Z4470 u100 100)⟩,⟨⟨(R u18 Z871 18),Z5498,(R u18 Z871 18),(R u18 Z871 18)⟩,⟨(R u108 Z2281 108),(R Z6534 u28 28),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3503,(R Z7748 u28 28),Z3503,Z3503⟩,Z4862⟩,⟨⟨(R u57 (R u29 Z1253 29) 57),(R Z5700 u100 100),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z6763 u68 68) u75 75) u119 119),(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,Z3762,(R (R Z5141 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z273 u14 14),Z5269,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u65 Z1704 65),(R (R Z5990 u28 28) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2960 121),Z7024,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R Z5391 u90 90),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨(R u7 Z1995 7),Z6268,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩,Z4551⟩,⟨⟨(R Z967 u84 84),(R Z5604 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2320 u61 61),Z6608,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3591,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨Z1389,Z5732,Z1389,Z1389⟩,⟨(R Z2581 u52 52),(R (R Z6808 u28 28) u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3833,(R (R Z5170 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5176 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1427,Z5742,Z1427,Z1427⟩,⟨Z2631,(R (R Z6817 u68 68) u119 119),Z2631,Z2631⟩,Z3854⟩,⟨⟨(R u78 Z293 78),Z5276,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1723,(R Z6002 u68 68),Z1723,Z1723⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7046 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4196⟩,⟨⟨Z551,(R Z5397 u90 90),Z551,Z551⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6304 u80 80),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3341,Z7364,Z3341,Z3341⟩,Z4587⟩,⟨⟨(R Z1072 u117 117),(R Z5613 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2339,Z6632,Z2339,Z2339⟩,Z3613,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5200 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5781,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2726,(R Z6850 u68 68),Z2726,Z2726⟩,Z3879⟩,⟨⟨(R u71 Z328 71),Z5305,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1762 u100 100),Z6080,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z3055 121),Z7100,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5444 u100 100),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6409 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3390,Z7571,Z3390,Z3390⟩,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R (R Z1127 u82 82) u118 118),(R Z5649 u117 117),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u126 Z2382 126),(R (R Z6720 u68 68) u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3663,(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5221,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1598,(R Z5848 u117 117),Z1598,Z1598⟩,⟨Z2836,(R Z6910 u75 75),Z2836,Z2836⟩,Z4022⟩,⟨⟨(R u1 Z392 1),(R Z5346 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1893,(R Z6168 u119 119),Z1893,Z1893⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7145,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,Z4319⟩,⟨⟨Z811,Z5466,Z811,Z811⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6492 u119 119),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3447,(R (R Z7694 u28 28) u88 88),Z3447,Z3447⟩,Z4831⟩,⟨⟨Z1184,(R Z5681 u100 100),Z1184,Z1184⟩,⟨Z2430,(R (R Z6747 u68 68) u119 119),Z2430,Z2430⟩,Z3737,(R (R (R Z5127 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5254 u100 100) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1663 1),(R (R Z5962 u68 68) u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6973,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R Z462 u14 14),(R Z5367 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u104 Z1952 104),(R Z6222 u75 75),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z7220 u75 75),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩,(R Z4494 u100 100)⟩,⟨⟨(R (R u18 Z887 18) u20 20),(R Z5590 u100 100),(R (R u18 Z887 18) u20 20),(R (R u18 Z887 18) u20 20)⟩,⟨Z2297,(R Z6558 u28 28),Z2297,Z2297⟩,Z3546,Z4892⟩,⟨⟨(R (R Z1311 u28 28) u30 30),Z5710,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),(R (R Z6780 u68 68) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780,(R (R Z5149 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5182 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5761,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u116 Z2642 116),(R Z6822 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3861⟩,⟨⟨(R u7 Z309 7),(R Z5288 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1734,(R Z6018 u68 68),Z1734,Z1734⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7065,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4216⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),(R Z5407 u90 90),(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z6312 u28 28) u80 80),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3355,(R Z7416 u80 80),Z3355,Z3355⟩,Z4643⟩,⟨⟨Z1076,Z5626,Z1076,Z1076⟩,⟨Z2346,(R Z6652 u119 119),Z2346,Z2346⟩,Z3619,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5204 u90 90) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨Z2738,(R Z6863 u68 68),Z2738,Z2738⟩,Z3885⟩,⟨⟨(R u71 Z332 71),Z5312,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1787 u43 43),(R Z6110 u80 80),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z3059 121),(R Z7107 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4272 u90 90)⟩,⟨⟨(R u78 Z703 78),(R (R Z5450 u100 100) u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z2141,Z6420,Z2141,Z2141⟩,⟨Z3417,(R Z7590 u28 28),Z3417,Z3417⟩,(R (R Z4762 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z5657 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6725 u68 68),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3675,(R (R Z5100 u20 20) u84 84)⟩⟩,⟨⟨⟨Z88,Z5239,Z88,Z88⟩,⟨(R Z1603 u93 93),(R Z5864 u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2842,Z6923,Z2842,Z2842⟩,Z4042⟩,⟨⟨(R u1 Z402 1),(R Z5351 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1919,(R Z6184 u75 75),Z1919,Z1919⟩,⟨(R u126 Z3206 126),Z7152,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4347⟩,⟨⟨(R u1 Z828 1),Z5481,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6502 u88 88),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3471,(R Z7733 u28 28),Z3471,Z3471⟩,(R Z4842 u100 100)⟩,⟨⟨(R Z1206 u56 56),(R (R Z5689 u100 100) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2444 107),(R (R Z6752 u68 68) u75 75),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3749,(R (R (R Z5132 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5260,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1689 65),(R (R Z5970 u68 68) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2952 121),(R Z6992 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4163 u20 20) u84 84)⟩,⟨⟨(R u78 Z477 78),(R Z5372 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u104 Z1963 104),(R Z6236 u80 80),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3318,(R (R Z7248 u28 28) u75 75),Z3318,Z3318⟩,Z4514⟩,⟨⟨(R Z938 u20 20),(R Z5596 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2306,Z6572,Z2306,Z2306⟩,Z3564,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z1358,Z5715,Z1358,Z1358⟩,⟨(R u121 Z2541 121),(R (R Z6785 u68 68) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3803,(R (R (R Z5153 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5767,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2665 u119 119),(R (R Z6833 u68 68) u88 88),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3866⟩,⟨⟨(R u71 Z318 71),Z5293,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1746,(R Z6044 u80 80),Z1746,Z1746⟩,⟨(R u57 Z3019 57),(R Z7075 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4230⟩,⟨⟨(R u78 Z632 78),(R Z5431 u100 100),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z6324 u80 80),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3375,(R (R Z7437 u80 80) u88 88),Z3375,Z3375⟩,Z4691⟩,⟨⟨(R u18 Z1082 18),Z5632,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u62 Z2354 62),(R Z6706 u119 119),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3644,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5210 u100 100),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1560,Z5831,Z1560,Z1560⟩,⟨(R Z2744 u61 61),(R Z6891 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3931⟩,⟨⟨(R u7 Z336 7),(R Z5320 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1814 u100 100),(R Z6126 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7120 u88 88),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4283 u90 90)⟩,⟨⟨(R u71 Z751 71),Z5456,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2161,Z6440,Z2161,Z2161⟩,⟨Z3427,Z7598,Z3427,Z3427⟩,(R (R Z4767 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z5662 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2401,(R (R Z6733 u68 68) u80 80),Z2401,Z2401⟩,Z3707,(R (R Z5117 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5243 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1614,Z5902,Z1614,Z1614⟩,⟨(R Z2850 u56 56),(R Z6933 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u65 Z421 65),(R (R Z5356 u90 90) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1923 u117 117),(R (R Z6194 u28 28) u75 75),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3228,(R Z7162 u119 119),Z3228,Z3228⟩,Z4439⟩,⟨⟨(R u65 Z854 65),Z5488,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6522 u88 88),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3493,(R Z7741 u28 28),Z3493,Z3493⟩,(R Z4855 u117 117)⟩,⟨⟨(R u57 (R u29 Z1242 29) 57),(R Z5696 u100 100),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2458,(R (R Z6757 u68 68) u75 75),Z2458,Z2458⟩,Z3757,(R (R (R Z5137 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z5264 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u65 Z1698 65),(R Z5984 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2957 121),Z7002,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4173 u20 20) u84 84) u117 117)⟩,⟨⟨Z496,(R Z5380 u90 90),Z496,Z496⟩,⟨(R u7 Z1990 7),(R Z6256 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3322,(R Z7269 u75 75),Z3322,Z3322⟩,Z4528⟩,⟨⟨Z958,Z5601,Z958,Z958⟩,⟨(R Z2316 u61 61),(R Z6600 u119 119),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3574,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R Z1365 u28 28),(R Z5728 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2556 u117 117),(R (R (R Z6792 u68 68) u80 80) u119 119),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3823,(R (R Z5166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5195 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1464 29),Z5773,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z6842 u28 28) u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3875⟩,⟨⟨(R u71 Z324 71),Z5298,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1758,Z6070,Z1758,Z1758⟩,⟨(R u57 Z3031 57),Z7095,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u78 Z686 78),(R Z5439 u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6346 u80 80) u119 119),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3384,(R (R Z7450 u28 28) u80 80),Z3384,Z3384⟩,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z1110,(R Z5639 u117 117),Z1110,Z1110⟩,⟨(R u62 Z2365 62),(R Z6715 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3651,(R (R (R Z5090 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5215,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1586,Z5838,Z1586,Z1586⟩,⟨(R u62 Z2781 62),(R Z6900 u119 119),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3986 u90 90)⟩,⟨⟨(R u7 Z342 7),(R Z5341 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z6138,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z7129 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z5460 u117 117),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R u108 Z2175 108),Z6460,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3441,(R Z7646 u28 28),Z3441,Z3441⟩,(R Z4793 u90 90)⟩,⟨⟨(R u7 Z1149 7),(R Z5667 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z6740 u68 68),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,Z3713,(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5248 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5954 u68 68),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2941 57),(R Z6961 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨(R Z436 u75 75),(R (R Z5362 u90 90) u100 100),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1931,(R Z6204 u75 75),Z1931,Z1931⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7194 u75 75) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4472 u100 100)⟩,⟨⟨(R u18 Z873 18),Z5501,(R u18 Z873 18),(R u18 Z873 18)⟩,⟨(R u108 Z2284 108),(R Z6536 u28 28),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3505,(R Z7751 u28 28),Z3505,Z3505⟩,Z4877⟩,⟨⟨(R u57 (R u29 Z1254 29) 57),(R (R Z5703 u100 100) u117 117),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R Z6764 u68 68) u80 80),(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,Z3763,(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z5270,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1706,(R (R Z5992 u28 28) u68 68),Z1706,Z1706⟩,⟨(R u121 Z2961 121),(R Z7026 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨(R (R Z519 u15 15) u43 43),(R Z5392 u90 90),(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,⟨(R u7 Z1996 7),Z6272,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3327,Z7337,Z3327,Z3327⟩,Z4559⟩,⟨⟨(R Z968 u84 84),Z5606,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2321 u61 61),Z6618,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3593,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨(R Z1390 u75 75),(R Z5734 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u116 Z2589 116),(R Z6809 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3835,(R (R Z5171 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22478 ok22478)
