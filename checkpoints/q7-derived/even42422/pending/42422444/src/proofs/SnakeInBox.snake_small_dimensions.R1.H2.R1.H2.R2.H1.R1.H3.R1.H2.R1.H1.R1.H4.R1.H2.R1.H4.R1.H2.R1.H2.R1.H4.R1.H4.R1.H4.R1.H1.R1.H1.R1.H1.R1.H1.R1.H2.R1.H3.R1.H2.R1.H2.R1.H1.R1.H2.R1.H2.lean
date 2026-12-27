import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s29520 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116978477548650524) (lf 155653) (lf 155653)) (node (lf 103915460059277) (lf 9150503897146556252218) (lf 103915460059277) (lf 103915460059277)) (node (lf 14497120404) (lf 855780695350951944) (lf 14497120404) (lf 14497120404)) (node (lf 3162395) (lf 1044953873557159998) (lf 3162395) (lf 3162395))) (node (node (lf 139275) (lf 7114244136) (lf 139275) (lf 139275)) (node (lf 1531963) (lf 1026930673317609544) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 7453223277486374420500) (lf 7181475939) (lf 7181475939)) (lf 3162443)) (node (node (lf 972878685320429704) (lf 1035922479141044268) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 15235342531) (lf 1130522262853320712) (lf 15235342531) (lf 15235342531)) (node (lf 7315693645) (lf 8781559990880253329434) (lf 7315693645) (lf 7315693645)) (lf 3359103)) (node (node (lf 11208532131) (lf 8264979114614571089974) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035209) (lf 138001998282822) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303956185273) (lf 1044939578295173158) (lf 141303956185273) (lf 141303956185273)) (lf 774704901304713244))) (node (node (node (lf 2483101701) (lf 1026915279751708712) (lf 2483101701) (lf 2483101701)) (node (lf 1564849) (lf 900825484362317888) (lf 1564849) (lf 1564849)) (node (lf 16711950553) (lf 8781559980984648679432) (lf 16711950553) (lf 16711950553)) (lf 3227943)) (node (node (lf 12013707411) (lf 918828887084269612) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 1008918473831350348) (lf 12953559213) (lf 12953559213)) (node (lf 130307497681093) (lf 127557308678164) (lf 130307497681093) (lf 130307497681093)) (lf 3490139)) (node (node (lf 1286173) (lf 1008906378532012084) (lf 1286173) (lf 1286173)) (node (lf 112713432342661) (lf 1130514567077117972) (lf 112713432342661) (lf 112713432342661)) (node (lf 24696963180) (lf 7453376406470775062560) (lf 24696963180) (lf 24696963180)) (lf 94563771711499)) (node (node (lf 55528088969221) (lf 900819987072614454) (lf 55528088969221) (lf 55528088969221)) (node (lf 13691871426) (lf 1130512370872401982) (lf 13691871426) (lf 13691871426)) (node (lf 2105533) (lf 108864000622662) (lf 2105533) (lf 2105533)) (lf 85769020932124))) (node (node (node (lf 13221666949) (lf 918834384642424872) (lf 13221666949) (lf 13221666949)) (node (lf 12282388643) (lf 1035933474257289280) (lf 12282388643) (lf 12282388643)) (node (lf 6241869901) (lf 7969660049559096819724) (lf 6241869901) (lf 6241869901)) (lf 3522861)) (node (node (lf 10537312389) (lf 9150404810258172526636) (lf 10537312389) (lf 10537312389)) (node (lf 105565935583414) (lf 126450951569494) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407277777063) (lf 1071953478404653078) (lf 131407277777063) (lf 131407277777063)) (lf 3391851)) (node (node (lf 103914386186381) (lf 1008916274136809524) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687883331) (lf 138001058578458) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023603) (lf 972874287541846052) (lf 2023603) (lf 2023603)) (lf 1116994970222805003)) (node (node (lf 15503515811) (lf 100062672371766) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 5460866824533992112136) (lf 130305886822541) (lf 130305886822541)) (node (lf 3293443) (lf 1071965574777389126) (lf 3293443) (lf 3293443)) (lf 837755299711893532))) (node (node (node (lf 221195) (lf 1026926274868150312) (lf 221195) (lf 221195)) (node (lf 101717107957927) (lf 8265060189303468556360) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 114361021595660) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 12416376969) (lf 8486403088396713525292) (lf 12416376969) (lf 12416376969)) (node (lf 9445602264933595545760) (lf 1117019159479009382) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355080077512) (lf 828753601236353050) (lf 136355080077512) (lf 136355080077512)) (lf 3375481)) (node (node (lf 253975) (lf 125351037190196) (lf 253975) (lf 253975)) (node (lf 1477229061188648968) (lf 138000521805862) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 974935) (lf 882802295128490022) (lf 974935) (lf 974935)) (lf 123152416636939)) (node (node (lf 102815948431523) (lf 864793389076840506) (lf 102815948431523) (lf 102815948431523)) (node (lf 15034097868) (lf 936831194992132104) (lf 15034097868) (lf 15034097868)) (node (lf 3162383) (lf 972888582535184458) (lf 3162383) (lf 3162383)) (lf 918820091662532636)))) (node (node (node (node (lf 548899) (lf 9150593952646429409308) (lf 548899) (lf 548899)) (node (lf 103915728511117) (lf 102261695627322) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839052823) (lf 114361021562888) (lf 5839052823) (lf 5839052823)) (node (lf 3293467) (lf 127557309071428) (lf 3293467) (lf 3293467))) (node (node (lf 1140957193) (lf 126450683035688) (lf 1140957193) (lf 1140957193)) (node (lf 1414164371814629402) (lf 1008918473160179788) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789603) (lf 7453250299084138692628) (lf 15369789603) (lf 15369789603)) (lf 3293515)) (node (node (lf 50031738724379) (lf 1008900881645305900) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 1130488178260787212) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 828753601639006240) (lf 15906676909) (lf 15906676909)) (lf 3473791)) (node (node (lf 12013854883) (lf 9150422830154240180278) (lf 12013854883) (lf 12013854883)) (node (lf 8560262142083443769480) (lf 16846028976) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1153058410315186360) (lf 936859784308146214) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 774704903854850076))) (node (node (node (lf 4630618117) (lf 105557411659816) (lf 4630618117) (lf 4630618117)) (node (lf 1958059) (lf 8486403099391829803072) (lf 1958059) (lf 1958059)) (node (lf 2040025) (lf 5534689831825006821388) (lf 2040025) (lf 2040025)) (lf 3424553)) (node (node (lf 14161240211) (lf 1026915279751774252) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244535) (lf 123151745499222) (lf 35738356244535) (lf 35738356244535)) (node (lf 1062977070778040516) (lf 7453223278585886048278) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490145)) (node (node (lf 15944730714125) (lf 900822184887795764) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758931077) (lf 1130491477466808342) (lf 13758931077) (lf 13758931077)) (node (lf 974965) (lf 127557308776480) (lf 974965) (lf 974965)) (lf 100059182432267)) (node (node (lf 125905692565667) (lf 900819988146356278) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 138004280098878) (lf 42336231399437) (lf 42336231399437)) (node (lf 974911) (lf 15570763952) (lf 974911) (lf 974911)) (lf 7379517370382741323804))) (node (node (node (lf 319495) (lf 1026920777309929512) (lf 319495) (lf 319495)) (node (lf 837769598262853778) (lf 1026926274868363328) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241755165) (lf 7453160222693544607756) (lf 6241755165) (lf 6241755165)) (lf 3473717)) (node (node (lf 10256777044238822162438) (lf 7379562415175108132908) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028256) (lf 1035951066443415642) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394278) (lf 7305766419586253045782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539307)) (node (node (lf 846764701413228692) (lf 112156226453556) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98531217821735768159698950) (lf 1130534358689366042) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 114361558663204) (lf 1859795) (lf 1859795)) (lf 105560230330379)) (node (node (lf 162730472685604) (lf 1035927976699183158) (lf 162730472685604) (lf 162730472685604)) (node (lf 1062962225558880396) (lf 7453115184498247565320) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3383707) (lf 1071967773800644682) (lf 3383707) (lf 3383707)) (lf 864776896133988380))) (node (node (node (lf 42334217805837) (lf 109956934729768) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 1008916274136924232) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555800609) (lf 1071957875780075532) (lf 53332555800609) (lf 53332555800609)) (lf 3506497)) (node (node (lf 14563942549) (lf 8265060173910305767468) (lf 14563942549) (lf 14563942549)) (node (lf 1597507) (lf 138004682154094) (lf 1597507) (lf 1597507)) (node (lf 13355938164705535475786) (lf 101166882177050) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3473785)) (node (node (lf 53330676293649) (lf 1026943867054456884) (lf 53330676293649) (lf 53330676293649)) (node (lf 119311039013063) (lf 1071947978631921702) (lf 119311039013063) (lf 119311039013063)) (node (lf 16712130791) (lf 972874287676063782) (lf 16712130791) (lf 16712130791)) (lf 774704900767809564)) (node (node (lf 24741897609229) (lf 864793390150582330) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 936833394015420424) (lf 5839151171) (lf 5839151171)) (node (lf 3293455) (lf 130855843856494) (lf 3293455) (lf 3293455)) (lf 8486421093999130017820)))) (node (node (node (node (lf 1597573) (lf 1116978477548781596) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 1035930175722438714) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 909828288926007304) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 1044953874094030918) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 1035951066443415592) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 1117004865827684428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 59930162520101) (lf 909828289731313684) (lf 59930162520101) (lf 59930162520101)) (lf 3490125)) (node (node (lf 85232590957989897477251082) (lf 9150611975841031946284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11953940559313576148996) (lf 1130507969470382092) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960551) (lf 101166882226208) (lf 7449960551) (lf 7449960551)) (lf 1116978477548142603)) (node (node (lf 8338730055520019054755) (lf 864791190053584950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 138004682637422) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056379) (lf 127555161374762) (lf 2056379) (lf 2056379)) (lf 819740897712701468))) (node (node (node (lf 9463472261) (lf 6040223784) (lf 9463472261) (lf 9463472261)) (node (lf 12953460909) (lf 918839883140268096) (lf 12953460909) (lf 12953460909)) (node (lf 16711885001) (lf 6272559594774731063308) (lf 16711885001) (lf 16711885001)) (lf 3244331)) (node (node (lf 29139004465157) (lf 7379517379178834346028) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362592287) (lf 136347495645270) (lf 4362592287) (lf 4362592287)) (node (lf 1062977070777794724) (lf 936839992024809494) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424613)) (node (node (lf 51129505521685) (lf 105559156588596) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630279) (lf 138001058545686) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 7453232293481722200100) (lf 974899) (lf 974899)) (lf 125351036878859)) (node (node (lf 125355399856260) (lf 8265060179407863906358) (lf 125355399856260) (lf 125355399856260)) (node (lf 100344827939107644646129676) (lf 1130534361642156102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17249018049) (lf 127556100948030) (lf 17249018049) (lf 17249018049)) (lf 8264961085922410414108))) (node (node (node (lf 9740061023700435124228) (lf 864793387331960872) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11363716796102272647188) (lf 8412724209487914467392) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 794715) (lf 7453178237092054122508) (lf 794715) (lf 794715)) (lf 3424567)) (node (node (lf 12215050386) (lf 8412580083304722071596) (lf 12215050386) (lf 12215050386)) (node (lf 141300197744817) (lf 1117018059967332442) (lf 141300197744817) (lf 141300197744817)) (node (lf 9076870067985174806694) (lf 1044939577221431318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441009)) (node (node (lf 2214846491) (lf 1117004865827602484) (lf 2214846491) (lf 2214846491)) (node (lf 15436677319) (lf 1130511269347491872) (lf 15436677319) (lf 15436677319)) (node (lf 991349) (lf 7453367401470543560740) (lf 991349) (lf 991349)) (lf 126450683002891)) (node (node (lf 1400875) (lf 8486511180285328752694) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 7305577260705321746440) (lf 7449731147) (lf 7449731147)) (node (lf 3260681) (lf 909831590682116158) (lf 3260681) (lf 3260681)) (lf 864776897476165660))) (node (node (node (lf 112710479093893) (lf 112156226453544) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076626847213796245654) (lf 1117002666804428872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 141302345375905) (lf 936859782563315724) (lf 141302345375905) (lf 141302345375905)) (lf 3227973)) (node (node (lf 12416458889) (lf 94564040491052) (lf 12416458889) (lf 12416458889)) (node (lf 5570650179) (lf 1130496974085505032) (lf 5570650179) (lf 5570650179)) (node (lf 1941613) (lf 114361558581274) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 15100813469) (lf 1035953265466703924) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147913) (lf 1130507971483648042) (lf 128106595147913) (lf 128106595147913)) (node (lf 2039929) (lf 891813892429758502) (lf 2039929) (lf 2039929)) (lf 918820090991149084)) (node (node (lf 1351139264859291660) (lf 900822186095870010) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14564352197) (lf 936838891573641224) (lf 14564352197) (lf 14564352197)) (node (lf 3227925) (lf 7453376422963449479230) (lf 3227925) (lf 3227925)) (lf 1008892084881113116)))) (node (node (node (node (lf 106663500726404) (lf 918828887084204072) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709974640019669132) (lf 1026922976736215098) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549304248956297302) (lf 1044939576281907208) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3195173)) (node (node (lf 3422773267) (lf 1117018059967332392) (lf 3422773267) (lf 3422773267)) (node (lf 9224227823600260169882) (lf 112157300310092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13134604253569890156580) (lf 936856484565254164) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342681)) (node (node (lf 10470252690) (lf 900819985864507444) (lf 10470252690) (lf 10470252690)) (node (lf 125907840311491) (lf 1130488178797658132) (lf 125907840311491) (lf 125907840311491)) (node (lf 909391) (lf 7453340377673756033056) (lf 909391) (lf 909391)) (lf 136347495235595)) (node (node (lf 24741763391493) (lf 864791191127326774) (lf 24741763391493) (lf 24741763391493)) (node (lf 99740291233317385788735498) (lf 138003206307928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105595) (lf 7453367404769078444074) (lf 2105595) (lf 2105595)) (lf 85767678754844))) (node (node (node (lf 10000375941) (lf 136347495333928) (lf 10000375941) (lf 10000375941)) (node (lf 3959857203) (lf 9150503900445091135552) (lf 3959857203) (lf 3959857203)) (node (lf 6107586635) (lf 7231790286609372577804) (lf 6107586635) (lf 6107586635)) (lf 3391789)) (node (node (lf 10537312403) (lf 8264961094718503436332) (lf 10537312403) (lf 10537312403)) (node (lf 106115691405495) (lf 1117015860944044118) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400242012121219142) (lf 909823891819020310) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408231)) (node (node (lf 10478164982626875768844) (lf 1116998268757737524) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 56630151028807) (lf 1130493676758532122) (lf 56630151028807) (lf 56630151028807)) (node (lf 13651122103079349665842) (lf 882802294994272292) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1116992771199516683)) (node (node (lf 10846928731713944436742) (lf 100061598629942) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 114912724082829) (lf 130855843307630) (lf 114912724082829) (lf 114912724082829)) (node (lf 3195139) (lf 909835988191756358) (lf 3195139) (lf 3195139)) (lf 7379535384781250838556))) (node (node (node (lf 9740205152083120300038) (lf 102261695397928) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11437512784544503578662) (lf 9150611986836148224064) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107619407) (lf 828753600296828940) (lf 6107619407) (lf 6107619407)) (lf 3473723)) (node (node (lf 14563860629) (lf 900814489246040108) (lf 14563860629) (lf 14563860629)) (node (lf 141300197695665) (lf 1026943867457142880) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899593) (lf 972891878788366358) (lf 136904835899593) (lf 136904835899593)) (lf 3359091)) (node (node (lf 2080595991) (lf 126450683002932) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 138000521789476) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147495) (lf 972891879727890468) (lf 8121147495) (lf 8121147495)) (lf 125351037190155)) (node (node (lf 10994736881380184383498) (lf 1116992771199942710) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 123709085556937) (lf 6272568599774962565128) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195149) (lf 909835988728627270) (lf 3195149) (lf 3195149)) (lf 8265042150715703230492))) (node (node (node (lf 112160656171140) (lf 6040502312) (lf 112160656171140) (lf 112160656171140)) (node (lf 136902151184567) (lf 109958277054536) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589553824) (lf 7453178241490100633620) (lf 140752589553824) (lf 140752589553824)) (lf 3260743)) (node (node (lf 828750302433935496) (lf 94565114232876) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 14161584323) (lf 1130511267736879112) (lf 14161584323) (lf 14161584323)) (node (lf 7315742765) (lf 7453376403172240179226) (lf 7315742765) (lf 7315742765)) (lf 3441021)) (node (node (lf 1335331) (lf 7379535399074901999670) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 1130534359763107882) (lf 119310502109321) (lf 119310502109321)) (node (lf 206716307144792) (lf 127555698212902) (lf 206716307144792) (lf 206716307144792)) (lf 1026906483658653724)) (node (node (lf 103915728511147) (lf 900822187169611834) (lf 103915728511147) (lf 103915728511147)) (node (lf 14497235140) (lf 936839991085285384) (lf 14497235140) (lf 14497235140)) (node (lf 3227927) (lf 936859785918758974) (lf 3227927) (lf 3227927)) (lf 1008892084881145884))))) (node (node (node (node (node (lf 286725) (lf 8412724189696705167388) (lf 286725) (lf 286725)) (node (lf 103915728511141) (lf 102260621885498) (lf 103915728511141) (lf 103915728511141)) (node (lf 5973401671) (lf 882802293115224072) (lf 5973401671) (lf 5973401671)) (node (lf 3195163) (lf 1071984267414585406) (lf 3195163) (lf 3195163))) (node (node (lf 253969) (lf 136347495612456) (lf 253969) (lf 253969)) (node (lf 34638576050203) (lf 9150611991234194735176) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 792724803814735892) (lf 7181492323) (lf 7181492323)) (lf 3195211)) (node (node (lf 972878685320413320) (lf 94565114265644) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14161633475) (lf 138004279656456) (lf 14161633475) (lf 14161633475)) (node (lf 7315693613) (lf 792723705108398112) (lf 7315693613) (lf 7315693613)) (lf 3383707)) (node (node (lf 11476967587) (lf 8412553067204515938358) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906121) (lf 111062486523978) (lf 128107668906121) (lf 128107668906121)) (node (lf 141303956054201) (lf 936856485773213734) (lf 141303956054201) (lf 141303956054201)) (lf 6715389547731715719196))) (node (node (node (lf 4630585349) (lf 94565113888808) (lf 4630585349) (lf 4630585349)) (node (lf 1958065) (lf 900825484630753344) (lf 1958065) (lf 1958065)) (node (lf 1843417) (lf 972891877848842248) (lf 1843417) (lf 1843417)) (lf 3260711)) (node (node (lf 14161191059) (lf 94563771777068) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 9150593979034708475980) (lf 12953559197) (lf 12953559197)) (node (lf 130307766132933) (lf 7453178242589612261398) (lf 130307766132933) (lf 130307766132933)) (lf 3178845)) (node (node (lf 18143888236565) (lf 1026920777309929524) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369576645) (lf 138002669142036) (lf 15369576645) (lf 15369576645)) (node (lf 24696963180) (lf 936859783905493024) (lf 24696963180) (lf 24696963180)) (lf 1008900880973791243)) (node (node (lf 29140078338053) (lf 8265042165009354391606) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663170) (lf 909831586185822270) (lf 1663170) (lf 1663170)) (node (lf 1941693) (lf 111063023878218) (lf 1941693) (lf 1941693)) (lf 1116978477548339228))) (node (node (node (lf 13221798021) (lf 100061329932328) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 105560230510656) (lf 12282388627) (lf 12282388627)) (node (lf 6241869853) (lf 1044916486805815308) (lf 6241869853) (lf 6241869853)) (lf 3375413)) (node (node (lf 1237015) (lf 7379535393577343860780) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1117019159478976598) (lf 1581121) (lf 1581121)) (node (lf 135805324288167) (lf 909828289865531414) (lf 135805324288167) (lf 135805324288167)) (lf 3441003)) (node (node (lf 88521223348365) (lf 1026930672914726964) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 1130507970409906202) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056419) (lf 127555161325604) (lf 2056419) (lf 2056419)) (lf 105558888153099)) (node (node (lf 127005875298467) (lf 1116992771199778870) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062963875027697860) (lf 5534653800828964536328) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3318163) (lf 114362766721098) (lf 3318163) (lf 3318163)) (lf 9150422815860589019164))) (node (node (node (lf 352267) (lf 105560230330408) (lf 352267) (lf 352267)) (node (lf 105015777091751) (lf 8486421118188385828936) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321753) (lf 127555161128972) (lf 6510321753) (lf 6510321753)) (lf 3408193)) (node (node (lf 14563860617) (lf 900814490588217388) (lf 14563860617) (lf 14563860617)) (node (lf 9445602264933595480224) (lf 137999716098084) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 59930564976683) (lf 7453232287984164061210) (lf 59930564976683) (lf 59930564976683)) (lf 3408249)) (node (node (lf 516127) (lf 126450683035700) (lf 516127) (lf 516127)) (node (lf 114912455614661) (lf 138001058676774) (lf 114912455614661) (lf 114912455614661)) (node (lf 974903) (lf 891809494383247398) (lf 974903) (lf 974903)) (lf 1117015860944044043)) (node (node (lf 12550758563) (lf 8265006138411358617658) (lf 12550758563) (lf 12550758563)) (node (lf 15034097864) (lf 8781325793804024987656) (lf 15034097864) (lf 15034097864)) (node (lf 3211535) (lf 1071967774337515594) (lf 3211535) (lf 3211535)) (lf 918820091930968092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906484061798428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 1116994970223034426) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 972874285662797832) (lf 1777753) (lf 1777753)) (node (lf 3391773) (lf 1071971073677705284) (lf 3391773) (lf 3391773))) (node (node (lf 2214731789) (lf 7114276904) (lf 2214731789) (lf 2214731789)) (node (lf 1414164371814563866) (lf 1026932871938097228) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007363) (lf 909823891684802580) (lf 15504007363) (lf 15504007363)) (lf 3375437)) (node (node (lf 32437673615379) (lf 9150593961442522431532) (lf 32437673615379) (lf 32437673615379)) (node (lf 55530236715075) (lf 1130491476795719692) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906480301) (lf 7453232291282698944544) (lf 15906480301) (lf 15906480301)) (lf 3539327)) (node (node (lf 15235080355) (lf 7379562420672666271798) (lf 15235080355) (lf 15235080355)) (node (lf 8560262142083443753096) (lf 138003206242392) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1153058410315055288) (lf 972891879862108198) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 8264916049926136627228))) (node (node (node (lf 2483200005) (lf 109955995041832) (lf 2483200005) (lf 2483200005)) (node (lf 1564839) (lf 900825485704495168) (lf 1564839) (lf 1564839)) (node (lf 136904298930377) (lf 5903624713299868942348) (lf 136904298930377) (lf 136904298930377)) (lf 3457321)) (node (node (lf 7748434236364146507923) (lf 94565113954348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244511) (lf 125351037190230) (lf 35738356244511) (lf 35738356244511)) (node (lf 1062977070778040484) (lf 792724803948953622) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3514795)) (node (node (lf 51129237069845) (lf 102261695397940) (lf 51129237069845) (lf 51129237069845)) (node (lf 125907840311429) (lf 1130494776001740822) (lf 125907840311429) (lf 125907840311429)) (node (lf 958563) (lf 8781623044573571514400) (lf 958563) (lf 958563)) (lf 105557411659787)) (node (node (lf 125905692565637) (lf 9150485880549023481910) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132458639373) (lf 1130534361105285182) (lf 51132458639373) (lf 51132458639373)) (node (lf 909375) (lf 130854233178222) (lf 909375) (lf 909375)) (lf 7527091322972686172188))) (node (node (node (lf 581639) (lf 1035927976698888232) (lf 581639) (lf 581639)) (node (lf 29140480991253) (lf 1035933474257322048) (lf 29140480991253) (lf 29140480991253)) (node (lf 12839366271999406604316) (lf 6272586616372495335436) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3522869)) (node (node (lf 10256777044239291965446) (lf 864785692227010604) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 21475368992) (lf 123152416637018) (lf 21475368992) (lf 21475368992)) (node (lf 8781695141208057757862) (lf 7453340372176197894166) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3285391)) (node (node (lf 846764701413228684) (lf 1008918473160097844) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13423403202) (lf 1130496975696117792) (lf 13423403202) (lf 13423403202)) (node (lf 1859763) (lf 1071957877390688292) (lf 1859763) (lf 1859763)) (lf 112156226453515)) (node (node (lf 1333088032240467976) (lf 100062672404534) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1062963875027648652) (lf 5534689829625983565832) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3178761) (lf 118761215885400) (lf 3178761) (lf 3178761)) (lf 864776896402423836))) (node (node (node (lf 80999653353768227677749252) (lf 109957203165224) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010591510958326464662) (lf 1026930672914841672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401323098144) (lf 7453340366678639755276) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522881)) (node (node (lf 12416360585) (lf 8412634126500250615852) (lf 12416360585) (lf 12416360585)) (node (lf 4765294659) (lf 1130485978969063432) (lf 4765294659) (lf 4765294659)) (node (lf 13355938164705535475754) (lf 855780696558911514) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3506553)) (node (node (lf 10625612834976808796176) (lf 1035951066443415604) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128107132035271) (lf 1130534359494672422) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712130743) (lf 127555161341990) (lf 16712130743) (lf 16712130743)) (lf 85765396955164)) (node (node (lf 59926403964941) (lf 9150449853951027707962) (lf 59926403964941) (lf 59926403964941)) (node (lf 5839151123) (lf 7453205256490795139080) (lf 5839151123) (lf 5839151123)) (node (lf 3457297) (lf 130857454469230) (lf 3457297) (lf 3457297)) (lf 918820093004709916)))) (node (node (node (node (lf 1335443) (lf 819749693805658152) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 102261695660090) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526963769417) (lf 114361558433800) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211553) (lf 127557846040664) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 123152416636968) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 1008918473160212556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 55531981545509) (lf 114361558532116) (lf 55531981545509) (lf 55531981545509)) (lf 3178841)) (node (node (lf 85232590957989897410068490) (lf 1116987273641803820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11953940561512800755716) (lf 1130514566540247052) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909419) (lf 909823892490108960) (lf 909419) (lf 909419)) (lf 94560953106443)) (node (node (lf 1351717) (lf 8265006136212335362102) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 138001461477438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958557) (lf 909828291207708714) (lf 958557) (lf 958557)) (lf 864776894657495068))) (node (node (node (lf 10000343173) (lf 123151745187880) (lf 10000343173) (lf 10000343173)) (node (lf 12886352044) (lf 8265060184905422045248) (lf 12886352044) (lf 12886352044)) (node (lf 6241869907) (lf 792714907673067532) (lf 6241869907) (lf 6241869907)) (lf 3260715)) (node (node (lf 10182836931262867980292) (lf 7527091331768779194412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576148511) (lf 1026943867054456918) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 7453250300183650320406) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 51129505521677) (lf 1008911876090232884) (lf 51129505521677) (lf 51129505521677)) (node (lf 43435608825923) (lf 1130514567211335702) (lf 43435608825923) (lf 43435608825923)) (node (lf 811091) (lf 936839992964333604) (lf 811091) (lf 811091)) (lf 136347495333899)) (node (node (lf 125355869642884) (lf 8412634131997808754742) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601103884) (lf 138002669584458) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17248821441) (lf 891820490170613828) (lf 17248821441) (lf 17248821441)) (lf 8412535038512355262492))) (node (node (node (lf 9740205138888510980100) (lf 900822184887795752) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387172460461588500) (lf 1008911876761583680) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 794711) (lf 8781343810401557757964) (lf 794711) (lf 794711)) (lf 3359035)) (node (node (lf 10805764245) (lf 864785693569187884) (lf 10805764245) (lf 10805764245)) (node (lf 106115557171377) (lf 126450951569498) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835916005) (lf 936856484699471894) (lf 136904835916005) (lf 136904835916005)) (lf 3457393)) (node (node (lf 2214846487) (lf 6040502324) (lf 2214846487) (lf 2214846487)) (node (lf 15436669122) (lf 1130512368859136032) (lf 15436669122) (lf 15436669122)) (node (lf 958565) (lf 7453376408669798318116) (lf 958565) (lf 958565)) (lf 7114244107)) (node (node (lf 58827831877675) (lf 1008906379203444790) (lf 58827831877675) (lf 58827831877675)) (node (lf 647239) (lf 7453151213295266594824) (lf 647239) (lf 647239)) (node (lf 3293449) (lf 114361961480254) (lf 3293449) (lf 3293449)) (lf 7527172387765978988572))) (node (node (node (lf 112711552835717) (lf 1008918473160097832) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651826838) (lf 1008916274136957000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 140752589619408) (lf 8781559983183671934988) (lf 140752589619408) (lf 140752589619408)) (lf 3162439)) (node (node (lf 14563942537) (lf 1008900880974135340) (lf 14563942537) (lf 14563942537)) (node (lf 6644392003) (lf 138000521560072) (lf 6644392003) (lf 6644392003)) (node (lf 893035) (lf 7453340374375221149722) (lf 893035) (lf 893035)) (lf 3375485)) (node (node (lf 123708011454621) (lf 125351439925300) (lf 123708011454621) (lf 123708011454621)) (node (lf 119311039013061) (lf 1130512369530224682) (lf 119311039013061) (lf 119311039013061)) (node (lf 1693419988264583256) (lf 909828290939273254) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 85767678656540)) (node (node (lf 11068532857727317475340) (lf 8265042167208377647162) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14564352149) (lf 792724803009429512) (lf 14564352149) (lf 14564352149)) (node (lf 3277077) (lf 936857586895470654) (lf 3277077) (lf 3277077)) (lf 1035913683047989276)))) (node (node (node (node (lf 1089541) (lf 94563771711528) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 1035930175990972474) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1549304248486510664) (lf 936856483759947784) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3309861)) (node (node (lf 5570256915) (lf 819749693805723692) (lf 5570256915) (lf 5570256915)) (node (lf 12953559227) (lf 1117004865827717196) (lf 12953559227) (lf 12953559227)) (node (lf 107598678076771388835266596) (lf 936857584076898324) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359067)) (node (node (lf 12483526811) (lf 918834384642424884) (lf 12483526811) (lf 12483526811)) (node (lf 15369543875) (lf 1130491477332590612) (lf 15369543875) (lf 15369543875)) (node (lf 7449960551) (lf 936853186835628064) (lf 7449960551) (lf 7449960551)) (lf 94561490010123)) (node (node (lf 55528357437477) (lf 9150449851752004452406) (lf 55528357437477) (lf 55528357437477)) (node (lf 13691871426) (lf 130854232694894) (lf 13691871426) (lf 13691871426)) (node (lf 2056429) (lf 7453376411968333201450) (lf 2056429) (lf 2056429)) (lf 85767947190300))) (node (node (node (lf 11074117765) (lf 837769590141796392) (lf 11074117765) (lf 11074117765)) (node (lf 3557187603) (lf 105559156768832) (lf 3557187603) (lf 3557187603)) (node (lf 6107521051) (lf 7305577262904345001996) (lf 6107521051) (lf 6107521051)) (lf 3440941)) (node (node (lf 10537312389) (lf 8412535047308448284716) (lf 10537312389) (lf 10537312389)) (node (lf 12953575611) (lf 1035953265466703958) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219110) (lf 114361021677590) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424615)) (node (node (lf 88521223397525) (lf 918844280247222324) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630687899719) (lf 1130494776270176282) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056439) (lf 891809494249029668) (lf 2056439) (lf 2056439)) (lf 102260353220619)) (node (node (lf 10847144904496058220550) (lf 1008906378532274230) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306155323589) (lf 138004682899566) (lf 130306155323589) (lf 130306155323589)) (node (lf 3227907) (lf 114362498285638) (lf 3227907) (lf 3227907)) (lf 7527109337371195686940))) (node (node (node (lf 13490004101) (lf 918839882200645672) (lf 13490004101) (lf 13490004101)) (node (lf 11437512784544503578646) (lf 1116998268758081600) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 745559) (lf 7453232280287582666764) (lf 745559) (lf 745559)) (lf 3522875)) (node (node (lf 10805764233) (lf 900814489514475564) (lf 10805764233) (lf 10805764233)) (node (lf 141300197630113) (lf 1117015860944126048) (lf 141300197630113) (lf 141300197630113)) (node (lf 136355080093924) (lf 1044953870872805398) (lf 136355080093924) (lf 136355080093924)) (lf 3391859)) (node (node (lf 4228112411) (lf 7114244148) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 1130514568150859812) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147479) (lf 7453250308979743342630) (lf 8121147479) (lf 8121147479)) (lf 126450683035659)) (node (node (lf 10994736881380117200906) (lf 7379562422871689527354) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123159329734856) (lf 792716006916276232) (lf 123159329734856) (lf 123159329734856)) (node (lf 3244301) (lf 114362498351174) (lf 3244301) (lf 3244301)) (lf 8412616103305648078876))) (node (node (node (lf 112161729912964) (lf 123151745466408) (lf 112161729912964) (lf 112161729912964)) (node (lf 16711622839) (lf 1117002666804461640) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214162190496) (lf 7453205263087864905748) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3293511)) (node (node (lf 972865490509791368) (lf 1116987273641639980) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 15235326147) (lf 1130512367248523272) (lf 15235326147) (lf 15235326147)) (node (lf 893029) (lf 936859783502839834) (lf 893029) (lf 893029)) (lf 3473789)) (node (node (lf 2617548835) (lf 7527109351664846848054) (lf 2617548835) (lf 2617548835)) (node (lf 128106595131529) (lf 16845832368) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303956299961) (lf 1071957877524906022) (lf 141303956299961) (lf 141303956299961)) (lf 1035913683047612444)) (node (node (lf 97318390292621) (lf 918836584605384762) (lf 97318390292621) (lf 97318390292621)) (node (lf 14497235092) (lf 7453250292487068925960) (lf 14497235092) (lf 14497235092)) (node (lf 3277079) (lf 7969903271426765963326) (lf 3277079) (lf 3277079)) (lf 1026906483659063324))))) (node (node (node (node (node (lf 286739) (lf 8486511165991677591580) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 1008908577555529786) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401623) (lf 891809492369981448) (lf 5973401623) (lf 5973401623)) (node (lf 3244315) (lf 936857587298123844) (lf 3244315) (lf 3244315))) (node (node (lf 647185) (lf 123151745499176) (lf 647185) (lf 647185)) (node (lf 32439015923739) (lf 1035937872572366920) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 828753600833699860) (lf 15504023779) (lf 15504023779)) (lf 3244363)) (node (node (lf 1269787) (lf 1116987273641672748) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1130534357481406472) (lf 15235375299) (lf 15235375299)) (node (lf 7315497005) (lf 7453223284083444187168) (lf 7315497005) (lf 7315497005)) (lf 3408255)) (node (node (lf 12013838499) (lf 8486340043499488362550) (lf 12013838499) (lf 12013838499)) (node (lf 7969930299079227113608) (lf 138002266718282) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835801273) (lf 7453376409769309945894) (lf 136904835801273) (lf 136904835801273)) (lf 7379472334386467536924))) (node (node (node (lf 1409392645) (lf 1116987273641295912) (lf 1409392645) (lf 1409392645)) (node (lf 1400999) (lf 8265042170506912530496) (lf 1400999) (lf 1400999)) (node (lf 16711885001) (lf 127557308579848) (lf 16711885001) (lf 16711885001)) (lf 3309863)) (node (node (lf 10403111059) (lf 94564040212524) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 1026932872340865100) (lf 12684992669) (lf 12684992669)) (node (lf 128108474179749) (lf 7453205264187376533526) (lf 128108474179749) (lf 128108474179749)) (lf 3277149)) (node (node (lf 18143888236557) (lf 100062672109620) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490495621) (lf 1130534358286712852) (lf 13490495621) (lf 13490495621)) (node (lf 3014766) (lf 1044946174962384928) (lf 3014766) (lf 3014766)) (lf 1026915279751708683)) (node (node (lf 55528894341157) (lf 8412616117599299239990) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 1130514569895690302) (lf 1679437) (lf 1679437)) (node (lf 140754267504828) (lf 13960151216) (lf 140754267504828) (lf 140754267504828)) (lf 6863008536317934354460))) (node (node (node (lf 73735) (lf 100061598367784) (lf 73735) (lf 73735)) (node (lf 12550824099) (lf 1116998268757917760) (lf 12550824099) (lf 12550824099)) (node (lf 6510321741) (lf 8781316788803793485836) (lf 6510321741) (lf 6510321741)) (lf 3391797)) (node (node (lf 10256632915856606773254) (lf 7527109346167288709164) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 21475369022) (lf 136347495776342) (lf 21475369022) (lf 21475369022)) (node (lf 128108608413863) (lf 114361558548502) (lf 128108608413863) (lf 128108608413863)) (lf 3457387)) (node (node (lf 103914654638221) (lf 1035937872303685684) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 1130512368456482842) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056403) (lf 855785095276511268) (lf 2056403) (lf 2056403)) (lf 105559156588555)) (node (node (lf 126456052375714) (lf 1008906378532306998) (lf 126456052375714) (lf 126456052375714)) (node (lf 936861435992506508) (lf 792710509358055432) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3449251) (lf 972888581998313546) (lf 3449251) (lf 3449251)) (lf 7379562406379015110684))) (node (node (node (lf 614411) (lf 1116998268757737512) (lf 614411) (lf 614411)) (node (lf 135802505339063) (lf 918844282260521032) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321697) (lf 909828289194442764) (lf 6510321697) (lf 6510321697)) (lf 3440961)) (node (node (lf 10805747849) (lf 918828887755554860) (lf 10805747849) (lf 10805747849)) (node (lf 9445602264933327044768) (lf 16845766773) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61030076604459) (lf 936839992293244954) (lf 61030076604459) (lf 61030076604459)) (lf 3424633)) (node (node (lf 1318945) (lf 7114276916) (lf 1318945) (lf 1318945)) (node (lf 128106595147973) (lf 1130507971215212582) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798647) (lf 909823892892762150) (lf 7986798647) (lf 7986798647)) (lf 1117018059967332363)) (node (node (lf 102266125508770) (lf 8412580091001303466042) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728595) (lf 7305604282303086018568) (lf 1728595) (lf 1728595)) (node (lf 3244303) (lf 118761215950936) (lf 3244303) (lf 3244303)) (lf 8265060165114212745244)))) (node (node (node (node (lf 1204357) (lf 9150611967044938924060) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 1008908577555562554) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348809) (lf 127555161096200) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490077) (lf 972891882009591878) (lf 3490077) (lf 3490077))) (node (node (lf 2214731785) (lf 136347495645224) (lf 2214731785) (lf 2214731785)) (node (lf 1414162721943142426) (lf 1035940071327055948) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 114361021661204) (lf 15504007331) (lf 15504007331)) (lf 3391821)) (node (node (lf 85231410240267290920763402) (lf 8486529189186280128556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 1130496974353940492) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307430383788) (lf 936839992695898144) (lf 130307430383788) (lf 130307430383788)) (lf 85767678558219)) (node (node (lf 12013887651) (lf 7527136373262611120182) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 16846225584) (lf 1663051) (lf 1663051)) (node (lf 1121531562716496056) (lf 101166882308138) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 8412490002516081475612))) (node (node (node (lf 4630683653) (lf 112155286732840) (lf 4630683653) (lf 4630683653)) (node (lf 1958055) (lf 9150485886046581620800) (lf 1958055) (lf 1958055)) (node (lf 15101272265) (lf 6051198665889813790732) (lf 15101272265) (lf 15101272265)) (lf 3162411)) (node (node (lf 1220629) (lf 1116987273641361452) (lf 1220629) (lf 1220629)) (node (lf 4362592315) (lf 126450683035734) (lf 4362592315) (lf 4362592315)) (node (lf 1044961022799544484) (lf 828753600967917590) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375461)) (node (node (lf 51129237069837) (lf 900825483422728244) (lf 51129237069837) (lf 51129237069837)) (node (lf 15369543813) (lf 1130496975025029142) (lf 15369543813) (lf 15369543813)) (node (lf 958547) (lf 792724804888477732) (lf 958547) (lf 958547)) (lf 112155286732811)) (node (node (lf 94569074278532) (lf 918834385313693750) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249124504285601153092) (lf 1130534361507938372) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 210014640652350) (lf 909831590145245246) (lf 210014640652350) (lf 210014640652350)) (lf 819740899860201500))) (node (node (node (lf 1122313) (lf 100062672109608) (lf 1122313) (lf 1122313)) (node (lf 1387172460461703204) (lf 105560230543424) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510305367) (lf 828747003226963980) (lf 6510305367) (lf 6510305367)) (lf 3359031)) (node (node (lf 84023517546408279781031942) (lf 864785692495446060) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691421873) (lf 1117015860944044122) (lf 106115691421873) (lf 106115691421873)) (node (lf 9076843046387410583718) (lf 936853186164539414) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375473)) (node (node (lf 846763051944411276) (lf 1035940071326974004) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 126457260597442) (lf 138000521756704) (lf 126457260597442) (lf 126457260597442)) (node (lf 1728691) (lf 7453340379872779288612) (lf 1728691) (lf 1728691)) (lf 1117004865827602443)) (node (node (lf 162730472685576) (lf 1116992771199811638) (lf 162730472685576) (lf 162730472685576)) (node (lf 5302214727) (lf 792714907404632072) (lf 5302214727) (lf 5302214727)) (node (lf 3211529) (lf 15570960560) (lf 3211529) (lf 3211529)) (lf 8265006121918684200988))) (node (node (node (lf 81000833945388945089052676) (lf 109958276907048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651925158) (lf 1035937872303800392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345441489) (lf 7453367388276404027404) (lf 141302345441489) (lf 141302345441489)) (lf 3547567)) (node (node (lf 14563844233) (lf 918828889097732140) (lf 14563844233) (lf 14563844233)) (node (lf 5033730115) (lf 1130488177992351752) (lf 5033730115) (lf 5033730115)) (node (lf 13355938164705535279146) (lf 909823892087455770) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3539321)) (node (node (lf 10625756950164884652048) (lf 123152416636980) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912455614601) (lf 138000521838634) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781943) (lf 1071953479478394918) (lf 16577781943) (lf 16577781943)) (lf 819740897712603164)) (node (node (lf 1351104630041640972) (lf 7527172404258653405242) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1728707) (lf 936836692550352904) (lf 1728707) (lf 1728707)) (node (lf 3178773) (lf 7453367415764194721854) (lf 3178773) (lf 3178773)) (lf 9150503880653881835548)))) (node (node (node (node (lf 1597587) (lf 864785690750451752) (lf 1597587) (lf 1597587)) (node (lf 8707655931444491223180) (lf 1116994970223067194) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691900407449987498056) (lf 7453340364479616499720) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3244321) (lf 1071975472529522776) (lf 3244321) (lf 3244321))) (node (node (lf 1812111379) (lf 1035953265466703912) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 1026932871938129996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13134604257418382426180) (lf 7305766418486741418004) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3277145)) (node (node (lf 102814874558611) (lf 837769590141796404) (lf 102814874558611) (lf 102814874558611)) (node (lf 13490495683) (lf 127552745021452) (lf 13490495683) (lf 13490495683)) (node (lf 909415) (lf 114361021759520) (lf 909415) (lf 909415)) (lf 105557411561483)) (node (node (lf 29139809902627) (lf 8412580088802280210486) (lf 29139809902627) (lf 29139809902627)) (node (lf 99740291179273090748661770) (lf 138002266783818) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 893021) (lf 114361558712362) (lf 893021) (lf 893021)) (lf 900805692213329948))) (node (node (node (lf 11074084997) (lf 125351036878888) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 8412634137495366893632) (lf 1466419) (lf 1466419)) (node (lf 6241869899) (lf 828743704692031500) (lf 6241869899) (lf 6241869899)) (lf 3309867)) (node (node (lf 1243008891726479364) (lf 819749695953223724) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4228341815) (lf 1035951066443415638) (lf 4228341815) (lf 4228341815)) (node (lf 56631493189671) (lf 882802294054748182) (lf 56631493189671) (lf 56631493189671)) (lf 3539301)) (node (node (lf 51129237020685) (lf 1026926274868150324) (lf 51129237020685) (lf 51129237020685)) (node (lf 56629748359235) (lf 1130534358420930582) (lf 56629748359235) (lf 56629748359235)) (node (lf 811059) (lf 7453250307880231714852) (lf 811059) (lf 811059)) (lf 864791188308672523)) (node (node (lf 1368103) (lf 918834386655871030) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1130534361910591562) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303889002688) (lf 909834888680128580) (lf 141303889002688) (lf 141303889002688)) (lf 819740901202378780))) (node (node (node (lf 79791760605864921497911300) (lf 918836583665713192) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 794703) (lf 7453205258689818394636) (lf 794703) (lf 794703)) (lf 3391803)) (node (node (lf 10134659209) (lf 9150449846254446313516) (lf 10134659209) (lf 10134659209)) (node (lf 106115557105825) (lf 1117019159478976602) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608659657) (lf 1044943975268007958) (lf 128108608659657) (lf 128108608659657)) (lf 3482023)) (node (node (lf 4228128799) (lf 123151745466420) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 1130522264463933472) (lf 1646665) (lf 1646665)) (node (lf 958517) (lf 936857585150640164) (lf 958517) (lf 958517)) (lf 136347495612427)) (node (node (lf 10994520700901422022666) (lf 9150593966940080570422) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7449731143) (lf 936830095480487944) (lf 7449731143) (lf 7449731143)) (node (lf 3326217) (lf 114362364133444) (lf 3326217) (lf 3326217)) (lf 900805693153017884))) (node (node (node (lf 112711552966797) (lf 1035940071326973992) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653868811560468630) (lf 1026930672914874440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709555343520) (lf 7453160227091591118868) (lf 123709555343520) (lf 123709555343520)) (lf 3211591)) (node (node (lf 14564139169) (lf 1026915279752052780) (lf 14564139169) (lf 14564139169)) (node (lf 13356277955) (lf 138001058430984) (lf 13356277955) (lf 13356277955)) (node (lf 7315742821) (lf 7969849208440028119066) (lf 7315742821) (lf 7315742821)) (lf 3391869)) (node (node (lf 15101075617) (lf 1117018059967332404) (lf 15101075617) (lf 15101075617)) (node (lf 128107132035269) (lf 1130514568553513002) (lf 128107132035269) (lf 128107132035269)) (node (lf 206716307161204) (lf 114361558679590) (lf 206716307161204) (lf 206716307161204)) (lf 85767947091996)) (node (node (lf 1351139264859242508) (lf 8412616119798322495546) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14161584277) (lf 828753600028393480) (lf 14161584277) (lf 14161584277)) (node (lf 3162391) (lf 7969885257028256448574) (lf 3162391) (lf 3162391)) (lf 85769021210652)))) (node (node (node (node (lf 872488965) (lf 94564040146984) (lf 872488965) (lf 872488965)) (node (lf 1450155) (lf 1116994970223198266) (lf 1450155) (lf 1450155)) (node (lf 1549304248956297288) (lf 936857583271591944) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3162407)) (node (node (lf 10134659219) (lf 864785690750517292) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 8412724216084984234060) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418382180388) (lf 936859783100186644) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3440987)) (node (node (lf 102265051635858) (lf 100061329932340) (lf 102265051635858) (lf 102265051635858)) (node (lf 13758963909) (lf 1130496974890811412) (lf 13758963909) (lf 13758963909)) (node (lf 1958118) (lf 1044939577892519968) (lf 1958118) (lf 1958118)) (lf 819749693805658123)) (node (node (lf 29139809902597) (lf 7527172402059630149686) (lf 29139809902597) (lf 29139809902597)) (node (lf 13691871426) (lf 138004682702958) (lf 13691871426) (lf 13691871426)) (node (lf 2056381) (lf 936859784576581674) (lf 2056381) (lf 2056381)) (lf 1008892084880834588))) (node (node (node (lf 13221601413) (lf 864791188308672552) (lf 13221601413) (lf 13221601413)) (node (lf 3959873587) (lf 1008911876090413120) (lf 3959873587) (lf 3959873587)) (node (lf 12765561280206010400794) (lf 7453151215494289850380) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3457325)) (node (node (lf 1286293) (lf 8486322023603420708908) (lf 1286293) (lf 1286293)) (node (lf 12953575607) (lf 125351439925334) (lf 12953575607) (lf 12953575607)) (node (lf 13208400242012120989734) (lf 972874286602321942) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457383)) (node (node (lf 88521223397517) (lf 109956934729780) (lf 88521223397517) (lf 88521223397517)) (node (lf 47834057990211) (lf 1130496975293464602) (lf 47834057990211) (lf 47834057990211)) (node (lf 2023651) (lf 909823892758544420) (lf 2023651) (lf 2023651)) (lf 102260621656075)) (node (node (lf 88859811120682653817520134) (lf 1026920777310191670) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724033677) (lf 138004280311896) (lf 114912724033677) (lf 114912724033677)) (node (lf 3252619) (lf 972886382975057990) (lf 3252619) (lf 3252619)) (lf 837755298638151708))) (node (node (node (lf 13422895236) (lf 105558888153128) (lf 13422895236) (lf 13422895236)) (node (lf 11437512780695877238806) (lf 918844280918343752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745551) (lf 7453250294686092181516) (lf 745551) (lf 745551)) (lf 3244351)) (node (node (lf 12416458903) (lf 8265042159511796252716) (lf 12416458903) (lf 12416458903)) (node (lf 7121298999747529801888) (lf 1035953265735155812) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108541542600) (lf 7453205266386399789082) (lf 128108541542600) (lf 128108541542600)) (lf 3424627)) (node (node (lf 253979) (lf 136347495612468) (lf 253979) (lf 253979)) (node (lf 48933166948361) (lf 1130534359360454692) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147447) (lf 936842192121839654) (lf 8121147447) (lf 8121147447)) (lf 7114276875)) (node (node (lf 11611234467) (lf 7527136375461634375738) (lf 11611234467) (lf 11611234467)) (node (lf 123159329734856) (lf 7010438362724686807048) (lf 123159329734856) (lf 123159329734856)) (node (lf 3260685) (lf 972886383511928902) (lf 3260685) (lf 3260685)) (lf 8486403079600620503068))) (node (node (node (lf 112161730035853) (lf 125351037157416) (lf 112161730035853) (lf 112161730035853)) (node (lf 16711688377) (lf 8412724213885960978504) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 936836693355659284) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 972878685320429716) (lf 1008900880974168108) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 13624729795) (lf 1130514566271811592) (lf 13624729795) (lf 13624729795)) (node (lf 893005) (lf 7969903251635556663322) (lf 893005) (lf 893005)) (lf 3506557)) (node (node (lf 2885984291) (lf 837769592020877366) (lf 2885984291) (lf 2885984291)) (node (lf 128107668971721) (lf 138001461411902) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905775456441) (lf 7453340380972290916390) (lf 136905775456441) (lf 136905775456441)) (lf 85769020833820)) (node (node (lf 130304007577771) (lf 8265060181606887161914) (lf 130304007577771) (lf 130304007577771)) (node (lf 118761350267028) (lf 936842190108573704) (lf 118761350267028) (lf 118761350267028)) (node (lf 3293463) (lf 8781560010671462629438) (lf 3293463) (lf 3293463)) (lf 1035913683048022044))))) (node (node (node (node (node (lf 548883) (lf 1008892085552283676) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 1035930175722405946) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 909823890879496200) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277083) (lf 972891881875374148) (lf 3277083) (lf 3277083))) (node (node (lf 9961593097067841011718) (lf 125351037190184) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1414164371814629418) (lf 112156226535500) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789635) (lf 7453232284685629177876) (lf 15369789635) (lf 15369789635)) (lf 3260747)) (node (node (lf 32437673631771) (lf 8412724198492798189612) (lf 32437673631771) (lf 32437673631771)) (node (lf 8338874188302428700867) (lf 1130484879725854732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 936838893184253984) (lf 15906676941) (lf 15906676941)) (lf 3441023)) (node (node (lf 15235063971) (lf 837769593363054646) (lf 15235063971) (lf 15235063971)) (node (lf 8560262138234951729288) (lf 13960085621) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1153058410315186392) (lf 936857585284857894) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 7527046286976412385308))) (node (node (node (lf 2483134469) (lf 100059182432296) (lf 2483134469) (lf 2483134469)) (node (lf 1564843) (lf 8412616123096857378880) (lf 1564843) (lf 1564843)) (node (lf 1777865) (lf 1071971069651173384) (lf 1777865) (lf 1777865)) (lf 3408169)) (node (node (lf 14161207443) (lf 1008900880973856812) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 1117004865827848268) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 792723704437309462) (lf 130307497435301) (lf 130307497435301)) (lf 3318163)) (node (node (lf 51129505521691) (lf 864793387331960884) (lf 51129505521691) (lf 51129505521691)) (node (lf 15369609413) (lf 1130488178931875862) (lf 15369609413) (lf 15369609413)) (node (lf 3014764) (lf 972891879459455008) (lf 3014764) (lf 3014764)) (lf 1116987273641295883)) (node (node (lf 88255274378863047984037892) (lf 8486403093894271664182) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132458688581) (lf 138002669486142) (lf 51132458688581) (lf 51132458688581)) (node (lf 974959) (lf 118759605272664) (lf 974959) (lf 974959)) (lf 7084369465202851627036))) (node (node (node (lf 188423) (lf 1008906378532012072) (lf 188423) (lf 188423)) (node (lf 12550824083) (lf 1008911876090445888) (lf 12550824083) (lf 12550824083)) (node (lf 6510321693) (lf 6272568601973985820684) (lf 6510321693) (lf 6510321693)) (lf 3424565)) (node (node (lf 10256777031044682629126) (lf 837764095804915756) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 175926223028256) (lf 1026943867054456922) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870068535266394310) (lf 972878684648833046) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506539)) (node (node (lf 720662262378037388) (lf 109958276907060) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768226848774) (lf 1130514567479771162) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056371) (lf 909828290805055524) (lf 2056371) (lf 2056371)) (lf 1008911876090232843)) (node (node (lf 22542605918217) (lf 1026920777310224438) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697804) (lf 7305541231908302716936) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3482023) (lf 127556906254410) (lf 3482023) (lf 3482023)) (lf 7527136358968959959068))) (node (node (node (lf 1155085) (lf 918844280247222312) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 109957203279944) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288929) (lf 114361558466572) (lf 6510288929) (lf 6510288929)) (lf 3473729)) (node (node (lf 12416458901) (lf 918828888023990316) (lf 12416458901) (lf 12416458901)) (node (lf 9445602263833815416992) (lf 138001460928574) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 58830516477995) (lf 7453250302382673575962) (lf 58830516477995) (lf 58830516477995)) (lf 3449251)) (node (node (lf 53330676293661) (lf 136347495645236) (lf 53330676293661) (lf 53330676293661)) (node (lf 110514274869385) (lf 1130514568285077542) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986667575) (lf 114361021808678) (lf 7986667575) (lf 7986667575)) (lf 136347495776267)) (node (node (lf 1417261) (lf 8486367067296275890234) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 7453178234893030866952) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 15570960568) (lf 3260687) (lf 3260687)) (lf 8412634117704157593628)))) (node (node (node (node (lf 1335429) (lf 1035913683316555804) (lf 1335429) (lf 1335429)) (node (lf 130303739076749) (lf 1026922976333479994) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 1071953477465128968) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522845) (lf 127557309087814) (lf 3522845) (lf 3522845))) (node (node (lf 1224996691971768328) (lf 1026943867054456872) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 105015911211163) (lf 112157300277324) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 127555161194516) (lf 1876069) (lf 1876069)) (lf 3457357)) (node (node (lf 85232590831888008332066826) (lf 1026915280154820652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953832472922519257092) (lf 138000521592844) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1957999) (lf 7453250305681208459296) (lf 1957999) (lf 1957999)) (lf 85767946993675)) (node (node (lf 15235113123) (lf 864791189785149494) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 130853695823982) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153058409375531192) (lf 909823893161197610) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 774704904928591900))) (node (node (node (lf 4630814725) (lf 5771788328) (lf 4630814725) (lf 4630814725)) (node (lf 1958079) (lf 918839882871832640) (lf 1958079) (lf 1958079)) (node (lf 16711950553) (lf 6124985642184786214924) (lf 16711950553) (lf 16711950553)) (lf 3195179)) (node (node (lf 29139004465171) (lf 6863008545114027376684) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362592311) (lf 7114276950) (lf 4362592311) (lf 4362592311)) (node (lf 1062975421309026468) (lf 7453232285785140805654) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391845)) (node (node (lf 18143888187405) (lf 105558888153140) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412634141899923931268) (lf 138000521674774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947)) (lf 6040223755)) (node (node (lf 125355869642914) (lf 918834385582129206) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285601153036) (lf 1130514570432561222) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17249018081) (lf 972881984928546878) (lf 17249018081) (lf 17249018081)) (lf 819740900128636956))) (node (node (node (lf 40134926016521) (lf 1116992771199516712) (lf 40134926016521) (lf 40134926016521)) (node (lf 1387172460461703188) (lf 1116998268757950528) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510305359) (lf 7010456379322219577356) (lf 6510305359) (lf 6510305359)) (lf 3408183)) (node (node (lf 12282159251) (lf 8265006130714777223212) (lf 12282159251) (lf 12282159251)) (node (lf 106115691389105) (lf 125351439925338) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266164902) (lf 7969849206241004863510) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408241)) (node (node (lf 846764701413179532) (lf 112157300195380) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 126457260597442) (lf 1130507970812559392) (lf 126457260597442) (lf 126457260597442)) (node (lf 1126035161941164210) (lf 936853187104063524) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 123151745466379)) (node (node (lf 162730472669192) (lf 8412724203990356328502) (lf 162730472669192) (lf 162730472669192)) (node (lf 647243) (lf 7010429355525432049672) (lf 647243) (lf 647243)) (node (lf 3227913) (lf 130855843790958) (lf 3227913) (lf 3227913)) (lf 8412580074508629049372))) (node (node (node (lf 95118293049477) (lf 1117002666804314152) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925142) (lf 109958277021768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622460577) (lf 7453376395475658784780) (lf 123709622460577) (lf 123709622460577)) (lf 3195205)) (node (node (lf 14564139157) (lf 9150503889449974857772) (lf 14564139157) (lf 14564139157)) (node (lf 5033746499) (lf 1130494775062216712) (lf 5033746499) (lf 5033746499)) (node (lf 13355929156955920744490) (lf 909828290133966874) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3187075)) (node (node (lf 12953329821) (lf 1117015860944044084) (lf 12953329821) (lf 12953329821)) (node (lf 119310502125705) (lf 138001058709546) (lf 119310502125705) (lf 119310502125705)) (node (lf 136356019617974) (lf 882806693175001126) (lf 136356019617974) (lf 136356019617974)) (lf 900805692213231644)) (node (node (lf 1351139264859291684) (lf 900822185827434554) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1728659) (lf 792723703497785352) (lf 1728659) (lf 1728659)) (node (lf 3195157) (lf 936856487383826494) (lf 3195157) (lf 3195157)) (lf 85767947468828)))) (node (node (node (node (lf 1597603) (lf 900814488306286632) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486540) (lf 1008908578226700346) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1549291054346977352) (lf 936853185225015304) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3277089)) (node (node (lf 1812127763) (lf 125351439925288) (lf 1812127763) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 1035940071327088716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13134604257418382426148) (lf 7453340371076686266388) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293529)) (node (node (lf 102265051635858) (lf 864791188308672564) (lf 102265051635858) (lf 102265051635858)) (node (lf 13758931139) (lf 1130534357749841932) (lf 13758931139) (lf 13758931139)) (node (lf 7449927759) (lf 909828290536620064) (lf 7449927759) (lf 7449927759)) (lf 123151745089547)) (node (node (lf 29140078370853) (lf 8486367065097252634678) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385855918090) (lf 13960151157) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 208914994790492) (lf 7453340383171314171946) (lf 208914994790492) (lf 208914994790492)) (lf 918820090991247388))) (node (node (node (lf 13221568645) (lf 126450682724392) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 918839884214009920) (lf 3691421747) (lf 3691421747)) (node (lf 6241869851) (lf 7010429357724455305228) (lf 6241869851) (lf 6241869851)) (lf 3375405)) (node (node (lf 1220755) (lf 819749696221659180) (lf 1220755) (lf 1220755)) (node (lf 11732417495893935570974) (lf 123152416637014) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 61029808136231) (lf 891809493309505558) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 10478164982626875817996) (lf 105560230330420) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834058006599) (lf 1130491477735243802) (lf 47834058006599) (lf 47834058006599)) (node (lf 679987) (lf 101166882258980) (lf 679987) (lf 679987)) (lf 1008906378532012043)) (node (node (lf 56628540153895) (lf 9150503894947532996662) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323595) (lf 15570960501) (lf 130306155323595) (lf 130306155323595)) (node (lf 3162371) (lf 972885283463430212) (lf 3162371) (lf 3162371)) (lf 7084387479601361141788))) (node (node (node (lf 9740205152082650513412) (lf 102260621656104) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 34638307581975) (lf 1026926275271098432) (lf 34638307581975) (lf 34638307581975)) (node (lf 794655) (lf 936838891842076684) (lf 794655) (lf 794655)) (lf 3440955)) (node (node (lf 12416376981) (lf 7527172396562072010796) (lf 12416376981) (lf 12416376981)) (node (lf 106115288670369) (lf 136347495776346) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835915977) (lf 936859783234404374) (lf 136904835915977) (lf 136904835915977)) (lf 3539313)) (node (node (lf 270367) (lf 125351037157428) (lf 270367) (lf 270367)) (node (lf 48933166964805) (lf 1130534359092019232) (lf 48933166964805) (lf 48933166964805)) (node (lf 991351) (lf 936859784173928484) (lf 991351) (lf 991351)) (lf 123151745499147)) (node (node (lf 10994736873683535806474) (lf 1026920777712959542) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 909391) (lf 5682272789415183171592) (lf 909391) (lf 909391)) (node (lf 3178765) (lf 1071964475802632260) (lf 3178765) (lf 3178765)) (lf 900805693421453340))) (node (node (node (lf 94568470126724) (lf 112157300195368) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953526455) (lf 1035937872303833160) (lf 12953526455) (lf 12953526455)) (node (lf 140752589619360) (lf 936831195797438484) (lf 140752589619360) (lf 140752589619360)) (lf 3227975)) (node (node (lf 14564139145) (lf 1035922479141011500) (lf 14564139145) (lf 14564139145)) (node (lf 13624713411) (lf 1130507969201946632) (lf 13624713411) (lf 13624713411)) (node (lf 7315742797) (lf 7453367395972985421850) (lf 7315742797) (lf 7315742797)) (lf 3416479)) (node (node (lf 123158188531868) (lf 136347495776308) (lf 123158188531868) (lf 123158188531868)) (node (lf 114912455598217) (lf 138002669322282) (lf 114912455598217) (lf 114912455598217)) (node (lf 1693419988264583256) (lf 972878685722574886) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1008892084880736284)) (node (node (lf 97318390292645) (lf 8486403096093294919738) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564237461) (lf 7453232278088559411208) (lf 14564237461) (lf 14564237461)) (node (lf 3211543) (lf 1044943977952362558) (lf 3211543) (lf 3211543)) (lf 1116978477548617756)))) (node (node (node (node (lf 1409359877) (lf 1008900880973791272) (lf 1409359877) (lf 1409359877)) (node (lf 1450151) (lf 7527172407557188288576) (lf 1450151) (lf 1450151)) (node (lf 15101272265) (lf 936859782294880264) (lf 15101272265) (lf 15101272265)) (lf 3211559)) (node (node (lf 10403094675) (lf 900814488306352172) (lf 10403094675) (lf 10403094675)) (node (lf 12685107357) (lf 8486511192379956658252) (lf 12685107357) (lf 12685107357)) (node (lf 128108474425541) (lf 972891878654148628) (lf 128108474425541) (lf 128108474425541)) (lf 3473755)) (node (node (lf 12483518610) (lf 100061598367796) (lf 12483518610) (lf 12483518610)) (node (lf 125907840344261) (lf 138000521658388) (lf 125907840344261) (lf 125907840344261)) (node (lf 24696963180) (lf 936856485370560544) (lf 24696963180) (lf 24696963180)) (lf 864785690750451723)) (node (node (lf 55528894308389) (lf 900819986804178998) (lf 55528894308389) (lf 55528894308389)) (node (lf 1671371) (lf 1130511271360757822) (lf 1671371) (lf 1671371)) (node (lf 2105581) (lf 7969903260431649685546) (lf 2105581) (lf 2105581)) (lf 1026906483658752028))) (node (node (node (lf 11074183301) (lf 900819985864507432) (lf 11074183301) (lf 11074183301)) (node (lf 12550856883) (lf 1026926274868330560) (lf 12550856883) (lf 12550856883)) (node (lf 6510321755) (lf 936830095748923404) (lf 6510321755) (lf 6510321755)) (lf 3506477)) (node (node (lf 1220741) (lf 819749697295401004) (lf 1220741) (lf 1220741)) (node (lf 12819325111) (lf 1117018059967332438) (lf 12819325111) (lf 12819325111)) (node (lf 131407277777095) (lf 127555161210902) (lf 131407277777095) (lf 131407277777095)) (lf 3359083)) (node (node (lf 86322065875085) (lf 109957203165236) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630151012419) (lf 138000521707546) (lf 56630151012419) (lf 56630151012419)) (node (lf 2023635) (lf 114361021792292) (lf 2023635) (lf 2023635)) (lf 102261695397899)) (node (node (lf 10847144912192639614982) (lf 1035927976699150390) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323533) (lf 138004683096174) (lf 130306155323533) (lf 130306155323533)) (node (lf 3260675) (lf 127556637818950) (lf 3260675) (lf 3260675)) (lf 8264979100320919928860))) (node (node (node (lf 106507) (lf 105559156588584) (lf 106507) (lf 106507)) (node (lf 105015777091763) (lf 918844281186779208) (lf 105015777091763) (lf 105015777091763)) (node (lf 712783) (lf 909823891147931660) (lf 712783) (lf 712783)) (lf 3350935)) (node (node (lf 14563942551) (lf 8412616112101741101100) (lf 14563942551) (lf 14563942551)) (node (lf 9445602264933595545776) (lf 1117018059967381604) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136355080093896) (lf 7453223280784909303834) (lf 136355080093896) (lf 136355080093896)) (lf 3252619)) (node (node (lf 4228112407) (lf 123151745499188) (lf 4228112407) (lf 4228112407)) (node (lf 1477229061188665412) (lf 1130496976098770982) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 974951) (lf 101166882275366) (lf 974951) (lf 974951)) (lf 136347495645195)) (node (node (lf 12550774955) (lf 864793388808405050) (lf 12550774955) (lf 12550774955)) (node (lf 14027423944) (lf 7453160220494521352200) (lf 14027423944) (lf 14027423944)) (node (lf 3293453) (lf 114362766786634) (lf 3293453) (lf 3293453)) (lf 900805694495195164))) (node (node (node (lf 918828892453707908) (lf 126450683002920) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 136352328261814) (lf 1008916274808094792) (lf 136352328261814) (lf 136352328261814)) (node (lf 6913040483) (lf 792723704303091732) (lf 6913040483) (lf 6913040483)) (lf 3457353)) (node (node (lf 972878684649324680) (lf 1026915279752085548) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 14161600707) (lf 138002669043720) (lf 14161600707) (lf 14161600707)) (node (lf 892973) (lf 1044946174559731738) (lf 892973) (lf 892973)) (lf 3539325)) (node (node (lf 2886000675) (lf 837769592289312822) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013001) (lf 138001864065092) (lf 119311039013001) (lf 119311039013001)) (node (lf 141303956185305) (lf 936853187238281254) (lf 141303956185305) (lf 141303956185305)) (lf 1116978477548240924)) (node (node (lf 95119232770189) (lf 918836585679126586) (lf 95119232770189) (lf 95119232770189)) (node (lf 14094467220) (lf 101166882029576) (lf 14094467220) (lf 14094467220)) (node (lf 3326231) (lf 972891881472720958) (lf 3326231) (lf 3326231)) (lf 85769021243420))))))
set_option maxRecDepth 524288 in
private def p29520 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c9c10f8b3e8f432cfc2ce80ad02922d0432982770f422c247918b391eca087c3298b4104ee3d6c59d8b27038e038457647a18b221e843e887c11d2708e41568e929e4708147914f6584422cfa751cf5d0cc9194e3298ea3056a272c22d8f649efb18d400586a70b813dee2ba8f798b2e1b8c37b86f49eef0c9c2574f758c923dce36a862a9ee300340188f6f829e04727b2c2b513813cb62ce859901ae3c2606982e09db7108c1fd4ed38c9619b437689248ca7194c751c5911d46284a167c591059e0b02751c45b1411194e3298f65139524962ab85748ca724942c8823d0ca6064c75182c115ce3cb449b4ea38ca63a8c5c98ed3168208847548ee50026003476d81ac9e07134c2644eff9e123c0c5b68eff15e6075c0468ed89d47158c13e8ea31ecd195e2c8811f02361674009800d013e195c0d64f6988ce101423b8ab68caf08140a746538ac608f47ad8f691ed6155414486530cae1c0c37386430ca2093412c819f036e3d9c2a1859b1ede3db4569845b15813dbe567845b15793db626984aa9ed7259422d895a9ed3158c2a885750dc61bdc32a8f429d47154411e8ea2924b249411e8e929ecf2b5c22d8ac49ecb116c4e04f6383ae03147b0cef70c61249649282391d253a4674886529ebf09dc1374f5d8dce1b922f4c5e9010d3d6e445845b11013d662aa8239049d3d5e2c88a1308a2285a7a9c591118e0ab44694b2796762d0c2a3853b0b222c9c13a82571ea6261a7aac2cf16813d4e15a82ad13313a4e14482c51d26194a7a8c23904993d3e5d283d117553d362c881e51e97004c7544f49813e047a7a3c2d71dca2c3c0f48b589e8b164404f813f02393d0e11e82b5051139662a882391d452cde59e84e5168d2c6e72c8aec9617027c7544b0996162c6c583812316112c6e097812516312c2e58d8b3702522c2a79fc5551e7d3d062c8827d04f60b0279fc2391e593cf62898eb29e77075c76cc0871db218ba316c6ef0c593ce65ba8e7516e53cde36f86209e6b03145964f338c2a3cc636f85ce9e5f2bf473a8afa819b011c0438ef501993cb61268e8905113cae38186529e5303c45784f2796ce12dc5d745d98de2176271fc5390b2e38fc36c4f259c521ab2764c5391d921ab2791c03b00ed3c2e031804902fe3c2c0eb861f1e431bc43174f1f82e60b9a78ec0491e153c6e01880769e3316442898a1a9e2f167406d8f1581aa0522789c59d006200cc0a64f1187a20f545d745bd8b7a3c3e2f280869e1b1b7c33b461d8c3a3c2a33dc6250d4e19ea785c17f03753c260318f07844e2db2782cee516993c0e0a88153167e3c067618b2e9dff0f441ea8efd970a39d45c04efb80a200040624ef9806a398277bc6df0bf13bd62fc86df0bc93bce01d81ac8343050c75c419d8dde17d20ccc199034206744544ef1808e00840468eef80a23af60438ebd0b953bb636586069dd7067c5594ee984c60b02773c03100ba0dec1c183f89d9b3b3430e4ee5827a3b52771c4d503613b86377861c9dbf088476d4edd8de2180a76dc59d0b36089c10b46738dde19ca76cc6f10bc53b5e308816c9dab164408d4ed38b3a16642c882c104420b9a768c5fb0d96188a767c0c500a217d4766c6ef0b953b2e37885ee9d931c0c36c4ec787720e7a2e1c5c30c491b0637b86c09d8b189404385c30bd13b0e2c88ebe835f06bc00781b29d8305fc0dc4ebf814a047a75ec6ef0bc13aee0908123024a2c9458b8eb9807201da75bc3d3079e3ad65d88e7517691b4e29085c78b8e1b4a759c22117213ac62cd8543006a00dc2574e2b8aae16b471585729d5f004400b81ac9d5b00dc72847018b5a172638085c90de71bcc2cb4eab86460fe2754c591023d3a9e0848b489c5b155c7164ea584f6162a751c2890ca6172437085749d133a24329418b8312062c2a74ea1884a3a7e26b85869d073a0c3294e9d8dc63a6e37b86449d330c741fc45c58dca171433282c49d2f15ac2d882790b153a560c280189d2717243304e918b9219841634e8f8cc21936381864c9d1b02f40a446478c8e0b1c2e286649d171c04744c7030c853a1e1278e678b2e399c3234e85846e06dc12c46dd8dba14e234dc7030d353a0e38186e09d031b9c3234e7f8a0e0c9c1e14e7d884216bc2c34e7b8a3e1c0438186cc9cf3158c15782589cef0a4c1138e7087370bf41cd4e7585fa0e8a739c5af0b1d0a5e2c8829d052d39c62c882969cdf0a842d24e6d8cf239ae36585fa9cd3165c3588e678dce1be20c2c185030e153a732c5870ad20d4a731c5690b1939861c0805c9cbf138426e85690b1616642a74e5d86f6017272dc4710b49396621d8afc9caf16445044e4f85ee393a72ac3631ca70bd41a64e5186ee0172727c3b5073539361b6834a9c970db41f14e498b2e0b1437a86f70cc5391e28585451c8b0a942d24e4385461692720c5970d3638fe38186f29c7b13dc1c784ec9c7715442ba84971c731b8c357c6f70d5d38de0f78e358b2e18f436a86fa9c671514718c50b0b4938be220838f087938b62ba85ad1c571b84714c7030e01389e2d7827b1c4b10bc2c54e2381520462710c5510aba15da70fc3ed07de006270ec4ff0a4d386e70d840f0822289270dca21082628f252aca55133e104c4dd4a55881e10444d14a2d948a29542068a2c9c3313fc0f745738aa215ca70bc33b06bd) (ReplayFast.packedGroup 6 0x178c37886030bc21bbc2e581d10b7a2ca47ce439788122cba04cc21f01310e4656582f388a62aba0eac591141a05762298a02825b10240634099844216f404c812d04463d3c04d8f64825b02645738b650b7a0184022859102ba088c5d580870bc61bc4301862f0d06026c5d08e75174a08745b8817f09ca3e1c50981d7072e001c17882f3050a169c282810f089238fa04dcbab16ca150c29d83311f51026604c82231d6d02661118fab02b601840228223010e026419885ab02b6018402280870bc61bc4341862f0c0616f45718eb5050605fc1c88393022207541d280690242079c03e8b16813316f42a1853b09a23e447d285e30de218bc301815b0b7a01842c88ae915c60a0c0bf8a130222044c0ea8a110b523aec04a809b0132079c27c84b51c7e2c9409681a1162d139e2d58bba89c70e44509811102260e4c27184e70b52112404d80991c7d3ebe33a8fad8de21a0a7cecf9d02253eae2d58b6a9f5313447d2c4b70a262b4a7d0c21d16e13dfe1178baa9deb021c77a80c69ec708745bb4bad843a2de233bc15b00c219da571c5e10dde172c5bc822516d62d745714b9f84ae174a33bc09704ae0332312c1db000a04322decfa10b7a189433b822b16f919de10f85bc8c4b087c7c145bd9f4a3e845d685bd01123dfc1108fa88b7b3e847d28bad17560e8c17b82e91cea3adc0ae8061008a021c2f286df0cee18941108b810b7a12dc5b046259f422eac0228f8f16ca18945cf4bad87460bdc1748e751d6e05740308045175a021c0448f62975b16ac2f286df0cee3adc0228bb1175a0d6422d834297573acc5d54fa9961e3b1c5c44fa7844a3d4a7d2c43b1f4a3e7c5d24fa588763e847cb4fa39e6218c27d0cfa1044610ec0ae80611f4639d41cf8ec7076a0e8c1748b0f0a3a12cc5c085bd808a0f4c2de8fa4961f02245874fa5808a19dc1a2835916fd3e8e1118b849f43088c5c44f9f84422e127cec00100a53e6e23783e29f33102459a4f638b563d8a7cbc5ab17693dfe5d38b1108763dfa779c2051de53df6022802102fa3df40ed4ebb96ae2eac75d828303ce044c00281d49f2b3d4c5b84f9388763ad27c8c5ab17613e3e5d08e7508762e927c6c4091f1701140634f8982362cde59b8b489f0f13941cc4f85855205aa1c8c283000e0024089839103b53e0e2d58b909e233c445d883cd17693e062f080869eff3b1c5d24f69971a12fc5c04f659cea2e827b1cb171d8e2eea312c4b70c493b1676281ba8db71bdc36d85389eb70ab441d497d855e25f277dc2af1eb53b3e2c88991056a27825aec045038e008402842b785060ada571cb7915c62d72312c3590689174e02285d30d4e18940dc800500063b3a2e9c0450ba617f477d4eb787ae3ada7adc591055a25fa7a9c5ab16f13d361e780869e972df412b8b2e9e8f0b5c79ac20504653bfe04b815900c60a0c12b810d0aee3bdc3024ee98d4e18d2571c18315c519c636f86709dbf060c10b467d8cbe19f2716c5e3010d2ca65b6828316f92c2e2c88ee895c716440fb81e48dcb3ccc0b54645808a022403580530c573cc42ed4577812e031222ec28303a9092e03181d482371e842bb8653009a1b94322845d0aa2079c76180450b3a151c29d859102363aa432b809f029e07fc1258275054e38b45b08b4d16da05fc77f424b8dca3d6c32987a10496191422e89250dd21b5431581b503911916761859d0a8e14ec2cd8ee51dbe1912492c551124915de37287a10aee3b9450e457784962b8c3d08ec30dca194c7ad804d0b3a151c29d859b08ba155c5858275036a089410c8f4501f6102c2bb86e90daa18ac0e44b0b8b3a166c113892b8442084a372c7a11d86092c37286530a8e14ec4958275043e2d62495c22116b11b963d086e51e9606b2372c591001a047a322c275044a087c10b424b965215443d08653009a164449286e50dce1994322824b161609dc49589371d270ab416246459eb62ca42a889250dca1b9c33281930f423b0c32981650c8a3b9450e8f4d1d26065c16589371e8e0b5c5b64e938f42064c7728a1d0b22194c76186451156231c749827711a52ca67ad81930f423b0c329859108ba3b943228f6b032e287446389131d2609e44694a1d8b3a1d262cd873f8436195610e82188c8b151c29d826f04422dea22ec7a10ca6013422e8b0b04f625da22ec6530f420134585827b04ee164452d8e931439092e7ad81970326194c3d0804d161609dc2aa8ec30b3a151c29d859b0b22249422e86e50472092c37389e9118e199416282a704ea08947b182191e8a2c7222ecf5b0aaa194c3d0804d1616249437286e70cca1b8c37b86550c8a065c0ca819304ee011476182550a8e14ec2c8824f165202343a482c5054e05541568f5304ea284c39f8f6308ba021c2f286df0bf2089459680931e693d8e2cd859d1ec91d262c88749149a27a4146828903ae055431786f10bc611740434b298f423b0c32982550b222ca416580930e9227a414681611ec53d960e88f5f843e084a585cec3161603e27aac6f70ca917d62fa86ef0bda02d2796cef70c292c9e36586328f431e8459f4b198b323da23d0cb271eaa2c9c32985470a763d7c59387a11e5a2c62593c221164d2d0617a834a964f1e8458c86530a8e14ec10f826d01ae2c9a59cc6350d4e177a3d0c653168209dc3d080dd1eca)) (q (ReplayFast.packedGroup 6 0x138a508c5a914223e5a3d2c7a515f916a6114809b0b522e123d2c0f1172916a604d8a1114361e942d44ad38b3a166407882de8b53026c02785a9163603743d04a1b88761e840278f288bcf179c0434a118b32167404d82e30f6e151c29d843b0f42259407082748f6f013c57947a5887603c43d0c59d0a8e14ec2cc826d05be2592341c0f1172518be28989868c47012477f45e58b22261c4bf838f12f516f61b8805c89c7013c198c5ab1609026e10e804f0136088c2f984e30b7a179457b8ba5175613945c980f1009e2bdc1988f8f174e0db402e803300623c4c58487fe8bcb3e5c14185470a7609d42c885e50876284c1cb84e504ae2daa2f2c2830b2210ec4bf45bd89c6088c2f985bd174a2eac272843b15a516f627182230be6026c2de45e18f4a0abc3db45bd8bc216a62a3853b04ea013c2c88aef15d62bdc58d85a88137138c11185f30b7a036c27182230be6026c19885bd0bca2e945a78f8f175613945d3836d1e2e058c3ff8125162117962f985ab05060cc42c88b571f262eec1b68f1702c61ef40928b16813716f406d853b0a8613442de859d0b2217845d28b6517422eac04d84b709ca286c0848f15101d17862d5853b0a8613442f285e1177517ce59b87a08bcb16ac5df45e187021374758805c8b7b013c2c88af715fa2c1414184e51636284a2d3c04f15fd138e1118f9482c700c402e411b88762e52089c6cb0be5013e027859103aa058a066c16f05cd013e027811b02260334113822f0259058e2718113844203360898b7d0226058c06641d5823e00541d14163809e0e8c00a8ea9167d0336027811b0c46058c1128a111d8618bc3118163044a28442c8811f013e00540898ae5019a01140ea8baf16422dd400f80630b4e3adc04345a7808a178437785cb0b4d07563118163044a28442c8811f013e00540898ae5019a01140328f4d009e046c11280450bc21bbc2e581d509ca2dcc58e801f0b4f014c1aa834a83ab178437785cb008a2c945d8801f00a60d545df84c5069d058e0b18113019a3bf408984e3079e01942c8811f01222b947618045010e179436f85f9008a2cbc2d38b60819b188c089804f023603341128a111d862b943178a110b22047c0488ec306623c44027811b008a075403280870bca1b7c2fc8f8d072f16f459a41d5808a2dd4599806308123bd2096cb8516da13945c840cd82c6188c08981d51d862b942c8811f01220cc47888045072e021c2f286df0bf204b4311811303aa3b0c2c8811f01222b941988f1101990e5e29d83310a8613440328bb516663c9c2048750819b2e147a58b2f072e019406646238226188c2718591023e00540898b811ed20d4a311c22d0c46058c0898ae504521a0c5c24ae5811a3c14587468385de0f340328591023e02447618045010e178c2f286f10dbe16e42fc8b6d0d0604b60968b2a8d07164408f809f012201140bf800b003e2c7a311c11309c7013c59f4113809e046c2c8822302262d0c5d5811f002a138c27283a31749138e7d08113843e013c2c8811309c639d41d18b45002a047a271c11304462b9410e8591023e0244761804f023601140b184e30d063ce45b38b3302fe095c06285fb0d96188c28881be8d07164408f80911d86013c08d804500ca0f442728b5f165a095c06285fb0d96179c043808d01122d2c7728b0c89c7058c2c8811f01223b0c0228b790d06018c75b85fb0d96179c271808695cb087450841138446013c57283a3002a3aa40894ae584460cc478881d5043a3d4c03185ab0b22047c0488ec302c62cd47cc8b6b04ae0334271c08d0112138a508c04f1f111a0e0228b350b4e2daa317c15f166a2ccc2dec4e51659169e12b80c489c72d5c7728b1683ab013c089c5ab1691026633985ca809f16f404c811303aa2c3c5c48ec71f3e08bc75984e31702089c5b684e51116013c3418a7883ab0884089c1130b4e087c31785bd0132022408981d514222c445d58ec7174a1394569888b0c5e044c5d585bd013202240ea8b111d8e2e94272804f14f20dac5d44ad396ca2eac2a1853b09a22e8425b8ad2942316ac50885910b7a18bc1418ae510ad2ba636b8ae78cda19ac1654ae58b7a026408981d50b22013c4f8836b177d28462c885bd0c5e0a0c08985430a7613445088857022616f42c88a130a362dac04c808d16ae151c29d81b7173a25fc571c0dd04e918be08985a71f42044c2d58bac83ab139c5d341138b7a164408982230c5e2df414181d51702215c04c85bd0b22013c4f8868386d62e320eac2230c5e2df41418099011a2d342de859116f603741cb8a02822716f42c88b89174e3d8c1418857013216f42cc8591009e27c40ea842d08e5026604c81130d060f3c77e49659df63b3a341c3d3022518be1148b6c896b0e941ef4113813216f42c88b8915ca044c25a8b9104562d842718efd044e2db42728a1311160a140e38b7b1e82259456b8ed30499138e1158b61172216742a1853b0b36164419884b709a22b4c5088f0703a213940e98b8512023b1c10b44b582260a9c2878f7e822702642d3809916fa056c57285bd00c201142c880870bc61bc4301862f0d06044c77e822916da2ca4271411381322df40ad85bd00c208a45b68b29096a044c1ad8359012a2e2c5bf83f7163d16a6141825712fd169e7c18b7c896b01840228099010e) (ReplayFast.packedGroup 6 0x1b72358c6e70d75194637386508c531b9c31446ab8dce1ac2352c6f70d491a3637b868c8c731bdc31c460b8dee182a2ddc6df0b7517c636f85f08d031bbc7c045b78dde16da336c6ef0d0119ae336866a8cb719b432d464b8cda192a320c66d0c81183e336860e8d531aac35446a18d561a82348c6ab0d211836355860c811f1b5404746bd8daa1b1235bc6d50d791a3e36a868e8cff1b5433f46b38daa1aca29cc7030a711a9e38186be8d331c0c35b465f8cbe1a6230dc6a70c35170636585c08d2b1b2c34a46178d96185a2dcc6f10b7119be378866e8c331bc430c45978dfe165a36cc6fd0b2d1a9637a85968d471bec2cb45eb8df2165a29cc6d90a71112e351844a8b831a94225408f8bd6023a005c5c1001516fe2df800a8b7716ec00545b98b72002a2dbc5b700151b9604680450dc92c6e0248ec0963315547a84b178ad23a82149c59105250a662c88298852b164414a42918b220a42096c38d02592c4e0278f2e96230bf41a54b05809e2c12580c04f16012bf60278afc95f7013c57d4af9809e2be2578c04f15e12bbe0278aee95d7013c5754aed809e2bb257bc04f15ed2c0e0278b0286df0dbc6d645ef8b9a1bc42f780b4961f03846e84b0d9bf20db46f84b0981ba374257fc5070b491b96372805095eb079c0d6463597a604a45e4436f86de33b46b28d8f00c2056c141817f03b618d435386091b4603746898af501ae322a57ac061012a048c0864af381ba364a572c6490c7b1b5431e4ae38c0605aa569c3bf1cb5287650e8125024630f250ecc55025231ea50dc0e119dd259607080d51921189668b81231921139e031815b0506139c086460380c6185c30986cb0de218cc3018624917b0a8471847a181d63742341c0f11ba1188631885f98dbe17e42bb461d8a160f0a2f1c0f11b25173e0788cee8aef056c02482570aed0dbe1b78dac8b5301242d483530b9612cc377861c8b53014402c802306aa2d046f64087812e05640308049021e181430186df0de2173c2fc86210bc6014402c8f8b0376021c0118337096616a2300c0e7192d0dbe6b2836f0c011976030812102860434303c09518e91806676804900c2056c6c7828302fe076c31886df0bf215dc65c45fb85d20cfc2f9c4b306a636e22d4cded1be239546fc44e783b60de6593860686df095c65c42b78092056c15b8ec10c421b7c32e42e5860e272a16ec2e50b420b72183cd730367095c661412d8442024208dc45311e1026e3778600812302445ca809b01222e4a04dc09b1d86024408285470a7609bc329811b044a08b40d9411b813604142a3853b1d86024413786530b32046c2ce82df025a1edc76a8ee50b3616a42f983c7079203cc1bb858b02e22cc45c5840514aa270a096c0911726026c08d80910f4a04b408285470a763b0c13786530b32167416f83071d52139c76185430a76004c04f81c501fa08b402e838306dd04b604d84e701223b0c2cd8591023e027c07e805d06fe0de41e140918236024407887b68123046c5be811b170a046c34187b701ee026c08d87b70f42057c02384e70b22047c048805d06aa22f40968965018e17ec3658679171239441b68b5116a60bb41a14965880a2d5245ec22d15c60db4788412d8f42046c1128b8b045a04b458c47a182363c0404d46838136046c76185470a7609d42cc859d05c61edc07b84e700ba2e241c0858704fd0e5e04980c48237087c10e809b02363b0c2a3853b04ea013c3418591023e00340098ed51dca04143298ec30a8614ec2cd87a10f4a01740b785a904462594728838106da12a41e484c91ea606c41cb8a1d16b62ed45898f2703d222f24b2c59b078e2b922f9c5f312c916a62d48b308f4b013c57a47a181e2013c57e8af109ca088c582411b8136046c5d2821d020a3b0c2a3853b04ea194c5b884e504462eaa183c7a112c906ce5b784e51739046e10e809b1d86151c29d82750236139c02e8223020a194c2ce85430b3215140d982e10f4a06445698e5106da0dfc07e83071423027c00c44e78066139a3d2c5911e9228420d9c11b0a76166407580f715e6139c02e83810b0e06cc13f44e78b3a16447b841b3823609f457981b3020a194c2738513177d139e1c08a1b1d6213820d9c11b01d6150c2cd80351df2394425481b2872f25941cb838f0f4a139a0d9c59d0b2206c40d98013040a3dba579c10515a6194a572cbb312ca0e5c1c78bbb09ce139412b8b5e95a72ecc5bb84e51775286e02e85430a76166c2de837b09a212bc26d4a118b3a08cc102814f1da91e9612b8b5f09ca2daa3d0c38f166216a427345f3871e139a2d4c25716c5139e2d4898c8663067c71d411b809e088c198409b8136089408d822d0be5046e08d8b9302361e8427346838d062bda08dc4e714221e9407880db0a8e14ec137811b12c91e962738a110f4a2b4a1b7c36f098d28463d287b689cf1e945be87a5170a026c3d28a1b09ce3e9c3db82831422089402e837f0b320a0c23b812d1ead2b8e1e88bba89cf139c50dc22d013528462cd8591006600c4789803716120f243de87c1071e1eea3d2c21f0135138e76c81da8137026c2718b3e8f43013c0788af689c7138c04d8b7c8bcb00d402e45a9855a1792271ca1109c6013c3d244e389c6284404d85470a7610ec3d08ae312c9138e2cc809b0b3a0b7c2d48a1101e2))) (q (q (ReplayFast.packedGroup 6 0x3122172c1211e3601dc5f5803902462f4a0ecc01b044605fc03180490daa07641728c1518420a0c0ad83d709c50b9600d822302ee036c078826b0dce31ac6398c4905ca0f5c22d86768dcf00c402e83d900f1076600d8df9183e31c40ec828301b603c4104826b060e0a544c346d584620b5c6328f1b1821076660f8f1b18e1001600d822103b22fdc6ad8d7d0daa316c04486e7003a338c00285cb00a6175c0368d8906aa12d2373cce30daa316c09281291a161b9c64346d58036088436a8d5b19c635f45aa8ce31ab62bd46858d7d0daa07645fb808d05060544301816d000a172c029835508c20f8c6c44af58daa006c6ad8ce316ca050c6438b5f012a2bd427346d58036088400d812119c62d946858123190e00e403b81e703b22fdc04681511e4634c46b980211ab605f402280611afa0a0c22e86311e423cc471680530daa025c06b8cae8dab0d546ad86d505d20ccc1a58d8496cb006c6b98b6705ae3624238c177046611c4104820b0b492d8600285cb00a22d56000800309cd0016141809b0c5a1be400281da95eb05e40be8ef31a611be6141815b0219182610486ee83b3338c00d86f91ae6316c6ad8b5f03b203ac64341d982520254141815b0dee04340bc817d0c1234c4774803515ea076237cc01b19c6356c37c8d0b1ae62d545afc2211af92b8e0a88ae296af0bac1a14b558506054401880eb190e02540918b3502f205f469882050359006e00d8da2813b027406845f389660d322edc16d00da1764309436f803a049437241e981aa330a00dc36f054e006c6b28ced1b1e2e0c62f817f0bb6344c0a881250116009c69e81e9180e007451681e703d617cc64580d71972025c0d78dc7094a03bc6da8dc506ba014c2e584590dff026c08745f382fe049451681eb003a022c013815100c201245c182a7012a2cd41428611013616dc340810f05d21164029835516a9116604585cd0ba2176430b806d02d6110472441e981d6317c6768d13024a022c0138c8b004a35940a8817f012a2cd4142806100920a9c308819d01361a040878459018e038465c402783d2009a2edcd8f19da317c0788c070bb6039c64545db82fe04a404a801d011201840248dc701ba32e40ac86ff0bb601b41d28dc30be60f7a516c01d011228b258ec129012a00740448b1c8bf708e41434341969e3672089c1290169006e1b782a702262bf46b28ced1b1e301c024817f00c20d046898151011a370c00d81c71a7a371c5ab85fb1972035c645809502462cd414286110d0216dc174822f1b920f546dc8b5b86d60d2a5abc03b004636d41de84a506ea0cbc00b81b08bf7025c046815100c217cc2fd80530b96067434085b7018e0ba419e834b1b7117ee0308151012e17cc69e808d054e17ec6e280ef1916048c59a82850c221a042db82e916ab0d2c1998db88c2317b430880b302d62cb61268b259d36198c16245fb86ba0d6c6da8db900762c9200dc08d02a2018400d80510b9a3b2c2fd8cb901ae322c04a8123016917ee03080970bf5006e0bf80490036008c6da83bd00f6079c0eb8f0b0c623c842598f311c5a395402c83391b7117ee0bf804900a2172c77086810b6e17ec78e434199da01846c7817f009203740738cb91916056404b801f1b860d040e38d3d1b8e2cb437785f386d60df41ba8db91b8a36d420382eb0b7f031c73585be868301840ac8dc3012e05fc0248b5500ae172c0ce8ee10b6e031c78e82e9068217ca5aac35516aa05143774b5596ae03d401e8b5496af01e407a83bd16ab37141ae8db4841b083c10685a496a7005c19741138062370c6b28ced1b1e01240bf806101e2344c0758c8b02460254756805d1b6a0db401681131b712d46233840502da3cb40634b4f86ee0db46cc8d9b005a101c05a80c7033a17b25a6c02d02252d2e3408ed696872cac0b6411385d602d408985be967f0bd41a94b3981ce319259bc5a50a0e06ba59ac10d06f2076a599c5390c852b4e03c8ad302ed08561df807a842308542d18210966305242d185e5035a06bc0c3831f09523be41e14b2f89f61a92596c03b041a051403b4b2b8dfe18522f7c5ef00a52ca60a88123003e1b92593c4a5035d2c9625283bd05ea0cba590cee903ad1bee0be80210df52c7e0918095003e2c762f78050804f009c0be8a2d80d62ce40eb47038bb61bfe2f880b48dfb165c17dc66b058d0be617d82f90a9d1bee0eb86311e62014237cc0f11ae51bde09482728deb038465946f18b0a137a377c3e315a60f7a139c09509cd09ae135854104e519ee33d83448dcf039c6b946df80923b1236ec55d1cb11b560318f7c8d97054c778445d80c61172322c05f0c891b162c88e768d7f386c516439782a60e5a02ac04500a90146022805080af011402b4053808a014a02cc04500b112662a984988937154c24d410d80c204320dcc0490371075e03181d6821f0184087434580960d12035c05f00d50e5603283948687012c1a1434980960d221a3c04b068d04460308110837b01240de41bf809206fa0ddc0490375031e02380c68193011c06440cb808e032a062c04701890e4e032839280db017c03642518aaa0942127c555049d094e2aa8252849b155412641db80c6076a1ccc065073115d62a885748af315442bc41d980c6076224ec553093912562a98494892f154c24b46bb8dce) (ReplayFast.packedGroup 6 0x31e40ec835502fe018c0248257012603142fb85fd1cd616e42e185e705d20ccc0df85f319f10166628801d02fe01645cf805103b6328c2e58ee116360aa467780dd19ba1b940978338822733cc089815519ba0acc0e38cdf1e8e33ba159c15519ba0acc2e58b5d00a2337c00f8f23028631e2159c17f1dc218b458d82b303b5044e679804f05ca3374089833f838e337c0f58cee822733bc5cf8ca302fe044c19f85cb0ba23b84316861716363e140ed433f80a2007c19cc0d718f1044e02781211e46337c37d81e700fa044c67d83bf04660b4e16985a485cb33bc17281c71e8e337a172ccf3173e076606e8ca2820f18ac0364087810e056c33b8b0905c9021e0138005010e071c0bf801b020e07646e88c6b003a0ce468c8125145a079c08586150c263cc42ec805300da0d541d283df1bf10ce616b8601025228b415bc1e70465076600d8005004e021c0e3810702fe0a0c0ed86310c663ba47988ef71dda185c2ef8577056e0ce419f81d90df20004029835501ae319468b806d02da0e9423083dd1bbd076606b81d918c90cfe6248ca5003a04940b6805300da11841aa83a507ba335a19cca1d0df2000404a8053187a31ec1aa806d02da0e9423083dd19390ade002817f0506076c3188ef70aee006c0138087038e041c0d980d301ce330a0d9c2b701ba06cc63242b798921bdc63a4107809e041c6a68dd103d7081401d807b0226261c59b411385b208ca083c17f0506076c31886331e623bdc77686170aee044c0f582b70df2000404a8053020e0ce41618f3506aa34140b6846107c6355a19cc28315c605ae06b8d16820f31ec640816b040a041a15bc1211e46351c682812301ae32020f5c04f03d604840a286f900020254029835502861bbc64e41eb9e4603746a34113850632a4791820502421974652810b82d6041e1618232810f009c002817f0036021c089815b0cee07ac635801d00a2172c2e6862d1d96076c083810b01a602d464b41eb82b619dc0bf86d50342325c04a801f00a2172c2e6862d1d96076c08380b48227006c0028027010e05fc0f5805903b60a0c635801d00a217342e885d91d96185c0898c9701a63464092806d02da0e9423083e11bf1016603180490c623c847988f371c5a014402c8f1d004600741aa8339096631b47298c6e83d7006c0028027010e07ac6e881eb0daa0adc68c8b1f01ae325a19ece8f05890ade0bf80630092068464b8095003e01442e58ee10d0216dc78e82e9067e16a46f841eb82fe018c024828316c2076c09086311e423c8c7988f371c5a2d7402880591e3a008c1aa8339096635447298d528227025408941b38dee3242043c17f010e332c1418b6103b604843188f3116ba0144654801d0dcd021e172817f0ba6095c5d1833d1a3206cc635801d024a0144516808703d611620d9c2e50ba6095c04b82b71a9a06cc79a433d85ca174c12b8dd1012e0adc6a681b31e6a31ac58e8600856f174c12b817f00c601240108b5d0b96067477086810b6e031c78e82e9067a12cc1a98df083670b0c0bf83c119960a0c5b082b703b604840d9863105ae3cc46528b5d06de32a4373cf2318910f0616185d304ae374416b82d905a634645948c9706de31ac1e086d583ce081437d8d4c8783013c01c807700f6048437285a500460f046f640278036088401341d9824a345a013c0050036009c6798be7089e076462885cf19ba012412b811118f200940978397012617d20ecc44f0b9e337414281d919be33bc018820500f603ac59841d984ae0a1409081d90d0705fc02483970056024c2fb85fd1d963c842e180b303ae065c58d428582fe3c6c0f381d70c623bdc142844f9436328a142c04904ae0e5c0eccc79022303ac6774027800a05fc031804903b2113c33b86350222009c3418d4d0bca2c3c1424611887e17aa142c0270cee05fc6658097166a0a143d08ccb012e346433b8c971ba2009407b86111bf6067450b468382fe1bdc31186e68c6b019c0bf8125143a2fac68c828303b618c477b857701aa3292227c17f0c06113c60a86f70c461b52227c68302fe1bdc311844e8c07019c0bf812909c6305431a828303b618c477b857701a62f7a271c68302fe0a0c0ed86311dee15dc227c0db01ca31d20ecc00502fe018c02481d909c619dc4b28111982a2fac141860303b605b43198f211dda38b4227811092cb00144b28b0f12ca332c4f48dd0942f031c2038b0c93d3346404b867701ee2d446fd498785a608ca4b2c17f09ce188c04a86e792ca31d40758cc289c70764002817f09c630542738623012a1b565ef80d317a5138e0ec800502fe138c63584e70c46025462480d51879138e0ec800501e2138c0a186219ba205fc27380951921138e002817f09c631ac14181db0c623bdc2bb80db1891138e0bf8f1b03ce075c3188ef701b603c46e8857719850b960ad815919950766090800502fe006c0ec82e509c630545f582830246076c5e986311dee15dc5ef80d71821138e0bf80490c421b542718c6a8dab19dc111812100c63c6c01886e703ce082402e8e4b03ae0a541c08f211c5a1b541418dfd07aa37c236ac9e9142e059c692462198e204840bf8f1b03ce075c3188ef70c4119de0ad81511a3118866fc8d230aee048c66b80d519390b960bf823105ca31ac5e484e3943a0a0c06a81db0c42)) (q (ReplayFast.packedGroup 6 0xd3617e834c8b77155435145b78d4616a62e385268aef1b243208e1889db059423b44e78dc6249215bc4f5056d138e29a849487070e0c3ad436f89e60dba238c2ad0515116627e85ea889f0c8c20043dd8b6611ca1e0c237055e096a1d7c6a30d7a13ba1c1c45b0ea10dbe28984ec868305cc170433f8d4e1a2a19cc6e30ae50cde27e83ae866b03041ff43138912121c00c4273888e09ca183cea3058d0c0605e83fa85d30a742d242e58d7a1a8a16dc29b0b490b5611c828c856f0194031821485673d7436142859ef215ca139c06100be059c09b4215890213ba105c00d035907ae01e807883d300fc0d841d9811231820dcc025008e022c0dc8397033a175a0dcc12f00d506ce0118359068a0264029416b80560aca0adc03100f1026e28583c8810300dc72e4059806a0e0c02e402786fa1bc200dc30105fe153a002c01b000a009c02c808117f602340448d0f1b3a31746738b75013634d4791803b021b042c088409b8442071c0bd8d9701362bcc659409b84ae15dc76881b88103016401380830102343c0458c5d1b3a026c0758d928137343c6738c89012a048c6c9803101c2017465980f7169e367a040c5e300b3009c04180050036026c027808d0112020466e8cfb18a2016463c80390342050c085820902b62b4a02cc10d04420162089c46f07b50436027833e80b333cc02c825701262c6c76880c48103009c04d8089011a001400d808118aa2ce4086822118d504360bf828303b618c477b857703650206013809b011a001400d8081021a0884089410d809e071c08681a1028608146a38d5705ae11c2089c081004e026c046800502fe044c68c828303b618c477b857702d63292089c17f0342079c0eb86311e6e2c6c06980e7060e3742040c01b04420202086cd0503d6345a040c02701360234002817f0102020c024801b021a346463d8283012a007c0ed8b350c6204847988f370b763c8c1748d05038e015c78e8355066a12cc1a68d20821b026c027800502fe009c041801b021a071c0898dd11922351c14180951e46048459a4113822602540ec81eb1a9907660bf828303b618c477b857709ce048479180dd1951044e0f58c80821b009c04d8081000a006c0868c91012a007c0898dd0822304440adc2db05aa1692089c17f00920a0c0ed86311e623cdc2dd80571e3a0ba41aa833509660d346ec410d821a0b5c027811308e201bc1194113821611c4088c1451cb608cc03a83e0821b05fc6fc828303b618c477b857719ae03746ef409b804e001400d809b17ce04341108cf2821b04440868c510116173c66e410d98f2173c66e828502420b9466f844f04ae1a0a04dc01b0442026a085c20b0429026e085809b000a044c0868c10822703ac6e8862303d1042e002809b02b63044056810b0c6a048406a811282b703ac086c0d702b5042e27181d91821026e002817f004e026c085810d056e09cc31042e59e4608140a482a304650ade15b809509ce31ac0458d18856f31ec0458c3c84e705fc040804901c200c402e8273192e02546fc8ead06da37b45a68df084e705fc311860709cd0436002809b0c4200140bf809b01e2042e60a827317a5026e0bf82b701360a0c0ed86311dee15dc085810d01c2189215bc1210c06076408980db1821044e0bf811302b5076606e80f102b705fc60a8bdf050615dc7b081da8227319478d81e703ae18c46e885f9198504365e9812317d5042e652812318e9026e64b81231a31009e00d8221004e364c0138ce71b2e00140898b750036026c0e38d3503d63174085810d02b615dc06b8cb282b700742fb8e6b0bb217440368053074a0d541ef8d9c821b04940738d0e82172dd469a81eb18ba339c0ad8c89012a04a408685771966339c5ba8d3503d63174644812901ba343c0ec81e7021604a404a801d1655076600e864500d60d542ee861702da367423083e2821b00742fa409b99ce365c0ad8b9f19660adc62e801d00a217342ec833700d601b428281d900a2173476585cb0136056c5cf8cb3012a0b94059810d05520ccc18943378252076215bcd9719ce056c5cf8cb3056e0762199c17b16ba3b340dc42b782b62e7c65982b7012a007c02885cb01363b8408682e5055206e40bc817b1de634d2172c0dd1652343a15bc0dd1a1e048c0ecc0d71911044e00d8221004e2fec0028d9703b2364c673815b01d6044c6448c5d012a009409482e50bb23b2c76e82b700d601b4059810d0a0a0c4e58c8ae503dd0b962fb85770de90ade01285d91d9601ac159c197016507660138d9717f6364c67380eb1912044c62e812901d603c40a3877c822703ac644809502b600c407080f100ba32cc07b8d0f1b3e048c1a0402780360884013408786ca0d32013c08719e6009c0aa815f19ba016665180dd19dd009e0138087003600140898cf303b2337402c8cff038e337c628801d02fe0acc02985cb0b9a1744316866f0c2e075c0f3810b00d206bc24784a5062633da159c05919de33fc0e38cdf056605fc06b8ca304ae0adc0eb81e7035e129467b80ef06ba33f215bc35502fe018c02486311e423bdc79b8e2d019606fc19b84b306a233e2159ccdd18a200740bf8c79025e28b40f3810b06aa184c2ec806d074a0f7c67d41d999e633bc628801d02fe0b5c07381d900a6172c31682b703ad07666778c51003a) (ReplayFast.packedGroup 6 0x114c5554ef5889a2af219ac32906693bce15085f49de31b0c3558b949dcb15442a989749dbb059c2354ed98826104455b4c6d98da12c216ac10505a93b5e056824e9da70a9c12c4ecf8b5e1692762c4fb1579085627a82149d83158c15785ac9d7702b4082814c9d073a242fd4a178aaa285a6cfc2ad124a3a0c2fd469f9eb23a7449243af875e14ac29684ef0d3e10f21d7c6f3075e1a6c6cf4eb7863e2daa052c0a502313ad662885789d63191c59b4c798d4a17ac3718e8118f215d2263c4d3090a131a751c45b156d04e60b381389967134c6594ea18d822dea73bc481168d131e2b484c69cc33a041294e5d8c86093272cc4cf0dc5395622d8ab49ca30b2c75185749c9713d45284e2b802206c2698cd31020137f626884c909ae0d2a6fcc3d9085611ca6f8c31f095d37b62898e2a9bbf192c59b4dd986de144c35e87090b590c1e1838e209ba30cac6e4c1ab095d366e2b182af1b35371e740824e9b8b14543a84dc3855a3cfa6dcc4fb0b2d0b961b784f305c90ace159836e9afb154c6be4d9b836e343a6bec4f509020eba6a6c4fb15bd2e467bc857892e713ec27989728bb7022c2ed4b6f89f62e425a4c08d02d92d1e27d8d7c8c0b05c42fc418983123532012c0250c091bbe27a86ee968b09f45b74b3d89e62e0a1cbc047072d2cee0308065168e39d45a28063167a089459d82291692150c29d8d9a9b6b0bdc1ff4d9f8a6610f26cec06100c60b526cdc4b709a20e0a6ccc0ad07fd365e3a9844d0eb9364e05682529b1f15541724d899c6a07c26c2c23f04d935f60cf84969af70fe429f858a9acb144c28f4d5b87b211ca6abc6a706dd354e0cd85030c013546009800d0361353613081c49a8f06040e24d3d89f6125269ac5270daa15e2698c09d020534960bf81be9a4713cc27e84fb1549348628a85131509322e6128c8b1c1d346627d8b7d0939345e0188e609a27153c17c8cdf891a0062054c0a9023d1e7e66f8d628f03344c3cf8781033e1e323cfc19703361e7a689c7690ef206943b54d0f8a2a16b438386510d62096429a84ba9a1700f403b4d05846e38fa67fc4b7037533f609e807899f713ec28f45db804a176a67cc46d0b4933de7368348983f10ec60f4cf38cca3d74492461b8c36069a677c3b507bd33b60498ce782c210240634b9f82be2e7a0a2c1450b49338e211847a99bf071c69d4605825e022c03645f18be218122edc12f0bb5337629f83fa8e070094045870299af12a4665c54907fd330e3728578996712142544caf8dd215e216cc6d50a490b4e16c82d2995314541578750994b192c1294ca38aea3a741274c9d8f6e169264bce1d19231b544924c8b86b6384a644c503034a094c643cb4d09390cce0e383329903261c59b4c7b825a2bf263cc531049d31d62b985390dc131c624084f5092d31be24284aa98db138426f8485095d318623f8494899f3a6c12944cb899e14f42654c5f86b23752381c12f0e05316e285807507953156177839298a31b8c624ce9b04992d965b2857898430694281849c8e071c0c0364b738ad609e45b94b2d846e2cb20d9c2eb03652cce599824c982b071c6054c118df6301e5a6824c97f70bac1874bf785d61734337830e85d316441744beb858a2f9e335870a8c270a943094be3890a13325efc5490a9a06425e9c23f17930a741494bbf85d60d5c1a14bbb8022005c5dace1f07f919c61c9830f0ce21a125d9c29f0b492ec6182854e814f029c068469f8d7a1a7a5d7c6a70c85185614d8614975b1b8c357849485b7164416d4ba98ab215ca5c9c50117252e9e2d98e6e870f0d4c1c34ba588020fb41974ba3884a3a625d0c53504a12e56240849497270c3424a4b9197221acc24b852f0a6a15d474e8250972319243748251171b14c42ba4b8b845e3aca5c4c6cf0a4d2dae2428b6a89c73a0435584e3049d2e162cf83cb08da0fe25c1c511090613a25c0c2a50a1601d410b4b7f855e0b1a5bec6af16f71b3c2904b318aaa2cc25bccbf51ade0d646b84b778a2235ea5bac6ab0da12dce2d8858896e302b41284b6f8b622db6214858a96d713542544b679c5216b25b2c6e31d363d625b0c24f16bf192c376857296bb155c5864b558a1216925a8c41f07f12d3e24b8b4d8d66192259cc6e30ae92cde11b824e966b11245864b319cce2c62595c55d165315d458fc5a90dd12c763718e9b16312c3e2ae8b0d8aa23dea584c38f09d12bd627c81d3051a13ac579c6bd0cb12b8e35186b309292b4e35e84ea945b120424b4a1d85ca13aa50dc6d30d45261e3258986942f08e474349e98b8e1a8a4c3c6ed0ae9259601e807a831f13e40e986f31e560a1a0c6c18d031e153a1ccc3cd05de0d247d78398810f0bd404347a180ca0f3c340475b83f601ea3a8c55f0b591bee27d86008df3120471d46f5893a1bc671c85748ddf120424d46e7856613aa372c5210dab171c374468b8cbe1752341c43b072519de01680b48bdf0d742f7465d97c613945ef4645808e3bd231ac043094a06c2319c043003118c62b6854e80ff12bc283850900fd18ae05280d08c4b13ac311c2a703a20a42310ce810cc9185615c823f0521184e03a814e8c0f1454290460382ea11da300c47f092d17e621784768beb16c42d245f3813e045a2f1c5130b59177e18e84008bbb13ec37945d38a9212a22e7c27d0b15)))) (q (q (q (ReplayFast.packedGroup 6 0x78a804c4ff117d3e0e09f8f8308a2114c2aa8a87088a2e442058fcc9faf02f421384009ef302f47bc4f83860604fc2b885070cc20f242da84511f6e078e03881e31a023f5c4e54ed78816100229bc3e50a6e3b5a291c453147504fe75184f3027e23f4289839f159a40245238f61138a08dc2918f830d9d402680483051389402655485611f8a0a9c7fccbeb0b593e0e74d824d032e221277dc2b91f0534062a48489090e3bec1ff413f827e0c9c75184f30aaa0a7c7fc83271a0140060cb824c827f3a8c71d8303027e13cc2aa829f1a023fe635186f30d7a38a434d900f0a260e3c71e8ffb09d207441538533052a04147174d018882403a09fc5551cfe141c1e48ff70cc213cc2898d01027e3fac55c4d019a02286a7fbc51d1d6e0f8a0f1cf390c2a04fc1ff81e31c3d340621a84371a013fae20083ff0afe174a172c38f08820b9435186f303a21af4714900105213f761f283f89f6f155c508c57514221ba277ec34b09993ade2838eb68cc3141c5d943059d820abc5f54303860a0c0c3308fdd08a2241471dc51309e60e7e372892486070c0c182c305073d36d62298a86860b0a7c2c88507064e38ec2d284a90afe3c041fc8401079604fc7f543039fba198418284f90aaa0c0c5b0c6a31423171c6b24303888a10fc50883a1154626bc00b801106060bdc2ab82371dfa0ffc20580ad16c128466da8a111e3b114c5584db588a626e2182c2bf060a0a7c2c88ff88cc340347ee8661060a13e47db85550de61a6c71485970c961a8c35e829f071a3fdc11b8f1d1b693b5e76b83fe9e3b08dc28383271c763c742574ff7a01227127dbcfdd0cc20a7c2c88fb71fee17d2808c9c5088226c27dbd011032e3edc44250119fba19841828fb7159a2714628c23718a13ede2208fb7201f116c5444fb79fba19841828fff1c763f5c55c4305860a0e7a508ce3b1fad0c1619385071e72185408a81e307460044181830514223edc254837d07c51986330900d91fa402e22d88f2a013144c1b78ffb09d207441538533052a041421e4db5849e0e8405683031b6940061538ffa8cc313e414f8591071a3fe480182bf2002198416242bf857e3f162b5823f053e3f12803c5130ac216b2802c29f0c76199416282cb054e0594148814f03a2019c0f85003948e116c51e5001855e27147ffc45b13753ff62148fcc8cc3198c33086c11c523fee28984e90a5e16b2164c29f0c76199470c81f503a2019c148814f054e05941644ff98b6a16947fbc507073d3fd60cf88229cc710c47314ff3832e3d0278ac55d1e293fc63528fef8cc60b2a7f6c4ff12253f1614882251f893fae2a686c485b716c416d4fe988a61fd27f3c1a51fcb155c5b74fe3888e11143f54fe18a2a1b927efc4fd09fe23b27eecea31fb711441794ea39d462b2a7ecc57f09513ad627f84fb121d2cb60d28b2c9c770c141d14b6f924a38ec371853518911bd64848ad9034a13fc5b780ad0dea0c2475a46f5834a13fc37a8c210a62301a75ac40108162adc75a855b0a6a38ea7ebc2370a0e3ddc0c98c509cb339642bc4fd5888a10fc54c4fd3854e17127e8c903089a23e277acef5159d3f3e223843f0ffd3f3605e84009f97103c2098a6e9f93114477b4fc7888a10fc54a4fc584f636127e1c1a5033e207a551cfc3088210fc5514fc3959a111454d4ba19d022e827e0c9cd055e293a7dfc56d091a153a7dec1a5033e209255cc45b08a22ae2404cfbd159a110c4044fbd887e111c4004fbb929611044af4fb9844a0a427d2c5490a7e3e927dbc33500320bdc1e5813f07fd3ed67da879d0886257a7dac43f088e1e6a6e3c5511b8d3ece4e7843f138d3ec67d88a330882291a7d8c43f088a28c254eca9d08822b1a7d5c1a510393ea621f87749f4f104c53547cd8f9610fc3e64fa583861342728c551050936660b38e5084a33a0435582511b32126a7d0c3090de13e7e020832e9f3b02b459b4dc79e2a17ac2988dc69f3310445594f97832e223a7cac19b10653da627a8f689b330c246cc4f93847e0afc1484f919f221fb422288089f2311242238aa29f1f109c1fd4f8b9f16111422387e69f1b11243bb4f8b953a11244014f8989ee2a2a5bfc16716fd3e1e7c3894b08921e727c3c445088e1e5a7c2c2af1c913e0e13b8d848b8b17142ba4f81855e2cb2378c4f50de22e527bfc19f16593df60d2819f10293dee7348b949ef305bc0a74f6f8c963dba63ac23718e93dc622d8ab29edf14c41264eb182ce3ac27b4c4f911a13d960cb88869ec72ebc1264f61847e185415c856b04f208941364f578ad609e41364f53867610442b986e90d6e12e27a8c2370aca14e27a7cb4d04a53c165f58ec09c433c147104bb38b222eca7a6c16505953d2e31185ac9e9315642ba4f47834a3d0611b824c97630c0c5d84ca5994a165a5c1c6a30d7a2e0a475c4f511d53cfe27c84f711413ce614d823f05720a4a79acf350a0614044764f35921e141455248eb89f213dc4754f2f807601e2796c1670df93ca615786fc9d630abc7584f2789ee13d454e4f1d8326093278bc19f0c013c562aa828498a3314449242fb85f61c2a788c48109ea3c1e73484969e0b08dc6284f01876a0fe41f683a29dff3d64127823713051f6e08487da9dfb387c1fc83fb05ee3bee05c80189d3b3a742bc4a1187f20fec17b8a109def) (ReplayFast.packedGroup 6 0x10e40b8829f017a10044b2814e8873276409f83350aee09fc7ee84810aa60a7c23a8f0107b23c74746862b1bc210e4663834b1ee30fb46eec31707f1331e6638de11bba10d420485eb1ee2270a746c29f1d193f760b8813e866b15341fc8335062e3faa7ecd0591fb137e62d78df89fb304fc2d7829f0b223b3c596850d17cf2f9c7ec4b2d884604fa4ecc9d914b60abc59644ef871a13ba78ec8ad11e6259a596c91312ee27645968a5a9e0b05c423d4be797ce04ec23b4e9f890213a26c2ca4f059224125f3c40115b70eec239496d949e24144e68fc1165923ce2898f0511e614824afc19b0b8115de7b1829f120a2ac42b0851312ce069483a85ad054e0a440e8857720a1242e2b08563138523ce21a90248df32f9c2d644338ad216bc2158e9e84a32acc20886f8827f094409f84331a311be681d8a7c8867094482f4331815a0fea128c251066208d411f8f1d086625b456d890913a60694126864b0dda1bd62ae857488670cc42a686f51b0a10cc2408f1d066208fc2a986f9117223f463a83e711e51be627a81a5145910ce1288f1d066225bc2a684f5121608fc4ea856308651bd620583008d0f08d4743449b88822a82219c1a5159a1a1c219849a8d0f12042a986868663257c78e833104a22b6c09f86f48d37110434d43319fba257c78e84f50902155c198881f1fba155c4af81a509ea1be2803c54907da3bf266fc48b19bd3f7678e825115722b32720c3091fb9257e78e896d2016401c78e855309ea25544af83e70822250481d8fbb1fb20414720900ea0173c744b68d85a00e3c7445389550ab63612803cf1d04a225ba78ec4511e39400e0568f94995f32bc24b4f1d9e3a404c2ab9007120613d42409002a00f404c0d285031fca3c72801c3311039301e60386ee9f73171c70e449b8aa606942f586ab1d02094c12680ad0a6a126c1ff4f1d88a23c727cac30908013c761288f1c9ee308dc2b186ba9ec7140c27a89128baf19b42eb4caf8d6632ba782c5030aa6286a778cef120a128b651685789b0b13d46c28f0498eb157463a4f058ae628b671c8a2c9a333dc456342519a3204fc1288f05158d2d9e5b386cc9e0b094468c813f1ee138fe15785131e09094668c82511d4536160d28f94966708fc7dc8d848b8313d4178cb7d1459094624084f50aa634647b18f6105e2170422d88f31376255454481a50ac608dc22085eb04a238fa343c23716651706240855312be23f455489c5034a158411b824d0c92190c35985390dde0f94184906d084a0fe2178cf631ec234641d282f1201634647b18f61090217044dd8955046e069412686490d662d1c43d45c19a323d8c7b083a508b60bc624084f50aa604844af88fd155227140d28561046e144c80185c120d21a1c36184e9049a117c321839305e214e2801c55320d217aa7e2c62515913d8e68c90671f8a0a9c839900320e2401c80581a509ea144c83a85ad086a14c47b18ffaa00f2fac8035073a00613d42a98e48a00f401c4aa5071a0e2144c83a50678902154c8019073114e23f447988b90a260f9c76090670e0d41ce839851320ea3b047ff507589ea39ea839c95f138a41bc5965071a00e2aa2837c2af138941b6549830d14e541ae4398441110941a611b855320ce09461f282509f57067c7d55067846e159c35d5065820a0522831cb450a7e415a830c4511491346668c905e89370c2424d4d19a0b611442299013155e06947fe85130612346282fc13f1f9141762b085631379416e228811a9d173a2c7a050598a9a415e05e905588520fea829c4510a45414624084eaa09f144c2754b4d833e2d3275ac4f31d6941360cb8894a09740dc2934b4d9e822d345165049834a411e6038a2c95d32ba429350459c3a40dc162504396ea149a569c6a309022b4a820c621049d40fe24185650a2240f60db84baa0770c747eb4f3597620e8a475c8eb1e6940e600d83529e23154c788501f8ab6407a81bc5c70ccd40d629086cf0d9a1b047148624a06700f40a650318a263b02817c27b0b1940b61128263052140ae2af8a6ca0531a6436650278a3a36aa812c6cf0d9a1b04714836f0c463fea5d4c6070daa2ea2811c2371d0d3cfe24284ac929f3cfc4a788aaa04301ec0a64631890a18c2142c5970c96093429882848dcf1b9c27b84f911d11b9e550850512110cae373857480e3141c00880710656330a687c5631a1d407e24185111ea540767f58290827f04fc7fbd0131fed406e05e896502994066207893ca02f120c28884eaa02b157472845d387f2167c2e9501388a611444a9500f92be252c717896c972315445c84ff792be116c4aa494f8a0a253a7f6c445087e2522149c2931fd7091412380189fb712240c84e878aaa3a1a7ecc29f0d893e0e222843f135d330e1d183c896c3156c2ae89ba8d371bcc34d8e2e83c710a413e858e827f078c1938fdf03c604fc2aa8cc308a23e0c2228b609f070c9c6da4cc39fb604fa3a8c51319851896241851b0c4a1d420f1c13f03c61144181c4f309fe240a179c4f31fd9078e7c181e3027e0c0c229855505e6144c5438d2b888a286a181c55505e6144c2298a1b060639fc28383c91fee01c4330846308ca2ac47f581a11a023f646954f8388a204fa0f1c13f06060a7c2c885711f0613c42d285b508a2078c7efc4f31fbd078e27883c909e6)) (q (ReplayFast.packedGroup 6 0x86287fc48903523dda7e7cfcf100e110c56550fd8a120c9c03a8cc3017a3f7287dc4f31ca11be615686f9198d38e622386a4989338e437d4499989214d424c4fc3843e1322064c093019106f60bd81c703793e5e41989690336229a483cfc31f2e241a775ceeb10f543e629a824ca1ef19cc34950f589f63f9204cc09921413b267648494a1e70ef40f54f7b89ea3dea187c02d061d43c62b68274851b08e40e9828c9e4b178c7928c70a1df067c489503d8aca40f2195c4830a220caa7bacf75170d43b634c8642a1d70aa41624cff890233fa874c19b18e13a760568f5908163a72873c1e1052d43965f8835b1aa92d4e0078b52a1c7067c7f250e1890a437e28383270951437628484aaa1b70c9c1fc50d9981a35ac0e38d429a2b023468a50d7802e003c14f901c9ff706040f44b438126054c5a149e7806201ea4ecc2b5047a0a1a258c5070961265e29f89d88b93279c15a89968a5313cc29486bd09d23fec29585c88a531c2435185290b5942362b281b72119435644c8839034a20924bac197033625d2869d0d31246065c45d50d3833e066c44d50d189fe16da867c097018d43360c281e8a1970a8c0a550c9813e0462863c2570195431676a8aeca187101c20b50bda17a2c321b1c3631681430617783cd068942fe00e805291bf13fc27d88dea17b15742ad899ea177003485d4289847a0a22625c06300c2312a85dc015065d11ee756847a835b00d40d881ad0a1212a2791c5af08f507ee79181fb03213db62428f6ca1730bf41a9436d86da01725f5cbeb1b89011e023804904b931d62aa8c749fcf13fc7f342f18a260bc285bc51516fa180285ace1f07f142ce0d18b18a16309dc0b782dca15f110c3524fe19fc22492750cea109d142b60218f5a95a7154c56950ab89e613f443b50a983be04fa853c50b046542960c581c484d306241a99039002e09a40e250a382c210147464bbf87a62efa850c3cd05de0d0a84fc09502a2043a84ec079073b00441ce45ef803e17ba187c2eb06ae0c3a84bd0970cc5426e0cf849c9823067c6084b6b864614245b54c81815a320284cc6eb0d5211aa84bcf5521293e3e05e8f8e9f3b3e741fe509584720a22000c001018d424e2048d70a12308e429c508f9d3608e429b8538a11b08f41548258a117142466584aea11313cc303439f89fe0e7a843c925210b1ba4841c5c7210313ec6b2507f86462daa83ec07501353a7e27a8e9ea0a313d482841e38b62078a6e8c50b1ba12e5627a8b949eef141c7bb46058b5e181282cc36b07bd3b9628490589c4f15547724d058ad6389a67fc5551a09180e2d986028cf712dc33d8cfea0f7154c3525079888217aa83bc41f08ed41068208cc6954f13cc27e8aa6a0eb08c410d5073855a3fe27f6c0cf04e13eee7f68fbaa0e3121c18d84a8a0db0ab449450698a9614f41375067854605cc0a7505f8742024282cc489035212aa812c019022a0a4a809c171201f108c23b500b83a607ba276c4ed058d4016415841310653fd602e80fa975f2ebc2754f6784723d9a643c197190d3f7618d83ed07fd3f667ec8a0d088227f27ecc43f088a27ea7e6c50509f228da6a2c5ab1a893d9e15682888417004c1054f5b85ee006278ec3a1090e0bdc2574e8d8126031a745c4e503ad3a0e21184009cf315242574de19572361655884531599191e323824c8783158c1e04cc7855a0b1a643c2c50c422c62610c1150156037c0a44b1d83a6256a4cdc56d163a153a4bbc97713352f9e1568978975b14140fa485190a23d6c41e4b87832e0722596c19716312c7612082430031214615782b510a127ae222846a933727ac15a899a95b7387c00c80b907f5296e08f814c93b31534136497d855a25f24c4c17108e925de15782ad1311028e328870681430284051854e9217155c485496d84f609b24adcb19055a3a0a4a3c239046e2602489cb1d124923ce7458ec091ab06dc73c48c1855a37122bbcb870b6d13be26786ce866313f42db42e5922e0ad449342c989fa2c3215fc2e508162cb4172840b027e3ad40a18577057e155c46a84ef12b50afe172840b066215dc75a823f057e296c4bb80bd08020c2448981a51bc20b222bbc2e511820cc411f88f3057e23ec22d857691e73ad4198823f053e0afc479857686630b94205813f0662050c4a388c112b7238c20888f8928f0b9420583311d6a04fc0a188c10aae13bc46ac9470822256a460c557066b102c05e8fa108010cc675a82e50816154c56d89d909020cd446a88ad11820abc11b85630bc61c1474d86db049e0f94198433593b2102c14f83351e3a23cc4b64adb827e16bc14f85911d9e0b942058bad0a9a2b6c1fc4bad827e0a7c2c88ecf0b5e2f9a5b7cc8704990b9609f82e508462cb609f89378b6605cc23b42e585ca15345968300915712045c942e585ca2cb44558eb5017a100418485790dc61abc5ca849d18423fd2455cb2d1d6a0b945b78937115615e47ae80bd20092dbe24080bd080215e41848bac82870c741ec840108e6167c1e5814308e91bbe1848fcc89df06945b7443983a213ba172cfd91ece10e411f8cc71fb23ad45968553053e0b947de80bd08020c2437786b30d561a8c6c2844111de0b2451c4de18d563082663c29f165a04fc05e81710802053c1de847485cb259c1728950887304fc5968eb51fb2) (ReplayFast.packedGroup 6 0xf3462a45cf8b62173a85fc089217d2efe2018bbea13f048c84f413b82764322625c05f1895409614f9024a0eb0a8483a504789ea411a142c5550509452e27f8a1a9ea7156c7a94dfd8ad237f2301c4230c05412627c9048a293111419b4ef189ea3bc27dfc2411f7d443e533845314e5433e2a8855512cd3a5601f8e949c0b022c88742d182b2433a166c2cd05a216924f1ce0513c60d6c1ab8c1a9c0b3834702835d1839451e21085af08e5451606080b919bd450e28383d9063e0f0a8a0c427089d44fe2238edca27b154c2db513ba27604fa752c4291d4944ee2858bb2a273145450d51378a2a2d9a89ac569098e08b45f15133888e17aa897c38b167e0e22894c27b1cc5449627e851ea247070c0c850f788423a5a1a0c2790681029e27e8ae8813b029c04e83faa1e30c541fc50a788460c0214cc26d04de029414c46e58dca15d2832c0ad20c941662428f769ab710b46ad45cf8ad2173a80bc50b05d13ebe23f903c9e9f13fc2f5430785520a2409183069cc7135c7314f4389a62dca3a8c4f30ea13cee4a28d9b925a24646cd882a95c3144c28a8ae09e6f13d428188d29c6b01a42248e3503e92df627d851316fa2e525b3cb670a3d276628a89d89e43018c79d4ee984560a42300cf4f0c013b460cf8f4f168d3a2e223878484e309bc11582709ccf128c26e4e5b93ce03e2724ce8f04b1354e0cf8cf78aaa1a8c2cb86b30c963112677c503034a1abc74d8c45a1f2125a40dc19f1035214e8718852828f053c0a3829f01512dbe11c8b6e8037006c1a54c438a264142620c3d308ce100c1a190f7082d30fe33a85cd0686021402945ef812a17ba341c3cf0d0530f60a58039029130ee01f803b02992bce0e9867a89d713ac5798286987300e403c4c3792fa263a61ac4ff0a2a2df46a94c33862612b2569c4f515a530c62aa8e48985f0a940a4445988921162616c22521e130ae2cf85a305bd30a61ec83ca97832ab42298ac896eb0a6c1704b078a7e153413743418b660a8c1a049e58a160f7a4ecc4fb08fe147c5ba84948d0b07b4572824c8cf713cc80b45e98a1212ba1e4c51309e6147a1ddc2a5022a39c40ff8146876f399c7f94379880a096a087c9d91e86075c1bc810e873b0c241c6907c86fb0abc162434d87f60dcc1ff43458a1604fa16bc59f00ee0f220edc54b0a7a09b20dec2a305c506ee1dc839d00f505560c08632810f30fc6198c4302aa087c61781bd043a30c40bf836b07c644a46229059010e08cc85381e70376187c7908e8b224906ee11989e517822c1c0dd8d25185a09541018c351d9e09fa0decc4302aa44a4622821d186241641d2808702fe088416b8c37076e0eec61e8c3907a2139417683950d0a1a2479b8ee91a4a0ad40ed4155810e310c61d8c3f225231140aa81bd07be0d341d283d513ca2f0410e8c3105ae0edc1dd8c3d187213941ac83951f5e0d121a6c2ef05d630f46148c38837b0dd461c82eb13ca2f041ba8c3900460d541ea83450cfa17540de4155869a310c61f8c3b13ca2f042f48c3d185230e41ac8c3b188630fc2f48c3d185230e41759129188a0f5404389e5178201141a2867b1e1a08841be8c3718560874046815498530dd4677437d987630fc8948c4507aa310c04389e517822c1c0e38221046630b461a8c37040e080c72d83e306fa0dd406e8c41187230a420382eb04ae057c67b45e9987630fc8948c4507aa021c4f28bc105de17a40468c2b1da20d1433a8f21046608740f38c3102fe3a2a33dc3d50cf605fc10e8c309da327945e0835506b60f8c2378c408bd301948948c4518760f544f28bc1008a08841198c35043a079c8918c310bd22c86272817f16410d3610f8c2e85af2c1c1698c34810f087c61784b31886088c62284b71876021c76884dd069a30fc82c8507079106f689882d680ab06f4010805493cb310c61f89e5186505566188155225d44a61118c3285af0b5c61547a182ae1e8214cc22505313e961208fa51f7d448e61b815f1852055406e8c2a93cb0e041118c4500ba004410f8c2f13ca0d2c61d49e5a25230ac0ab9123185210244f25131811a014a32fc5ff0cbe105a896c5ff0cfa0d1a863c36916213b361be8f9a99ef33dc06541bb82fa071c0dd40559d9a0152768d12d187d39360038009018e3b440dd49e59d5a30e402e8e4d187627946198679044239ac8638c369c9b00447268c3ea25f018c787512d86d6310a895c2fd1c9918ce17c863285af0b5c61a512981e230d2893c367223144965888c3ca247038461a49e5896e0bac1ea83488c430b1431090008be70fec18085f293c7381c1ac8c22930b26144ca82b513c9261615782ad130517262e482af055a26124c9c993056a278a890c153080e032a88fc0070685447649088b9034a273a88dc2ad055e26025f3c2af17cd20a64148f7d10c140ae2b0902aa23300dc02e5117855a392234dc4f70d352c760d28b1ca22b107c227511389fe3922796c4471e59410611c90409b8714245d3495b96323a6c331895b1b860a0c162511182ce3fc232ec65d17b1443e092816ca21b10942ef510b8a260e7a884c5070951332e1938ccb1eed441e27b84490d492d3627a8b4ca20b165487147cd8f9a111c2218a46a20705bc05e86129fab164450947bf888a11243df449b9faa126c5654dc98a120cb46e4510180f2))) (q (q (ReplayFast.packedGroup 6 0x47ae18a8ada9ef30a8c7bc51e981a609aa8f3cfcb14fd3bee1128efaa3cb3eac4184c2d847e0ae409f8c2ca3c700f40a74c2d9e7218540528c2ca32731ec3db43219c3e266a039c3a1064201cc6615165a28a0fec1fc83171c0945161f68e1f1c0a0ca4200448b891a122a887c549228a0fea245c549091638141fd50bd87da45927f6c21322de085a71ac0bd23252dd62828e3495070ae45ba424384863fb2540c1650205297e27e90788fa7297c3e987d693eb299422487de934b27d44d24a7594fe111453249f589f63edc7b590e310d927ce2899124934b249437485c7239a359454048538cd60df23edca7508b629aa36ed10f08a2116c5344289854a01d40a5410f821e29ec087845b14e105fe21191e0821f05fc42986dd0fb60ad449286e31eaa0a2474d823d0aa213ec0878b5d215e04ac127893e8fb7214c36e91d121791b764d28943056a1f6c36e485393ea473c85e417f824205fc42989f323ca043e15a823d0aba249437186e11eaa38a4326810e93e70a8c4d28943056a1b7434f8105015a05bc0a4485393ea24a427d885284b727cc22289ec82ff04848ef8a83124a1b8c3708f551c5219348f391e30aba08f4087c289050e096c12c8159012e05fc144855d09f6178c5ae8437127e3f9c08751e3924a1b8c7aa891923c63f9c34f909502ca22c40568105185d479e8ef8979236a276a819d03300ea47120dec5b302e606f28f2c91921de20fa3edc7db14e9478e4d5915f1315477e5f391df131547860b8814f0292058c75f80faa3bf2f9c15a89da83cb06340f24275814a09d28eec4471619476e35686a720a142f627d90bca3b310fc3eb51d79c3e0fea52fc4430892297a3e9c4410fa547563e284471449474e3d48447134547463d484431341473e3dc844313e11f663ec8449088e29823ecc7d9088a1f4a8e6c4fb09e62a028e2c3fb07de296a170c22105c120ae8e2882aa0670fec20083ef07da047c81951cb823e432a8e4ca63088229da8e3cb371e9b02b47a64c75861214dc63a51c5834a205a819d033065d470e46e843f11b53d367a68612a3832504222893aa36f0a9403a8a5aa35f0a948d74a8393ea2a0c51391b7134945ae2a4854d22d546fe054814899bf08dc66f51bd8ab62c328ddc167059546e680b82bea36f0aa48dac55d0b8946ce2858ef29cbb067c23f82371ea2397202cc05918e146c67f388daa35f142c03a8218a35b171c67d405980b21ad28d5c6cf229d46a626f84aaa06f0b2c81b914e9bbb006470f8ddca34f004c0f0811e8dab15cc36a9124a34b02b465151a38a0241e278fc5b305463c7a8d0c4f317212c2627b8b089a1f06dc687519f838e32aa8cece7d084233728cdc511229d46662848e44a32f0a9c5f551958ab2465287cc6af1d3643e45a3519589e614443725167846e459a8c9c427028e0c028c8c2a500ea142c10d518f854a14247674cbd881232f28c6c08300a539ee73d8ec09beb15a42c54ccf9bea333a8bfc0bd01f540ce0209032909715642ae884aa2eb08f411c8920a2e734dc2c28d4099af141c1938cd68ba7136419184250ba6161a752c56b1d4944b681f9029a05214827cbc0f31d5744642004e958a7e109475540a181420fd474a4da3891206042554907806601723f8c9071f2d13963fc845b0fe106b62728da280b319048054035806a016402e40cb880e45cc0654059835a0e0402c80eb043e36920afc15302be346a834d12d018d06b602c80eb035a030c8ba818122fe351c11590689dc713ec5b345298a2614a21a3c3d5068d01660d680c322ea06047718d470456463402c80f720d146368ba8400a3130a74148517d883e10028bdce1f07fd3b8e0c080351dc645fa6fac409080a37d20d6d175030245ec8c4917d030200d46a380cf03620c4c0d65189a2f645d40c091891a8e08ac8c680eb20d146368bd91891a8e0604115917520d203dc0d6918b8a920ff2834d069035946268bd917ea30f38141fe518188a228ea8bdc18122f6351c02c9175006a46048c380cf177600628c3c21f070232ea8c2c02d0621460e01682eb0621460610f838101aa32ea8bdc03522f545fe8ba818122fb00d40d88485035902ae2a480aaa2f7060477151798a1630a28bbc153018945d601a8181064606c28b9c3d5225945c6003831086571564195516f807606c27c6c4451f19075e0bf81d685a31014168516d85360a42694cd2908ce384a736ce6d05a13c162cf8f0485f70bec6e24f63880610146644adf9ec6244427c8ade96df067c5b74b9388fe2e4a8b5c01b09a145a621190daa12f436c2a48f76a11b041484b4e49884e177a69ec47f1a790b1e72482c6821304248aa4b2f8aa62cba19ec2a9067a42327bdc5531ef53a2659b8e8922a93a461548e9122a9459e2ae8ca294e71f642218a7298f3154463c516585ea0fe2637c4d518dd425e84b82c6a2c709fc07e51618b4211ca8afccf3058d45762798f6aa2b7144c8acc4f31435337e2798e868f4f13ec6a945e18bc20ab415a87a6922b0abc1568914824f049c16340ab8156337a8abc9fd088e1eea8aac2a90511454e11c9047833e411a725ce4b14a5331e0918cc6a2a32d344464879910a114c43c4e05816e02fc00c415182a238128a7c4ff0a4145360a980caa09f13cc827500b89f2402a15fc48f057d050e20f814298ab) (ReplayFast.packedGroup 6 0xce424d8d23161d450e55090b988a62a3a824c3391486412452986ff0672290c8248a5320c315c43e750498672157420785730dd2171c7258a37017a3da480acccb064e43fc7d3c1ab22f53da619c8f3794ae13ec5954e4b89fa149a722c5750dc61b043578e4189021bc49238c709c37112422087ca9b4f11145864803958e110c4014a338a0e425c51a86ff064e09fc7578a3308010ce619c855d0aea1b84714903094c3298420984111511298652e840f14c130a6283842d1d6e0c7c8a183d9185242e478d838494fb15c426f4a339ed2330a3cbc79708821e6a513c4df1dc9249e28485b51c891f3e05e8a331749091605e829d048a381229cc5391f4e2aca29cc41108a629f219cc5391c960ce42b8827f124e108c2ae85750dc63a6c3e78a271b4e104470d4da78466369a513c927084615742ba86e30f9e28d45138411125e1f248488a2e946b43fc8a290da944f15742ba8f5d0dc615442798a27146a441c2218a30946b1f1c83c87ca944f13cc80a4927a28202b42ae85750dc63a6c279904916190ec61c783b08f9f3a6c49687c51e8242440c99097143d1e4e14e82448a73392c19c8792892b120424a8e410a711e4e3e7855d08461e4c056840106121bc451f8a27245e104487d47938aba15d43718e9b0aa2493459b84f50f2628d435247cf8aba15d43718e9b084615443e780ad124e3cdc3529049966e1e4c51ac44312611f3e2ba86e31c92100418486f1126a1f3c8488a34924f15742ba86e31d3602b4824924d053a249c8da50498aba15d43718e9b084602b405f924d0de246d4184892707f2091470f4ff589e61a92725c3391c953da60d08f1b1a61392e3e6923e98eb13cc5864245848a07848648e7086730ce437f8c749c3724bc4658ff310b91bfe37f8ded8b42404a63ac339017a15c45198ba5209231d420889a498eb157405e857114662e942b986e30d5e3a6c7b44ba582e20a940a7806f0c26429c2118ba4946705c421691630c5605242d08476919f0ad46f646ff82e202f4211914102921004315832d1fe910e637f85ec8673157419c8e1b20c22ce219cc3390aba15cc05e8439119e332c0c99218919f13cc5198f5d0aa241e45234439817a10e466581931c4224c4226892e887315742798fb11ca10ce62ae85730dc61b0474d86af067231d45128a511c9612045ca8c7111560c240c98a330872233a63acc750aba13cc728843f149131d62ae84f518ea394421f893086730ce4830cfd706121abc5ca91f120c22942801d067200631e2824c92f1196412451f524d966e24d291fc4f3161d3b4e70f854d248607840da8ed32311249e11b8926a36b15d4371855109021bc436d83092499216642c91b51fe648fa42cd0eb10b1495644b8ff3121d494e27d8896a1e3067c7a04caf8af23d742a89133172243c465788471efa1db2928c19320b132be24084f5033e32ba927c193015a332a926c3e516a148b606080b906253df62238b909ed33da443088d11fe624d27b4cc71113b3df4414819b11393d1e2a88f690d4a43c49168fe7226527ae48489eb11d9249e11e8926919f24cc7a388cea497144489252499f0e1a92923c193061210e2899c79122662482922c4f91c71490e70f81e117bd487609882ca8fc748743f15241869e0bfe17f83f8a12315548834f138aaa4242195c4f306550c662438318801b3c4c0068ed50b3a1644018803314b5423e2aa908e86f315841bc51358aa617aa777c0451ddd33fe27a8cfe9d4313cc75043bb89a644d2123c247077501560e380548be702a42f94f518aaa3d42178c4fb05e122be35785511fce12045ca88b5115e0c242ad908e93af275c7f388bea0fb13ec27989d6887346bc21c907ca47f0aa44635049846e412263ac5790dc63a6c357848118ea2e5291ec443129148ee3fa8453100d48e629f916a953b126c5ca8fc7153948de86587eaa46b0fd42a752339c461b12918c43f088e1fea3d9c7b30886271a917c7cf08862922916c783088e22e2915c2ad1bd948a686587ff08821faa865c44308922a627f1cfe3242e112455050678aa217ac58686ab0a5e156c2ae84951379027e0b99067013e432a887c3011fae443c29f83670999489e05e8c2e8147028c2f15225856a178a911c82d088220c2910c59f0b42084a90fc20500f50f7621683dc8fcf1f9c901c4492405487621f87e4a1e3273c22387b29f93109c1fd842721e2381268ccfc91a313c9e58c8f41130539567938ad897832f042288e54a4371eac27b87b4a43338844994f8da432111c22489b08ee33e3443984470ee13da67b488bb09ea22fa7b4c4f90a06275a79bcf371ed2295a90cc7ab088a1ec290bcfe3100d30861528c20a42b11042228ac8a3df47bc109521391b248460cb8868a41f02b476d520da41a235c27b88e2a41b13e42828a64a417235c22088daa41324ec220893ea40f0abc23386fca40b112422189ae8fcf1fec22087e6a407110c54a520189e613fc471510982e604fa18cc31922113d7e1128f5ea3ff00ec01f814e97c712145f182f51df930ce05c80c1186547e618d91f8a3fb16cc72151fb847e18928face1f23e947e6242832d064147de19383daa3eb381476d51f38886112454b51f186463f5a067c0cf062547be797821684e3152c13851ed865a0c4a138c53d04e12e0e27b838f1705)) (q (ReplayFast.packedGroup 6 0x156c2ac8aba986f14bc5304993a236264a60ad06f148d2eb620988e893bb0fec29f9006931b263415a82af13b926364bd82ad13192e9603d8a5a92fb30dc15a897d13bd2cd62d7858a957f110c54fc447152529862a98f0685bb47a416e4a378abe44da3a8cfe30ea23e42519ccc51ba6095c6ba4a2d80d22eb24f5ce131c120d746124917922e37924ebc4850c62166c25449c18b6237d24d9c011069d26666b48c151a8106b66c681ad1b55265600f801d010d260e55f845b15a126062898b66924f376c62f8c12922f304c1ad8dda87fb15341fe48ed864e34023f0ca8708861f823dec7bd1995201690a8a97087e2a7a3f4d1f30fd11f1e3e387cf888a110422487f88f8f165453087e31efa110c54947bd864e141c7ee8cc3007645ec87f80768973120c28d840309711e5e3cb844924791eee3dd844908821e223ddc7870886239a3d9c7b3089211043de47b393f6110c3dd46719c3628c422187c6892302f45d2444b888611043f24393889619b41c943d1900a110c56442ab8eee110c4424215842a414417683d10ce104263e787b302120aac18387b50ae223b42248491136923b63d987cf0ae212445ae8109055622ee27e89b490c73d9c6638f588f9f042415583070f6a15444928f5d20fa17ac22189ca8f67042415589d3060e1ed44cc87b3081e27023d9c167088e42642bc47ab888e2d72183c3070dfe0aac08483070ae21f3c4eb8f6a860f042415589c1055604244e98307087e272a183c1090556274c207855b0ae63d7418389b50aa21eac87e8f4f117d1eae08482ab13a6103c2ad85730dda19ac18389b520fa042415589991ed6275c7a68dc6860f042415589d3138213f42078d3485570c1c08482ab0dfe15c42118a330d521baa261cee50352078426181908d5348143d584410f5d0c1e843830702121ecc08482ab210e26f42ad85750dd2171c2b887cf1c3a22ea21cc5131d410c1e08482ab084641f4586855b20062472155c6eb060e042443182ab0dd60c1c08485790dc63a6c2ca855108721aa4469c8ed088e10fc3d748af99963ddc42cc0b7017e0c4a354c0bd027e332c0c986a9087e248458c89808d53247c2fdcb1912fd10e619386e31d363d7487f90fd0d52381405684871eee064c129913285571bac183810910c6216437581090af21b8c3708f5d1e8e04fc21c81210556234a21cc595087e3ecc88e8a2c85573d5474d88af124622ec4c18eff051a42cc0e980950bf602d41558438915f22bc48f48d3932a22bc48b48598dd60c1c084885910c7218c46988ed8f62110c4e248d3887e111c3d78863a076295242cc595195e16542ab8e451f651bae2ab8c748d533e9c845446b96c22c32183c10906720424183846b1362103c4d6446b89ee2d72183c109060e11ac5c8857909ee486c375898d13621aa476e446ba3e229548d0430782120c1c19ccf8320210c1e0848b5d09ea13dc4d94109860e0ce42ae8f6b0aea08dc65186e3015a3a6c7a0819319960ce4084855d0aea3d7423583070aa21bfc865918a8213042423583070ae212462118a32821304247ef8b0e88d711ac19c81091ed615742ba86e31d361bb4335885911a63fcc431446b867204247b5855d0aea1b8c74d8f41032608dc65180ad060e04fc2358ccb1fc511ae19c8109060e3dac2ae85751eba08dc65180ad0dc63a6c7a08193027e11ac37586a9161e12442828ccb0dce36643f5449189e224243c7816719964184906841313d511ae2a888d3199628dc7e6907914990c1e2ae8f6902120ce47b5823718a2328c056846b060e1244405842308022b3c18484431d6a419a248c2370aba328c05685750dc615447f3878f08463b6c200890307ca0c2422186db0922419a183c3070aba15d43718e9b1eba49542a88fe7057e23b448188eb20f111ae19c81091ed23dac18382370aba328c05685750dda19ac8b1813f08d6202c8dd8ad888d715742ba86eb0d523f9c484878f088e059c7248fcb08d50c1e2ae85750dc63a6c376866b10b1043e2ba8f5d2269042608483391ed6043c11b855d146a102c651924f1c41043e19c892702123cdc2ae85750dc219343718f551ed608dc65180ad18a2064c2b885511c922cd482484231db610041f2830906521b6c769810f227e419c2488abd14321044183513f888604ac8aa8a12a09315742ba86eb0d523f3c58784fb15b214e476e4b358aba15d43718e9b10161df6878877c821341242ae8b350aea1b8c74d83391ed62cdc0568c51032608dc49386e10c9a3d547ae855108463b6c2008309227e0cb48c590cb161e13f47698a99021227fa8c5c7eb14be1ffa89fc55d0aea3d742a8913f2196348c833513f8fd6202c8d187fea09344fc82485090aba2cd42ba86e31d360ce47b58b37015a31440c9892720c216542ae85750dd61aa427e87eb1542298476e513f966a0ce47b58c51032615742ba86e31d362cdc05690490a12418437586a9124e462c3f58aa114c244fa8c5c339124e48ec875c449161d41862138323231612ba824c9270672348c2ae85751eba41243f58aa1154a111c89a5049961e112490b4b35924e0ce42ae87d1146e13f459a49278672157482485750dc61bb474d866b124e471c7b54927924e1bfc8308927a0920ce48b1855d0aea1bb43358f5d21d6450c27e85710aa241e47ea8926a2c7) (q (ReplayFast.packedGroup 6 0x3afc72d425f848247e208fc11f0462233a121c0a504d5076e10f81da823f02e4132856d136a0a8c12f850904260b341128277017a05bc121811f185d097e4da82a30ae2130c12f8c6d0b3e033212fc0b904ca26d412f813f054602f40b7814f13ce098e24287b723f20794120425f854615b42428f1f02e606f412f82b904c6089c04f89e70942166c70d8631015230f24dac265090a233c28482a1043607ac2f448e986961342472c59103c20c82467c6030ae212b67ef8751172112862d98c9c8483090489141e58ada0894114916b03c9099605c8571119e0a8c1328509042609dc26f822521ba089c0ed42658986233c2b880b904ca04fc26f84a10b3e31b413882a31d7e406a250c8cf0546130c0664265854616cc78f81bd04be0994131822709be22ec25084ad0a9230cc1ff44a18b360cb42508e1a919f15c4467884b8a12212a467c6030ae214747ef84c309be2e447f185131bd522ee25585430b4922ce78e809091370a6c15c8b33185614f48d4484b9e6e31b2138c2710955027e0b9809f239521062ab85511dfe1c023d8c7cf0fc1130e13b80b886c3065c48940b986c202e437f878706722d72166c509054616441664313888a16da166c2bb06360cb422781e104260b3480e40b981723df42ae85510aea1b8c6a68312889f3fac56d8e1f00320fdc6104313a1561a92183c4f310810b3e44d8445087e239a05cc55d06c215c43d88237060e3df4189844f0a123c742ba86e10c9a0b3c15d832301723da4261840f08263c5452e44c38aba15d43708e29098627f49128aa0898715d437485c7161a27cc24d444f881615747ef84c31902113a261c55d0aa215d43718f5d1d363fcc44d840f08262362189cf7d06c20c1c3d882370aba15c42b986e90dc2171c32688bb0a123c7416782bb01720c4c78a84c310962c34467849a898713cc85c431386c21ec41838f7d1176142478e855d0ae61b8432682cf0ae208dc15d80b911650aee2f4922d211502e6191831b065a3fac76980b9093e137c2a784c30576409205ccfeb21ba3b941898adb0172308245dc55d0ae63d745af85511fbe226c6d388e7087e2c32459c8e513fa233c550489b91fa41e447442cf8a8602442f490dd01021e9416787b6909735944ff484189fa27fa3d8c55d1ed615d437485c707911e4619187908f0f13cc45d478389e613f43f5436186c20c8c44d8f7d0f063e347ef8b5c8f0715743c3836106461e0c2058f7d0aea1b8c74d87b1116615742ba86e31d363fcc7ef87bb16191ec62ae8f8718ea3daa3c3c78308160d8419187911efa212c2ba86e30dd2171c3c388411d360c8c3d888b38bd215247ce478386c20c8c3c1889b8bd215242438489136921368d08f6a908321043b6909110991e1e4168f6b249620da3c1cf7d0f0615742b986e30f623a6c7ef87871f651e763dd8b908f23135479f47839fbe15442bc86e31d362c3c3ce87911f9622fc3c1909111651e4644d8791248a3daa587c813108e1db4922884c936b109c8c3479d9d3615443ce8fcb12121e2c84888e88f3b1e744a587e5a20e3daa3d8c55d1fbe1dc458643619efa0d8452a83611efa15442ae85750dc61ec47b487e508261f6435247e58aba15d43718551157e1f923d8cf7d09fa1f3c587436191ca0d8469a84f313690d8647287b10a120424150857118da0cb488082251efa3e0c5958d3506c213cc53243618af21b8c74d8f410dd219fc2b8850918da0c241ed8361009e071c6ba82d31acd3e0e7be894122ba34d278ac4fd16512cae5958f911efa3e0c20985791e2a1ba442085c71c953e0e3b8886709fa3e0a78acb2b1efa1dc48558f149f233df43bb884710e615742ba86e32122224a595cf7d200a20b4472c4fd1a691ec67be88e50aa21ec420987d91656315e198899c9657104c3ec8bad161d1ec67be83db1f22239403e8b2b1f4e22e44d887b1032e01a462b4fa78aba15d43718e9b1fe61b9c8014b2b9f4e2cac49048e59efa23947c88fcd200d2d7e2ae8b5f1fe5401e7be8fb2a007400c20987d9161e22c2801c78b117243ac4744fcd8af21b8c74d87879f963f343c38b909f9b1e2c45c88e908923c523c3cf8d0aba1e1a7e5c1971fe63e3414248e59efa1b9c27e84ff08a623927d9c94f1f0e2e427d3c4fd12953e467be88190ee23e0e5c88b0f108e104c41f4f7d8c0604227b4c4f309fa29942098aa08fc31f8420887d29ecf1f5c20887ee9e9b3d74371855120f2441c53c8411155d2afe55f86a48fd3154435246d58ae63d7472887d30daa48dc3f4901f0fc11b562a8844914be1b543fe85110ffd2eb627e84ff175a235a4a0c941082640624aac97d23be0cec2e4494192aa10444a040ff81a203fa7a3c6a9166e1e5a13ac27517913cde0f590749e0f16940a781710b69265e0e19123044e265a256c4df09593bfe28a8bc09dbb13cc80447bf8f7e455a462c4ff09fa231252dca5b00762e92722c4f324a5386e2a781911c3d11ee078847a8f3f1e7c6024df5a3b631c261dcc3b2041371e01d921e9a9b353483547ed9b8e200422087ec9b8f11242218a9a8157152c0554d9989fe13ec4104d8d815a1ef26b4c769088e207a3c3cf7d1ca211143c34d4d887e11144384d019c3e3b6a663cedb222a15248d44803a462200a40cc4ff09fa2062657c4f31a991a6634c86f298bf) (ReplayFast.packedGroup 6 0x1f86131819321ea1f82407c0171c551f8613181930fc215e23f5cf5920ca42523dacdf7096e36023bec427228a3f221afc109124a421449286e31d36123c7b5877d06be1ed487884fb16ba111c44947b593a641f43d5435f9ed61df43f582a106be24943718e9b0b6613ec5ae844313962cdc09586531c611df63da8f6b124a1b8c74d877c8fd7123c75a89250dd2171c6b287e9124a1b8c74d8f6b117e43c441147e99fce442c7b542ab8556111c7d4478b8fd210fc221878a8fd323f422387888fcf114c3f7435f86be1f8e249819321e90d7e1af891b0aba124c0c985750fc31b8c3e3c6af0d1b31c47b5435f8a02124c0c9835f0892124c0c98501124a1b8c357849d061a0c2474d8fe520f61e543468f868927124c05c87e70172348c5ae464d98be2c32164c49301721f9c16443798c9a0de23d8c6e30dda3a6c7aa866b10c51e7619284008f2306dc4b846d58a2e12ea249c4930172348c5ae86d508861e5c88288708dab3edc3f544938daa1e5c24987512451124e2808fe5074e124c21c92288ea3155c378410f821e0c2476b8b908dab14045ae46bf8a2a3eba087c551021e14bc571468da2fa02b47a345f38a2a3d4a2f4c7cf0fc509062468240889710fc22545d39d2a174a261c427221d12b62a98ec8895713ec85b4073802201ca250c2a520650fc601c8ddc8767155472e439981ca3e5a138c237047220ea131c60304c60e6405c8d191a46249437186af1ef2019c13883f10942067c6388451154109c669189250dd2171c6b28d23124a1ba433f86e30d1a1abc24d8ea304e20ecc1848fd71349128654c8e7710e1098e30184a109f62d7413187708943155c05c8f8b161a02e469143f1924a1ba42e38d6510ed0b262ab82c8875b09dc54143998172249437485c71ed625cc6b2435f986e2c32190c8d908b6236a138c501172609c2167cefb0c290a4e28a912484e31114209830d1156114422983ad07320d7a131cb5d21c63e1a12fcead03cb03ac20040cf845e0b8a05cc5710172033c0a381e5090a17a42848c6f0462437412f82a5010205fc1ed85b50b4e46620bfc0bd02fd097e05c814703ca12146e485e906361424637825f0f8e098c1908b5c84c702e40a381e5090a37242f4831b0a1231bc3e38b9109fa098c2ce91f9133609040e183f103f244644cc84f310ed098e0f5873e84bf47d40ee8240846312142f4831b1b921644472825e83cb051c3c880cf0ae215447ef81e516ba098c11882cd12821afc7ec89251b3e3d740e982ce8463102c11880bd202616848f04263881609c411880bd02e20a7c20080bb04c509c609f87b084c708c414f836084631f842ab82630ae907960a38fdf090a15e43718f5d1d360a4c5c881e5095e167c1388423202610043d982310f2d079605c8147090a3f7c14985790dc63a6c7ae832d063609c421181e50b322e6423d8b00852702e40678147090a3f7c2bc86e90b8e15b42c8823f0c620fb45c884a1095e168c149813f0f8d0a4e2118401017a02fc86486710aae3f4c14944a18b220cb491a84a1053e04fc1b0c17100f6053a118c0ad16c9051e0a391f1046109c62a88b911fb23eec1678b2d1a99051e2b880cf0462051c2da85510aae15d437186e91eba171c1b08fdf04e21a9416682cf233620121b0c509054a137c45d42718ae2051c06782310aae15d437182710aa23f7c352849b1f6248ac7ec427184e204fa0a3c2310ae2051a138c2bb065a0c6c135ca27089d051e0b880bd214e108c200832d028e01ec2848cc6817702ec8f142638aa23d747a690791ecd08c62a8823104e2155c2ba86e304c62c343e7826a84c713c4131832084e308c42ab85750dd2171c1b0827106462d442a485e9161a128670e87ba84e308c41b085570942284413844a18aae15d437485c713e62d744fa844908221fd21b0c4f106420c8c73c8b50864313f42798271951e104453242318ae215e4371832104e208c43a887e884630c8c2788230864315e437485c704e20c8c5a885490bd23f7c70e879c84e3155c36a832109e609c2190c5790dd2171c27e8b9108922ea428f8513101d0b3676c91e684e32a6422d8a8e84d72afc3f1411f89e613f454740cd854609dc06640cf819e47c408f4265a37e0ffa0edc549245a0ffa08fc0cf0172076c15c860304c614242ab811f1671098e1918231a0c2216425741db819e02e4131840b064609dc11881db0b3e45041fc8b070b463c220edc1db095d047e2a8811f1f0e1efc3b883610f75098e06783230c0602e42b88277084e08c425681db0bd1090e30a8f39044a090a118cc2b1cf20fe208fcfdf0d49033e0678231023e102c13180cf0462047c1328bad04d509962d9811f08160f7c23940cf823e102c0678265059a02f40b785f3185d099608f840b04c702e413b80bd02de3de44f38102819f15c442580b90ae2099413b82630b4616740678c6c84d71ec45ae42638172047c20586030ae2099413582a7044e09c4242824104c60fe41f68e050801098e88c826284e32eb43d8884084d702e42b8826504ee30ac16f8c6d0b32033e196831b019e12140f2c1e504820c82067c4df0956033c138426584ee164411f8f391136388c318411f823e02e42b882650a120b34636911904ee02f40b792271d7e03e2132c11f0c0602e409f82a304ee02f40b78149029e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cf421a8a668c6700d48448a6c8c5f00d453686bd0b8e19ec8a781d1231223622d6c5ad093a27bc2c8854b14d6155490888d90a120a74537803514da120c33d832b09e61b245388a1d0cd60b2c767846514d116b624e89ef006a40ac0e88ff9054e0abc4cf823f2312484a24ec03520560ab424e85ad0e1619ac7494035927a00d4535854b90d2067c1788a6e8a3f067c4ad40a399de46aa01ac03509e629ba01ac03509a629c464880a30a1e147a1cfc9ef094221a201ac54b0ada12141cf88d90a12437477284a917c600d42a58b0323f10e7e434854b09fe24f42aa856d0146143c0cb839f14e23d0c510895b13de08fc8708a5d16ea1f5414f862f2226188c71b462f888a39f4534454b8146143c4cf854b11b213fc434893d1fe61b4c324454b933e152c2698a710dea1b8c74d862f03263d0449e462f8a96134c6378a708a9714244cf8485014643742548193127a31445388569045a2f8a12cc19f1c3218ec74086ab200214d45a340a390d218bc5108a6f09e624f405185131c76148453886cf1e861abc73b8a6a814729bc279893d0146144c71d852114e21b3c2b486af1cee29ac2428f028147267c3178a21127a06d4112823714de13cc2898e3b0146148453882a7056a1b3c36889ef0d5e3a6c314916d1cee3fcc0e4854b14d623640c98df08147158c05182588c5f29bc71d8a710ad2144c49e84f30a421b3c36686d70d5e38a43358e771d823a4c535899f13de131c2c8823f003512860cb900b15ca2cb224ec51314dd0e66201840919b50846115889a832310a4108819107322c5c2d091c502ed0e660c88211085238941cc84a102ed0e667128429032208441cc8d1908020c2475a8633093a1ad4357864b0d9e3fdc7a08b190c5e147a319cb7d13310e6671281af032210a42a685490a8a14fc13d89970dba45941cc83db0036245a108c1911c4a0fbc2a6821104f63a9473185a10c6604fc619421183220fb41f7854d0a92084431a829d0d8a1a6c08c479f911e1144443469b9bfa42a47744635832204fc0bb4211832210a410886dd07da153458b85a108020c9470f822f24661b1480e91a7027d0f1e2a98555128508460c883c7157e08421e3c3550a9a151429f8f3507c60f1c1a2817684230d5472d80f107da0d2c0c884291c4a0f941ed8c8b13c6088c18486351b9625cc3cf840d0a1e05dc14f813f029a084408281d116721a6c545479f9c4a064468c8e25085206441f6835506960f6c72d8b6701e2322c11189e30c6a08440e883090a1e1e7c7788ab69cb710a41f7839901fd2d9e07881af0fe225ca3cfc42903220d541ed83ed0696143c71283ef01a205dc7fe813f065e00dc0218c8b044613041088dcb03a21e7c778889296733bc47b5819f110125ce8728d5883233894741842902e22ce4682843307da15342a49147032245941ef4191861207046fe81910a1e08a40c981af052e396c72e86af1d363d044b9849d20ba26145b34e5d8e0a1b3c2b1851f0b5a13ec4c24e5ba0fa2dec3578e9b093a3c9c491469b957a1a6c5554e2b97de34ec1ad8d409c4b10a40aac3ed0a7e15242e984d31dfa0fbc2a685450b0e10042cf81551ed9218e335864b0cb6218a6fbd06d125937d60d581a9003124d661e8dbc91a3012c03283cd1e1d22762cf83ca905322744148935032e234232ac5a10b3e19541194df189a643726eec5571f4120ae4e9882a9b9314448d64b8388822e0a6d3c5071be132962aa8ca49b3f02f46f68171029d360605e8e82998f107c2ef4c9da07e43b459b463596a618d2640c19318eb3ddc05c4c6fa0b202e22c6c42920ae14fc2c64c5f833a19cc20483d3223e339a61ec405080632da3cfc79f080e329c8cf8bda840f081c119448d880e2f820c8c017091a06441148dfc871b16441608091071a2bdc4aa8b12986f089410f8210986704643624b358ad62cd20a3c14709630c9c2584987930e094a1f9c3f307ea0e12617c3d31ae116262698588985712245cc8b50984307841204bb187f20c6c7024ba988a21f9a5d0c50903560cb463644898a1212240d484ae973315246e48e1e91b7061446d4b93884647d470f831b07f12d9605e8b5f864e3a0a59cce2321923b6a595c44315a10c6618c848921bd0c6618c8e0519ad2c3e45780b895c7156c4ab4adb89fe44e255fc5551fed2a7e8f681da9507127c0ed4a6189b6350a508c23314210d8681d8ded06c1289e1f2920e942313846a142438572090a4fed03b154527d62d78e2493a7067c0cd889e873b2df41ce8ea0936b144c6fa49a5833e3c42319cea5085215ac2c684dd091616842cc859f20aa10042a683ed0c66070c44d826c8c670fbc2a68e1f0c6600f439f49999ed6067c4cc499ba3ca3eac0cd88a493333dac0d2882292372ec41d048e9827a085a472c59f0b460b9a46dc18d220117a63e785e908962a7a377c5530ddd2276247889c919f144c7b548bf83c2435a45dc4fb0a4d226e11788e890b33c447b5484ba3d642d21b0cfd7017a0c941b04841884e02f48e2483b9d363d543f547e184ca0422377c5eb17422982132c35f0dde440c1af816f04ca16cc809835e84cb0d7c37782bf06be0a8c49286e30d5e1f8441d8265172920ee7b58cef1fa22422132c30904c91f8605e835e8ddf1f84205826303260d7c27d85570aea1b8c35786ef0939) (ReplayFast.packedGroup 6 0x10ec84f8eed0bcd03b60b68d7701da0bfc0718bf485ff00946b98033190a011400f808d00a61e842e540ed82da35dc1b980ed006905b60928157006632142338343003e44c47998b48824b00cc6428121025e43cc62c40fd8066059407e410787521c0a036c04506ba023475e8150804b0bfc6ba90c706da31640928d09006632140978d7502da35bc01682ff00da0e940128bf516f2041a1b6c36d1aea0494684806d05fd049617f841718b235d41dc8124882f017c17f8033190a037c656809302c235d420b8d71185e1024322808901e62fd220bd0c705fd0ed667384090bfe19f45ab416d9aea0bfc1b9816c86db0ee46ba42ff806635d4727840085a32d4c680416d876a01b40898d08824b11bc1f040ed995a03961b19092804b0ee40128c590bb2017c045912b1ae2012c61781571c5901b60368bf506fe0f7a036c033190a023403685d10c2e0394090812f213a3162072c3e108c2055c0b6406d811a00cc642801f00a60d541ef4025806632141d283b9004a3162019c0e500da00cc65680ed01a611d2076c1251ae20b441a581251ae203b403682fe85a304946b8813b86d635e2019c0ed1ade01b46bb803306aa0d744834033806633840368d7701ca1184202865f05a100ce09d806d1aee10140928d7101da35bc07284611a1211d40198bf502a2174434a8416806700cc1b64151804644c2092c0ed1ade01b46bb80e508c20d5c0928cad2186317c349412581ca03b40368d6f1aee0d5c05e846101a602946848ce101aa2fd4011808d00a617342e8866f0c2e2fec0a883a5128503b66ba80d91ae201b46bb8ead17ea0d6c6ba8ead17ea02f48798c5901b235c485f85d10d2a01b46bb80e508c2100c20b40d986c635d2036c91101ca03b45fa897318b200740448d7508de342406c8d7300da338405e90c880db049403640d981b225b4588497381ca02f45b18eb91872142c6ba8cf90412357a06ccd75122203942378d0901da2fd40468d7106b2008c06c805292db107c07243439d5a2fd2083d0bf0112041a063c673033a0d0c00380c6928730e462c4907920e2fd2072c0e51ae903a61ab8403006903961f080e901ca35c47b88b5b1af104066f087e11a3103960748d7701ca34240808d6f06ae0bac620410181ca34240748d77076a35cc177810101aa2fd41ad8c4087ef0d6c04c410181ca03a46bc8081020103960748d7707ee0ef41da8c591ae603940698bf5195a24f61ad84070133026485f43f79aee35bc09d80d319c232b42028e6d177d03a61d280e91a1203b41fb8bf51ade02341f1802306aa0da40298bf71ae124461fb8d6e81b3172c62f80d9195917762a985dc873b12041ce44eb8aca0abc28a8ff8850f144c2ca828709d6196c297891080b3066c02c49118e16178a46cc5951ac9226e28e8dea85ab05340e882d490770aa4309469b8e0a059441d46898b0a36f22a3c56b12d914ee0cf8f80895308a426443cb835e0c7e1198d428507065c2ca86cf0dae18e474d866b03ea400412982cb04761c0a0ffc6cf1c39026e2b4858680ff150c6e8850900fe12a418f805d0506464a03fc50900fe026c0fb84a503fe23641e5409b8b3a151c2a1853b0a8a142434d80810136086c63d8283876a169a04dc3bd0b4d01fe2a18dd10b3a43f4284809b043201fc1de80810b4d026e2ce85430a7643f428484a50d12085c04d83cb044639d477c8b0515f6087c8628af104422bbc2688af7096e0a0c78c4689894a43f41d281e711363b1c77c809115f243145788afd045e08ac17686831d662bbc590868891b33be43db489b8a8a3b9c2d34899a1fe2e648b44529871e14a2309c613015a2c947ac461380ea0a94309814d02ca4232443c1650fd521a615680751d26198c74d8f551eb23aec84a47d589fe3fcc0cb86490c7a07d23d2c1971c311bd6561845b15a91b4e0468b4a8d3712bc2cd854e8c6b25dc3f089848c6713cc27e8a648baf3d8c667406d85da0ea434185d700d90bf65d2811c825b04b486a40c18182387a096c12d12ea3ef4456412d913225d44884027802201743d2801100ba009c11187b6804f18cc17e801100ba150c29d8015002e18d463d812d004d18d6008805d0f6d009e73a8f5b162613442d38af906ae2c0c0138b008c67004402e863285fb004402e82fd0c67087c3db42fd8f4a16742cc8591002a2bbc17e822f04522bdc5788ea923be2bb411182e3050603744bc825715d50bf62a1853b160a348426882fd232518be2a885971ede2c322d6cf770326244a2c4c45b0069152e2b48588898f121426985691dfa08b41a584c6806b00d449e449d8326098a21ac1b71eea3fca1cfc2b509d500d62d6862f0c66236401a8a6f027e0e7a01ac435144205cc46c85b1054600d453685150a9629ac2aa8a6f090612744f7866114ba2e0c533449d847212748328af48c6718bc2d6803514da145421a8a210a9629ac36e918f0b222e2c28e89ef06822eac15a899e8c5f00d43178a6c8b5b1f5401a8a6d0a2a15542d688d92296110c53345ad806a29b421a8a210b5a16c4317ca71232a29ba2d6c7d5006a29b428a8a670b5a164476a89ef0a3a3a9a2d6c54b14d6142421a8e6f1441127627c81d3175e3d6221ac03514da145401a8a6d232e16b4479899f093a27bc11f8a6f09e600d453685550c5e1a8c31986cf0d82)) (q (ReplayFast.packedGroup 6 0x67407984c11b82448466040f3995644846b140ed896612fc2628c0f00aa35b2065c35501be035c3db84b301da2f6c0a980cb180a0dac60440ed81ae0d54259913100aa172c0ce80ed01fa03cc1b584c51acd03f61ea9121036632d2079d1310b9a19bc2e5819d1b6632dc8b8917681db0d5406b837506ca36ec0ce86730a1e12cc860912119720bdc7d28e0481bf12cc0d78d3717fe0084046913100aa172c00a8673098213146d58da108060d1a062c165081609542ae827f0aea040c37480ad0b8e459c70e88a88187014427082330702369402884e106f6036420581e480a3036406381af0466350c6d4882904fe095407680fd00a2031465f80df01d6030c64740df835e36a406281650816436407d81c3017a459424940c584ce038486c40c383320594259840b1c4e030c049839701f617dc2fe804d1d96170c06280df0aea03cc37488a91ee606540df81cc81bf156c2db84ff11e9014612a8da9035e350c2058821106a36640d18051181a03ac0708c8f197e024c1cb85f71d9621f42ad8b0d018b04c405a405182ca09546d4804d011a037c02880fb197e172c0568153033a4534062855b0476328a07ec233018e06bc6a18829059619947ae85750ab6199c2e38e1d11e903b60d78d4301da0b2c3328f5d0aea1564486904d12e103b612a80ed01fa22546cc8fe081fb06bc6a180fd121a065c4b840fd9b5230340758c8f01c232fc1cb85f71d96024c0d78d430ab203cc0dc8c6302c639244f340f389fe05ac0988b0c81db05946d481af1a86102c0268045011a037c07d8cbf015a054c07681b5044a364403180f301fa22a44b884ff1fc103f60be8197121a15647a4919519461ba479085350d6e1b52079c8951b321b2c2ac85170dc903b602690d91ad622545cf85590b89037e12a8267066635aa06cc0c71d6a34d2063c233035e04b45088a6115be389c06380d90b6e037c456882501cb43e45c440df846634dc06f827e81c733bc5c440df81be036c41c40df885a3504230825506aa12cc06f8443083a1a5c2e1896719de09643138d250391037e06d83610f45036e67781fe81b306bc0968a11018e2b7c71385b716560d8440640c7835e04b45088adf1c4e16dc4fe8808816733dc42c409989e613fc484406d90ca24e43d38a58809709c412740338d9e1492018c4f903a608f41cf402d8b46167c17088e4804b088c7e14015802a00c409d8d74802b00546ba804b1ade00cc5fa802d1a120d747cd8d76802b35d4018834b002200cc5fa802d1a122d8c00a90bf18b2357c07e81110c1201da00ac0251ae601b4018834b002a012c6b782ed005a34242e5866d0d06338408c81710db901b625a8d748097036401840338062449c02580330801012e01680f31a1100c60168d090062036c0168d09006235c45fa804b06b6037c6bb404b8066321400f8d75018e048403680251ae635c4177804b005a34240328b630132428461f8c590cfa3b2c09e85d519c2015c04a85b90166357c0ca81111a5e00ec08540c79aea01b40168d09006200946b98d7105de00cc64280db17ea037c00f8d7707ee0d6c62c90a1187e43cc33c866f1ade1a5418783a508363cbc164406d9ae203b40168d0901be00c66b8802d1a1232b40368031080e03cc6bb40319ae200946b982ef079a32b40638349006212cc28e40319ae200946b982ef079a32b401880c70692038c2fb8fad16ee0e52071cd71195a00cc6768c84818f00cc64280930cf239ac673406d995a35c40128d73006632145fa801f00da038c06390a081c72fd46b8802d1a1235d41ad8d771d9a35e2036d093195900c60198c85195a024c0128d731ae20f341d2806d1ade0ea462c803116f20ed2063c6790cfa39ac2ea918d1d1900c60198c85012600946b983cd005a3424018815b19fa03cc0908ce11aee05641ab84070cee031c2f6406d995a35d41d28d7100da31640718bf5010235e2071c0251ae6038c49e8d7681c700b40718d0880db35d40168d0916c601b46af40e386e6044a036d0f3007a0432016cd7502ae00946b98033190a03946b7802d00da038c1aa837f06d22fd46b8808d00a63cc446840fd877e279403d40e3806632140728d6f005a00946b980e319c20254091843b024a02d2071c06d01ca35bc0ab80251ae600cc6428b6307c611840b68c5901c602345fa8d5f0062042c67c820901f9038e1f1806d020e32b4071814082db0ea42ed414188c200946b983cf02ae01945fa80450da60484052410780da0f8c2368461006632140728d6f005a00946b983cf02ae01940498b43020e19140908c59081235c41a580150022047403c901700ed03f60a08f1a80db35dc0728d6f004a35cc0198c8502da338403283cf02ae01b45fa80fd014a3afc6bc829f02ca345c0a7416d812a048c21d8677024b17c484f40ed880635da072c125195a03940198c85012603b41aa80251ae60f3c0ab80650c8a023488c8bf4824b03b41aa8125004a35cc1e7815700ca3ab45fa8045011a05b46708d79068635dc1b182ff1ae20bbc0528ebf0da62344230844d1e1a0d2425984df0afe44ec1ed4343808a00946b983cf02ae019423386d285ff0d8c6b880251ae603b47568bf5011a01141aa8125079e055c03286d31c5a11847d68c55074a0f6a0b6cbf5011a00cc6428045004a35cc1e7815700ca) (ReplayFast.packedGroup 6 0xd2653c8acf04ea30a21a3c7f508862aba1a1cf990fb50cd67ac8124851b0d0c146840b066a346417681a917320c0219ac3470aae0cd424d4347851a118c20590fd00ea142c7b8834704a2330c6ee8ab6851b139c231900d068604fc09286af1eaa0a3420883470dba47c47eb830915390a365548ab7086e0a347fb4347882240ec36e43439c763f3a19dc33b0f16442c7e7433b8aa215e4371833b201a2e4427c8ea286772ea4229845120b6491455742c98592211a199c55520c62d142e7853f13a2436c4d88f8d05260ccc4f4433996320492198c33113aa174c4e784fb108e0ce481d88d306750ce619889d50ba6273c7fb83390f4d0cee6a98ff68663109c19889cf23e22c3c46981931fee18bc199c4ff09fa22e451a89b0866313ec1af903b067211aa188c7a703710c3e0569014824742540918f5885ff004c8b242f79c460fea177c47f21e2067c5a7400989e60022176d09701710b86357819f09310b5619d8e0c859320f40b3876c850f351c61b4275864630aa0a8c35d02a1099e2428df084c313d424a425f8abe12e20bfcded02fd09662a2923881ef03dc12f423b84c240b2104c4ff03e107fe279898083c716bc2fc407b800e05c46c08d9f1bda2d9405d807a83a70ae430a821d037907262d78476837f0a7c2c891b915fe1f6a013c02720bd06e62c4886a8347068c433886d09ee3edc43741a390de068c3b789251eba154443684f30bd6110c43541a3837243f40d141b9902e21bc27f8fb710d9068e0d187da836713d472041a390de249437485c7210221b20d0cb191e26064c23e8c7482db0a8c2fa416b8fb605ac0b6899d034626ac4928f5d0341068e0dc87a909fa15540d181b2837313f42aa844916ba26ac0d9c4d32272269a0b6c7db0aaa141c0b681b309a6269c28a81bf116206e44c58beb17ce164414e8ecf1352474c8ac41bf8aaa47448a541b98b6206643ed41b382da26ac26f8925090a1b8c7ae8e9b1902155412980ad202a22c48e88f4e82db20fc87e88b109fe06cc0b689ab1f6e26a20d9c32702123ff44d5416b863205aa0b6c5b102d905ae4ce883f02d61ea40d1855518ad068e22286ff134505ae4ce84fd0aaa1124352866302d602b40d18b5d1355068e0f1919d131646ec4d1416b933a13f42aa84490d461af42f58e810d4a1c147ac82531d0e06544bc8193046a22c405c8509053a26ac0b589a88343155452f89a0833301fc45e41958aaa3d3c0cb8e6082db43f433088b112f212844d4416b8c4a3db44d340c589062c22060ce3f1ed50166060814c806737243514031806204fc0b6893305361644019816b12de16c446788a710663dac27c85210d9e1abc87489690ba62bfc269894b07b63e1c5db8330806300cc0b5896f02da24cc46788a710663dac092805912d23d0c490917500620ad429580c48067233c4538f6b12d606540928af30d8200ca0cac83312d605ac4b7816d1266233c7b58f61124240fc35886d10a4905b646788a710663dac0b5896f058608cc0b6896b0906466c36886b1207a24840c7c27b204d05b67b588a7119e20cc4af896902d625bc26982c3046643842e983db1b9905ae7b5910b114d05a615a80c4826713ec72a412f82d2140c0d281f50aaa04cc129812f026a3fc2099c64b1d36165c3318133059505a60d285030aaa18ec320863d1d02199c12982cb0262165a0adc4ff0aed056618e83d9083e356c44e81a108e9055e10e8f928283324c2c28c9e82772ffc2c28c0c825b067c0e790f90c4d0496506845b1409044e53289ed11ae128449d41118f4e2232086c19f1119042e2c8829f1d9e04fa04dc4d30135041e14e91fa820738ec7b540fd8b1229ea079c23f04e903b649286e31d36094c3cb894f16b9037e24384ae81b3112428285ea8197434c4138813034a2122064c5130739031e86f832703b503160e98287031d030e3788f6a81171ef41938507084602fc7b88a35010b01dc6614083854a01d416a91ae80ab15541db4051855a144c01cc5611ff10026288912c800f0024063800709f6007c2979043092d007e27d8b288013007c00380c700123f9c40d401f800e13ec063855b16510026417819b1145001e0638e27035e08cc06c805109b613842598007001209fc12a80391a06039c06e80f118fe329c5f7801f0ab6103c20385751a761bb41b2866b059645f4528401f8126007c1aa80c91cd617440298083010a34fc834836b1a7500e60638007105233cc1654009835e08cc69b8d1110520b2c33186651d363d742ba85310ab60024056824f12ad00260d78d37081600243f88e4911d63f1c3524009835e05c4065400780a213841aa84db0966036406381af0466030c06280df04fe00e45f7808b2262172c2e68ee10cde001c653826701ae34b463f81bf0012461402a400786aa44c42e6866f0b9606748bb9121000e34ec1b283111a71022e01180559a720dd469f4039905200e40cc8821034620d201cc35501be0594259840b007203ec133808b011a44c402a85cd190619bc6b3837506d635848c18d6281172f345f9817b037e187c337808b1811032e2ef849281170d541ba836b1806460c60240398196022c046816918122f143f8803907b201ea065c35501be035c25980cb01da03cc5ed8c0f180a13048908bf30bfa05ec2e181be81e712cc89880550b96))) (q (q (ReplayFast.packedGroup 6 0x4541c0833f072e43f41a290a9235e42b40d8807306850e5e032805f00c6077c62e43738b5631ca19fc38100ca017c1b9833f04f6319219fc37300ca017c1c0806318ba089c635833f0e8e0abc39b43738b220dca1cac743055a1cea1c0c075067e0dfe3ab845b0e9d0dce1bf833f86e60cfc6cb437f80c2019403187470ec20dbc36486bd0cb61c242389031024a1cdc2b5823f12350dce228874a86db313c2d58c5286d7082431b8f2b08e10da6282834f0c821b5c293434f80be018c10441f3869e0b340f943639daa2cea0f9c1f306c31c4403080650ebe110c1b186a106c210f21b1c76700ca018c363836e856f16445d341f38ece1ccc1b182a700ca018c0f98765056e1b2432d8d9d0e820ae439c85631bb107ce0f9806100ca018c87e82d10ebe1d3422083ae83e71c9c3b387190e6613e402f8063032e0da431b81f286d301940318d5686c71ccc1a7806306c61d042c883691b861c643b2819f136a1d9a1b4c3630e820d3c0de805f00c61c9c38c81970d0a08d410e916c86c7367432c86bd00c601941b7876686c30f9c3aa434f869e0d24228875e86af1094076434f8ec60d2621480ec867f019402f806322920cfc1b74335866a3fda1a3c56303fd0d0e1f18c5a84373b7c10d433384a64572198c0191fd6439a178c8bf027d0b466578aa721fa0bca01bc401006e475a15ac18122dd083e0cf82f0828b083c0a24189844a06241159188851b0ad46874241869e394c5dd411f9916394c4f540ed84fa03b2087caef001b003402e40ed823e0a342aa82410b62162c29f8e9701da0b3408782d121b60ccc7c68453227213f44d642d1859a03b412085b10b1614f42a0853f0b1e3a5c72f82d108a60cc2076c2410a2a0a342d8858f010203b40db8015045a087c6d540ed81da0b342d8858f09b206e44e0828d1ca60f8c48b410f8b62163c74b816f010234c2076c28d059a0c2412080ed0b62043c3cf8d3d1bbe1ad217fc2ff21750c06277852485a3210c4de819f09550b360ba81e2851b16c46bd410f846e06dc21a8015021e0a8464e8c11121d098627d86ee84bf2244229887e848327043018bc0823f180c7fb410f8456087c16f40ed8b62162c0568cdc8187064c07640bb818602ec2058241021e094408f8b5c84a328d45b28084821f043c2798ec4848302ec8de84110186102c12091cd0c6628d490042418482348c13a8fde84833a6418e854d04bd05c63178f6a810b3dc43de83270a0e02fc04240c38186043e05d8b5c8187030c209840f006a043c27982411ed5043e724811e8187030c3f0840b1fee043c8b38c51015a064c17685391c9204ca087c33114a9030e05d840b018602b405e81711ed631e4120840f0ab6043c651819304720bb4249812515b23dc412285031211090605d80ad18f2102c27d8abd023e220451a819511f105c605d86ea821f156c4c38ff68187102c05d810f02e209040c980c3059a0d0c7ca8f7a848305c40878ff7081602ec31781330bbe0b34788834282e3043c7fb840b01760bb41288193048218bc37381ab035205c416684f71512116c549410f8826103c01a9141081e104c01a8e490176030c0c9828c81873924061840b0176124c09f840106120c9442582611842043c32640c38176030c1688413081e00d4724849303264504146c3010c5e0a347888f8886033dac788895685a3030c05d8ff7024a090424981930c5e2c6432586ed0aea156c08f42418176102c2ef84010f7a0b341848f7b0685030e2058401061202ec12882d1018623ac2ef82cd11be3dec2098240818746f408780c312ae21f40cb88f485a30944205830107de100418480bb0aa246dc15291c500ce098435191bd021e1a3c55e8aab07622a2a130c0bb04c2103c099426184c20a3655e8501151d09867bd8f8884a3102c180840101760bb48f883270326250431782431759090605d825104822aca121c3ef07da37d417642419caa46f210ac277048505c61918bb4818718bc5718b0c81770a3410a8241088202ec0b88d81061209842ad86f10186441443b42618ea22a3a0b8c40b051a08540a1cd811b3e0ef44c440bb851a085405d814316ca1f6c2088e3b157902ee10a828d081609846c081711b3e37b485380bd0176387c16882ed03522592130c21523e20904220845b15150906120828d042a155c6c083090de2030c882888a8483102c1468215048236046cf90a707da0fbc13082ed1bea2592130c5570aea1ba42e385951aca2b3a120c215051a050c5b287db08222aaa10ac349051a102c2a883470ab610442ba86e30dc21abc10a82410de209846388309046a064c249825f08b61f5a12fc3f90a8a14fc20083d902b23cd430e4241a4521f7c7b88cc702b202b41228f6b0d3e1f0210ac4110816110c10a922914f23dc46638159015a09147b5869f1425085622184490ab615d437186c10d5e10443788c71005e08540e8835f0ab615d437186af18e2064c249840b0de20c242008411048205648d8893e8483102c2ad86f1061210042ba86e30d5e31c40c983f907da1b8424086e90d6e09148b2824106ae097c4b14357a20a423c42b43478692102c1a3848106ae11242218a870aae3dc4378857506121b8c370840112a63f9c84788f1048a280a1abc3490f3244143b943499c760a34914834708220d24221808b1015) (ReplayFast.packedGroup 6 0x2e40c989590aaa2a341cf8ac109ee41e4556414786de2a3427e8147148225642aa80a7062605940f18ab486df25641e7864b0dda04ac55d836f21fe2e6486d840b0af210a437a43cf86de04ac55d9015015a094c1e6c193115d04ae1e6812b1a0a2ad443f89590f4e10fc556412b937e051c520895906de0f3c55a83d5151a142c3f086f50b5e0ba4503883b0fe6218c217847702ca4104748812b051d0f5627e81471482154c429859708822ab21e7c147148226fc1578959079e2a34222850118610f3e0a38a4112b20f3c8188ac0879f051c520836f0e0a1c2c74d866b238e2dfc3f9436f92b20dbc55d88f70146144c560436f828e290447b836f079e34144df887f12b2065c7c043cf879e1bd21b7cab511ee051c520887f12b2155427f83438626387414190d0828f0d244ac814715760d0c37a81471576249437186af06dd051e37a8959028e23dc1ea8ab5155a0a1405c8193151a13f4220862e87ef0ffc7ee844e87ab0f3455d86f507aa155c49286e90b8e0fdc546832721fe43f45cc87f307f2111c20590fb15810fde4f98ac087ab23dc1e7c14712b10f3637a8959124a1b8c357887f033e0dbe6388ac08687067c43f414783ce0dbc49283430dc63a6c0a38193163204fc5034147828e2a0c63a43bd846e1574628819301724694665436f8fe6155449283430dc62ad49228ac0868724943718e9b1eba15c42aa84ff0686094c0569115155a41e454684df19ad0d0e0cb887e834b06941a142cf854e1faa06fc31b01bd05fe1b789e280f7325c0bf8591090a15b411f854f00f60ed45cc407b82fe12142b68c750326040c16783cd077a01ec7ef83ce80f715c403d43cf8f7618ba1dec3cd02fe040c2428c7503260ef409f85e8879b05fc2c884850ada08fc2a78c750a0e0c9c167857107da330c01d8077077f01ec09f43bd9fbe18ba1dac1a918410a1603f8dc282ff040c24289250dc63a6c63a819302fe0a1412980ad0f7a24943718e9b03262c6446283b4850b121463a81a902fe064c08189250dc63a6c5cc828500fe24943718e9b16321ecc183862e82ff05fc87e848518ea0ede08189250dc63a6c0c98b19060e07c2142c4850ada47e41d8854e83e32c7c492417f83e2040c49286e31d36121463a819302fe0c9c1d88d93064e15b41ff85451e6a39fc5af83e282ff02ec0f88103124a1b8c74d848518ea064c58c88c5050a05fc7ec43b18a9a08d45b883fe83e3040c24289250dc63a6c75b907f09e20ec48f881f103262c641dac7b30c5d0ec683f85a30646135411f89d70d8a47c471143af93e622820e9c1e7041613fc0c9862f124a1b8c74d8253015a0ea40e982a314b50ea68859228873f3a047ae8b8d0499017e02f85be873b017c369439780be3bba1cac05f0c890e0e02f85b88703017c340400b80be002a1bfc05f0dbd0df61948e1e86e713f42aa8d2a86df03bc493436d9a8e3d7a0eac19f08fe1e9c76886fb026207521b5cb9917620fea1b4c50900fe22ca1b1c55521a10d860cb8a2c868b11447ff43438a0633da19fc6891b7d0cde5669111149d0ace7a085fa8517438c44542899cee2232139c2f1204904ee09d8c0a84530a7c7674071817201c44768c74841313fc0a6c167029907ce55e844d15b107c66d380b883db15ac81741d595ce1ad20cdc5131021020e0568082829b38e47f741378d361be2039ce590f2e2132032c4090069018e02480450399017e19f805f00ca018c159892480c32e64318405f80c207cc38a806103e61cac09b873500e61c7c02f87d4826f0a240f980611a0a0752030c07300c21c6c19b807300c204dc39182730c1a19a48dd4137851216bc03080731a0a10bc38e871300c201cc1448f8109d6067c1c1809b0e49018619b814d00c205940b3871703c60a22030c3371fde018402f80630c1618e409b859503e105360a68193032e066c3988369115e1cb20a6c337029a017c03181ed0c7a199c104837d0e51082619b80730512017c03182090c7e18341398229051605340d8428b80e60a240cb81b08453341438b414d8aaa017c03182090c7a199c165863b1d02094c098814c83633414018407383620dfc14485af066e0184032806306861b2432d833f00e60a2c2218228851707cc030806500c61d143ac84711afa1cf422490170e9501ce19b82890b5e0d0c36386910d92196c039836303e6018403183450e8a11c4145873d0e960d3e14e8afe868b0cdc1a186c70d420cfc353806100ca110c21e852d09e61bca1a1c06500c60dbc19fc75d08b61d4a19bc0730e1e116c38641b1836201cc228870e8363111c0d882730c1e114439785550b2e13cc3ae41b183e606c2147c5531b710a2e032805f08920cda144c07306c108a627983ae80e701cc3af807308b61d520a6c05f00c60532039c1f30c0a01ca0a6c4ff1b1101ce039813f029907563a381b188a61d0a0a6c073029a1c8c2298720829b053409284530e7505360a6806100c60a2c32c863d069d0536039839508a6018402f80630e8e04941b5872280e70e04039805f00ca018c62e814d044e31aa0a6c06500e6017c1c08373070201cc02f806500c608a462e407380e60e040a681d5189505360398229044e07541c0806100be0db2039c381067e0a940398289029a018402f80e7189901ce19f8073051e08845c04073917e)) (q (ReplayFast.packedGroup 6 0x63c458402b80560d2407e40358aaa34848a5402b925a2324005855515b500362c88228801703f41a4800b001a2464032889f0b2a009e496851517d637dc14e823f206a3daa006c1b9001a1f6c2ca851520521afa006c1a30016019407e889f1252028c2c890fd231e4702005c00d0346003411b806500aa03f400588c30b220b6c46482af19520bec3828e9b049e04c43c2829f1d9e470a005c00d046e01942af859300aa03f4013859105b60a74767803500c6038c38287070e123a6c32886b11e82093c023802b14ea40fc36084830db6372433d83eb07d205f400540e39952114c5124063801a028c2ca90fd00c5028e02a80fd053a164476782db23aa0abc68781b8804f473c12a859500aa03f40dc82ef1a1e1f6c15391df21fa009c779407da1fa1f6a031c7db05de06e2006c06300ca03f400688c31162028c464807d1a0a11aa03ec05501fa01f40b640a380ca018c00688c3055a2faa03ec51501fa16745c591c301460d04464400d8a2a12cc02a807d01c60a942d2851d001a2c12071c0e323a2341407e40e394e6111c8ec407d80c603f42d785b100fa1f348e78a73026e476203ec0fd0b621684031807d01fa16c42d785a104b6028c5128445143d028e28a855f022501f687e87db019228ac43489f880c7019402a80fd05b6018c46482e90b5e289421f8a2280c706e428a855f0b2a03f45f58521054e0ac436786d10dae1abc74d86290d6219ac78b82cb028e08fc031824f0a6a01f425d406388ca018c09880a3097a07341e9839c814708fc03e80fc80cb157c07e80650a2a038c0b481350146051c7fc823f03720a9c29286d10c5201f45c3413580aa03f40b482db01c614540328595131608fc0dc8525032e1b3c36683010c7238a43d281f51b8a074409a82a705220a7c3e2416981c601940b481b90a2a03f461a8525032e051c36786d10d9a3a6c3148e29165a09345c38dc513b608d40da82a71ead05a607185150abe41cc0dc8525050611044f840e381c61454032855f01fa24644949073125a43dc7fb40e380aa03f416d892d00ca14540f380fd123240dc23281b080fb06d42a340658372157c0db85150a4a1b4432886b1207a12f429a806504b901560dd816900fa015449680e30b3e03f4283850b037e0f1c44f8795041206c20ddc05509e206ec2848f6b078e144c9048a1a8377038c0b4823f00aa168c2cf84f101fa3dac2868513206a083c4a2416980aa3dac02a891900fa38fc49640e380aa01f449689291ed6014401a405581c61f6c03e81691456168c2cf859b16aa232407e84f10a2601540a381b90942276c11f9035041e28a202ac5a30b36038c3ed807d02d2167c5aa88c909e2015407187db0a0e01f40b48a1f0882288a0b4c5a30b36038c3ed85070b3e2d540b4920b037203f4071859f032e3e04752814682d303f407187db0b3e141c2aa84f10b2e10dc33581470372445c16582c502ca0a9c0dd8adb02d2298c107c27b0a9506ee07e856b0b46167c2cd8b55118609ec59941698aaa13c42d185eb1d021a8c31e819720021e941b081f5194a08d40e88067015a0a440a787b880ab01540dc41379182218c3854113855a04dc46040e381c620ac0dc84f101c9038e28580e3022629d41884113841e06e2071c48f0a160c4424887d280fb03f4076842101c614243ed807d0a1606e47b58a750f4d038e0dc807d0226167c07e816901c61f6c4d488e3086a2a1413e854a81c705a403e84f101c505a67b5807d8a2603f413e807d0226168c2cf859b01fa06ec3ed814716aa152c28e8b9b02d201f40d1c28d037105a611e816911c101f60dc81130376051c3ed85070b46167c2cd8b550a2603f407682df113e24a449d85250da21ac481f894509a60c4c0d18795229601a403e8b148627141c2d1859f0b362d54884813f07be11e216fc1bb0fb6168c2cf859b16aa044c0a382df1d363fcc19042df8a2613c45bd41bb822606e40dd820f123106ee0dc81bb0a26142c4e985c0837706e45a681bb090210e20ddc93b071e24fa089c1b9022614241e387db0a1613c40dd82df14ca0c4c53f42df81fa3d8416f91531fed0b7e107892883770b3407e411381fa3d845b982790b3e13c40dc82df0a96141c2518d210a3a044c5cd8dd714360eac1d38c691bc606ec6f442df81fa09e42d1859f0fb606bc4158035079a0b7c1118d451a950f3615384f10ac23c947b580e381c6238a0d1c0fd08421f6207ec0fd079a03f42ca81a31f6e3daa0d1c0fd08da068c3ed446d81fa040c247859508de3f8454283bd08d911be49286e90b8e2362236c07b028d0f361e6920116b90f3623687db01fa154449286e31d361a943199015015a0f34199446d81fa24943718b2f01fa249437485c721023dac0d1d105034511ae74588dc887b0ab43f544378aaa3e12063c4df018d10b636187071e96310a0dec2850b6646640de8dc706d1105e64381b8872b15941628e8f1d090ace3718e9b1eba15441ca8a5f0565103e27f84f3118d002e30d800a860f457458c830688131e8c50b87c287ff12dc6ed4263840a098a19cc3391fed033e11180ce878b0c741e243d580f6137a1e7c4fd0c5d0e7e8ae8e211db90e567a08b1912f50dbe2eb812b0f6a380a0f1cba909c905ae74d8b19249105860b08394828f05ac48c412b82562aec1b781470dea) (q (ReplayFast.packedGroup 6 0x17e2499203152a01560c983ce80731e6c061806900aa0d7c4e3403385da3a7466540098066023c01980e5001200cc3f3803902ce111c2aa820900be057400684fd055a1ec482080a522be24141878a9a814b2494568405f82ce017c27884f309fa284c2298239055a04dc323819315563db44578a9680bf15540a6403982ce111c2aa84fb001a1e9c42b4033801201a45238ff7024a00cc563851f110900ce7fb80690012049452387f90072271409b87b1159224940198acc8073218c38590311595002601c80f3021e017c4428ff700d2291c0048ac7182a3dfa004cff7014a3d047f9819311fa099c5658009159102960348a471d36198c60a82c480bf029408780f31fee017c047c0690a45017e11b85550ac6111c0b382af1d6208242298b7f086e0bec1638647016202bc332866709e213ec22a8457009205ec0c986510782017c0b08e4d038e023c0338113053a077c10c411391fe3db4480410f814a00e4034891f1322234c4e285552376198c7fa89ca81e701a486780a50072042456b89cd149e2b3440484f302ce3ca2052c03900d21f2c3d78e3f0ffd00e608780a5007220042b5827b047e0a6201cc0a5054e1ffc03485130f9600e43f740a580d2043c0988ff7014a293c3e688cd01e60a9c526855500d213cc28987010ac228ea052c10f026208fc0898acd11fa15ac0cb8bc9014a051a0cbc113054e2b2c2898039155105a61da806082273fdc2aa810f026201a4223816902260a9c0798ad709e60cda079c23f1792029414e856b01e608ec137411382263cb20b4c167088e0b2c3318ff51205051e13d826e82633fdc27f80690aaa04c41b187cd0f9e17a4223812f158e141c1938cb31592181c14182aa8263293c1048acc821f24947ae86e300d215c42a885b5021e04c40b48147032e1f343c5812f1005065e5978f4f11fd05a60348571124a1b8c2da810f0aa205a40b6cb2f1fea2b3a0b4d0170bd104c63cd87fb1fce1f8c80b8788821f01a42b885b50b22043c08dc29d16a9043e64b80d9823623f2034c0690692433c08789250dc61b847ae85571d361b04714813102d205b430187f911fa3f9c06c8ac7152613fc19385370342049411f829b185a3f14565418f92063f9c567416d9ed60d240878169221622920b4c60302620d2408789250dd2171c3718e9b1eba433c3fc8459152605b42d58169066a02b480a8cfb158d05a6098834900d2043c49286e90c2a2b2c0e8832b210605a20b6c9250dc238a42ab85e3159505a6564807b158d05660cf90f8828f22943f48960826b22bc24941318692043c49286e3219e1f9c71c811388a613cc557410f8c06361207ec4a11119038e0568cd680fb1fb4088406980fa0d240348ad1139a259c8a88ad680d30d2403e8967139a20040718905111a1f5403380691536141c19388af1d5e330a071c34900fa038c54d84fd0fda433c35185c713e62b5a071c30f069201f41428809139a259c66f8ad680fb03f4071807d0aae043c80a8327050a43fc5cc80ad07f2102c72884f31fee459c4e5410f8926064c58684fd129231444d740fd81c601f407e8797077a1aa207ed015050a02b47da916711a503b627f84fd11cd038e03e860301c60ef47fb40e588a6254a071c5570f5e271445b84ff23b9030e1de87ae8147445420f8063015a030c176407d86be25844e3807d11fe3d94628407d854225846289167032602b42498aab08a62b1c2d98e331db501964fd833d152d018e0ac8cc680ab095408440478aae171201ac0c9057d00ae2898adc801b0ab437e400b81fa1b74166800b008e03f436e85af084206e404d802b00aa03f40c9819f1eda1f6a005c00b14521b7407e80470016015401a800d13ee0ab403188e10c2601943198c3080cb002c07e80550dba00344fb86132391018e1568417008d00d600587dd006a110c53b403581fa1b742d780470016015401a87db034a238417489f710c60a3a01ac0fd0dba1084023800b0aaa00d42db88e109fa28d4531404781fa002c4a286dd0b5e1084076809b0fb613ec0238165201d011e574892c8067134c21481ec80571f6c013c4fb01c9002e00580470066018c013802b01f9018e023851b004e03f407684b300ca14742108062806700cc3ed40658016456c023c00b1ed6155402386332271011e07e80470fb6009c015c02b0b620662023c00b06223daa013c4b3008e009c79d40478372009c0328237008e193c35c88d5207e28aa023c02700ca15540058d0f1fea038a013c047005603f4013807d0fbe28ac09b89f9047e2fac1539189044a151a03ec4f3004e15540058ff50d9e12cc6908520804f009c0154047808e12cc01580fd0a3a3484051827900fa009e7b584f3004d01f60dc84b31a4200ac005855514361e9c03e8632814703f402a82a501463b3c44d84dd21fa0f6c6f440a384f62e72031c3db177100ce27985530065011e01582a5096601540dc836d008e028c03280631a1e038e1578a2a80cb002c03240a3808e366a031c51b036e002c259851d09e640fc5b48698808f0154259802b054a0db40dc80fd0b62018c023891880c706e4005806300cb26a44d2814680c703f402a85b1096600ac152836d0372011e0db810f1c8500ae01580470586002c259851d1a42452c1198b8e808f00ac07e8515058612cc5f58233055e) (ReplayFast.packedGroup 6 0x55400583db138a2724729840d05a901a600480390c0a34641578009017a00e47fe905708520c9c034859502aa28dc4024069855e155401c8009086e444c2788f8109fa064c7b680af21fa2a5c1ca887080cb01844e34027833e009a030c06100ca01a406c800921fa01f454984fd054a00e42b580a70a4e059436786d71d363d54335843d058a04941538591047e2f4c178811517322a7c2a7407d801243f46da84fd088a155401c80092272114c09584d304f61632034cef7158d019603081e7208a019415684ff0aaa04941a1885680cb04fc00440619a0a00e2028c13f1fb100e601c8009124a1ba42e3805100c243f40328e4b1531018601c89250dd2171c1e48f6b00722494371855102da00e42ca806105162b3a030c5951f6e00e2028c051000e01a401c89250dc63a6c0308b191c7600e40288109124a1bb433586e30c720024526890314260b1470c829f047e188a034c03900d20022023c2ad008d017e624892480a300e4028805f00fa20747f3883080fb00e40288009013e222a02fc03900a20994004805f013e01f40ef8614813f249437186af18e2032424e407d9ed643bc509405f924a1b8c357848f133631c40c7868c80a3017c0288039001201844898069832601c2032c51300720b64492405180a20186081803880a3017c01c89250dd2171c3718e9b1eba01840048551060617ac02880651c76141c445890301723fcc0e989ca80a3002409f805080c300e400490fd0172064c034891300c101a601c89250dd2171c7b589f31291018601c850900120184032d1fd1c763f52030c039124a1ba42e3800921fa01841e48a9880c300e449286e90b8e27cc1c8405f8072155c2ba86e90b8e0f24567405191b2284a01cc96700a22b44088803915360144568805f00160c345be8ad680bf00e4004896700be2734551805115a2107c49b8a4f1f823dfc446405f95ae0144568851300be08fc004829f12ce2ac42b0842d0d560a2202fca1512ce00e454d805115a2140402f800b061a2dbc446405f92ce28540288ad100be190c0868b1880bf0144568803915462b5c2408ab10ac2259c50a82391e260f945a88309021a301a028c05f00120144284859100c247f46c24061949e2b5c2898061060a2732030c06100be00240288509007201945518275174208c415d80df04d501960048ad70a260b448678a1a80c3017c004805115ae144c52782d10b22259c1528193035223cc4e6823f206a018437a405180722a6c27e8a1500be002401c8ad700ca2a8c558856100a207fc52782a7037a027a032ca1515ae259c867805f0a120024152803915361bcc2f58b311e563a040c99117149e144c1b98acd174e05cc167836880bf2414032805f14290196004813f0c060efc004403980722b44193800900722b440ed803915a2141c257819315ae144c00490fd120a13fc0328591053e04fc8fe8a4f229e1b3c36686391c5207bc81881d11f262732032ca15001200e456890fd120a017e56b80fd12cd00e601c86cf09f6359456b403992ce056444640098162030401c8069139a08dc400806500be002456b842300fa2b440978481120a2ac42b380e50fda459407680ad0f262cdc50a8e9b05523a24331812681db3b6c74183e5061212b2072d023144e33fa03ec009007203040588069139a017c211806504a21fb421b4069818200e456b80c1007201f45688065100202c402f855500d21fb42cb8863142a1bcc3538e290c822a6c00480e5120a0d8444640e588460dac1da81070de901f60608039016201f4034c0390182223400480690846039450a8251011e001a072c039018220040588065026e147c4ad86f524a22b42060c0091a0a03043d7842f0b5e02c42aa805f108a039490287a70d4a271c367809b0c0e2722072c0091a0a030442280650f5e10bc2d780b101ca272404d89c70a3e04bc4bf9017116d03961d280091a0a030442280650f5e10bc058855500be14540ea85211436271c1418a35116d030e1578e9b0cc613b2060c065055e017c82582c481630194004803912ce3414060891e80cb01a40588065149102c6034885f00d2002401c8a4f1a0a2644498842f0b5e026c5258435119a142414682e913c10196034885f1262002401c8a4f1a0a264411b90471499017e02f806509f613fc47f40658012017c032842f1a0a16bc034809b09fe22dc46680af89d62402032c03909fe241202fc0390012017c2d784f315ad017e02f84f105d1017e01c800900d2017c52789e11a0a10bc4c884fb1492026c42f828d1495017e01c805f142a00e403286f512ce04dc40040658072002427d8ad1090a13f454d8dd121fe2e4a02fc05f09f613cc567405f801210bc04d84fd00be20c44448857026e1dd202fc009085e026c682805f00ca26ba02fc009085e28d201cc039003f155c00f4039801200e44b0842304a2155c01c85750dc615443cb8ff51ed500e6004855700be1fec5878193007215d437186e91d3619fc12980ad222a3a0c3f7807b00160c242088e170ff9017e004805f015e2264057849303520024211836a815f01a42a880af0926064c49286e30dda3d7474d866b04a603b422c862f243a28c2057c009014b108c128405f80d215c400380090846017c49286ed00d229240478863141d023e8b28013001e3dc412282f70661))))) (q (q (q (ReplayFast.packedGroup 6 0x180c04c90fd01a642ac05c81ab0352064c49286e31d363d742a885eb019e488a069c09921fa24947ae85510012297c42d804710a90266066807b0132206449286e90b8e3d742a8800920f2181c43a4099819a15c40028098819f094c034c0ad00d100ce58c8193006602e2066c1090c06031e71d88928183110400440bf88860022042c317010902c63e08e930fa102be2118d811b3e050c4b240a78546166c2cc80a7015e084c0b7822705c502be0b792270546029c0b7874900ea151430180af1f1e058a057cec31e8a03e413e82631bc1029e151816f014e1edc0b782a30b320b8c06682e701d605240828653019e3cf2053c2050cae052a042c329089d020e284829d047e06a40f08f5f1fb501a65cc83f680cf08fc2c8816880cb278c1c2800a80ab0be47cf40318062460451e403180ce28fc032892f006228bc02a885d033e05643138069035e08cc0e783cb009a34dc00591730b0a0d747158b411a7101a602a85af202e277c8a98a4280cb0194018c92f00aa01a451e8067010610cc018408380ce28fc005830d16fa290a034c445125e019c51f87a710b9019e0338a2f125e1554521805500d228f42d78421013604ac5c1800880d311148ad406780aa0c9c7fe842901090156522892f00d21f240338a2f0926112402a406780ce28fc522892501061b8a033ca4500ce009c03bc3d5063101a60338a4500ee01a404f8a3e80d329142ab807700d21b8c3608f551d361abc4978fe711960a94285807500da06cc72b80bd1e0d027e013809980f6031a03bc077145d020e497815910b901de03380690dc61abc0058077147e22ac5214077948a019c01380690dd2171c03d8293025501a64928a4480cf291427380691fae0c240338a3f0d5e2e54521406d96323d640c9808280d300145228067147e24943718e9b0d5e24bc51784930a02064c6224067925e291400291f1161e28bc338805480cb0014517406396ba291202fc005018d00c642e8a3f033e04ac018805f148900c62d7812b147e108401880ad07f60f941d98ea5131d00c651f819f09f628fc300812a800b00146fc8030800b00c418e8ffd000900b64be844d132500160188ba307ca174c002802d1cc6018c0048ff71a322f042ee847f1ea20d12031c00911a610fc7da880305560ecc1e8402d863a00c42128ba30a7e00b43be910d01d60fb41c380bf001215342a48545015a174c0e084a91c36064c7fb81e31a32110c130402d8062174c26b802c80633924056803100ca0014033806900c6251c5b08ca280c70014018810100ce002421f80691c92018c0568005077a113445a8195108501a60188ff680cf00c46f04063863a1df42448031000a0402018c31d083e331c01880670912018a033c06507b200141ee82c104fe18d46e94065a0760c74032841f198e018c5a891790f260fbc1f840659bc200142ab87e10aa202ec2b98f5d00ca200c724877d0f263ad42f54065884e0212016c0091a32078c5e08553088613ec89c4005863a109c1fc8e49017e3dc47eb8085000a019403b8f0119860b5c752800704ee00b406982bd160d0196213831d1fae00141fc854d0a8a14fc7248f351d720f12018cf711c090016213831d1ee2142c00283a3078500160328031063a109c7b8850b198645947eb8e49016e0fe4122811d010a0f641dc8de11d4a168400282b51ebd001613d80090a9a15240fd8547044e14740d68005087633a2032c031063a109c7b8850b1986019c8b28e4907f215341228fd7010a15242a2853f015a070c79a81fb07860f6403291291c4e32bc40484090bd61b640368e810c1a04e419a406584ee0af416e4031884e0c742858f711c920fe42a682450a8a14fc05680090aa224943718f5d1d363cd41e183d9066a1134308915d09e63d64504402780ca17940348031004e0264042ca3501090266013806900621ef42118065032602b42ab80bb0ae61b8c74d83330012078c7fb84430c5d01ce193800b1cfe2c440bf406980e6009c0328069094a3df40848b0307b6129c1698dcc80fb38842ab8f8d0f0e2c32039c02700ca01a42528f7d07b6379a034c03100ca064c0348e83015a02ec039406980ca064c2ab85750dc63a6c0048ff71e820d12018c02700ca01a405d85790dd2171c3718e9b006204240c9816f017a3f746fa8247060e149a034c109054600c403280270dfe05bc05e813f23fe30ec10582fc8063009c032819300162d9419381db21fa04fc03480310b5a0492034c06908262e4421f800880d30e7c209809880cb009c05c905914fa12c201ccb7f0ed1009e084860304ca3462004c09f004e00e4032807d00d2002c004842920ae3ff437f80bd14760c9c5238155048210341ed82d51495019604f802714920194184809f004e2df4526409f869200e203ec0390012418c013803900fa3414523407d804e414a034c0390012181401c8357004e28ec2298a4680cb00e47fe800880c310ac59a402780c2009c7fb406180721814004402780c2009c032853b01b62072032c03900c2009c004806500d216bc29d887880d30abc3028f7f20ae391c6a64065804e018427d8436804f00e40138061001209ec03280391a0a21e2032c159025a198c1658429017a0134540402780c2009c4224061801202f401c8ffd20ae10a40308069137201942e983270dfe) (ReplayFast.packedGroup 6 0x36c028823f0a2612042a9802b00d20a7404586a30de62b4c35e8e2903a2020c8c48561054e023a028c07f00c6036c03180070902154c01580690d461acc0458b4700a1018e045802b0aaa01a414e807f0176018c35286f3047e019c38286a70c4a03e205dc4f300fd018e045802b00d21554352870500fe018c00440b198ce33c40948c92815f236c00c40a78162023e618803080c7018c22d80e280c7116c03140858882049a02cc55501bd00d601a802b015d00d609f802b80fe0404015800700b20a9c004810d006a026202cc059047e077c8c44059818a180c004805907ce01fc289802b000e13ec0188e7b01750166062860300b20024082802b000e0a7c0ef829121ae153411a823f1216021403f855309021aec34e87071c5e023a042c075202e02145c2408f8a26023c76080a681c740c405d4059818a429c2a6829f052e078402c806f1c3d031607180088057002408f807f21fa00ac14f80c50a26022c28480ed08820e3c2aa90790db21bcc74086a10d4e13a471e85330a6a0744717824d020a064c495829481db023c71f8067014d0316004808b00fe43f401580f901da049c06284411b1d049e22d8098823f002430180e2822b0c8c8fb405786aa015a029c35500a503661aa80d881a70d5406940cf86aa033a005c3590015044e1ad800a82230d74005410f881a002a086c4410a510426231920681fb0a7436240f380fe389c8ad40df88b602c2045c1010161020e82786230bc501a607980bf00d20014005808b000e01fc2408047074a037c23080fd16fa0c2c08486ad168e020a084c6a708b63a7c22f83928117022c06f4107873233542028e10805b0b0401681039b5a10ec675405f823e002a028c051086e017a03fc00908b601fa080c45b0011001e003898281fb001c0cd40f9800e1bd2079c0070fd903b60038ae081cb001c17940e3800e2ae206fc0071011036e0038cae81b3001c20a40d3800e106a067c0070839033600384188177001c4e140b9800e282a058c00712b9029e00389b68147001c477409f800e254204cc0071521023e0038a388107001c3bf407f800e2b1203ec007140101ee00387c280ef001c47d4071800e220a036c007115901a600387a280bf001c4324051800e213a023c0070fed00ce0038aa68057001c16840278a2a00aa00fc225038a08ac86b4007800e009c03d8009000e00cc0388193003e011c2b8805f124a1b8c74d83391eba15441838610808f00cc03480268067009c0198215008e24943718e9b003e001c09a819306721eac0288d8d0665011e00f81e2804f00cc00f80070ae2009c19180050172064c03b804700da02ec2b789250dc63a6c03e80a7076212240ed8b990a9d011e0038027000a02e403b8193003e011c09f80bb0af20acc03640478aae009c002804680ef001c013801f16d602ec19d800723e2009a036c9250dd2171c7b589f3232a2532034c033003e001c09f8615057243f485881f7017100ce2b8801f0212001c2da803300d201b403b85090172064c49286e30aa205ac35282e90f7d01b628485710b6a24943718e9b1eba154487e80090172064c5d98611067101a600f806909e6414c52940698ae24574019801f0b6a2494376866b000e13cc034806d00fe020c40387b1069e0492041c4f3003e2494376866b0596001c019806902ce3fa2036c4fd09e61e0c8dd8aa080d313f427990fd2285014605c8193060d00ce02880331fbd014649286e90b8e00cc0288f6b1c3a0eba028c007003e2d7401980b90326244c02885e88067042403b8006803f155c034801f0066011e7ef8083161900ce003803300ee0422019c175003e24943718e9b000e01b40238b5d081e00cc8ae404780d2007c04c80090b2a249437485c70dc63a6c2a890af1aca011a041c3a90f7501b600f8069000e16cc1d680a3004d007e0038509003e0adc003801f050a0edc05c401f80d2001c00f8109124a1bb43358f5d0aa201b471d80b108b201dc4ff406d9c7624943718e9b000e00cc7b5401f800e007c05c81ab0212020c5c94069800e01b404781f1017206ac0d48193124a1b8c74d830700d20cca047c06d1fbe07c2036c09f000d011e3c78f6b165a1f0200fc00500ee009a003c01f000e011c036880b22161e32036c0470012110c75a8b5c808f38ec03684231c76007c003806d019a249405d855110163d7422c8aa50a1615c42708bbd174e295c023808f1431033600f880b000a124c6918aa5032611240b8406d803e2b6400f8ef4800f001c49286e90b8e180c00483c9003e07ca003c571000e040c0678109124a1b8c7aa8e9b00da03340698571019e142c2c88075054a3c1a069c2a5015a094c0c981572321033e4928f5d003e15440048e3b14be2a92066c01f1c76286204fc571000a027a04cc099018f11440044099819a031c04c8077800a15c403b4099819e2494371855101321f9441640998132124c0c980c7124a1b8c74d8f5d0aa2094c056845910e63b6c21182430012206485740cf818e026406689250dc63a6c3b58777019e124c0c9824d04a614d4056911500f61dcc00585f30ef5033e04c876b018e03342b88507000a0c9c0058c6d00f61dcc208819309be038c72c40c7803e02643bc80bf124a1b8c00f85511fea225a04cc099124a1ba42e3801f112e39146b24099818e)) (q (ReplayFast.packedGroup 6 0x11600384d9008a087c7fd822d045634fc65d8d151b9e00840af80530b960f5c1c0405d84d20fcc852403b9a66087c69f40278076009c00381c709ae136400e805d09f6149c3e386ce80bb1e44491405b80ee08cc0d78d3e804f00ec0e384ef1176001c29284d709b2009a01dc00709ae136401d805b099e1b3c293852509f6145444a405b906e12ac41a403b80b618642e6803a80b701dc003817b0042136400a858500b6069c43081e709fe08cc0ad8ae91b9605942348f230fe1016e00380150b0a00142c0805b08e6353202dc4fb2279015e003801501ae135c2be8425009e0fe485283651a66362c6c38cb10042101c024401d800e09ec00a40119942001c5918011000a10941fd853f0a9215342008325003a021c646875b043e371c70d401d800e015c63e8011084a10041bd8bd5011200741b28c9b193e005406e805318ee1744203869501a5015e0038011084a10041bd8bd50112007464f80530ba21a5423380ce8023001c65081410022015c64d811301022f5202bcb410023001c64c8ca1028204445ea80e9193616f4008834a8087174c003403180ee00c201fc015038e03ac612402f80ee24541724029810a1daa00ac00700ba379c26b8043002a3524014803f000e01746f384d909ae00bc0138de8805f001c02e8de709ae1472014c00700ba379c26c802900c21e7c003805d005201846f384d7172e13ec002825f13b244e41848ffd0ee100a6003805d086237946f384d909ae00a43158cc500ae00bc4fa853f00f6101c02d8dda80f701dc03d8031025621f415785151dc500be003807700ba379c26c84311bca00a43158cc500ae1e7c27d802f1bb6101c018882f10f6118c21b402f800e017421880290c56379c6f28cc500ae00bc2c5853f00b70d941fc4057880a210a017c0070b42167c6f2805d1bce136400a8d49172e00bc7af8a33044e08849104015800e017473180148093014c34580d2802b001c02e84311bca379c26c880f002a100c1a98dda802b04ac6d2800700ba379c26c880f0446087c6f4801506a60ffa014c0291bcd00be03b88290fe23664084402980ee02ec014802f1b29010e28e8de8805f08746d24029805e001c0148d4900ba1364731851d1bd2009c01fc19f119d00be00381d103ce00a402e8431005e005401f858b0b3e16847af403f800e01dc2a0856b04560a5c4288dd2805f001c02e8431005235240be8de519e2012404a85cb0076304c1bd8371008637546ed802f05d6016a01dc02100ad00a6003805d09b2203c6a881af007600640bc81831b2a00a401f40958c5a3b8422e81d7068e2c6a014c00700ba13646a8880f007600640c08015009205e40d784311bca33c41bd83711baa376c17580430052016e1c18675177d00a60148c67040a3692021c097012a331406a8c92807f079c02e8cf118263694102822118ce374c044801d08ba3e8c029403b800e01742188de519e2016c021803b007e304c6ea8c670162324c04485ee80c30184003405d800e10a4003805d0ad2162c2cf85a10172058c2f2873f00ee02ee1198da4817337946098111022637545a08dda80bb379405d805d0172304a02ec0bb1366017205dcddb1bca044c60980e91bce02046ea40b98222394c6ea401f800e137400f90571ffa0cb473384a52486042a053c077000e0a742c88e3107f610041f6832f007a06440a781df018902967f581e12311028e2148006813f108400340999ffa001a047ce532481022e05d8fc8810b04040038ff7084216bc042809b12ae154c27d80bf0b6d021603b8007006204ac2758d05123901fe073800c80fb451c003407b8abe158409540778692001a038cc1f17d101b609589bb1a1e21ea034c0e707fa0f8481c806480b304cc2db40478ef2218444788491d6220d201ac0070ba60f6a019c0eb00bd00ae00385870ad2017a006c1c9000f00340458555000e01fc01590fd00d2456a015c02b0202030404c402b8066011c045400d81da00240728059001a01dc04280c922950036006803500d200ac03680478b5216ea015c00d1f7200d403480070d4615540528ff6801b003407f811f055a116c053400d80ee01a421f8441000e003403e8b650249003603880de800f023c0768009000e038c01a80f30882028c03e8071013d001e045800701b60024023811f005603b4004845b00f5001e152811f0056022c004808f010a036c00480ed000e154c00680fe80f70ab405c4047823e00ac03480070aa61a9407c8705008e01ec07fc45b017103e608f845b0061023e04780e380d203ca064c51300fd023e04580ed000e01fc0648007006a038c0048b1d00ef116c03b407184720ab4310810100e101ee2cb865b0bd63a0409186fc808f047c015804700f61584156808e81db047c0764037843600da076c1010061038e08080b8818b15347118e708177109c1f68e1f1c0a1e72048c3ed07f1023e2f1807e801b0ab42cb800d0c96196c4434083869216642b48b6d0a8a135c2c283f907f603ac5a085430ad2169c7278091161608bc2684067a366142c2b485a51d9e16042bf806722ca06340c28fbf010246bc0bb8d3080cf142c2d2857f0b020ca42b485490a9a0df40e0806703ba386a033c3170a9a135c1fa83ef0a9215a42f2821104da03fa031cfed03024882028c45b025500ae031800700fe) (ReplayFast.packedGroup 6 0x458200dc015007600d405b80c70146009c26e805b0196036c3f880c90f02030c0428b37015a3b6c23b8d0b0035016e01a8b27002a016401d80a300c2350469d811300b603dc5f7405980762d0401a803b0146023c25f84c504b20fe201dc0350076015600a80a306f6079201dc015008606bc01a807b000a02bc06380a300c201543f88b591a822fbc06786950ba200ec1ba80691a720544681403b818e0154021803a80ab005401a80b7014611cc00a8035016e0dd474180e720ed013e00a80a306ce079201ac015014600d403f80f2806b031c030804f063200d46e6404f835e1fc4033401581460052023c5a10b3e089402c4015802a015402380b10176013c1ba853f16a1008601491190041015602a805d002a011c26e80b1009e14fc86d83de80bb02ec0234059843e018a02ac097009e02c4023404d8bca058c0924047808e0054025c00507c1011e1f18014808300c41a28451055e01b2011c023005100fe0448227044203f44748132803b022400e4029982e37cc0898dfe804337fc6f980e91bdd00761b7810701fd002e00e80210262002c097402388b603fa010c0e90222301200ecc031b66044c6db401b87ea048a008cd5902263552001c0150022039c00180078162338a001c00300220054077801d01d6169c010802b015e001c7fb855500360c24020802309e2019425183f505fe00ec2858d13046a02f412786490d66426c7c580588047004400d8041000e005400e80eb01de008401580af0006009c2d3802901020fd417f802300760ba46898249011204140c58d7f182e071c6a7403b8fe2016a014c01d002a004407580ef0052006c0208007004200ac05780d7004e169c26e849f063648d47f58039811204142eb806c8053006c00e8e528037005400880ef026d001e003801d002a004407580ef004200ac00d8015015e004407380eb0b4e0fd4011802908ce341a014c011003a005400180e701d600e46048113005236ec26283508073004400e810f006202f400a800301ce035c01380eb043e00a45f08bed17f2059c3d68799166e095c5924029838e119c6864007802a007400880eb01de008401580af0006169c61180071c0e0fd40118d59038e372c10f8d8a804712948664007803a005400880eb01de008401583090035000e00a801d002203ac07780e701aa008401580af005202f406b80270b4e000c04d807300ca1dc4011849f246a08d4743824f09fe3a0401c4003803a005400880eb01de039c010802b01ae000c00880bd002a009c07380ef01aa011c27d800680730354332803b05d2207c4098039009900ee04780d50216022401f8ccd0076346a003c0110052005407580ef01ce035401080bd004e011c1848c890aaa169c00385a509c617ac6b4829d02160224138804b1a3601746ff864306f204b2003c0110052007400a80eb01de039c06a8021005602f401380470612322405785a70b4601945be80070ee21a1c02a4007800e208a014c0bd0051019600e8015002203ac2cf802b011e399c0324023803a005400880eb0042035c073802b026a000e00a80eb00ca137425984bf098a008c60d8d1f1c16334c6c18153011a14641bf8003072d008e00a80eb00ee008c5fc8c270a263024030821d03ce3c2c5fe40238222008c6938e1502a6023428c8396826b0054075813500c904de00e8015002203ac010802b0037005405780eb00ca169c1fc854d003504d604d808e80ef2f840888cd8807f022470681351bfd008600e8011002a011405b801501d6309470981130222383c5a08e08803b004400a80eb0042004400e803f17c10076010801d002201f404a8c2300ee00ec5f6405d90f600c4796877280771014233887a803b0084008801d012a017401d807701a900ee01f8be100ee00ec5f6403f81ae005201dc09518462fe400a803b001201442028467036e009c4dd403b97f2169c021801500f602fc01f859f0b4200ec5f8409186a62cfc048407781ce005202ec01101d6005200ec015002203ac0088021002a169c61280af00f6007402e406780ee0c7a023c077008d001e0338006805b01dc01640838106001a09ac07712a904ce03b8176826304ec003412f867e001a04dc09b000d04b603b82c8824f0554003412580ee1952091c00700ee064208fc4c7000d043603b8206821701dc428410980ee0e32082c077132503fe03b897c81f301dc4c640f3a33a001a076c0770bc103961dd800681c701dc4c240df80ee172206dc07710510356791800681a73b3c00340c98c0a001a05fcb17000d02ee73980068173161c00340b78b02001a058c5af000d02be2be8006814315ec00340978ad2001a04ac425000d022603b82c08103134c003407b89ae001a030c0770465015e2c28006809f162c003404d80ee2052022c583000d00ee00381e9101e061c077838b0b4a15ec050402180ee001c01d8021009e0134008801508620e2c1c4804105ea01142cf85a10af608cc00280bd016e0fd405740459cca001a01dc0211b99009e13d80068043001c0088015004e09ec00384d9002a16042be804f01ae039c0228d0d011a00848668056804301dc6b38233009e008410382030b49008603b8d6704660234027803b0042014c2e5862d00f60884030407b83fa07e42d240619afe15340f38d5d231205f422e80a919c9))) (q (q (ReplayFast.packedGroup 5 0x167c0219071023d006e00880a30136403c0638eeb1f01006618a8325003e0fec1f7800b0032077418a8005003e0fec29f832506460e8418480530076167c05c83650036008c0058009000a004403e8033043e0a1c67e802c80670fec29f802300220144044859f0b46002c01e83ef0a9a15242a28009000a386c086820d1082047401f80711b5e175c0ec89950091006e1fd859f0b46002400583ef003205e40f38051007a008c2a280110502016480e9243018a08840a281211e0a00cc00d804080a7007c002837501e60f8201dc315000a007c00483fb0a7e002c192832300a200f4011854d0a921514184801100ba014c01d85a1053a0a9405c808903d60d940ec8995007e37fc2eb8048807f348c06f80e301f2154c63084411cd100ee1d08d2301a616941098217007e47bc139802f032633f401d405d843e386c8978203005e1692029c315000a002419283a1007a014c67e807080a70c54002801f07f614fc005832507de006402983a102f2014401e80230436168414e82a50172022408b836500ba018403181310112101c07f8c0080c72f645ee8bd71786197437b8bca80c32f445e3812917c9017604480ed182d014e008851c806707644ca80530b96173431685d91d9601ac04380b50126092c62340158066005202dc0f5002901660c4801480af035c00a405181ba0052022c0eb002900f60788014805f02dc00a402781420052012c057002900860228014803f039c00a401b9846123460e4011802a039c00a802500f60204008801b16a6015c1fd801f23ad006e00a802500ae039c2004011802a009c00a80250106015c00d807b010202dc073800b07f6100480b8e3102460df4184820d04022f7c0da84c501120084085802f01c6067c17086270022072a00dc02500f60f8c00a80e701923a0c879801a807324d461e8cbc804b005407a800b004a3b941b54025812e02e40058047002a0094073840107f62774091800503d5009604b80390916009201cc0970172002c2cf8039008e368c1b54039802a039c00580970172168406e8039027a01bc0558075004602c426484cd09520e6c1179221052a00240c983fb024e348c01dc03b087e36c405980e2807704140814039812e02e42d0800b0b3e085c112848b0951008e0138014803f00f4091401b82463b6a005c01500c2028c01d805900361004075800a8037016c00480150036045401a802700b2039401d80c70146014400f8089007203840114051818e3fdc2aa8035164e006c45786e700b20394225913900a10036051800c80b7005401d80a3006a006c25180b7004e0164072847b0212169459388af07be) (ReplayFast.packedGroup 4 0x3ca002c01f000a004400584dd202a0f7a002c00100fa0412000c0890202000400380050022027c04e808f0012004404f801c8013007c004840107f6393c0548021007a006a010cdfb087633d200dc0cd0d26067400d81131992428c64a401b97ba428c5e74007801a0016080803113763fdc00a801b00d900060808015008602fc002812b000200840038ab313762a242a985010ac614540608700804302540134001802a02fc0448101000201b404a83750802007c8074001812a005405c853f069a0fe402b801f06ee38046688c191a3a036404681530d2601240ce8000803b023c01e8028802b002c00a8021003a009e00c801f0801007600a808b002e003c0218023008e009c0178021005a0884052809d0446132c00e402d802a167c2d0808b001e010c0118047004e001401780b10042086c03c83e1244e0e2431584c30a3a007417882a71a5200e403640278042024400580150022001401180210116013c007802700f202748bf4027805a003c00a8005004616842cc80270b3e008404e8e3501f60fd446d402d802a001401780b100420f841c54015805e009c010800b002a00b4245803b008e42f477e40158066167c2d0800b005e008402f8015009a058c01b403b801600bc0138021005a122c02384cc806702c41f1402d805e)) (q (ReplayFast.packedGroup 2 0x1605180b88007000c02a80048007009401180010006002c045800f0026005c19880d1023202f404c801901f5000e00384dd00220034012800709ba002c0008015014e02b480b83db0005001e0008591002a046c00540058146011475540018046031c0008105001a0004082809f004e00040828005003e) (q (ReplayFast.packedGroup 1 0x240064001800e0004051804507f5000600580030002005405180350056405c1ed400b80060254025912e8013001c02d801f07f5001e00180150a7e) (ReplayFast.packedGroup 0 0xa80030002025c00240018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29520 : (runProg 6 (evenMask 217) (s29520,get4 s29520 0) p29520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h40 h47 h52 h56 h63 h64 h76 h84 h87 h90 h106 h107 h109 h110 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29520 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5034 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1110,Z5540,Z1110,Z1110⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6830 u24 24),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3441,(R Z7792 u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1447,(R Z5694 u117 117),Z1447,Z1447⟩,⟨(R u57 Z2512 57),Z7089,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3661⟩,⟨⟨(R u76 Z597 76),(R Z5287 u109 109),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u65 Z1701 65),Z6016,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2789 62),Z7387,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3880⟩,⟨⟨(R u65 Z840 65),Z5424,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1863,(R Z6508 u24 24),Z1863,Z1863⟩,⟨Z3115,(R Z7603 u52 52),Z3115,Z3115⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5067 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5589 u107 107),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u106 Z2280 106),Z6873,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3501⟩,⟨⟨(R u65 Z421 65),(R Z5197 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),(R Z5734 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2592,(R (R Z7165 u40 40) u52 52),Z2592,Z2592⟩,Z3739⟩,⟨⟨Z652,(R Z5320 u90 90),Z652,Z652⟩,⟨Z1751,Z6148,Z1751,Z1751⟩,⟨(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),Z7468,(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64),(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩,(R Z4219 u107 107)⟩,⟨⟨Z880,(R Z5446 u109 109),Z880,Z880⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6576,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u126 Z3203 126),(R (R Z7690 u24 24) u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4948 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5091 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1276 121),(R Z5620 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2356 62),Z6897,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3534⟩,⟨⟨(R u106 Z484 106),Z5220,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1602 u79 79) u127 127),(R (R Z5807 u107 107) u117 117),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2646,(R Z7247 u24 24),Z2646,Z2646⟩,Z3803⟩,⟨⟨Z686,(R Z5356 u90 90),Z686,Z686⟩,⟨Z1779,(R Z6256 u28 28),Z1779,Z1779⟩,⟨(R u121 Z2957 121),(R Z7518 u24 24),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4415⟩,⟨⟨(R u87 Z956 87),(R (R Z5477 u107 107) u117 117),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1969,Z6713,Z1969,Z1969⟩,⟨Z3325,(R Z7717 u24 24),Z3325,Z3325⟩,(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5121 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1369,Z5656,Z1369,Z1369⟩,⟨Z2454,(R (R Z6987 u24 24) u40 40),Z2454,Z2454⟩,Z3614⟩,⟨⟨(R u76 Z580 76),Z5253,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1655,(R Z5864 u117 117),Z1655,Z1655⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7322 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3858⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R (R Z5391 u90 90) u109 109),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6408 u24 24),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7580 u24 24),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4659 u117 117)⟩,⟨⟨Z1054,(R Z5513 u109 109),Z1054,Z1054⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6759 u40 40),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3382,(R Z7755 u28 28),Z3382,Z3382⟩,(R Z5003 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5040,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1116,(R (R Z5555 u107 107) u117 117),Z1116,Z1116⟩,⟨(R u47 Z2207 47),(R (R Z6834 u24 24) u40 40),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3447,(R (R Z7810 u40 40) u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5167 u84 84) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5718 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z7112,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3668⟩,⟨⟨Z609,(R Z5294 u117 117),Z609,Z609⟩,⟨Z1712,Z6040,Z1712,Z1712⟩,⟨(R u126 Z2816 126),(R Z7413 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3884⟩,⟨⟨(R u65 Z851 65),Z5429,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1869,(R (R Z6516 u24 24) u40 40),Z1869,Z1869⟩,⟨(R Z3119 u122 122),(R Z7618 u40 40),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5075 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5593,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6884,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3510⟩,⟨⟨(R u65 Z431 65),(R Z5202 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1554,(R (R Z5789 u107 107) u109 109),Z1554,Z1554⟩,⟨(R Z2607 u122 122),Z7209,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3762⟩,⟨⟨Z657,(R Z5328 u90 90),Z657,Z657⟩,⟨(R u106 Z1756 106),Z6176,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u57 Z2933 57),(R (R Z7481 u40 40) u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4255 u90 90)⟩,⟨⟨Z897,(R Z5450 u117 117),Z897,Z897⟩,⟨Z1931,(R Z6596 u52 52),Z1931,Z1931⟩,⟨(R u63 (R u47 Z3230 47) 63),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩,Z4954⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5096 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1282 u90 90),(R Z5626 u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2368 62),Z6911,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3568⟩,⟨⟨(R Z517 u12 12),Z5235,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R Z5818 u109 109),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2661,Z7258,Z2661,Z2661⟩,Z3809⟩,⟨⟨(R Z701 u110 110),(R (R Z5365 u90 90) u109 109),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1791,Z6292,Z1791,Z1791⟩,⟨(R u121 Z2961 121),(R (R Z7526 u28 28) u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4455 u117 117)⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R Z5483 u109 109),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R Z1975 u110 110),Z6725,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3341,(R Z7722 u24 24),Z3341,Z3341⟩,(R Z4982 u107 107)⟩⟩,⟨⟨⟨Z267,(R (R Z5129 u84 84) u107 107),Z267,Z267⟩,⟨Z1376,(R Z5673 u107 107),Z1376,Z1376⟩,⟨Z2467,(R Z7000 u28 28),Z2467,Z2467⟩,Z3618⟩,⟨⟨(R u76 Z585 76),Z5261,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1659,Z5950,Z1659,Z1659⟩,⟨(R Z2740 u61 61),(R (R Z7343 u24 24) u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3862⟩,⟨⟨Z778,(R Z5397 u90 90),Z778,Z778⟩,⟨Z1849,Z6445,Z1849,Z1849⟩,⟨(R u121 Z3046 121),(R Z7584 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4904 u84 84)⟩,⟨⟨Z1082,(R Z5517 u117 117),Z1082,Z1082⟩,⟨(R u57 Z2097 57),(R Z6774 u40 40),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3388,(R (R Z7762 u28 28) u40 40),Z3388,Z3388⟩,Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5052 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1123,(R Z5561 u109 109),Z1123,Z1123⟩,⟨Z2250,(R Z6842 u28 28),Z2250,Z2250⟩,⟨Z3469,(R Z7828 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z387,(R Z5173 u84 84),Z387,Z387⟩,⟨Z1495,(R Z5723 u107 107),Z1495,Z1495⟩,⟨Z2567,(R Z7131 u28 28),Z2567,Z2567⟩,Z3677⟩,⟨⟨Z623,Z5301,Z623,Z623⟩,⟨(R Z1736 u42 42),Z6068,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u56 Z2826 56),(R (R Z7434 u24 24) u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4115⟩,⟨⟨Z859,(R Z5435 u109 109),Z859,Z859⟩,⟨Z1888,(R Z6532 u24 24),Z1888,Z1888⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7641 u24 24) u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1210 87),(R Z5600 u109 109),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u76 Z2288 76),Z6889,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3521⟩,⟨⟨Z457,Z5210,Z457,Z457⟩,⟨(R u63 Z1563 63),(R (R Z5794 u107 107) u109 109),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2612 u122 122),(R Z7222 u40 40),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3778⟩,⟨⟨Z665,(R (R Z5344 u90 90) u109 109),Z665,Z665⟩,⟨Z1765,(R Z6196 u28 28),Z1765,Z1765⟩,⟨(R u57 Z2941 57),Z7495,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4291 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5457,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1949,Z6652,Z1949,Z1949⟩,⟨(R u126 Z3303 126),(R (R Z7703 u24 24) u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4959⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5102 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1312 u28 28),Z5632,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6926,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3575⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5241,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1641,(R Z5826 u109 109),Z1641,Z1641⟩,⟨Z2665,(R Z7263 u52 52),Z2665,Z2665⟩,Z3828⟩,⟨⟨(R u7 Z707 7),(R Z5371 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6320,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7540,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4603 u107 107)⟩,⟨⟨Z1023,Z5489,Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3355,(R Z7735 u28 28),Z3355,Z3355⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z291,(R (R Z5140 u84 84) u109 109),Z291,Z291⟩,⟨Z1391,(R Z5678 u107 107),Z1391,Z1391⟩,⟨Z2500,(R Z7022 u40 40),Z2500,Z2500⟩,Z3635⟩,⟨⟨(R u76 Z589 76),(R (R Z5277 u107 107) u109 109),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1677 1),Z5984,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2772,(R (R Z7357 u28 28) u40 40),Z2772,Z2772⟩,Z3868⟩,⟨⟨(R u76 Z797 76),(R Z5403 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1854,Z6460,Z1854,Z1854⟩,⟨Z3071,(R Z7590 u28 28),Z3071,Z3071⟩,(R Z4910 u84 84)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R Z5524 u109 109),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u106 Z2164 106),(R Z6801 u40 40),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3415,Z7776,Z3415,Z3415⟩,(R Z5022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5062 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1127,(R Z5573 u117 117),Z1127,Z1127⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6854 u52 52),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,Z3489⟩,⟨⟨(R u1 Z404 1),(R Z5181 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1499,(R (R Z5728 u109 109) u117 117),Z1499,Z1499⟩,⟨(R Z2584 u52 52),(R Z7147 u40 40),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3732⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5315 u90 90),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1744,Z6108,Z1744,Z1744⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7455,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,(R Z4183 u84 84)⟩,⟨⟨Z876,(R Z5439 u117 117),Z876,Z876⟩,⟨Z1897,(R Z6556 u28 28),Z1897,Z1897⟩,⟨(R u126 Z3195 126),Z7661,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5086 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1242 57),Z5606,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2306 47),Z6893,(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3528⟩,⟨⟨(R u106 Z473 106),Z5215,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1580,(R Z5800 u107 107),Z1580,Z1580⟩,⟨(R Z2634 u52 52),(R Z7242 u24 24),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3786⟩,⟨⟨(R Z678 u30 30),(R Z5350 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1771,Z6240,Z1771,Z1771⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7514 u24 24),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4363⟩,⟨⟨(R Z938 u23 23),(R (R Z5473 u107 107) u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1954,(R Z6685 u40 40),Z1954,Z1954⟩,⟨Z3319,(R Z7712 u24 24),Z3319,Z3319⟩,Z4967⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5111 u84 84) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1363 u28 28),Z5641,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2412 47),(R Z6961 u28 28),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3594⟩,⟨⟨(R u76 Z576 76),(R Z5249 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1650,(R Z5839 u117 117),Z1650,Z1650⟩,⟨Z2706,(R Z7283 u40 40),Z2706,Z2706⟩,Z3833⟩,⟨⟨(R u7 Z716 7),(R (R Z5385 u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R Z6360 u24 24),Z1822,Z1822⟩,⟨(R u57 Z3020 57),(R Z7557 u40 40),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4627 u109 109)⟩,⟨⟨(R Z1047 u23 23),(R Z5504 u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2067,Z6752,Z2067,Z2067⟩,⟨Z3373,(R Z7748 u28 28),Z3373,Z3373⟩,Z4995⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5157 u84 84) u107 107) u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1427,(R (R Z5683 u109 109) u117 117),Z1427,Z1427⟩,⟨(R (R Z2504 u110 110) u111 111),Z7062,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3647⟩,⟨⟨(R u76 Z593 76),(R (R Z5281 u107 107) u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1694 65),Z6000,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2781 62),Z7377,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩,⟨⟨Z811,Z5419,Z811,Z811⟩,⟨Z1859,Z6492,Z1859,Z1859⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7595 u28 28) u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R Z4915 u84 84)⟩,⟨⟨Z1104,(R Z5528 u117 117),Z1104,Z1104⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6813 u40 40),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3425,(R Z7782 u40 40),Z3425,Z3425⟩,(R Z5029 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5036,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1113,(R (R Z5551 u107 107) u109 109),Z1113,Z1113⟩,⟨(R u47 Z2194 47),(R Z6831 u24 24),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3443,(R Z7796 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5163 u84 84) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1461,Z5696,Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z7096 u24 24),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩,⟨⟨(R u76 Z598 76),(R (R Z5288 u109 109) u117 117),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u65 Z1703 65),(R Z6024 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2790 62),(R Z7400 u24 24),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3881⟩,⟨⟨(R u65 Z843 65),Z5425,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1864,(R Z6509 u24 24),Z1864,Z1864⟩,⟨Z3116,(R Z7607 u40 40),Z3116,Z3116⟩,Z4922⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5069 u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5590 u109 109),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6874 u40 40),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3503⟩,⟨⟨(R u65 Z422 65),(R (R Z5199 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),Z5736,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2598,Z7182,Z2598,Z2598⟩,Z3742⟩,⟨⟨Z653,(R Z5321 u90 90),Z653,Z653⟩,⟨(R u106 Z1752 106),(R Z6152 u40 40),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R Z7474 u40 40),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2902 u24 24) u40 40) 56) u64 64)⟩,Z4227⟩,⟨⟨Z881,Z5447,Z881,Z881⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6577,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u126 Z3208 126),(R (R Z7691 u24 24) u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5093 u84 84) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1277 121),(R (R Z5621 u107 107) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2358 62),(R Z6899 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3563⟩,⟨⟨Z493,Z5223,Z493,Z493⟩,⟨Z1606,(R Z5809 u107 107),Z1606,Z1606⟩,⟨Z2648,(R Z7251 u28 28),Z2648,Z2648⟩,Z3805⟩,⟨⟨Z689,(R Z5357 u90 90),Z689,Z689⟩,⟨Z1787,Z6260,Z1787,Z1787⟩,⟨(R u121 Z2958 121),(R (R Z7520 u24 24) u52 52),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4435 u107 107)⟩,⟨⟨Z958,(R Z5479 u107 107),Z958,Z958⟩,⟨(R Z1971 u110 110),Z6714,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3326,(R (R Z7718 u24 24) u40 40),Z3326,Z3326⟩,Z4977⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5123 u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1372,Z5658,Z1372,Z1372⟩,⟨(R u47 Z2455 47),(R (R Z6990 u24 24) u52 52),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3615⟩,⟨⟨(R u76 Z581 76),(R Z5254 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1656,Z5898,Z1656,Z1656⟩,⟨Z2729,Z7326,Z2729,Z2729⟩,Z3859⟩,⟨⟨(R u47 (R u7 Z725 7) 47),(R (R Z5392 u90 90) u109 109),(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1845,(R Z6412 u28 28),Z1845,Z1845⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7581 u24 24),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4667⟩,⟨⟨(R u87 Z1060 87),Z5514,(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6763,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z3384,(R Z7758 u28 28),Z3384,Z3384⟩,(R Z5004 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5043 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,(R Z5557 u107 107),Z1118,Z1118⟩,⟨Z2242,(R Z6835 u24 24),Z2242,Z2242⟩,⟨Z3452,(R Z7811 u40 40),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5719 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7122 u24 24),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3671⟩,⟨⟨Z611,Z5296,Z611,Z611⟩,⟨Z1715,Z6044,Z1715,Z1715⟩,⟨(R u126 Z2818 126),Z7417,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3886⟩,⟨⟨(R u65 Z853 65),Z5431,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1870,(R Z6520 u24 24),Z1870,Z1870⟩,⟨(R Z3120 u122 122),(R Z7623 u40 40),(R Z3120 u122 122),(R Z3120 u122 122)⟩,Z4930⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5076 u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5594 u117 117),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2285,Z6886,Z2285,Z2285⟩,Z3512⟩,⟨⟨Z436,(R (R Z5204 u90 90) u117 117),Z436,Z436⟩,⟨Z1556,(R (R Z5790 u107 107) u109 109),Z1556,Z1556⟩,⟨(R Z2608 u122 122),(R Z7216 u24 24),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3763⟩,⟨⟨Z659,(R (R Z5336 u90 90) u117 117),Z659,Z659⟩,⟨Z1757,Z6184,Z1757,Z1757⟩,⟨(R u57 Z2935 57),Z7485,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4263 u90 90)⟩,⟨⟨Z909,Z5452,Z909,Z909⟩,⟨Z1942,Z6600,Z1942,Z1942⟩,⟨(R u63 (R u47 Z3231 47) 63),(R (R Z7696 u24 24) u28 28),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩,Z4955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5097 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1296,(R Z5627 u109 109),Z1296,Z1296⟩,⟨(R Z2370 u42 42),Z6920,(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3570⟩,⟨⟨(R Z518 u12 12),(R Z5238 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5819 u109 109) u117 117),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2662,Z7259,Z2662,Z2662⟩,Z3823⟩,⟨⟨(R Z702 u110 110),(R Z5366 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6304,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2962 121),(R Z7530 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4523 u109 109)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R Z5484 u109 109) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1976 u110 110),Z6731,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3351,(R (R Z7723 u24 24) u40 40),Z3351,Z3351⟩,(R Z4983 u109 109)⟩⟩,⟨⟨⟨Z268,(R (R Z5130 u84 84) u109 109),Z268,Z268⟩,⟨Z1388,(R Z5674 u107 107),Z1388,Z1388⟩,⟨(R (R Z2480 u40 40) u64 64),Z7003,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3619⟩,⟨⟨(R u76 Z586 76),Z5262,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1663 1),Z5964,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2741 u61 61),(R Z7344 u24 24),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3863⟩,⟨⟨(R Z779 u12 12),(R Z5398 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1850,Z6448,Z1850,Z1850⟩,⟨(R u121 Z3048 121),(R (R Z7586 u24 24) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z1086,Z5519,Z1086,Z1086⟩,⟨(R u57 Z2099 57),Z6787,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3395,(R (R Z7768 u28 28) u52 52),Z3395,Z3395⟩,(R Z5008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5058 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R (R Z5562 u109 109) u117 117),Z1124,Z1124⟩,⟨Z2259,(R (R Z6843 u28 28) u40 40),Z2259,Z2259⟩,⟨Z3470,(R (R Z7844 u40 40) u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5174 u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,(R Z5725 u109 109),Z1496,Z1496⟩,⟨Z2570,(R (R Z7132 u28 28) u40 40),Z2570,Z2570⟩,Z3725⟩,⟨⟨Z625,(R Z5308 u117 117),Z625,Z625⟩,⟨(R Z1738 u42 42),Z6080,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z7438 u24 24),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,(R Z4123 u84 84)⟩,⟨⟨Z864,Z5436,Z864,Z864⟩,⟨Z1893,(R Z6536 u28 28),Z1893,Z1893⟩,⟨(R u62 Z3189 62),(R Z7646 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩,(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5081 u84 84) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5601,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u47 Z2296 47),(R Z6890 u24 24),(R u47 Z2296 47),(R u47 Z2296 47)⟩,Z3522⟩,⟨⟨(R Z461 u12 12),Z5211,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1565,(R Z5796 u107 107),Z1565,Z1565⟩,⟨Z2613,Z7232,Z2613,Z2613⟩,Z3780⟩,⟨⟨Z667,(R Z5345 u90 90),Z667,Z667⟩,⟨Z1766,Z6212,Z1766,Z1766⟩,⟨(R u57 Z2945 57),(R Z7496 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4307 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5458,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1950 u40 40),(R Z6656 u40 40),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z3306 126),(R Z7705 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4960⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5103 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5634 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6931,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z3589⟩,⟨⟨(R u76 Z573 76),(R Z5243 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1643,(R (R Z5828 u109 109) u117 117),Z1643,Z1643⟩,⟨Z2694,(R Z7267 u40 40),Z2694,Z2694⟩,Z3829⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6324,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7546,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4607 u107 107) u117 117)⟩,⟨⟨Z1032,(R Z5490 u117 117),Z1032,Z1032⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6742,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3357,(R (R Z7736 u28 28) u40 40),Z3357,Z3357⟩,Z4991⟩⟩,⟨⟨⟨Z292,(R Z5141 u84 84),Z292,Z292⟩,⟨Z1392,(R Z5680 u109 109),Z1392,Z1392⟩,⟨(R (R Z2501 u110 110) u111 111),Z7026,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3642⟩,⟨⟨(R u76 Z590 76),(R Z5278 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1678 1),(R Z5988 u24 24),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7364,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3873⟩,⟨⟨Z800,(R (R Z5404 u90 90) u117 117),Z800,Z800⟩,⟨Z1855,Z6468,Z1855,Z1855⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7591 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R Z1101 u30 30),Z5525,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u106 Z2166 106),(R Z6807 u24 24),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3417,(R Z7777 u40 40),Z3417,Z3417⟩,(R Z5024 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5064 u84 84) u107 107),Z35,Z35⟩,⟨Z1128,(R Z5577 u117 117),Z1128,Z1128⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6858 u40 40),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3495⟩,⟨⟨(R u1 Z405 1),(R Z5193 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1530 126),(R Z5730 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2585,(R Z7153 u40 40),Z2585,Z2585⟩,Z3733⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R Z5316 u90 90),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u106 Z1746 106),Z6112,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u63 Z2836 63),(R Z7456 u40 40),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4191 u90 90)⟩,⟨⟨Z877,Z5441,Z877,Z877⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z6565 u28 28),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u126 Z3197 126),Z7667,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4944 u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5088 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1245 57),(R (R Z5617 u107 107) u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z2310 47),Z6894,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3530⟩,⟨⟨(R u76 Z477 76),Z5216,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u87 Z1581 87),(R Z5802 u107 107),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R Z2635 u52 52),(R (R Z7243 u24 24) u40 40),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3787⟩,⟨⟨Z679,(R Z5352 u90 90),Z679,Z679⟩,⟨Z1773,Z6244,Z1773,Z1773⟩,⟨(R u121 Z2954 121),(R Z7515 u24 24),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4387 u107 107)⟩,⟨⟨(R Z940 u23 23),(R Z5474 u107 107),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1962,(R Z6688 u40 40),Z1962,Z1962⟩,⟨Z3321,(R (R Z7713 u24 24) u40 40),Z3321,Z3321⟩,Z4968⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5116 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1364 u28 28),(R Z5648 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6965,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3596⟩,⟨⟨(R u76 Z577 76),(R Z5250 u109 109),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1652,(R Z5848 u117 117),Z1652,Z1652⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7288 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3835⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,Z6380,Z1827,Z1827⟩,⟨(R u57 Z3021 57),Z7572,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4631 u109 109)⟩,⟨⟨(R Z1049 u23 23),Z5509,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6753 u24 24),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3375,(R (R Z7749 u28 28) u40 40),Z3375,Z3375⟩,Z4996⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5158 u84 84) u107 107),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u76 Z1430 76),(R Z5685 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2506 u110 110),Z7076,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3649⟩,⟨⟨(R u76 Z594 76),(R Z5283 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1695 65),Z6004,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7383 u40 40),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3877⟩,⟨⟨(R u1 Z814 1),Z5420,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1860,(R (R Z6496 u24 24) u28 28),Z1860,Z1860⟩,⟨Z3104,(R Z7596 u28 28),Z3104,Z3104⟩,(R Z4916 u84 84)⟩,⟨⟨Z1105,(R Z5534 u109 109),Z1105,Z1105⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6823,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3427,Z7783,Z3427,Z3427⟩,(R Z5030 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5037,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R Z5552 u107 107),Z1114,Z1114⟩,⟨(R u47 Z2196 47),(R Z6832 u24 24),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3445,(R Z7798 u40 40),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5165 u84 84) u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1464,(R Z5698 u117 117),Z1464,Z1464⟩,⟨(R u121 Z2535 121),(R Z7097 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3665⟩,⟨⟨Z599,(R Z5290 u109 109),Z599,Z599⟩,⟨(R u65 Z1704 65),Z6028,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2792 62),Z7405,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3882⟩,⟨⟨(R u65 Z845 65),Z5426,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1866,(R Z6512 u24 24),Z1866,Z1866⟩,⟨Z3117,Z7612,Z3117,Z3117⟩,Z4925⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5071 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5591,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u106 Z2282 106),(R (R Z6876 u40 40) u52 52),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3505⟩,⟨⟨(R u65 Z424 65),(R (R Z5200 u90 90) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R Z5739 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2602,Z7196,Z2602,Z2602⟩,Z3746⟩,⟨⟨Z654,(R (R Z5323 u90 90) u117 117),Z654,Z654⟩,⟨(R u106 Z1753 106),Z6168,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R u56 (R (R (R Z2903 u24 24) u40 40) u52 52) 56) u64 64),(R Z7477 u52 52),(R (R u56 (R (R (R Z2903 u24 24) u40 40) u52 52) 56) u64 64),(R (R u56 (R (R (R Z2903 u24 24) u40 40) u52 52) 56) u64 64)⟩,Z4231⟩,⟨⟨Z882,Z5448,Z882,Z882⟩,⟨Z1924,Z6580,Z1924,Z1924⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R (R Z7692 u24 24) u28 28) u40 40),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,Z4952⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5094 u84 84) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5623 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2362 62),Z6900,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3564⟩,⟨⟨(R Z514 u12 12),Z5224,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z5812 u107 107) u117 117),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2649,(R (R Z7252 u28 28) u40 40),Z2649,Z2649⟩,Z3806⟩,⟨⟨Z692,(R Z5358 u90 90),Z692,Z692⟩,⟨Z1788,Z6268,Z1788,Z1788⟩,⟨(R u121 Z2959 121),(R Z7522 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4439 u109 109)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5481 u109 109),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1972 u110 110),(R Z6720 u24 24),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3333,(R Z7719 u24 24),Z3333,Z3333⟩,Z4979⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5125 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1374,(R Z5659 u117 117),Z1374,Z1374⟩,⟨(R u47 Z2458 47),(R Z6995 u28 28),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3616⟩,⟨⟨(R u76 Z583 76),(R Z5259 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1657,(R Z5910 u24 24),Z1657,Z1657⟩,⟨Z2735,(R Z7327 u40 40),Z2735,Z2735⟩,Z3860⟩,⟨⟨Z758,(R (R (R Z5393 u90 90) u109 109) u117 117),Z758,Z758⟩,⟨Z1847,Z6416,Z1847,Z1847⟩,⟨(R u57 Z3033 57),(R Z7582 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4687⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5515,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2083,Z6772,Z2083,Z2083⟩,⟨Z3385,(R (R Z7759 u28 28) u40 40),Z3385,Z3385⟩,Z5005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5045,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1119,(R Z5559 u109 109),Z1119,Z1119⟩,⟨Z2247,(R (R Z6837 u24 24) u52 52),Z2247,Z2247⟩,⟨Z3456,(R Z7823 u40 40),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5170 u84 84) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5720 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R (R Z7123 u24 24) u40 40),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩,⟨⟨Z620,Z5298,Z620,Z620⟩,⟨Z1724,Z6056,Z1724,Z1724⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7418 u40 40),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4087 u107 107)⟩,⟨⟨(R u65 Z854 65),Z5432,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R (R Z6528 u24 24) u52 52),Z1871,Z1871⟩,⟨(R Z3121 u122 122),(R (R Z7633 u24 24) u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4931⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5077 u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5596,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u76 Z2286 76),Z6887,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3517⟩,⟨⟨Z440,(R Z5206 u90 90),Z440,Z440⟩,⟨(R u63 Z1557 63),(R (R Z5791 u107 107) u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2610 u122 122),(R Z7217 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3775⟩,⟨⟨Z661,(R Z5340 u90 90),Z661,Z661⟩,⟨(R u106 Z1758 106),Z6188,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u57 Z2936 57),(R Z7490 u24 24),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4271 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5455 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),Z6628,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7699 u24 24),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4957 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z5098 u84 84) u117 117),Z141,Z141⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5628 u109 109) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u47 Z2402 47),(R Z6922 u28 28),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3572⟩,⟨⟨Z519,(R Z5239 u109 109),Z519,Z519⟩,⟨Z1634,(R Z5821 u109 109),Z1634,Z1634⟩,⟨Z2663,(R Z7260 u40 40),Z2663,Z2663⟩,Z3826⟩,⟨⟨(R Z703 u110 110),(R Z5368 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6308 u24 24),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2963 121),Z7533,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4547⟩,⟨⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R Z5486 u109 109),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z6737 u24 24),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3352,(R (R (R Z7725 u24 24) u40 40) u52 52),Z3352,Z3352⟩,Z4984⟩⟩,⟨⟨⟨Z269,(R (R Z5134 u84 84) u117 117),Z269,Z269⟩,⟨Z1389,(R Z5675 u107 107),Z1389,Z1389⟩,⟨Z2497,Z7010,Z2497,Z2497⟩,Z3620⟩,⟨⟨(R u76 Z587 76),(R Z5264 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1666 1),Z5968,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2743 u61 61),(R Z7347 u24 24),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3864⟩,⟨⟨(R Z780 u12 12),(R (R Z5399 u90 90) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1851,(R Z6452 u24 24),Z1851,Z1851⟩,⟨(R u121 Z3059 121),(R Z7587 u24 24),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4906 u84 84)⟩,⟨⟨(R (R Z1097 u24 24) u30 30),Z5521,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6788 u40 40),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3412,Z7770,Z3412,Z3412⟩,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5060 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R Z5564 u109 109),Z1125,Z1125⟩,⟨(R Z2263 u42 42),Z6850,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3471,(R Z7845 u40 40),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z392 1),(R Z5178 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,(R Z5726 u109 109),Z1497,Z1497⟩,⟨(R Z2581 u52 52),Z7138,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3729⟩,⟨⟨Z631,(R Z5313 u90 90),Z631,Z631⟩,⟨(R u106 Z1740 106),(R Z6093 u52 52),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7439 u24 24) u40 40),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R Z4139 u84 84)⟩,⟨⟨Z866,Z5437,Z866,Z866⟩,⟨Z1894,(R Z6548 u28 28),Z1894,Z1894⟩,⟨(R u62 Z3191 62),(R (R Z7647 u28 28) u40 40),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4940 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5082 u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1235,Z5602,Z1235,Z1235⟩,⟨(R u47 Z2297 47),(R Z6891 u28 28),(R u47 Z2297 47),(R u47 Z2297 47)⟩,Z3524⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5213 u107 107),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u63 Z1566 63),(R Z5797 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2629,(R Z7240 u24 24),Z2629,Z2629⟩,Z3783⟩,⟨⟨Z670,(R Z5346 u90 90),Z670,Z670⟩,⟨Z1768,Z6232,Z1768,Z1768⟩,⟨(R u57 Z2946 57),Z7506,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4319⟩,⟨⟨Z917,(R Z5460 u117 117),Z917,Z917⟩,⟨Z1951,Z6672,Z1951,Z1951⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7706 u24 24),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4962 u117 117)⟩⟩,⟨⟨⟨Z164,(R Z5104 u84 84),Z164,Z164⟩,⟨Z1341,Z5636,Z1341,Z1341⟩,⟨(R u63 (R u47 Z2409 47) 63),Z6940,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,Z3591⟩,⟨⟨(R u76 Z574 76),Z5245,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1646,(R Z5830 u109 109),Z1646,Z1646⟩,⟨Z2695,(R Z7276 u52 52),Z2695,Z2695⟩,Z3830⟩,⟨⟨(R u7 Z713 7),(R (R Z5383 u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,Z6336,Z1818,Z1818⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7547 u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4615 u107 107)⟩,⟨⟨(R Z1044 u23 23),Z5492,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1996 7),(R Z6743 u40 40),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3359,(R (R Z7743 u28 28) u40 40),Z3359,Z3359⟩,(R Z4993 u107 107)⟩⟩,⟨⟨⟨Z293,(R Z5143 u84 84),Z293,Z293⟩,⟨Z1393,(R Z5681 u109 109),Z1393,Z1393⟩,⟨(R (R Z2502 u110 110) u111 111),Z7047,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3644⟩,⟨⟨(R u76 Z591 76),(R Z5279 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1689 65),(R Z5992 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2777 62),Z7366,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3874⟩,⟨⟨(R u76 Z803 76),(R Z5406 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1856,Z6472,Z1856,Z1856⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7592 u28 28) u40 40),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R Z4913 u84 84) u109 109)⟩,⟨⟨(R (R Z1102 u24 24) u30 30),Z5526,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u106 Z2171 106),(R Z6808 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3422,Z7778,Z3422,Z3422⟩,(R (R Z5025 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5065 u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5582 u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6864 u40 40),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3498⟩,⟨⟨(R u65 Z415 65),(R Z5195 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),Z5732,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2586 u52 52),(R Z7158 u40 40),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3737⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5318 u90 90) u107 107),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u106 Z1749 106),Z6124,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z7459 u52 52),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,Z4195⟩,⟨⟨Z878,Z5443,Z878,Z878⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6568 u28 28),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u126 Z3199 126),(R Z7673 u40 40),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5089 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1248 57),(R Z5618 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2320 u61 61),Z6895,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3531⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z5217,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R u87 Z1584 87),(R (R Z5803 u107 107) u117 117),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R Z2638 u52 52),(R Z7244 u24 24),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3789⟩,⟨⟨Z680,(R (R Z5354 u90 90) u107 107),Z680,Z680⟩,⟨Z1776,Z6248,Z1776,Z1776⟩,⟨(R u121 Z2955 121),(R Z7516 u24 24),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4391 u109 109)⟩,⟨⟨Z941,(R Z5475 u107 107),Z941,Z941⟩,⟨Z1963,(R Z6696 u52 52),Z1963,Z1963⟩,⟨Z3322,(R Z7714 u24 24),Z3322,Z3322⟩,(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5118 u84 84) u107 107),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1365 u28 28),(R Z5654 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 (R u47 Z2415 47) 63),Z6976,(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,Z3609⟩,⟨⟨(R u76 Z578 76),Z5251,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1653,(R Z5853 u117 117),Z1653,Z1653⟩,⟨(R (R Z2715 u84 84) u120 120),Z7301,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3837⟩,⟨⟨(R u47 (R u7 Z720 7) 47),(R (R Z5388 u90 90) u107 107),(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨Z1833,Z6400,Z1833,Z1833⟩,⟨(R u57 Z3022 57),(R Z7573 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u87 Z1050 87),Z5510,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6755,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3376,(R Z7750 u28 28),Z3376,Z3376⟩,Z4997⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5159 u84 84) u107 107),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u76 Z1439 76),Z5687,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2507,(R Z7077 u40 40),Z2507,Z2507⟩,Z3651⟩,⟨⟨(R u76 Z595 76),(R Z5285 u109 109),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1698 65),Z6008,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7384,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3878⟩,⟨⟨(R u1 Z817 1),(R Z5422 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1861,(R Z6500 u24 24),Z1861,Z1861⟩,⟨Z3106,Z7599,Z3106,Z3106⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨Z1106,Z5535,Z1106,Z1106⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6824 u40 40),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3428,Z7786,Z3428,Z3428⟩,(R Z5031 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5038 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R Z5554 u107 107),Z1115,Z1115⟩,⟨Z2198,(R Z6833 u24 24),Z2198,Z2198⟩,⟨Z3446,(R Z7808 u40 40),Z3446,Z3446⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5166 u84 84) u109 109),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5717 u107 107) u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z7101,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3666⟩,⟨⟨Z602,Z5292,Z602,Z602⟩,⟨Z1706,Z6032,Z1706,Z1706⟩,⟨(R u126 Z2815 126),(R Z7406 u40 40),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3883⟩,⟨⟨(R u65 Z847 65),(R Z5427 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1868,(R (R Z6513 u24 24) u40 40),Z1868,Z1868⟩,⟨(R Z3118 u122 122),(R Z7613 u40 40),(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4926⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5073 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5592,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z6877 u40 40),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3509⟩,⟨⟨(R u65 Z428 65),(R Z5201 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z5748 u117 117),Z1553,Z1553⟩,⟨Z2605,(R Z7204 u24 24),Z2605,Z2605⟩,Z3756⟩,⟨⟨Z656,(R Z5327 u90 90),Z656,Z656⟩,⟨(R u106 Z1755 106),Z6172,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R u56 (R (R (R Z2904 u24 24) u40 40) u52 52) 56) u64 64),(R Z7479 u40 40),(R (R u56 (R (R (R Z2904 u24 24) u40 40) u52 52) 56) u64 64),(R (R u56 (R (R (R Z2904 u24 24) u40 40) u52 52) 56) u64 64)⟩,Z4247⟩,⟨⟨Z887,Z5449,Z887,Z887⟩,⟨Z1929,(R Z6584 u40 40),Z1929,Z1929⟩,⟨(R u63 (R u47 Z3228 47) 63),(R (R Z7693 u24 24) u28 28),(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩,Z4953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5095 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5625 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2364 62),Z6905,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3566⟩,⟨⟨(R Z515 u12 12),(R Z5231 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5817 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2660,(R Z7253 u28 28),Z2660,Z2660⟩,Z3808⟩,⟨⟨(R Z700 u110 110),(R (R Z5359 u90 90) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1790,Z6272,Z1790,Z1790⟩,⟨(R u121 Z2960 121),(R Z7525 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4443⟩,⟨⟨Z973,(R Z5482 u109 109),Z973,Z973⟩,⟨(R Z1974 u110 110),Z6724,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3335,(R (R Z7721 u24 24) u52 52),Z3335,Z3335⟩,Z4980⟩⟩,⟨⟨⟨Z247,(R Z5127 u84 84),Z247,Z247⟩,⟨Z1375,(R (R Z5672 u107 107) u109 109),Z1375,Z1375⟩,⟨(R u47 Z2461 47),(R (R Z6996 u28 28) u40 40),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3617⟩,⟨⟨(R u76 Z584 76),(R Z5260 u109 109),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1658,Z5918,Z1658,Z1658⟩,⟨Z2738,Z7337,Z2738,Z2738⟩,Z3861⟩,⟨⟨Z774,(R (R Z5395 u90 90) u109 109),Z774,Z774⟩,⟨Z1848,Z6428,Z1848,Z1848⟩,⟨(R u57 Z3034 57),(R (R Z7583 u24 24) u40 40),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4715 u117 117)⟩,⟨⟨Z1076,Z5516,Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6773,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,(R (R (R Z7761 u28 28) u40 40) u52 52),Z3386,Z3386⟩,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5047 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1121,(R Z5560 u109 109),Z1121,Z1121⟩,⟨Z2248,(R Z6838 u24 24),Z2248,Z2248⟩,⟨Z3458,(R (R Z7825 u40 40) u52 52),Z3458,Z3458⟩⟩,⟨⟨(R (R Z360 u24 24) u40 40),(R Z5172 u84 84),(R (R Z360 u24 24) u40 40),(R (R Z360 u24 24) u40 40)⟩,⟨Z1487,(R (R Z5721 u107 107) u117 117),Z1487,Z1487⟩,⟨Z2560,(R (R Z7126 u24 24) u52 52),Z2560,Z2560⟩,Z3675⟩,⟨⟨Z621,(R Z5299 u117 117),Z621,Z621⟩,⟨(R Z1734 u42 42),(R Z6060 u24 24),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2825,Z7428,Z2825,Z2825⟩,(R Z4091 u109 109)⟩,⟨⟨(R u65 Z856 65),(R Z5434 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z6529 u24 24),Z1879,Z1879⟩,⟨(R Z3123 u122 122),(R Z7637 u24 24),(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5599 u107 107),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u76 Z2287 76),Z6888,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3519⟩,⟨⟨Z446,Z5208,Z446,Z446⟩,⟨(R u63 Z1560 63),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2611 u122 122),Z7221,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3776⟩,⟨⟨Z663,(R (R Z5343 u90 90) u107 107),Z663,Z663⟩,⟨Z1761,(R Z6192 u24 24),Z1761,Z1761⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5456 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1948 u40 40),Z6632,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z3302 126),(R Z7701 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4958 u109 109)⟩⟩,⟨⟨⟨Z160,(R Z5100 u84 84),Z160,Z160⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5630 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u47 Z2403 47),Z6923,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3574⟩,⟨⟨(R u76 Z522 76),Z5240,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1637,(R (R Z5824 u109 109) u117 117),Z1637,Z1637⟩,⟨Z2664,Z7261,Z2664,Z2664⟩,Z3827⟩,⟨⟨(R Z704 u110 110),(R (R Z5369 u90 90) u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6316,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7534 u40 40),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4595 u107 107)⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z5488,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6739,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3353,(R (R Z7726 u24 24) u40 40),Z3353,Z3353⟩,Z4985⟩⟩,⟨⟨⟨Z290,(R Z5136 u84 84),Z290,Z290⟩,⟨Z1390,(R (R Z5676 u107 107) u117 117),Z1390,Z1390⟩,⟨Z2498,Z7016,Z2498,Z2498⟩,Z3633⟩,⟨⟨(R u76 Z588 76),Z5266,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1672 1),Z5980,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2744 u61 61),(R Z7356 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3866⟩,⟨⟨(R u76 Z796 76),(R Z5401 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1853,(R Z6456 u28 28),Z1853,Z1853⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7589 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4909 u84 84)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R Z5523 u107 107),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6795 u24 24),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3413,(R Z7771 u40 40),Z3413,Z3413⟩,(R (R Z5021 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5061 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1126,(R Z5568 u117 117),Z1126,Z1126⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6851 u40 40),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3472⟩,⟨⟨(R u1 Z398 1),(R (R Z5179 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1498,(R Z5727 u109 109),Z1498,Z1498⟩,⟨(R Z2582 u52 52),Z7139,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3730⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5314 u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u106 Z1743 106),Z6100,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u56 Z2831 56),(R Z7447 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R Z4163 u84 84)⟩,⟨⟨Z875,Z5438,Z875,Z875⟩,⟨Z1895,(R (R Z6549 u28 28) u40 40),Z1895,Z1895⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7654,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5083 u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1239 57),(R Z5604 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2299 47),Z6892,(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3527⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z5214 u109 109),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1574 u23 23),(R (R Z5798 u107 107) u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2632,(R Z7241 u24 24),Z2632,Z2632⟩,Z3784⟩,⟨⟨(R Z676 u30 30),(R (R Z5348 u90 90) u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1770,Z6236,Z1770,Z1770⟩,⟨(R u57 Z2947 57),(R (R Z7512 u24 24) u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4343⟩,⟨⟨Z926,Z5462,Z926,Z926⟩,⟨Z1953,(R (R Z6681 u40 40) u52 52),Z1953,Z1953⟩,⟨Z3317,(R Z7708 u24 24),Z3317,Z3317⟩,Z4966⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5107 u84 84) u109 109),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1358,(R Z5639 u117 117),Z1358,Z1358⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z6954 u40 40),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,Z3593⟩,⟨⟨(R u76 Z575 76),Z5247,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1649,(R (R Z5833 u109 109) u117 117),Z1649,Z1649⟩,⟨Z2700,(R Z7278 u40 40),Z2700,Z2700⟩,Z3832⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R (R Z5384 u90 90) u107 107),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨Z1820,Z6348,Z1820,Z1820⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7552 u40 40),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4623 u109 109)⟩,⟨⟨(R Z1046 u23 23),(R Z5495 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6748,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3372,(R Z7747 u28 28),Z3372,Z3372⟩,(R Z4994 u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5144 u84 84) u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u76 Z1426 76),(R Z5682 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7048 u40 40),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3645⟩,⟨⟨(R u76 Z592 76),(R Z5280 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1692 65),Z5996,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2780 62),Z7371,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3875⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5413 u90 90) u117 117),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1857,(R Z6476 u40 40),Z1857,Z1857⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7593 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4914 u84 84)⟩,⟨⟨Z1103,Z5527,Z1103,Z1103⟩,⟨(R u106 Z2177 106),Z6812,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3424,(R Z7780 u52 52),Z3424,Z3424⟩,(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5066 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5587,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u106 Z2279 106),(R Z6869 u40 40),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3500⟩,⟨⟨(R u65 Z418 65),(R Z5196 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1536 126),Z5733,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2589,(R Z7163 u40 40),Z2589,Z2589⟩,Z3738⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5319 u90 90) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1750,(R Z6128 u24 24),Z1750,Z1750⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R Z7463 u40 40),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩,Z4203⟩,⟨⟨Z879,(R Z5445 u107 107),Z879,Z879⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z6572,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u126 Z3201 126),Z7674,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5090 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1274 121),(R Z5619 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2351 62),(R Z6896 u40 40),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3533⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5218 u117 117),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨(R u87 Z1590 87),(R Z5805 u107 107),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2645,(R (R Z7246 u24 24) u52 52),Z2645,Z2645⟩,Z3801⟩,⟨⟨Z683,(R (R Z5355 u90 90) u109 109),Z683,Z683⟩,⟨Z1777,(R Z6252 u24 24),Z1777,Z1777⟩,⟨(R u121 Z2956 121),(R (R Z7517 u24 24) u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4407 u117 117)⟩,⟨⟨(R Z943 u23 23),(R Z5476 u107 107),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1966,(R Z6712 u52 52),Z1966,Z1966⟩,⟨Z3323,(R (R Z7716 u24 24) u52 52),Z3323,Z3323⟩,Z4972⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5119 u84 84) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1368,(R Z5655 u109 109),Z1368,Z1368⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z6986 u24 24),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,Z3613⟩,⟨⟨(R u76 Z579 76),Z5252,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1654,(R Z5858 u117 117),Z1654,Z1654⟩,⟨(R (R Z2717 u84 84) u120 120),Z7314,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3854⟩,⟨⟨(R u7 Z722 7),(R (R Z5390 u90 90) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6404,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7578 u24 24) u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4643 u109 109)⟩,⟨⟨(R u87 Z1051 87),(R Z5512 u107 107),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6758,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3378,(R (R Z7754 u28 28) u40 40),Z3378,Z3378⟩,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5160 u84 84) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5689 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2509 57),(R Z7084 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3656⟩,⟨⟨(R u76 Z596 76),(R Z5286 u109 109),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1700 65),(R Z6012 u40 40),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7386 u52 52),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3879⟩,⟨⟨(R u1 Z823 1),(R Z5423 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1862,(R Z6504 u24 24),Z1862,Z1862⟩,⟨Z3114,(R Z7600 u40 40),Z3114,Z3114⟩,(R Z4919 u84 84)⟩,⟨⟨Z1108,(R Z5538 u117 117),Z1108,Z1108⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6829 u24 24) u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3430,(R Z7787 u40 40),Z3430,Z3430⟩,(R (R Z5032 u109 109) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29520 ok29520)
