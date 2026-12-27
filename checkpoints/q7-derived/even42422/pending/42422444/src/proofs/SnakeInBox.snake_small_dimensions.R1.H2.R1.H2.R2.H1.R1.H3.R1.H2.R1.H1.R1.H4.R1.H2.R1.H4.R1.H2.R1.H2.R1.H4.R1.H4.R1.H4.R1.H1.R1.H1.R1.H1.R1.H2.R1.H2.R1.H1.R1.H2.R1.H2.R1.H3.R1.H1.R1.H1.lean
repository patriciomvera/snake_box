import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s38433 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277151) (lf 7453376400973216923670) (lf 155653)) (node (lf 94569074278532) (lf 1116978477548388380) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 123152416636986) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 1130525565414785092) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 954848891969896476) (lf 7453277329477995986980) (lf 1663115)) (node (lf 11215908654132681342992) (lf 109963377180726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535523156041) (lf 981901274113589332) (lf 44535523156041) (lf 44535523156041)) (node (lf 991349) (lf 127554087092232) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 9329000500) (lf 909831590682116158) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 9150503889449974857772) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1794139) (lf 1130496974353940492) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 6272586616372495335436) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 119856096428122) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624729795) (lf 1008906378532044854) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 111061412831306) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 7305703368091958116372) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1138823) (lf 3285391) (lf 7453250302382673575962) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 8486421093999130017820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 9150503900445091135552) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927759) (lf 87970325561352) (lf 7449927759) (lf 7449927759))) (node (node (lf 6346382602072256233604) (lf 1138740) (lf 909828290939273254) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 1032250) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229322158224) (lf 1117012562812010586) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 891806189405683720) (lf 2039929) (lf 2039929))) (node (node (lf 116558702747794) (lf 105557411708939) (lf 1044949475108126800) (lf 116558702747794)) (node (lf 96114251522628260181950494) (lf 100064014286900) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305051) (lf 1130500273425743892) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 882806691430170636) (lf 3195149) (lf 3195149))) (node (node (lf 6375596055) (lf 126452897923174) (lf 6375596055) (lf 6375596055)) (node (lf 14295834821) (lf 918834387998048310) (lf 14295834821) (lf 14295834821)) (node (lf 129757540286628) (lf 1130496976098770982) (lf 129757540286628) (lf 129757540286628)) (node (lf 3506491) (lf 7453367392674450538516) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 101166882226224) (lf 1409392645)) (node (lf 97318390292645) (lf 1008892086894460956) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 8043699260418551283784) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449747505) (lf 101165002031112) (lf 7449747505) (lf 7449747505))) (node (node (lf 1695883) (lf 1138794) (lf 828759099868315690) (lf 1695883)) (node (lf 11437512780695877238806) (lf 116561923440716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308434414017740820) (lf 138001997799494) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056411) (lf 130854232637448) (lf 2056411) (lf 2056411))) (node (node (lf 50029859676187) (lf 9329164346) (lf 8560289158177139441734) (lf 50029859676187)) (node (lf 106115691389089) (lf 1116998268757737524) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756454942) (lf 1130507970141470742) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408153) (lf 8191029990041315360788) (lf 3408153) (lf 3408153))) (node (node (lf 106113677893777) (lf 123155772080156) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007486189767) (lf 954868679756480570) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288199) (lf 909820591472197674) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162439) (lf 101165808402454) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 100064886702087) (lf 936856485370658884) (lf 581639)) (node (lf 8707655931444491223180) (lf 11543593004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 954875278302806092) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 1044917583901540360) (lf 1007667) (lf 1007667))) (node (node (lf 14027071633) (lf 94567328989228) (lf 855785096081817648) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 126458870415456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1630359) (lf 16845832200) (lf 1630359) (lf 1630359)) (node (lf 69826438225983) (lf 1044946171204288520) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981870491076804746) (lf 112159515033676) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9445602264933327044768) (lf 1035947767908483124) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17248821471) (lf 1130511268944838682) (lf 17248821471) (lf 17248821471)) (node (lf 3178789) (lf 1044923084413141012) (lf 3178789) (lf 3178789))) (node (node (lf 6644129827) (lf 85769020932124) (lf 6644129827) (lf 6644129827)) (node (lf 12101532530700077006856) (lf 1008918473160097850) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16712016103) (lf 138001998348358) (lf 16712016103) (lf 16712016103)) (node (lf 3490125) (lf 828759098526138390) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548871) (lf 3408225) (lf 7674755344256643710998) (lf 548871)) (node (lf 10847144907794593103878) (lf 7822284264148849655836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300482) (lf 1117019159478976570) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 893005) (lf 1130525565549002822) (lf 893005) (lf 893005))) (node (node (lf 42334217805837) (lf 1008892087766876188) (lf 7305793448880598712356) (lf 42334217805837)) (node (lf 11879678096) (lf 123157516910646) (lf 11879678096) (lf 11879678096)) (node (lf 5436448841) (lf 1035944469642133588) (lf 5436448841) (lf 5436448841)) (node (lf 8523817079) (lf 882795691481792520) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004465171) (lf 100064886734902) (lf 909834889216999492) (lf 29139004465171)) (node (lf 12684992669) (lf 981879283881033772) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002698) (lf 1130511268005314572) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3416479) (lf 909815095054909452) (lf 3416479) (lf 3416479))) (node (node (lf 121506572181645) (lf 119856096591962) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 100064014319670) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906709731) (lf 138003608764510) (lf 15906709731) (lf 15906709731)) (node (lf 3391797) (lf 882806691967041556) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3482023) (lf 909828290133966874) (lf 1204363)) (node (lf 94569476931722) (lf 8043735265026314502172) (lf 94569476931722) (lf 94569476931722)) (node (lf 12249124497688531337228) (lf 9150539929242110165056) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 69826438324303) (lf 792710503452475400) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046286980775231620) (lf 12885426187) (lf 1071957877524906022) (lf 7527046286980775231620)) (node (lf 11363716796102272647188) (lf 123158187999296) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1745107) (lf 123153758896224) (lf 1745107) (lf 1745107)) (node (lf 206716307144808) (lf 882802288551657480) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1237015) (lf 116553870163975) (lf 7453367415764194721854) (lf 1237015)) (node (lf 12886466718) (lf 116553870164020) (lf 12886466718) (lf 12886466718)) (node (lf 15101305045) (lf 1130511268542185492) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 7453340366678639755276) (lf 3162383) (lf 3162383))) (node (node (lf 12819112095) (lf 136348770959466) (lf 12819112095) (lf 12819112095)) (node (lf 13758931077) (lf 8265123229802647207990) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616103) (lf 1130511269750145062) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 7674737328758622568468) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 104465953980478) (lf 4630683653)) (node (lf 95119232770189) (lf 1116978477548781596) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 954873079279550536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7047094321) (lf 909808493555515400) (lf 7047094321) (lf 7047094321))) (node (node (lf 927828394321723526) (lf 1032203) (lf 936849888971980842) (lf 927828394321723526)) (node (lf 105015777091751) (lf 136353133035596) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330785989) (lf 138004682154094) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056413) (lf 999903577189629960) (lf 2056413) (lf 2056413))) (node (node (lf 50031738740763) (lf 954868683447631936) (lf 8781695136252470034526) (lf 50031738740763)) (node (lf 141300197744801) (lf 1117002666804314164) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101321435) (lf 1130517865746268182) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 7453178241490100633620) (lf 3162395) (lf 3162395))) (node (node (lf 1008894837821505680) (lf 10470015004) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8486430125394151096454) (lf 105560230330426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 1130531061228175402) (lf 135805189808295) (lf 135805189808295)) (node (lf 3293511) (lf 936836693490270230) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1140924421) (lf 774704900767711243) (lf 1044943975939375174) (lf 1140924421)) (node (lf 3288719403) (lf 12885426228) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 8486484170782192386124) (lf 14027448523) (lf 14027448523)) (node (lf 111830139851395718072385586) (lf 909811792090447880) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 3892740107) (lf 7453340386469849055280) (lf 1812111379)) (node (lf 136902151184567) (lf 15436071014) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568218308758) (lf 111058526748680) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 14093884496544365527102) (lf 1044957166320730120) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 156132597514260) (lf 981901276328181844) (lf 156132597514260) (lf 156132597514260)) (node (lf 5033730115) (lf 1035951066443415604) (lf 5033730115) (lf 5033730115)) (node (lf 15101305041) (lf 1130525562596212762) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 7674584206371291693076) (lf 3211559) (lf 3211559))) (node (node (lf 15235063971) (lf 7379517370382741323804) (lf 15235063971) (lf 15235063971)) (node (lf 14027399367) (lf 112158642372666) (lf 14027399367) (lf 14027399367)) (node (lf 61030211084363) (lf 138002669437008) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375445) (lf 855785094336987158) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3539297) (lf 765699907918315546) (lf 548883)) (node (lf 100066766635142) (lf 9150449837458353291292) (lf 100066766635142) (lf 100066766635142)) (node (lf 981896882577490058) (lf 136347898544186) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941677) (lf 1130531063375659082) (lf 1941677) (lf 1941677))) (node (node (lf 81000834017453136398098442) (lf 85770967695388) (lf 7674755351953225105444) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 12885426234) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 1117009264277127252) (lf 5436416017) (lf 5436416017)) (node (lf 8523800631) (lf 882796790993436680) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704687637) (lf 954863185889493046) (lf 909835988728627270) (lf 5704687637)) (node (lf 35738356211743) (lf 100059450884148) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 1130517865075179532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 828753600296828940) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939724) (lf 123154631311456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 97926090784102505085681668) (lf 8265006136212335362102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15235326117) (lf 1130500274499485732) (lf 15235326117) (lf 15235326117)) (node (lf 3522869) (lf 999900282278887444) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3252619) (lf 7674755346455666966554) (lf 1597587)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 9150566950839874437184) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958094) (lf 909804095508938760) (lf 1958094) (lf 1958094))) (node (node (lf 385055) (lf 13691347020) (lf 7453376409769309945894) (lf 385055)) (node (lf 34638307680279) (lf 112163608428616) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794259) (lf 136347898544234) (lf 1794259) (lf 1794259)) (node (lf 17249018041) (lf 1044931877552914440) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159251) (lf 119852807700491) (lf 8191264200311683235902) (lf 12282159251)) (node (lf 175926223028272) (lf 136347495383092) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832803997) (lf 1130534358286712852) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 7674737324360576057356) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 136348771008632) (lf 14966579355) (lf 14966579355)) (node (lf 43435608825923) (lf 1008906380545622070) (lf 43435608825923) (lf 43435608825923)) (node (lf 65428391780423) (lf 1130525563401519142) (lf 65428391780423) (lf 65428391780423)) (node (lf 3408193) (lf 8191264177221939052564) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 114361558630480) (lf 13221601413)) (node (lf 97318390243469) (lf 11543199788) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 9150593976835685220424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974965) (lf 1071938082556772360) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 819749699509993516) (lf 7305793452179133595690) (lf 5435957261)) (node (lf 135802102669463) (lf 126458065109076) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 137998641561608) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105533) (lf 999906875724562440) (lf 2105533) (lf 2105533))) (node (node (lf 85232590957989897477251082) (lf 981894679258415176) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288670369) (lf 112158642372660) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 137999447965722) (lf 1843297) (lf 1843297)) (node (lf 3293467) (lf 792721505279934484) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880453062800) (lf 819740897712701468) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 40136939708425) (lf 954873077803057210) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076843046387410583718) (lf 1130512369932877872) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195211) (lf 7674584207470803320854) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 85771235524636) (lf 1044949473497514064) (lf 1138699)) (node (lf 3154468903) (lf 14630469684) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 9150593979034708475980) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 96767761055752) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 112159514787892) (lf 7453376415266868084784) (lf 10134659219)) (node (lf 16644513974) (lf 981879282806980652) (lf 16644513974) (lf 16644513974)) (node (lf 1843401) (lf 138004279394312) (lf 1843401) (lf 1843401)) (node (lf 141303889002688) (lf 7231790286609372577804) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 88521223397525) (lf 116557561544788) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644359235) (lf 126452293746740) (lf 6644359235) (lf 6644359235)) (node (lf 15101206689) (lf 138000119103530) (lf 15101206689) (lf 15101206689)) (node (lf 3162411) (lf 7453232284685629177876) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 864776894657544220) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 1117009263874179130) (lf 15638012101) (lf 15638012101)) (node (lf 61030076801067) (lf 1130512370872401982) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539285) (lf 999900282413105174) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 7453223280784909303834) (lf 1138821)) (node (lf 1035927981061849222) (lf 900805694495195164) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162635) (lf 900825487046672448) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523735147) (lf 1130534362313244752) (lf 8523735147) (lf 8523735147))) (node (node (lf 95118293049477) (lf 11543085067) (lf 7453277330577507614758) (lf 95118293049477)) (node (lf 3959873587) (lf 15033172026) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322191048) (lf 1035947768177016922) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130743) (lf 999890383049900040) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 1035927978913873974) (lf 1071965575314260038) (lf 117108525670547)) (node (lf 69823216705591) (lf 954863182198259764) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 87970863341588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227913) (lf 8560054939110678544396) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 123154631475296) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 9150485880549023481910) (lf 13758931139) (lf 13758931139)) (node (lf 15906414757) (lf 1130514568150859812) (lf 15906414757) (lf 15906414757)) (node (lf 3359035) (lf 7674701299961603538964) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3449251) (lf 101166211137574) (lf 872488965)) (node (lf 26941055082509) (lf 981870487788011548) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 9150620994035402981440) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449976913) (lf 87970862497800) (lf 7449976913) (lf 7449976913))) (node (node (lf 1187975) (lf 15033491552) (lf 7674755353052736733222) (lf 1187975)) (node (lf 65425170161687) (lf 126457259802696) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698569875) (lf 137999850315814) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 111063023042568) (lf 1040507) (lf 1040507))) (node (node (lf 18790662164) (lf 136347495383051) (lf 8560226106682844512324) (lf 18790662164)) (node (lf 106115691421881) (lf 954868679756480564) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701915) (lf 1130494776001740822) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 828744804740546580) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104918) (lf 109961632350236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027628456416746422278) (lf 100064014712886) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407277777123) (lf 1130507971483648042) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 8560289130689348747284) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3473791) (lf 909831589071503422) (lf 1105927)) (node (lf 103915460010125) (lf 116559775957036) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 1035937873914544200) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 891795194289242120) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 918828891312324652) (lf 8191264189316566958122) (lf 10805715085)) (node (lf 105015642742935) (lf 123159932829786) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827015) (lf 137999715434504) (lf 1827015) (lf 1827015)) (node (lf 1153058959399813308) (lf 999907975236206600) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 120407194820755) (lf 1008918473160097803) (lf 120407194820755) (lf 120407194820755)) (node (lf 7121298999747529801888) (lf 116555346772020) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 193520556818512) (lf 1130496975293464602) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440925) (lf 891800697082265620) (lf 3440925) (lf 3440925))) (node (node (lf 2886000675) (lf 918820090991247388) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 1117002666804314170) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032807) (lf 1130534360165761072) (lf 8121032807) (lf 8121032807)) (node (lf 3342667) (lf 7674593214670058078230) (lf 3342667) (lf 3342667)))) (node (node (node (lf 614411) (lf 864776899690758172) (lf 828755800930730020) (lf 614411)) (node (lf 7449468967) (lf 16643981364) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1035940072937799756) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 108862389141512) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 119852807651339) (lf 8560199074089963962416) (lf 10403111059)) (node (lf 34638576050203) (lf 1116987273641410604) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950549) (lf 1130488178260787212) (lf 16711950549) (lf 16711950549)) (node (lf 3219847) (lf 7231799293808627335180) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 1008926169741606923) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 900819985864540214) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 138001461280830) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 6494019607249497178132) (lf 3309867) (lf 3309867))) (node (node (lf 10773132750418740527108) (lf 981870486714007580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 50032947060803) (lf 119853881704506) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176133265261609002) (lf 1130531062570352702) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473755) (lf 7674701301061115166742) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 7674737329858134196246) (lf 286725)) (node (lf 1368103) (lf 85770363158556) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1117015860944044090) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 893035) (lf 1130534361507938372) (lf 893035) (lf 893035))) (node (node (lf 1155085) (lf 954848892238331932) (lf 8560081973902582349860) (lf 1155085)) (node (lf 106114751766673) (lf 112162400469046) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465229) (lf 9150566961834990714964) (lf 5436465229) (lf 5436465229)) (node (lf 958549) (lf 130852622024712) (lf 958549) (lf 958549))) (node (node (lf 7748434236364146507923) (lf 136347495333899) (lf 936853188446388286) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 8043735273822407524396) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909905947) (lf 1130500272888872972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 7453178237092054122508) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638221) (lf 1117012562409111563) (lf 103914654638221) (lf 103914654638221)) (node (lf 14161600707) (lf 1035927976698921014) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 138002266587210) (lf 1859747) (lf 1859747)) (node (lf 3244337) (lf 7453277320681902964756) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204359) (lf 3375473) (lf 7453277323980437848090) (lf 1204359)) (node (lf 90068884532267570048622602) (lf 918820093004709916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928820162573) (lf 8043735284817523802176) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927727) (lf 738667307118723080) (lf 7449927727) (lf 7449927727))) (node (node (lf 7526974222789667537028) (lf 12214919222) (lf 936849888703545382) (lf 7526974222789667537028)) (node (lf 100067571941522) (lf 109964048269376) (lf 100067571941522) (lf 100067571941522)) (node (lf 1008921229187940496) (lf 9150621011627589025888) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264583272) (lf 909820588183601160) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 116558232961156) (lf 109960223064122) (lf 1071971072872398928) (lf 116558232961156)) (node (lf 106115691372703) (lf 105557411708980) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853205) (lf 101165002874900) (lf 14832853205) (lf 14832853205)) (node (lf 3244301) (lf 909828289194442764) (lf 3244301) (lf 3244301))) (node (node (lf 6375858207) (lf 126452293746699) (lf 6375858207) (lf 6375858207)) (node (lf 13490495621) (lf 8043735279319965663286) (lf 13490495621) (lf 13490495621)) (node (lf 129757942939812) (lf 1130500274633703462) (lf 129757942939812) (lf 129757942939812)) (node (lf 3522875) (lf 7674728321559367811092) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 909823892490108976) (lf 2483134469)) (node (lf 97318390292621) (lf 1035913683316555804) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 918844282260521032) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315726417) (lf 855765297221763080) (lf 7315726417) (lf 7315726417))) (node (node (lf 1302663) (lf 16644104312) (lf 7453277332776530870314) (lf 1302663)) (node (lf 105015777091763) (lf 119860458373196) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531287650685190164) (lf 138002266234954) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 208915397509228) (lf 891817184522125320) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 50029725442067) (lf 900825487650652224) (lf 8781650087062056714310) (lf 50029725442067)) (node (lf 141300197744825) (lf 105561572507700) (lf 141300197744825) (lf 141300197744825)) (node (lf 105785658228184424664121374) (lf 1130511268676403222) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424537) (lf 720660612706942996) (lf 3424537) (lf 3424537))) (node (node (lf 123705863938193) (lf 126454307012636) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503794375) (lf 981890277923356730) (lf 15503794375) (lf 15503794375)) (node (lf 128108608413863) (lf 1130514568553513002) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 882793497961725974) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1237127) (lf 112159246352395) (lf 1044942876427747396) (lf 1237127)) (node (lf 8707709976289488486540) (lf 11543756844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 9150539935839179931724) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 87971265200136) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 1116987274916986924) (lf 909828291610361904) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 15033253984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023575) (lf 138001460477960) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902529118) (lf 999913472794427400) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 981871590588432522) (lf 1117004867103031372) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9445602263833815416992) (lf 119853881704500) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15101321377) (lf 1130512368456482842) (lf 15101321377) (lf 15101321377)) (node (lf 3195173) (lf 6272631656766815633428) (lf 3195173) (lf 3195173))) (node (node (lf 11208532131) (lf 1116978477548339228) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 1035940071326974010) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 138002266783818) (lf 15638257865) (lf 15638257865)) (node (lf 3178833) (lf 7305703369191469744150) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 8191264178321450680342) (lf 286731)) (node (lf 10847144912193109417990) (lf 8043645193033766928412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 126452293746746) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892973) (lf 1130534361642156102) (lf 892973) (lf 892973))) (node (node (lf 80999653353768227677749252) (lf 85769020735499) (lf 7674728330355460833316) (lf 80999653353768227677749252)) (node (lf 105564995944592) (lf 126456051843126) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223437) (lf 9150621005030519259220) (lf 6510223437) (lf 6510223437)) (node (lf 8121147495) (lf 909817289648668680) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509587) (lf 900819990092513334) (lf 936856486981271620) (lf 46731190509587)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 12765696389844703002650) (lf 1130512367516958732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3449251) (lf 936836692819181580) (lf 3449251) (lf 3449251))) (node (node (lf 6936696433977169445004) (lf 1035951068658057312) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 15638225093) (lf 138004682506350) (lf 15638225093) (lf 15638225093)) (node (lf 3424565) (lf 891813891221798932) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3506545) (lf 7453340374375221149722) (lf 1335435)) (node (lf 11476942986) (lf 8265096193911231774748) (lf 11476942986) (lf 11476942986)) (node (lf 114912724082885) (lf 954868682575216704) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902862) (lf 101164465094664) (lf 16040902862) (lf 16040902862))) (node (node (lf 253969) (lf 12886040640) (lf 7453340380972290916390) (lf 253969)) (node (lf 1387172460461588500) (lf 126456722931776) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698586323) (lf 1117015861346893920) (lf 14698586323) (lf 14698586323)) (node (lf 141303956300009) (lf 891809487940616200) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 3691175955) (lf 116553870163979) (lf 7453376422963449479230) (lf 3691175955)) (node (lf 105565935550622) (lf 119852807700532) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305037) (lf 1130512368053829652) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 7305793435686459179020) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 8456585227) (lf 14966595743) (lf 14966595743)) (node (lf 14295801989) (lf 8486484158687564480566) (lf 14295801989) (lf 14295801989)) (node (lf 57731273252903) (lf 1130512369261789222) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 8191246162823429537812) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 107764488863812) (lf 4630814725)) (node (lf 130303739125925) (lf 85770363551772) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 8265123239698251857992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657385143260479568) (lf 936830091722391560) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1187857) (lf 1138814) (lf 1071957877793341482) (lf 1187857)) (node (lf 105015777091735) (lf 13691240524) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832804037) (lf 137998104625160) (lf 14832804037) (lf 14832804037)) (node (lf 2056381) (lf 891820483057057800) (lf 2056381) (lf 2056381))) (node (node (lf 50031738707987) (lf 105560230330379) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557171377) (lf 109959619084340) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070927) (lf 1130525562327777302) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 738678309751390228) (lf 3195163) (lf 3195163))) (node (node (lf 1008911880453079196) (lf 8486276978811053899804) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1646665) (lf 1116998268757737530) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1130534359763107882) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342663) (lf 1044923084547358742) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899020805) (lf 774704907143184412) (lf 936859783905542218) (lf 4899020805)) (node (lf 3288719399) (lf 13422362676) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 981896876067078220) (lf 14027448519) (lf 14027448519)) (node (lf 2056439) (lf 999883785980035080) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 105557411659787) (lf 7305793455477668479024) (lf 1812127763)) (node (lf 12886417590) (lf 16643981418) (lf 12886417590) (lf 12886417590)) (node (lf 1843413) (lf 138002265882632) (lf 1843413) (lf 1843413)) (node (lf 17249018081) (lf 720657313635139596) (lf 17249018081) (lf 17249018081))) (node (node (lf 156132597514252) (lf 1008922874092453972) (lf 156132597514252) (lf 156132597514252)) (node (lf 6644342851) (lf 1117015860944044084) (lf 6644342851) (lf 6644342851)) (node (lf 15101304993) (lf 1130534358689366042) (lf 15101304993) (lf 15101304993)) (node (lf 3227943) (lf 8560027921910960783380) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 8043600157037493141532) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 981901273039798330) (lf 128107132035271) (lf 128107132035271)) (node (lf 61030211084331) (lf 138003608961118) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391829) (lf 891813891356016662) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 101165808435226) (lf 548899)) (node (lf 126455045701766) (lf 864776898818342940) (lf 126455045701766) (lf 126455045701766)) (node (lf 981897982089117834) (lf 8043681241621995257920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906480301) (lf 1130534361910591562) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 85770362912779) (lf 828755801064947750) (lf 95118293082253)) (node (lf 3691421747) (lf 13422362682) (lf 3691421747) (lf 3691421747)) (node (lf 101553310987325458780586000) (lf 8486511200076538052698) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 891803990382395400) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509573) (lf 981884783653765174) (lf 936857586492899398) (lf 46731190509573)) (node (lf 69823350956087) (lf 864791188308672564) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245001371) (lf 1130525561656688652) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 7453232280287582666764) (lf 3383707) (lf 3383707))) (node (node (lf 8117414155484147122316) (lf 1117015861950873696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953832472922519257092) (lf 864791191127326774) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906709701) (lf 138001058660388) (lf 15906709701) (lf 15906709701)) (node (lf 3359031) (lf 1044936278552674324) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3375481) (lf 8191264180520473935898) (lf 1597603)) (node (lf 59926672416811) (lf 954848891365916700) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 981890280339488832) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902862) (lf 936825693675814920) (lf 16040902862) (lf 16040902862))) (node (node (lf 647199) (lf 14228185172) (lf 7674737338654227218470) (lf 647199)) (node (lf 30239992635415) (lf 116561655005256) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728707) (lf 16845283336) (lf 1728707) (lf 1728707)) (node (lf 16712016057) (lf 104465953177608) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282224791) (lf 119856096297018) (lf 8560226103384309628990) (lf 12282224791)) (node (lf 175926223028272) (lf 8456192052) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832738461) (lf 1130488178931875862) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 7674755338759085572108) (lf 3326223) (lf 3326223))) (node (node (lf 12819095703) (lf 10469408796) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 1035927976967716918) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808136231) (lf 1130534359494672422) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 8781559987581718446100) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 122058140024926) (lf 11074183301)) (node (lf 130304007577765) (lf 105564659515436) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1008916276150272072) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 87970996731912) (lf 958563) (lf 958563))) (node (node (lf 3288473609) (lf 94561892663307) (lf 7453367404769078444074) (lf 3288473609)) (node (lf 105015642841255) (lf 14227947604) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827027) (lf 137998775795720) (lf 1827027) (lf 1827027)) (node (lf 1941725) (lf 1044942872669356040) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897410068490) (lf 1008916277022687304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 981901273039798324) (lf 141300197695665) (lf 141300197695665)) (node (lf 193520556818512) (lf 1130493676758532122) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326235) (lf 101165808386068) (lf 3326235) (lf 3326235))) (node (node (lf 1335331) (lf 85765799706652) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 981894675969933370) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1130514568956166192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244363) (lf 828753600967917590) (lf 3244363) (lf 3244363)))) (node (node (node (lf 106507) (lf 819740903416971292) (lf 1071971071261786192) (lf 106507)) (node (lf 4228243499) (lf 15033172020) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1008918475173527628) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 12349341704) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 116557292929076) (lf 7674737344151785357360) (lf 10403094675)) (node (lf 136352328261814) (lf 1116987273641361452) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040033) (lf 138004682096648) (lf 2040033) (lf 2040033)) (node (lf 3162371) (lf 7305577262904345001996) (lf 3162371) (lf 3162371))) (node (node (lf 88521223397517) (lf 1117009265149542484) (lf 88521223397517) (lf 88521223397517)) (node (lf 5570650179) (lf 8456585268) (lf 5570650179) (lf 5570650179)) (node (lf 17248821409) (lf 138000521756720) (lf 17248821409) (lf 17248821409)) (node (lf 3195179) (lf 7674593213570546450452) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 900805692213379100) (lf 15235113123) (lf 15235113123)) (node (lf 15638077641) (lf 116556688949306) (lf 15638077641) (lf 15638077641)) (node (lf 61030076604459) (lf 1130514569895690302) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359067) (lf 1044936278686892054) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 828753601236353050) (lf 1204357)) (node (lf 1400875) (lf 9150485866255372320796) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 7822338327135587500096) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960527) (lf 1130534363252768862) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479093893) (lf 11543863340) (lf 855785095410728998) (lf 112710479093893)) (node (lf 3959840803) (lf 15435874362) (lf 3959840803) (lf 3959840803)) (node (lf 8265082710607389065360) (lf 9150621008329054142554) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023655) (lf 1044926379994693640) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670533) (lf 100064887128118) (lf 936859785516154954) (lf 117108525670533)) (node (lf 96111964126363120197550110) (lf 981884780365135924) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956933029609626) (lf 137999447916564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 828759097855049740) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 126453166194790) (lf 4228112411) (lf 4228112411)) (node (lf 14295802051) (lf 8043699250522946633782) (lf 14295802051) (lf 14295802051)) (node (lf 129757943185604) (lf 1130517866685792292) (lf 129757943185604) (lf 129757943185604)) (node (lf 3391803) (lf 8191210134026410508308) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 909818394931970086) (lf 1409359877)) (node (lf 59926672416781) (lf 9150566931048665137180) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 1116998268758081600) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976881) (lf 738671705165299720) (lf 7449976881) (lf 7449976881))) (node (node (lf 1302673) (lf 15436144742) (lf 8191264187117543702566) (lf 1302673)) (node (lf 65424633159703) (lf 13422641224) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 138000118751274) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 114361557975048) (lf 1007723) (lf 1007723))) (node (node (lf 18790645768) (lf 136348770959418) (lf 8191264204709729747014) (lf 18790645768)) (node (lf 106115691421873) (lf 981890277923356724) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701855) (lf 1130496975025029142) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 7305586274501646270484) (lf 3227927) (lf 3227927))) (node (node (lf 106113677910173) (lf 112160655638556) (lf 106113677910173) (lf 106113677910173)) (node (lf 98531217785703672605851654) (lf 1116992771602710582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 1130511270018580522) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391811) (lf 6272586621870053474326) (lf 3391811) (lf 3391811)))) (node (node (node (lf 73735) (lf 3506559) (lf 1044939577892864062) (lf 73735)) (node (lf 130303739076749) (lf 119858310889516) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 109959619362888) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 909809593067159560) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 954857688331354156) (lf 8560199070791429079082) (lf 11879456909)) (node (lf 135802505322647) (lf 14630600794) (lf 135802505322647) (lf 135802505322647)) (node (lf 2023647) (lf 137999849668616) (lf 2023647) (lf 2023647)) (node (lf 69826975227999) (lf 1044943972181000200) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 711654513434574986) (lf 1008918476045942860) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9445602264933595545776) (lf 1117009263874179124) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 23623114832) (lf 1130500273828397082) (lf 23623114832) (lf 23623114832)) (node (lf 3473693) (lf 909815095591780372) (lf 3473693) (lf 3473693))) (node (node (lf 3422871587) (lf 981870486713958428) (lf 3422871587) (lf 3422871587)) (node (lf 44535120437257) (lf 109959619084346) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274569) (lf 104465953628222) (lf 7047274569) (lf 7047274569)) (node (lf 3375437) (lf 8191102048734865047574) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1155211) (lf 900805696441352220) (lf 7453250307880231714852) (lf 1155211)) (node (lf 7449600047) (lf 1032244) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1117004865827848268) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 111061412429832) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 119856096297012) (lf 8781695110963702595632) (lf 12013723795)) (node (lf 32439015923739) (lf 94566456180780) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711852233) (lf 137999447851020) (lf 16711852233) (lf 16711852233)) (node (lf 3227907) (lf 7305586270103599759372) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186389) (lf 1008926172627337306) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624713411) (lf 918834384642457654) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 138001863934020) (lf 6913024067) (lf 6913024067)) (node (lf 3391789) (lf 828755799856988180) (lf 3391789) (lf 3391789))) (node (node (lf 1315075282931302404) (lf 1008892084880883740) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979623499) (lf 1117012562409111610) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261412394) (lf 1130534361105285182) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490139) (lf 7305793441184017317910) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 8191246163922941165590) (lf 548869)) (node (lf 56628540137507) (lf 7379562406379015110684) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385788735498) (lf 123153758814266) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 1130514570432561222) (lf 7315742797) (lf 7315742797))) (node (node (lf 24740957921293) (lf 981870490002604060) (lf 909828290805055524) (lf 24740957921293)) (node (lf 105564995944592) (lf 116560447045686) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436465225) (lf 981901275455766612) (lf 5436465225) (lf 5436465225)) (node (lf 958517) (lf 765702099425329160) (lf 958517) (lf 958517))) (node (node (lf 1220629) (lf 136348770959412) (lf 1071961177267748926) (lf 1220629)) (node (lf 12953559213) (lf 954857686116761644) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 138001058463756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326211) (lf 765699906978791436) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682637) (lf 1117012563684425818) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 100062672142390) (lf 15235342531) (lf 15235342531)) (node (lf 15504007363) (lf 114359947665488) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 7674638249566820237332) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335431) (lf 3408241) (lf 882806692369694746) (lf 1335431)) (node (lf 90068884532267569981440010) (lf 9150503880653881835548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124497688531386436) (lf 8265096213702441074752) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523735087) (lf 747674506507681800) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046280383705464964) (lf 12214951990) (lf 999900283486847014) (lf 7527046280383705464964)) (node (lf 1387172460461703204) (lf 116561118134336) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728595) (lf 1035951068054077536) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 1044928579017981960) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848892909928580) (lf 112155286781963) (lf 1071984267011932264) (lf 954848892909928580)) (node (lf 105565935550622) (lf 109955995090996) (lf 105565935550622) (lf 105565935550622)) (node (lf 14832853197) (lf 138001058529300) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 936849886958714892) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 126453166358630) (lf 10805829787) (lf 10805829787)) (node (lf 14295867589) (lf 8265096208204882935862) (lf 14295867589) (lf 14295867589)) (node (lf 1892455) (lf 138001058676774) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 8560172037099036901396) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 936845490254381104) (lf 4630618117)) (node (lf 130304007577771) (lf 9150620974244193681436) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 9150503904843137646664) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315726385) (lf 882786895388639240) (lf 7315726385) (lf 7315726385))) (node (node (lf 1695879) (lf 16643981323) (lf 8560081977201117233194) (lf 1695879)) (node (lf 101717107957927) (lf 123158993305676) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 138002668888144) (lf 14295916741) (lf 14295916741)) (node (lf 2105595) (lf 909831583300042760) (lf 2105595) (lf 2105595))) (node (node (lf 50031738724379) (lf 900825487919087680) (lf 8560226109981379395658) (lf 50031738724379)) (node (lf 106115691323553) (lf 918844280247222324) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913288357932668928030) (lf 1130512368188047382) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3490073) (lf 828747003763834900) (lf 3490073) (lf 3490073))) (node (node (lf 123708011454621) (lf 10469851164) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503777987) (lf 1008911876090232890) (lf 15503777987) (lf 15503777987)) (node (lf 127008828350631) (lf 1130517867088445482) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227975) (lf 891800697216483350) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 123154362793995) (lf 909835987118014534) (lf 1368199)) (node (lf 8707709974640019669132) (lf 12214255668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 954875279644983372) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 101165404733448) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 94566456066059) (lf 936849889374634032) (lf 1204243)) (node (lf 9076653869361651826838) (lf 15033417824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14161600663) (lf 138001863180296) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544902529086) (lf 1044949469739221000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1286173) (lf 112158642372619) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1117012562409111604) (lf 1597507) (lf 1597507)) (node (lf 123710025113761) (lf 1130514567479771162) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227941) (lf 7305649324896429572116) (lf 3227941) (lf 3227941))) (node (node (lf 11476967587) (lf 85770363109404) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 112157300195386) (lf 13490512069) (lf 13490512069)) (node (lf 16712016073) (lf 114361558278224) (lf 16712016073) (lf 16712016073)) (node (lf 3244369) (lf 7453277321781414592534) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 8560226081394077073430) (lf 548875)) (node (lf 88859811120685952352403462) (lf 8265006121918684200988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 136347495776314) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315497005) (lf 1130517869235929162) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000833945388945089052676) (lf 85771235967004) (lf 7453376408669798318116) (lf 81000833945388945089052676)) (node (lf 12886352016) (lf 12214681654) (lf 12886352016) (lf 12886352016)) (node (lf 6510223433) (lf 1035944470984310868) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 1044925280483049480) (lf 8121147447) (lf 8121147447))) (node (node (lf 3557007381) (lf 900819990360948790) (lf 999906881764573252) (lf 3557007381)) (node (lf 35738356244535) (lf 9150620983040286703660) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765696389844702937114) (lf 1130514566540247052) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3482023) (lf 828752500785184780) (lf 3482023) (lf 3482023))) (node (node (lf 8117288054694580748428) (lf 1035951068926492768) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 42336097181763) (lf 7822284278442500816950) (lf 42336097181763) (lf 42336097181763)) (node (lf 15638225061) (lf 1130494776941264932) (lf 15638225061) (lf 15638225061)) (node (lf 3473717) (lf 909828289731313684) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3359091) (lf 7305793443383040573466) (lf 1597579)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 8265123235300205346880) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958118) (lf 882782497342062600) (lf 1958118) (lf 1958118))) (node (node (lf 385041) (lf 13422878792) (lf 7305793449980110340134) (lf 385041)) (node (lf 1499191) (lf 12885770304) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1117019159479009382) (lf 14295916739) (lf 14295916739)) (node (lf 16712130793) (lf 909823886718533640) (lf 16712130793) (lf 16712130793))) (node (node (lf 3691241495) (lf 116557561364538) (lf 7674737351848366751806) (lf 3691241495)) (node (lf 12819284126) (lf 123151745237044) (lf 12819284126) (lf 12819284126)) (node (lf 15101304989) (lf 1130514567077117972) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 7674728317161321299980) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 9329164394) (lf 10671579287) (lf 10671579287)) (node (lf 7822338331541218279556) (lf 981884781439172662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808365639) (lf 1130514568285077542) (lf 61029808365639) (lf 61029808365639)) (node (lf 3350935) (lf 8560181044298291658772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 108864000491590) (lf 10000375941)) (node (lf 130303739125901) (lf 1116978477951549468) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 9150566955237920948296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657385143260479536) (lf 999880487445102600) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1140957193) (lf 94561490010123) (lf 7453340383171314171946) (lf 1140957193)) (node (lf 135802505339063) (lf 119860995244116) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832803989) (lf 81371712356360) (lf 14832803989) (lf 14832803989)) (node (lf 2105581) (lf 909834881834975240) (lf 2105581) (lf 2105581))) (node (node (lf 85231410240267290920763402) (lf 918844284475113544) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171361) (lf 981896874993221684) (lf 106115557171361) (lf 106115557171361)) (node (lf 14967070879) (lf 1130531059885998102) (lf 14967070879) (lf 14967070879)) (node (lf 3244315) (lf 747685509006147604) (lf 3244315) (lf 3244315))) (node (node (lf 8265006124671624773776) (lf 774704904928591900) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 105561572507706) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394278) (lf 138001058758704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457353) (lf 7305649325995941199894) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899086345) (lf 85770967089180) (lf 999910178688843850) (lf 4899086345)) (node (lf 4228259887) (lf 13690830900) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 981896877409255500) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 90170691190792) (lf 2023651) (lf 2023651))) (node (node (lf 3422773267) (lf 109960223064116) (lf 7453367408067613327408) (lf 3422773267)) (node (lf 136352328261814) (lf 1032298) (lf 136352328261814) (lf 136352328261814)) (node (lf 1745097) (lf 138002668584968) (lf 1745097) (lf 1745097)) (node (lf 17249018049) (lf 6272559594774731063308) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279038238836817932) (lf 1035944471588290644) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5033746499) (lf 123153758814260) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 137999716450340) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260711) (lf 828753600833699860) (lf 3260711) (lf 3260711))) (node (node (lf 12013854883) (lf 8264961085922410414108) (lf 12013854883) (lf 12013854883)) (node (lf 15638012103) (lf 1008922871206674490) (lf 15638012103) (lf 15638012103)) (node (lf 59930564976683) (lf 138004682702958) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424597) (lf 909828289865531414) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 909815095994433562) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 7822320292945868685340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 1130525566220091472) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 85771236130844) (lf 7453250308979743342630) (lf 112710479126669)) (node (lf 3959857203) (lf 14227767354) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 1008926170412744794) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 909818389160312840) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 1008906381149601846) (lf 999907981276201030) (lf 46732801187861)) (node (lf 69823350956079) (lf 900819985864507444) (lf 69823350956079) (lf 69823350956079)) (node (lf 120410684874907) (lf 1130534357749841932) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 828755799320117260) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615890572) (lf 1117015860944044043) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490495683) (lf 9150449851752004452406) (lf 13490495683) (lf 13490495683)) (node (lf 15906709669) (lf 1130507971080994852) (lf 15906709669) (lf 15906709669)) (node (lf 3408183) (lf 7305766418486741418004) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 8560226083593100328986) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 8265123215508996046876) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8486511185782886891584) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902862) (lf 1044912086343319560) (lf 16040902862) (lf 16040902862))) (node (node (lf 81605370723245044590002182) (lf 14228217940) (lf 8191246172719034187814) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 119860189937736) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728659) (lf 137998105485324) (lf 1728659) (lf 1728659)) (node (lf 1153058410315186360) (lf 107764488110088) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 819742003734659206) (lf 7114014731) (lf 7674737355146901635140) (lf 819742003734659206)) (node (lf 21475369022) (lf 900825483422728244) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 137999447932950) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 8191264172823892541452) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 100066027552796) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 9150620988537844842550) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427854647335) (lf 1130500274902138922) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506497) (lf 8191291198819703324692) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 127555698163816) (lf 13221666949)) (node (lf 103915728511117) (lf 109962706092076) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 1035937872572366920) (lf 5436465227) (lf 5436465227)) (node (lf 958515) (lf 101165136265224) (lf 958515) (lf 958515))) (node (node (lf 5435957257) (lf 900814492802809900) (lf 7453376411968333201450) (lf 5435957257)) (node (lf 105015642841239) (lf 136353669906516) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 137999044263944) (lf 1728711) (lf 1728711)) (node (lf 1941693) (lf 1071964470836232200) (lf 1941693) (lf 1941693))) (node (node (lf 120407194837147) (lf 109958276907019) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197695649) (lf 1008922871206674484) (lf 141300197695649) (lf 141300197695649)) (node (lf 23623114846) (lf 1130494776270176282) (lf 23623114846) (lf 23623114846)) (node (lf 3375389) (lf 855771900063236116) (lf 3375389) (lf 3375389))) (node (node (lf 2617548835) (lf 864776894657495068) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 1008916274136809530) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870067985174806694) (lf 1130517867491098672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260747) (lf 7305658333195195957270) (lf 3260747) (lf 3260747)))) (node (node (node (lf 221195) (lf 85765799510027) (lf 828753601907441700) (lf 221195)) (node (lf 7449468971) (lf 15435874356) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1035940071595622476) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 104464342564872) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 116553870114827) (lf 7674755358550294872112) (lf 12013707411)) (node (lf 16644571321) (lf 8043600165833586163756) (lf 16644571321) (lf 16644571321)) (node (lf 2040009) (lf 1130484879725854732) (lf 2040009) (lf 2040009)) (node (lf 3187075) (lf 7453151215494289850380) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638235) (lf 116556688949259) (lf 103914654638235) (lf 103914654638235)) (node (lf 6644392003) (lf 136347898544180) (lf 6644392003) (lf 6644392003)) (node (lf 141302345375905) (lf 16845832352) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244331) (lf 8191102047635353419796) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 918820090991296540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747652) (lf 1008926169741606970) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 58830516477995) (lf 1130517868430622782) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391835) (lf 7305766419586253045782) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 7453232287984164061210) (lf 1335429)) (node (lf 58827831877675) (lf 900805695837372444) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 666609712007053320) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552835717) (lf 1105972) (lf 882806693175001126) (lf 112711552835717)) (node (lf 3959840787) (lf 868410) (lf 3959840787) (lf 3959840787)) (node (lf 941365585509941392) (lf 1035947769519194202) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781943) (lf 101166478606344) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 1116992772475125814) (lf 999910180299456586) (lf 85771907383428)) (node (lf 96114251527134608856825886) (lf 1008906378532012084) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9224362949183415074970) (lf 1130494775867523092) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326217) (lf 7453277316283856453644) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 1117019160485757030) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 918834386655871030) (lf 117111747322053) (lf 117111747322053)) (node (lf 129757943185572) (lf 1130525563267301412) (lf 129757943185572) (lf 129757943185572)) (node (lf 3440955) (lf 8560145015501272629268) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3506553) (lf 101166479573034) (lf 2483101701)) (node (lf 59926403915789) (lf 981870489130188828) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 105561572851776) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449944145) (lf 747678904554258440) (lf 7449944145) (lf 7449944145))) (node (node (lf 1695889) (lf 15435874315) (lf 8560289140584953397286) (lf 1695889)) (node (lf 11437512784544503578662) (lf 136352864600136) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531287650685304900) (lf 138000521404464) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007707) (lf 122058139484168) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 9060728890) (lf 8781560015069509140550) (lf 1269787)) (node (lf 106115691421857) (lf 1008911876090232884) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825364451407) (lf 1130500273559961622) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277079) (lf 7453160227091591118868) (lf 3277079) (lf 3277079))) (node (node (lf 123705863954589) (lf 116558702215196) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106405347334) (lf 900825483422728250) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407277777095) (lf 1130512369530224682) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178821) (lf 7305604289999667413014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3539327) (lf 891820489096872004) (lf 188423)) (node (lf 6936768500368374268044) (lf 123156845821996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1117002667207360584) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 936831191234035720) (lf 974899) (lf 974899))) (node (node (lf 14026940557) (lf 981879286095626284) (lf 8781559999676346351658) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 136354072559706) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826967) (lf 138000118136840) (lf 1826967) (lf 1826967)) (node (lf 69826975227967) (lf 936859778536783880) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8043492070650799079562) (lf 1035940073810214988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445602264933595545760) (lf 116556688949300) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025212065) (lf 138001058578458) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490077) (lf 936836693356052500) (lf 3490077) (lf 3490077))) (node (node (lf 6644097059) (lf 1008892084880834588) (lf 6644097059) (lf 6644097059)) (node (lf 57729259970569) (lf 954875276826345530) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 104465953677374) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440973) (lf 7305676347593705472022) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1269899) (lf 900805696709787676) (lf 8560054952304818077732) (lf 1269899)) (node (lf 1450033) (lf 12214288438) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 112158642618444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 114359947362312) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 123154631229492) (lf 882809992917844030) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 900814490588217388) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950537) (lf 1130493675819008012) (lf 16711950537) (lf 16711950537)) (node (lf 3252619) (lf 7453160222693544607756) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 1035947770123173978) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 954863182198292534) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 138001998151750) (lf 6913024035) (lf 6913024035)) (node (lf 3457325) (lf 7453250299084138692628) (lf 3457325) (lf 3457325))) (node (node (lf 11611185315) (lf 1035913683047759900) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 119855223881786) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288167125515646877738) (lf 1130512371275055172) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539291) (lf 7453367393773962166294) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286727) (lf 3375457) (lf 8560181045397803286550) (lf 286727)) (node (lf 10846928735012479320070) (lf 7527136358968959959068) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 126450951569466) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 1130517868967493702) (lf 7315742765) (lf 7315742765))) (node (node (lf 24740957888517) (lf 1008892084880637963) (lf 936849888569327652) (lf 24740957888517)) (node (lf 12886352044) (lf 119858981978166) (lf 12886352044) (lf 12886352044)) (node (lf 53331750395977) (lf 1008922873220038740) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 101166075904008) (lf 2023543) (lf 2023543))) (node (node (lf 1946329107) (lf 8456142859) (lf 891820490707484740) (lf 1946329107)) (node (lf 12953559197) (lf 8265123224305089069100) (lf 12953559197) (lf 12953559197)) (node (lf 50033349713947) (lf 1130507969470382092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 101165808320524) (lf 3350935) (lf 3350935))) (node (node (lf 103914386137229) (lf 119855828156506) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235375299) (lf 1116992771199549494) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 138002669240400) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 855785094202769428) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3457393) (lf 891813891624452122) (lf 1597575)) (node (lf 11544125578) (lf 918820094346887196) (lf 11544125578) (lf 11544125578)) (node (lf 12249124497688531386380) (lf 954868681233039424) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826438324327) (lf 765688905285599240) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046286980976582794) (lf 1138746) (lf 1044936279760633894) (lf 7527046286980976582794)) (node (lf 1387172460461703188) (lf 119859653066816) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107603027) (lf 1117015860944126048) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161204) (lf 101166881308680) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 116558702747780) (lf 112159514787898) (lf 7305793463174249873470) (lf 116558702747780)) (node (lf 12886466742) (lf 112155286782004) (lf 12886466742) (lf 12886466742)) (node (lf 14832853149) (lf 1130507970007253012) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 1071957875780075532) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 136347495776267) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 954863185017077814) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 1130507971215212582) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 7453376399873705295892) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 1071953479075741744) (lf 2483200005)) (node (lf 103915460059301) (lf 1035913684658733084) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 918844283602698312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315529777) (lf 891794094777597960) (lf 7315529777) (lf 7315529777))) (node (node (lf 1695903) (lf 16644137080) (lf 909828291207708714) (lf 1695903)) (node (lf 101717107957911) (lf 13691076684) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916693) (lf 138003608412254) (lf 14295916693) (lf 14295916693)) (node (lf 2056429) (lf 936853181466918920) (lf 2056429) (lf 2056429))) (node (node (lf 50029859659795) (lf 918839882200645643) (lf 8781650089261079969866) (lf 50029859659795)) (node (lf 141300197744817) (lf 954873077803057204) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913288357382577569822) (lf 1130514567211335702) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522841) (lf 7305604288900155785236) (lf 3522841) (lf 3522841))) (node (node (lf 864779649745649808) (lf 136349911810076) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503843527) (lf 1035933474257109050) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 1130525563669954602) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260743) (lf 909815095725998102) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 10470121500) (lf 936857584882286662) (lf 1630343)) (node (lf 8707709976289488437388) (lf 475188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 8265123241897275113548) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 891797393312530440) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 100064886702132) (lf 1071957878195994672) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 15435907174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14966907031) (lf 138001997414408) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544902398014) (lf 1071971067906097160) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15944730714125) (lf 981901273039798283) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 119855223881780) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490593) (lf 1130517866014703642) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162407) (lf 7453223277486374420500) (lf 3162407) (lf 3162407))) (node (node (lf 12013838499) (lf 7084369465202851627036) (lf 12013838499) (lf 12013838499)) (node (lf 128106595147973) (lf 1117004865827602490) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 114361558327376) (lf 136355080093896) (lf 136355080093896)) (node (lf 3342673) (lf 7674638250666331865110) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 8560289131788860375062) (lf 286739)) (node (lf 127005875298467) (lf 864776897476165660) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300426) (lf 8456585274) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941709) (lf 1130525565817438282) (lf 1941709) (lf 1941709))) (node (node (lf 81000834017446539126980612) (lf 1116978478823964700) (lf 7674737337554715590692) (lf 81000834017446539126980612)) (node (lf 105564995944592) (lf 12214845494) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750363153) (lf 116556689129556) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800679) (lf 101166210138120) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704491029) (lf 918834388870463542) (lf 1044942878038360132) (lf 5704491029)) (node (lf 69823350956091) (lf 1116987273641803820) (lf 69823350956091) (lf 69823350956091)) (node (lf 12765696388194831515674) (lf 936825696159399948) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3514795) (lf 8560027917512914272268) (lf 3514795) (lf 3514795))) (node (node (lf 8117414157133615939732) (lf 123152416636939) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 8043645207327418089526) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906660549) (lf 1130496975964553252) (lf 15906660549) (lf 15906660549)) (node (lf 3506485) (lf 936849887495585812) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3391859) (lf 7453376403172240179226) (lf 1335443)) (node (lf 26941055131685) (lf 954848890023739420) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 981890278997311552) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040902862) (lf 891789696731021320) (lf 16040902862) (lf 16040902862))) (node (node (lf 253959) (lf 13422911560) (lf 7674728331454972461094) (lf 253959)) (node (lf 34638307680295) (lf 12885934144) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916691) (lf 1117019159881777254) (lf 14295916691) (lf 14295916691)) (node (lf 17249018089) (lf 936845484885409800) (lf 17249018089) (lf 17249018089))) (node (node (lf 10256632915856606773254) (lf 119855827861562) (lf 7674755366246876266558) (lf 10256632915856606773254)) (node (lf 1581121) (lf 126450682773556) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1130517865612050452) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 7453376395475658784780) (lf 3260687) (lf 3260687))) (node (node (lf 12819095707) (lf 136347898544139) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 981884782781349942) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 1130517866820010022) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375425) (lf 7674755343157132083220) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 111063023747146) (lf 11074117765)) (node (lf 103915728511141) (lf 11543150636) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 981894678385999944) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657384043480219696) (lf 1044916484389896200) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 3288473613) (lf 94567328546860) (lf 8781505956480817807402) (lf 3288473613)) (node (lf 101717107859607) (lf 123159530176596) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295802005) (lf 81372115009544) (lf 14295802005) (lf 14295802005)) (node (lf 2105565) (lf 936856480001851400) (lf 2105565) (lf 2105565))) (node (node (lf 85232590831888008332066826) (lf 954873081494143048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 1117004865827602484) (lf 106115557105825) (lf 106115557105825)) (node (lf 1008928926708908190) (lf 1130534358420930582) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 765699907515662356) (lf 3277083) (lf 3277083))) (node (node (lf 1008911880453079184) (lf 774704906270769180) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259987013) (lf 918844280247222330) (lf 57729259987013) (lf 57729259987013)) (node (lf 8781695141208057757862) (lf 1130507971886301232) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162443) (lf 7453223278585886048278) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 85765396856843) (lf 1044946174962630730) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 14227767348) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1008918473831350348) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 91270202834952) (lf 2023635) (lf 2023635))) (node (node (lf 5570256915) (lf 109955995041803) (lf 7674728336952530599984) (lf 5570256915)) (node (lf 136352328261814) (lf 16644030584) (lf 136352328261814) (lf 136352328261814)) (node (lf 2040021) (lf 138003608223752) (lf 2040021) (lf 2040021)) (node (lf 17248821441) (lf 828743704692031500) (lf 17248821441) (lf 17248821441))) (node (node (lf 156132597465100) (lf 116555346771979) (lf 156132597465100) (lf 156132597465100)) (node (lf 5570617411) (lf 1117019159478976564) (lf 5570617411) (lf 5570617411)) (node (lf 17248821457) (lf 137999850668070) (lf 17248821457) (lf 17248821457)) (node (lf 3309863) (lf 7305658332095684329492) (lf 3309863) (lf 3309863))) (node (node (lf 15235080355) (lf 819740902544556060) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 116555346772026) (lf 14027399365) (lf 14027399365)) (node (lf 61030076801099) (lf 1130511271360757822) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490133) (lf 936849887629803542) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 936836693758705690) (lf 1106053)) (node (lf 126456052375686) (lf 8265042150715703230492) (lf 126456052375686) (lf 126456052375686)) (node (lf 44535388921925) (lf 9150485886046581620800) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449960551) (lf 1044949470611832912) (lf 7449960551) (lf 7449960551))) (node (node (lf 112711552868493) (lf 11543085063) (lf 828759099599880230) (lf 112711552868493)) (node (lf 3557187603) (lf 14630469690) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 1008926171754922074) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040055) (lf 936839987327189000) (lf 2040055) (lf 2040055))) (node (node (lf 83418980840616371454885892) (lf 1008906381418037302) (lf 1044943977549987910) (lf 83418980840616371454885892)) (node (lf 69823350956063) (lf 918834384642424884) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956933029675210) (lf 1130485979774369812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211529) (lf 7453250294686092181516) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 123153758814219) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 864791192469504054) (lf 117111747289283) (lf 117111747289283)) (node (lf 15637979301) (lf 1130512369127571492) (lf 15637979301) (lf 15637979301)) (node (lf 3522871) (lf 7453340371076686266388) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3424633) (lf 909817295420342308) (lf 1089541)) (node (lf 59926403964965) (lf 8486484144393913319452) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849485) (lf 9150593972437638709312) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449976937) (lf 675621309442588680) (lf 7449976937) (lf 7449976937))) (node (node (lf 1187979) (lf 14630871130) (lf 8560181054193896308774) (lf 1187979)) (node (lf 65425170161703) (lf 123158724870216) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569923) (lf 137999716098084) (lf 14698569923) (lf 14698569923)) (node (lf 2056315) (lf 108863999754248) (lf 2056315) (lf 2056315))) (node (node (lf 1543675913) (lf 9329000506) (lf 8560181070686570725444) (lf 1543675913)) (node (lf 21475369008) (lf 918839882200645684) (lf 21475369008) (lf 21475369008)) (node (lf 53332690034767) (lf 1130493676490096662) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 720658413683654676) (lf 3162391) (lf 3162391))) (node (node (lf 14966841503) (lf 10469457948) (lf 14966841503) (lf 14966841503)) (node (lf 56630151012419) (lf 1035927978309894198) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214782563847118798918) (lf 138001058709546) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 8560226080294565445652) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 130854233047150) (lf 13221798021)) (node (lf 130304007577741) (lf 112161729380396) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 9150620998433449492552) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 882787994900283400) (lf 1007735) (lf 1007735))) (node (node (lf 5436219409) (lf 918828891043889196) (lf 7674755355251759988778) (lf 5436219409)) (node (lf 100617327796375) (lf 14228111444) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728663) (lf 16845635592) (lf 1728663) (lf 1728663)) (node (lf 1810621) (lf 936857579513495560) (lf 1810621) (lf 1810621))) (node (node (lf 120407060603027) (lf 954875280517398604) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197630113) (lf 1035944469373550644) (lf 141300197630113) (lf 141300197630113)) (node (lf 193520556818512) (lf 765696606900404250) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391773) (lf 882793497827508244) (lf 3391773) (lf 3391773))) (node (node (lf 2885984291) (lf 900805692213329948) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 109958276907066) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1130525564072607792) (lf 1908841) (lf 1908841)) (node (lf 3293515) (lf 7453232285785140805654) (lf 3293515) (lf 3293515)))) (node (node (node (lf 352267) (lf 864776894657298443) (lf 7453232293481722200100) (lf 352267)) (node (lf 4228243495) (lf 868404) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 9150621000632472748108) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 107762877497352) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 116557561364532) (lf 8191264192615101841456) (lf 14161191059)) (node (lf 34638576115739) (lf 819749697295401004) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101239497) (lf 1130485979237498892) (lf 15101239497) (lf 15101239497)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682651) (lf 116557561708628) (lf 121506840682651) (lf 121506840682651)) (node (lf 97322144410151951708749891) (lf 864791188308705334) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9445746397716005126304) (lf 104464343015486) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260715) (lf 8560036929110215540756) (lf 3260715) (lf 3260715))) (node (node (lf 1351717) (lf 954848888547131420) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1035947767908483130) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609034) (lf 1130525565012131902) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3440987) (lf 7453340372176197894166) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3539307) (lf 828755800259641370) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 7822338307344378200092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710733) (lf 918839884214009920) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735143) (lf 693631310173929480) (lf 8523735143) (lf 8523735143))) (node (node (lf 112711552966797) (lf 425995) (lf 891813892429758502) (lf 112711552966797)) (node (lf 12282388643) (lf 16643981370) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322190992) (lf 119855224012890) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023607) (lf 882798990016725000) (lf 2023607) (lf 2023607))) (node (node (lf 954848892909928580) (lf 100064014286859) (lf 999913478834339920) (lf 954848892909928580)) (node (lf 96114251527134608588390430) (lf 1116992771199516724) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9224371956382669815962) (lf 1130496974890811412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178765) (lf 8560081960708442816524) (lf 3178765) (lf 3178765))) (node (node (lf 4228112407) (lf 1117019160754192486) (lf 4228112407) (lf 4228112407)) (node (lf 13758963909) (lf 9150503894947532996662) (lf 13758963909) (lf 13758963909)) (node (lf 127558517031076) (lf 1130534359360454692) (lf 127558517031076) (lf 127558517031076)) (node (lf 3473723) (lf 7305793440084505690132) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 909820593955225642) (lf 4630585349)) (node (lf 11068532859376786292748) (lf 9150593952646429409308) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121510062301325) (lf 1116998269160849472) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449944113) (lf 792714901499052040) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302667) (lf 15436177510) (lf 8781650069469870669862) (lf 1302667)) (node (lf 11437512784544503578646) (lf 13422805064) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531287650685304852) (lf 138001460928574) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1007675) (lf 127555697704968) (lf 1007675) (lf 1007675))) (node (node (lf 32437673631771) (lf 8456192011) (lf 8560226107782356140102) (lf 32437673631771)) (node (lf 106115691389105) (lf 1035933474257109044) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451359) (lf 138001058545686) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293463) (lf 7674521155976508391444) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454623) (lf 119857237147676) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736546106338197510) (lf 918839882200645690) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407277777063) (lf 909820591069544490) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195205) (lf 7453178242589612261398) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 94567060045835) (lf 909834887606386756) (lf 319495)) (node (lf 8707709976289488486564) (lf 126455380754476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 8043735291414593568844) (lf 6375989323) (lf 6375989323)) (node (lf 1007699) (lf 999881586956746760) (lf 1007699) (lf 1007699))) (node (node (lf 11879587985) (lf 1008900883591462956) (lf 8560226092389193351210) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 14630764634) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023623) (lf 138000520839176) (lf 2023623) (lf 2023623)) (node (lf 69826975096895) (lf 999910174259494920) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 981871590655615114) (lf 112157300195339) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9445602264933595480224) (lf 1008926169741606964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101321425) (lf 1130507970409906202) (lf 15101321425) (lf 15101321425)) (node (lf 3522845) (lf 999887088139354132) (lf 3522845) (lf 3522845))) (node (node (lf 3422904355) (lf 1035913683047710748) (lf 3422904355) (lf 3422904355)) (node (lf 57729796874249) (lf 981896874993221690) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 138001461477438) (lf 8121032777) (lf 8121032777)) (node (lf 3457357) (lf 7453250300183650320406) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1400971) (lf 918820090991050763) (lf 828759099465662500) (lf 1400971)) (node (lf 4362477613) (lf 105565330604086) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 1117004866230616140) (lf 1712209) (lf 1712209)) (node (lf 1126035161941164210) (lf 122056528871432) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013756563) (lf 126452897726516) (lf 891817192172601406) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 918828889097732140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136354475966664) (lf 1130494775330652172) (lf 136354475966664) (lf 136354475966664)) (node (lf 3285391) (lf 7674521151578461880332) (lf 3285391) (lf 3285391))) (node (node (lf 103914654638229) (lf 1035947770391609434) (lf 103914654638229) (lf 103914654638229)) (node (lf 15235326147) (lf 981884780365168694) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 111061412782154) (lf 1892579) (lf 1892579)) (node (lf 3178801) (lf 8560054943508725055508) (lf 3178801) (lf 3178801))) (node (node (lf 11611185285) (lf 85769020981276) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 1035951066443415610) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288176132714901618730) (lf 1130517868833275972) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3211615) (lf 7674728322658879438870) (lf 3211615) (lf 3211615)))))))
set_option maxRecDepth 524288 in
private def p38433 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc11880cf24a91c268c98e08857b0af4915920b242a1c246828db6a4df1b0422d84671b8a45ac6e34dcd81ca03ac9078d589a0b485415e87091aea373490a82bd0e1248ac0d48329065a0ab416c8d051a7e08c413a807700ca49bc0cc80eb00ba033c118827500ee49c493980c908a6499a939c0e10c8237a2938c08111c217cc6f1526f865e35748e69219003600bc0b282011b26033c021926d81160a0439088430f01373690a82bd0e123732923c08122f311a40644709a456482c03286c1059248441968211017e031c0db81af0066078c2098d731ae2360c384822f046233f215ec065057a078c9239179035235d2934d269016949ae418873aa4d31cec926c8310e5945e68ec82bd00f648fc03292150d961b14194832d01920cbc1b182d9246649341169178a4cf02d439692658dfa1cec09752638c8233b23c2c7030f0945e63609179249649748b5925f033249863208d48a4bf19046b3525da4b635a40d08d32a4b706640ce8d4aa2f345e46e65259800a0eea8bcd25108a649540698cdd01a61b0466a924f08d245e467592578be62b6a92ac26f0d820a048f7877f000e017403086f51a7635143b891930442494e2f98d46a4a301d403b8d58a49f035c0698ceca49b078c922c04f04010af603d923f00ca485436586c5057a0ca4196832f05920b648ec8363019248cc9228db71a7e37346ae8275033201d4229805d23de034c670524b9ab6066469e52459b9a49146c9524980f605f48f55245845e36da39bc8410e6d0af60d48d6d035235cc90a807b247e0af492281a9035e06dc06386cb0d8e097c032822f248e01ec36086411bd21c249048de2a48f0b24108524580ca08441648db6a48720843a747098d8217cc5848d510a0a362215ec6cb0d8e01ec91f825f242a0af4164820f0e12490c3ca8db6a3b31b2c36280bb01b24762921cae72483187c5764795843a2a843138a9a8e132984531862714bd0af6019807b247e080c360830b065a031c0db81a908261b2c363825f1ae2360c2f98a8d0d821adc2f98a61153a2b6c57682990d220af43ca87090f360bfc2828d9d045e375a91fc1eb045548f62d283bea4770cfc1648326a4730ab41979230a3234644140523784d6017c05a91ef0e5a0cbc37e83270ed648d61568206a3f70ab419351ed8d8247b48f78e1923d247ea919c173243148c61409191040d48be4208766a45b210c3a5522b8d961b1c914c26304ce489603f9224a44f099c912c1e5045545c620a86c1232610d42178e0b1c063864030845706ce0f349108e1b08e6153c2a89170a44721043e0522188ae01840ce921f816a1cb43eac6fd0f8a0ee237fc74b0df3210c3954009829e1d2c3a786f90dfe1cac3ea80b500120ffa90ec1a924370d141945215a42a37b290cc6c1242f01f40af51e58cee19ac031806505c6479290ad2111b15484e19f832901760a12908c1a906820ca2907c1af2399483607881348e6b210c39a520b80fe089a904c42f081d481e381876ea40b464c274520390ae20664248818a4030b2c09a51ff81b60a228fec76f016a1c0c39851f18d8247c28fdd16b1c3547e616591f786820c9a8fac07d23e102be05880af23e7076410351f181f2058a8f7c281016a1dfc4208728a3db1b0406b82810efe1bd439480b508aa115c8f351eb809a02828f4c6c108c6117c8f3ce0b2326384a8f2c0c30659478e8ef8d9ea3c302ec19651df83c608428eec4cf0245476e03281e30425209e326870d8e1a209a8ecc3630651475e34486e523ab456435151d3803e00cc10051d18dca473e4298713108b211436151cd8d82472e03e8162a33b031c1944797891a177c8ce47118e221e5a8d9d1b30f3107b60f681ef0cfd472625f87ef0d4e1c3e387883ca38f05140b451c58d121e2a8e1c835238321243c451b78d86155c8db8846a37f203438787b5066946f60f48034a3771a44373479390aa1e4a8dcc7eb236f212440442bf8cce0afa3c5c6b90dcd1c2e3c583350e161eca8dac853236721543c351b1854e461636191850f15466619a87b10e12211c8cc51af8d021a9a8d6c7590fdb20e43f647f38fe621543aa47458e1e1d128d5c7e9235321543f951a78eb2469641c878aa3470c1c36c51a18a5e183c1d28446a33f1ae4371864b10a62154411519d8d46466e2a984a3906e20e44054499893202f425151998c121b0a8cbc01b00620eb28cac0f50239464e04084710702104a8c8c767231f21043bf518d860a1b628c5c0bd018e07228c4c8210e7917061e485bb8b76170433f51878182031401a51859072212a0f4c1e703d219fa8c1c08119de11cc20951818d6613fa8bfc47b019145f6295844ca2f714e42ab51798a0245ac8b741d18a5611420e5c1d10176072a8bbc46d09410a2e1a780df051545d606f917386a20a328b8c3b909261f0442087e28aeb15d42b686d8a2df33ac2828cee8abb06ac0e381c90dde157436c516981020dec8b4516d88d6019c1f18379079145ae0d5856508da153a8b4c42b08d2102a8b3c6c30666211c42487b0a2cb14cc18486d8a2c714cc36c51618a121b0c3f9915f90aa21123bec6c30efa20a4426515d8c26456e29586d8a2b320cc8abc85510a5455634091538d1a1a9a8a8c4ad095e00d28a7c6bf05320c3417e514d8c121092351c6810d45452e244848d18e1) (ReplayFast.packedGroup 6 0x4d0603d80db04a24a9a99fd21d1ab52d6641b87b293c34cf45ac810f13c14cf60868111145d4cee1e88d6096e704345b953398ef2005440187008d4b1a9499bc6c3106a2124423533589de0bc2999c6b305e14cc63188d6a97df2fbc08789fea65318c46a751c98d02129c8e4470f8e1e1fba97cc33f064d49ee34486a48feb06a490e920f246600bc00d922b04011e6693d8da28f1321243fa46e78bc21672353ca9d0d4e2ab4576830f066a4be43d846a7a6521a9c3738d5f06823572373c6a726521b0456d8aed11821adc0d2815f038a2b8c29c85550a7220244068849101e1fd442d850b0cb61b9a353c79902524ca454e86c115b62bb446086770cd60c2c18c8a8d05c20ba41a88aeb14ee1a043448789034a057c0e28ae30a72155425186a6906f20e441b4789953a0a5457686890d021b2c35b86c71ab61a9c41a88490f121e6c152830303ee08bc10d825f14c14cbe39880b48f331e6453b532d9abe47c46a04799a6522a743608adb15da1a1414a87991a7e0a9c99691f123f2357c086830f138a2ab40e28ae30a7213746b4532d953a0a5434287991a7e0a9c15281f726521b2c3638d33034a48cc67b811115a64cac1a88d3d04ce08e4530532b89de0bd298ed21d24551e6669f8aed153a0a5435b878710aa1e6417f830f155a4c3454687910f7220fc342931ca6532a74576932b06322a3436586c506160c3c556835d14ee0a541748aeb0d121a046a891f11a6a4ca415387910f7220fc353532b9af235448f892ff1a6a346c994c13719ad34fe69f9327a3e235723f5c8490fd54be6424879b25f14c963428295054d4c761748aeb0d121a9a97cca9d0d6e4be28c7c22b1b712e4e1978b93263a303a3b8c771231e0a02991d16b24bd4a8e0ec92a323e54c8602f91f3040e4a146ac531f97262e1261ec33f1ab92e4e5c9830d063230f25c9cbb9061e2e4a98ec31317094c6e941862b8b4a18aa98cc29505494c5e6f984611bf54c5603e8226a62706bc1965311834a48ca8f8c1ad23e14c3e03e86c101e605e40b0530d85320c6417f530b81b2492267ac1371a3648cc67a52f985fe0a5453b527f88de18c2429c85510a6471244bc89725f145be6ac85f31ac922668b78cd4912f482c93f866b0cee0cb444c930b05c647c4928930706520cbc3608a6314a2296c44b863108a611d4237847b0a7e47bc06b8e151c1a14146b3453f829214fc6b4530ba4fe0cb416c862d0cd619d42e384e9260311ec318527f913209f43358675018e06cc0db81a90c6a4c0493f530988de0322983c26904d636826e6c05d1b8e37340d0812ea60b0db400a48999132484498282c91add4c1644c827d24f64c0e8c8832ca5af118c22f92d6a603171c27452ff81e6483a8f5c0bb017e47aa97ecd1b1aa2059c67d51b38d0a46ca900c0630366480244cd2f911324646063863091334be490892c5232209ac02f8329065e22648f792fb88a618c28c8d21104d6482c0cb80ab1ae20cb419482ad065e464405751b3852a46ca97cca6125f2485295fd2bf1a694be630c8a62a5e309f497852f7816a1be43b952bd90821dc26c7cd8f257a3402920c55f0a9d48de3608dc3232636f237ec05f04de02d439686fd0ed6076494192370b4a1e5492052f1a4f6485415e86c10ce619ac90892c525e2360c8c985d51afa4bd62d98ae70c322ba2978c05f04de01e423080b50e5a1bf43b592f11ae24bce03f8227045608b40e99236a5e3017c13785f324824a0a977c1d90b660832976c05f23e6082c2d98dbca5d702d4974d24d23e54b9e418876aa5cb03ac93352e381a6033c6654d8f847208c46c752e190621c6296fc6c119d6464c673527ba4f64b2e0d982cb065949ee15e927b25be48543608d39259606846b78db122d619046d7527b80e201d403b8d551b4206bc93d52df81a6336a965c2bd1a724b2c90a92d904de35bc1a0832725bb0ab493352db8be636b296cc6c108c2119496bcdad232636aa933c05d24cd4b2e07280eb25954b5606b80b4a3670a948d982fea5a721543cc52d181c24b3e2b881cea59b034c067924f2412332a965d20f1aa94b26063832ca58f1b040409193081e342c2178e06a58b034c66b52c38c3e30f2960c685054a470c35252bf8332354295ec22f19f94aee33b866b03524844171832ca57336b42d98e04a56f210c39052b5855a47ca959c6c11aaa35942d991931ac5457e33486c322be20b2958d1cf0dcd1c4e38988530f154abe70384e71c294ab630f92ab8c2e327a954c0dd254f013c05052a580ee017c0ec928325470884950c769253f210c3b9524da49a1daa94ec1c506c54a6e39488410e3d4a6630c8a46a52f302c30c8c068deb00e4381806f04121c5400986f50f820eea904c4692411496623084651c091c1e3e580b50e0e1cca381c7670ede1bd438187150f92496294ac6fd25271cb405a52918c823712947c0b50e521cb437a86fd0e2a1f1492cd25900dd4a3641887c4a5171dbc40187c8a513017c0308daaa50f09bc3208daf1c0e4a0c232876f0e061f241de528583a608aa941c1d9041149f62d9927ca41301ec3609208a50305f40e3527f8d961b1433b866b05c60d8c193527d86da0efa93dd1cd24f300bc115527780be081c8f981d3045636d293ad2331ae549ce360846108ca49c66e991931ba147c603e91f09a0b)) (q (ReplayFast.packedGroup 6 0x19dc3358129178600dc682830b05ce1cf415a932101d609dc18581290406065c02d9331037247b46c981d5278d4d0e360846108ca4e428f6c30b040606e46f58dd706a22e3c9a18b768e7b2f0c01b8d05056a04a433b866b06160b9c990805b01a6464439e933123da386a998c2b5272a4c828f6c07504ee47b46e382f914f947b60cb80c7017e1b041158227006608b420991ef08c2383a39ec05b04ee0ad40699191264201d41018197017e1cf49be91ed0dc2119c9c751eda3da4de41168226a64309dc1018197018e02fc9d993210ed620c43d39331063d364e9be82f91b22364c1a88b8f172e051429c89e7037a2e426c9cdb70482364a9bec6c127262dfa682c2032712357c6bc8bc302520cc49de8037278a377c682937d232237ea9bec2031abe01d48c78129032e016c360827908ce4b0c9be93bb04121dbc40187310f9202d49e480cd1be6341c2829371185e4f062f98db8a7771b042d98df1232637cc2828aa6a58709e402d80d3016a1cb4418876b0412185c9614d058406357c03a8197017602fc02d81bb06a24df4069826b232237ec23391ef045a089c6dc8d05045e341c9538d94a71304a419893bd1786080c95d8d512782080c6a88075032e031c6ba833f1ae6034c9c48d7308ce4bcc37e8d70806f04a410193bb066200dc6af92bb1aa10cc60d581b71af100de09493bb277a0cbc5e180c70cee19ac9e082e72786463c0758075032e031c061805b0d820cc46fa80d508b202d4394872b0e5a210442188310e2a1bdc3a587d10ed608242d286351bf616cc6f891931be614140a78165006e0d94002935587920f2c0374037817602fc02d801507fe00dc01c84150146341a198d3c51bbe0aec159918f01d60cbc02d935504121dbc40187c9279237cc22f850506614f2606380bf0d82464c2098df106ca118c1df5355818e169431a8dfb0b5237e4380c6b305dd0cc665f8075032e016c35b87310e021d4405a814f01a605949aa8331002a1ec41b98375105f21244178668a78b463c075819700b64f149e3d3bf040d4f1606393c384f218c46fd53c1978604a406392bb064e0ab439e827927114efe3b788030e7e04ba9decdf7257636229ddcbc3025219dc335830b056a0b9c9dd534380ea09dc05f805b05f205146e3822b044e4dc40e9822d1a26081c066803901164d0c3b753bb951e4ee61878a7ca72b0ad413b9394a76f076417c93b5845a087a9cac1ab0e7b03ac0cb805b025e1cf4410876d27294ece6b481ab1aa14e9e2b883e909414e4e0758075032e2e2429e853924ce2e04278806d16f12f0e09482030d8219dc33586751aaa35bc95d81ab05ce369c6d88bc327664b5e3609393061a0c4c5fe4bc3818e4b5c9d34b8f8d822e3c619831917854b5e6b781ab1b6204a495d8da70cd6080c6aa86c10cea1b8496b8da105f22ff49d9c505240a36b296bcd6f035636c409492bb1b4e1b8413d92d70406355403a8197018e02fc02d86c10456089c019822d082636b42828c331b4a0d446d180d323dd4ebe029811c8c37186c5d653a585f20c6a9aed2e10f054d5605d80bf006e00e401f8d0726aa37ba8c7c0bf03a607648c75355887a028a68dcdcb0482367a101c1a5040635bc0d891f1018e4d849d79355274a346a9aac6c10cd619d403b8079261f48146e14d1b9a36069491ed3611ae1346e0d281af23e2065c05f805b0d8248f49ae8d79261e346c139803901e602d40b0872902ca210438f808b045a08d49aa8d6ca47b033491e53b184e609a46e7530f99f64c3c68d523d827a1a9c0d280c701aa361c67d9209247a360a9aac1e326aa08029d7c1a5036236229d6c0c708ba11847048e1b2757171c31a53a98be6383a9d3c6311b654b5e36092d6a74b119c31891e8a74709ec6e5523d8be64e2210cc0c7018602fc3608df32326104c6f8803306ca48f410c53a18186477a8f1c2ad0186478a9cfc0c7018602fc02d86c12326104c6a2803306ca0dec10c8d430b4a4e761e883baa73716941095399863e4e5e197828ca72b02fc8f9820727174a146b84203834a06c41018d88a70304dc68d537f88ce47a2101d37f270247c40d786770cd6080c173938b151d4936926820aa7170694063938aa7271b045d7830f16fd4e466c191931af94e3e05a831f0e5e4e3641087a8a7171b849c4c6311b154e069c081a523e234d29c3c32f045a0a129c2d37119ed4e0e360845f08c6351c8c98d44a70306940d782b51af14dfe0d781a51af14df66e782b51a791be600a80b50df21bda9bdc8030ef136466c892251b694cc63709330a6f34de46b5424183ca09029bcc2f91b954dbe0cd807526dd48060789200a6ef0d7c17a53758f5a1f2a9b9c33f05194dc603d8243044d4dbe18d814d26db1eac9b5c8030ea14da694d80b4a6cf079410053658e5602d237fc2f9016a1bfc0a653639b6a0be46e7536180fe48fa9afcb59066d090603f824104514d7609b8d34a6b70be40a64d25826e34929acd2e10e4549ee340927aa6af47340798194a6ab01f436586c90d82006c029804f02c2058c0d28194a6a70c3c199479b90921e6a67ac8210eed057e365807d0d82057c36491cd01e6065404191f119ea34d29a8c5e10d694d3e0d78328a69b02ec146534b8d660bd29a4c0df05194d1e3d68726a68b1de49a1c8030e491e5e34485390f2d) (q (ReplayFast.packedGroup 6 0xdc9b082191b6a09cc1018d5b05f232f49288197018e016c36086b7016a1cac421874b0ee61f449378dd12326374c94793ab1bb217cc6078bf9044a088c20086dd0a0e4cc60f081df261f18348af528f84e60be4008801302a60ff4112526f843248146b9525580660842902c3af0cd619d48f4c1a7035613a210cc0c70c6208625c9c3d715f7016c94742338e0e0ef210cc203006e4d84928819700b61b0435b82bd23fa0864119803726c20af48fe820324a2065c02d86cb0d8a2e4c8f180b515f61cb46a88d7106be20c417c8bcd17921f142f9930ea3c711849024afb835600dc15e936123fa08cc5c9820324a2065c02d80b50e521cbc42088210efe1ea48f186e12766371c17c831b055a4e8457d8d9ca3c7080c01b936124a20af48fe819700b602d439788210f52069c119831d23c634ec17c8d32a3c7080c01b936124a20af48fe819700b602d439788210f5208cc18f82ad063a1ca4420877f034e2e4c36586c723c64e8412f82811b1e04dc9858d1ea3c7080c01b936124a2065c17c86a7043a49525c9c203006e4d84928819700b6362c6e593790356386c8f480b50e521cbc42088210efe1ea418d91e315f708bc1404233806e4d8415e91fd040649440cb80c7017e016c360823315f635ac6c59379034e06ac6a78e1b01d647a405a872b0e5a210c418874b0f8a054c2828e132326104c705836506f60ee41e88e0295f7016c1018037057a4d848fe823324a2065c06380bf0d822e4c93785eb0be617c490280b50e5a20c43e2930f15f635948c984131ac64ca61b2837b26760ee2987d205018e02fc02d86c10dc2189c8c781ab1b06464c2098d7d06ca0dec1dd83d11af5463e06380bf00b61b047079193082638241b2837b231d4816360934308ce4ca257dc2f90d822ff4101803726c249440cb805b0cd61adc33a80b50e5a1cbc41888210f8a1ea419082ad261e2bec0d381ab26620ac428192051c1d2bee9b086cb0d8e4e846b6825f045e2bea998c037273e351a158c2b90562457a987c0c7017e1b0433986c719864e84207841307321682937d251032e1b0433586751ae2356493781a7035602d46e3872f104220046c9930e972749440cb86a717260ab49988d7124de069c9aad2e51a754cc617c8a9ca65311940d58708856f464c7074233a6c249440cb86c10d6e08661988d791abe32fc6fd8db91bee069c15b8d41016a03ac39588430e961dcc3e882190be614142028373193e004c0a983750db6088417d823322bd08660cb82b7016a1cb441887c525ba086292cd2591c16117470953218e5202d2961d2091be547f69d8826d1b7100de0638631006d34169288d5903b2345a15bc6c108be118c6f991931be100de01b81b3056e2f0e5e1827904f6369a5e1cdb304ee37ea15bc037034e0adc6c5473d807a07ea15bcbc3006e06cc39e82030d820adc6d88df71ad234146e382f923fa118423287098e12383a8fecd051b8e07641018d6900ea065c06380bf00b61b0405a872b0e5a210c41887730f8a08942f98e0f2326104c704836506f616cc8c7d39d1c0134161018d6900ea065c06380c3017e016c360822b0066074c0f284131b3a383c01e84611a2e02d42d285b30e52382442091ec856f2f0c01b81a7032e016c233918f056e47f403a80b50e5a20c43e28d051ade4b0c0d380bf27154b0e233819700b601d405a872f1042200439688310ed61b1436581b3034e0d7c68b8207055a4c8437092c31b06141496b532188ce065c6f985050c3e151a961c07508ce1b0461992c30a0a374a8fec037034e080c6a842b7806e069c10182b71aa1463e2338bc30406065c06380bf00b61b048c786a71aaa47f49288d5922de02d42f9919308261cb49598d6306ca0dec4188d610f8a4e728fec203032e031c06180bf00b608ac9b8803303a633e40398039016a345c39485a50b6621046b191ed8e2a4d528c7c467178600dc0d381b3032e016c03a80b50e5a1cbc41888210f8a200415b8d051af2360c6c9c6e10a0a151a6a6c6c11b72370c37085051939341606380bf00b61b041fb841300660d941bd822b1b7636846829236856f119c5e1819700b601d405a872f10421ea439688310f8a1cac42187d10ee600dc0d381b3018e02fc36082b72326104c1b2837b00b635bc6be8d7b1a0b16cc9ce42b780ea119c0cb86c10d6e0adc6d3918f197e37cc28285f317f2088464f8403080a0bec36d8d04856f1b0435b86e105f22ff41908c0f0a0a140c2f885eb1b5a330c157c2b7055e457a094c6c1025235e26a1c5f317f12f0e01b81a703661cf410186c101a6033406a8d511af236246c58d7319f6361c9b892091ae204a66c182f90be614145fc40378e7a00dc1018197017e016c6998d391a9601d40949383178634ec11580332322353c13c8d431a2e034c06693851a79350e06380c30b4a16cc2d48d451a9a0fb41e44d17a3fa08225e1c037018e4ca401b8d3904e21cf46a59383040634cc3608bc31a8e14142f98c9f0dc2350495d8d349a0b18341b9837522bd2f0e09482031a6601d40cb80c7017e016c3609193081e104c6a284150062007c1b2837b0b66350c01f83d107761f043e187c51082210c41887bd0dee1cb41c88015016a12ec07480cd1a2e34d467b817d023d1cf601b81b5035634d2094c0bf03a607641158d3a806f) (ReplayFast.packedGroup 6 0x341c28292c28253371c6808dc50a0a48246e140ad8432034c01b8d7323d608640668cfb01aa361c9048d83006e4d846b891911b1617cc3608d79015a0be41b48bf91af60fe421e8be4815b08640668cfb01aa361c9048d83006e4d846b891911b1617cc0698d73015a080c9288d7902520be46c481b51a6a03ac1588d6d03c6094492242b180b600f40eb93390449086601b8203018e1b041c882191ac6464c9d5938a84330e44101803726c249440cb80c700b60ac410c81a7035206ac9299391016a1cac397884310421d2c3b987d110024cc49d586c12662464c35b8d93262e4954075815305f20bec65f8df71be617cc2028403193e004c1b983750db64c3c11053179a9e4c5c6fd4d939b7248dc6e38d931b954cc66a28dbd1be24c5e075923d85f2054a10cd191043206dc15883910d8248f49988d7d23264c5c17c8bfd17f218a46c55331a47a46440638037072208640db9253036a0ac4101936124a2065c02d86c1016a1cac421874b0ee61f446c58d7d2326495407593a102a549566a08d47251e10128f1d23b1b6d08668c8803704320e44158936123d635c46c58d790d820be46be8bfd17f2464c399c6e127510cc639980b485630e44101803726c249440cb80c7018602fc02d86c10662069c0d481ab270a494c9c09391016a1cac397884310421d2c3b987d10f5246448f1919324aa4e5417c86b7198e383c66185030dc2303c1588320998f0be435b85f30a0a141c9478c0f044608942008cc70dba4cc29cacd4b0a0a351a92ace1b0a0a479a8f1d36127020be43608e0b1c1214143708e050642104c156925486630e4401b80c7273a06dc9298331272a4eac8f1535b9a9e11846a35253a4a609cc13a8df1275637ea929d3611b7236f49d5938286630cc49ce81b5036e0e44101803726c249440cb80c700b61b0405a872b10861d2c3b9935b23264eac91e93a3029a003c075822524a6353a9d1d39d247a06dc9d0c2f91af14d6e6a28dbd1be203ac9ad4331866246448f1d1e31b154e7e41886fa86634e740db803726c24e7c1989273a70649ca198d39d273e05140b28391040600dc9b09251032e02ec05f805b0d8202d439588430e961dcc3e8923d1afa464c6c583311b064a3c2f9840104461054044822d014e33ea9cfc391006e031c9d58d7ca73b36243608505272a464c6c15395872235f29c8c0c70d8218c49bf8e09275a0ada8f3c6c123cd4e163608df11bee464c2828df2a70348dc2828dc6a5fb17cc6f952739b7209d46fd51e9882612ec1bd8dee87230ebc335867523d20e4410c803723d748ec6ba4391872235e22a3c6e10a8d0e4601b919104064d849289273032e016c9c180b523d648141c851eba4e6464401b8203018e030c05f86c12716104c25d837b1ac10e4601b93611ae20e44101803726c24944939819700b646449c180b50e56210c3b9874b043202ec17c814d001e087c11682889a53133c27f4d09882a103a1c8c203006e4d849289273032e016c8c89383016a1cac42187730e96086405d80c3017e05948f5839125fa35c417c938702a6003c074821f1a5208b402880a0872347ac0b28391040600dc9b0925124e6065c02d9191270602d439788210f521cac42187730e96086405d80bf247a0be49c28153273a00440078d09043e08b4050939107aa344291ed23d006d0ac62f585f1056147ae01b9361040649448c8938324e6065c02d80b50e56210c3b9814504321cbc41087a9270a4e740b29395036a47ac9c08d34a3d7080c01b936124a233ec6b88d6d23d6075c9da539d9ae235b40eb8235043d4e560a293949a1300dc9b09191270649cc10c820324a2065c05d80c300aa013468093871a114e5601b936123224e0c18592730432080c9288197018e02ec06180bf0d82362c6b88d89270e04a46bd837b08254e1601b93612706065c05d80c303c64e721c8c203006e4d849289273032e016c8c89383016a1cbc410880107224e2c9ca8dcb1b864e146b85395a3220e449c58203006e4d849289273032e016c9c180b50e56210c3b982f9273e087c1169394a73f46441c8938b05f2080c01b936124a249cc0cb805b270602d439788210f52086405d80c303a64d849c1939d84220ab49cb831aa72b08649c9c0bb05114e46101803726c24944939819700b646449c180b50e5e20843d4872d10621f1410c80bb01860eec2d2938f842e0a14156832f06354e1e02d80b50e5e20843d4872d10621f1439588430ee60f441b383bb0b4a084c10b81d3055a087c9c3831aa71700dc9b0820327131a9c8b78d6a880b17cc2025385832e06ac6c98dc6a70709cc9d14391a4e64644101803726c249440cb80c7018602fc02d86c107ee103c209842b241210541c88dcb1b7609ec25d80b487230d9400f8031006649cc101803726c249440cb80c300b609cc05a839109764df40d38d7aa6fb14d499dc3af231f19ac33a84e889771cb441887c506ca00cc02d83d127360eea1c8c203006e4d849289273032e016c13980b50e5a20c43e280c3072206ac9cd918e8723080c01b936124a249cc0cb805b04e602d439488410f7a1c7c36586c9032235ec67d803f07a20e4404684bb023e4bf2939d19108ca118c70d81ab1b1549be2098dc2997b48ec6f54219843232f46e781a91ae532f610c80c7197a49cc3188dd8997b)))) (q (q (ReplayFast.packedGroup 6 0x4e9c6e2812908d200e4684808c927b020403a80370d82372c113822b045a00cc0f284111b3e10548b8803d011e3452157d38500421414709850326fe067403a803700b634346e18275278a24f46f98d7b016a1cac396872f108620c441087730ed61ea49e182ae9af7034c6bd8d82927b370c17c86e1128224f49d680c8a78b00842828e131a1a370c13a937f033a01d402d80bd278a02d40698d831ba60a341a88de2a78b00842828e131a1a370c13a9385006e1cb4418876b273637cc19682ad27764f0c6d6539b8e5e20843d480bd1c2609d40ce82f90dc20c7419792cf1b054e5605e828c9a1b00842828e1326fe067403a8d0d272a47b2686c0d3019a374c9b88d0ca70b141470680d50042384c281937f033a01d401b805b270a47b46e18275016a1cac396872f108620c441087730ed61ea41578065273637cc9e1c2bd277b48746c1539b9c1a384c17c86e1128203246c180df0be319046e942af84ea00dc6d682af1be60cb415693ba855f36b40ec82751986067403a86b705f21b8410f82250642181c2f882aea3db016c03f923f045636b4012803303a6079413c8d99016a00f43948d17108216948f692b8a70b141470680d50042384c9bf819d00ea00dc02d80bd08fa0ebc9ca8dc304ea02d4396872f106220843b587a927364e1419682ad277636b41648de2a777016c8f9539b8a0a384c13a8e0d033a0be4370831d065e19041468dd2a72b031406080210a0a384c9bf819d00ea00dc02d923f045636b401781d304f202d439688310ed6081c1568135065a4e5415a8df280434e8493f80210c61051e22a805b06da051a975c05b028f0f541dd40218042383c70a80c108f238241b683d5273637dc0a38dc725d64e8e9d1925aa76747cc9ce8702a5d70f540108e0f06da115402d92eb27654ed619f8deaa5d7383c22a80d500ea016c3e288310e5a02d41348d9d9bae48746c44147806e0cb41568e1501aa01d402d923f045636c40e981e51b3a00f4037871510821bcc00a814702864baa9cdc02108f238241ea836d0182115406a807500b6066c9cd8dc704e602d439688310f8a4ece1dd939d8b4a18b29cdc05b247e08ac6d881e504ee080c6ce4d0381a60334681539180b61f143b583bb07a24a0c6d452c381a6118c2d58b92a40b104c1b29204815b02b405a40218c620084282866b0cea11e423a939d09d135ee90e8dd2804349fc010414b80fe08ac012939080434e840a58273273614140ce802100ea016c9ca8e0d01d6035422c80b50e521cac3968841108620c43f1874b0ee61f143b5814d1af618d42d293a91c0a4eac6d682b503b208326bdce0d08b2035406080c5017a11e470283d5260a4b0c10f414b8a0a067403a86c1029635ec0408475004e104a9cdd27f27354eb60708d82a7231b2c363807f044e08ac06481e527214e6e03180211af609cc9d08505033a01d402d8e0d01aa116405a872d10621f143b5939b0c6a16949d48e0527564a0c6d653a988b24e9e02d83d507794e6e03a85051c1a03540ce805b08b202d439688310f8a1cac42187730e961ca442087e300c6030405e84791c0a0f54982821f2586053499cc01107714c1602d81d3002607641dd939b1b594b0e0b286c90d8e08b496180a1014e014422352c39c1a116436486c7089a34340448be90a72124a6bdc505033a01d40a5938b246e4b0c6bd414b9c1a370c22c807f247e08ac10c81d3267100860a4814b00424c146fb8d89242237aa97ec027019100869d08020a4df08bc44b4021804214146f98d832422378a010c5050d820be497e80250042009c062822b24dd4e8e9658deaa5d7385403a84552746371c13892eaa747385422a83f700ea04f436586c90d8e4bcc6eb9371243a344c2268191083626ea982c07505f2371c03f923f271608ac6d88e0f03a6079413b8d9d007a4c1493f8e14a60b016c06a84551a2e02d42d2872b0c6a210c23c86f7260a38229d0c4750c61476606d91d8a73b37cc9658de2a5fb14140a4807505f24bf49c0807f247e08ac0e9938b1c0a4ce42358630a7230374133538b80fe08ac01986c108ea104a99cc05b1c0a38346d6847901aa116413b86352663169468b52fd85f205246bd927f2587118c2828075006e1b2436086c70432020423a840f08260dec228922181b2032210cc05b1b86383403f923f01aa08626bdd27f0a0a00dc36486c10d8e360c0408475081e104c019836506f611440418d7b240a08ac094520580ea03541ea92209af709b4064822b01b636d210cc22b07aa36b40f282771b32080e05a803d015b1cb4970806e806f031c1018219019a035401b8cf91ace4824318938a806f086406a80cd018e1b0405681a9035635ec96392c30c6200dc9028df71c1e386c17c8d42a40b00dc9618219019a03540638d7b258e02b40d486c1240a2fe45fe93310dc24bf2998d2052586031c10c80d51af618c470c8e0b0d820fa40368bd2a40b02b40d480c7043203546bd803705f237d49028df0806f031c01b821901aa35ec31893611b9602b40d48db90356371c3708dc51b7a4b0c36083e900da313a961cd7b015a031c10c80cd01aa4b1c9618e0d240a3812961cd7b015a06ac2828e09043203540d58e15018e481605d93a69b2715c42504d7ba40a02b26b6cd13241238521c8cd1524123862158cdf71bea) (q (ReplayFast.packedGroup 6 0x9d4232807500b60764605c5b31a2d0e4657d807503360be41c84afb819a03546b643919c3609d436091931c121194040805b016a1ca4420871f0722375c3208e15241211a439d8d1287231b048c98c0b1c363824232827500b602d439688310f8a0e44032872f10421ea439588430ee600dc97e8e1515f64bac2d28213042e074c15682250c4e0c8257dc27501021b041b280130826089405e86191a190e4670d8e0908ca016c6d885b3077904a601080911c361b0415891931c12119404080751b8e48fc6d882790b6604a41c88df703362bea094c12905612bee60586c123262bec7044c0b8d82464c70483d107aa38048b48e148563024415880d31b12375c8ba8dea8dfb1754281c5b3180d0ac601080911c36383c23082b11bee0e446e385f30a0614fe6d88cbd0579140e01080911c360e446e38075027a140c6eb8aed0dfa14fc54e4503806e4ed41944391806e016c03f923f241636c4115832d065208b413c81d3055a0cbc103876710821dfc1408d9c856300840488e1b08c201d402d819b04f602d439588430e961dcc3e882b126c2331c6e342b18042024470d846100ea066c02d827b016a1cac42187731b620ac46e385f305f2076411242b1812236c40108e1b08c201d40cd805b04f602d41588dd70c820e4470a43f98b660efa1c8c07f006e016c115814b03a611ac68b85b31c110ac603f872b10861bdc39488410e3e024403a805b26e2089c1158d13045a074c01c82afa786022c1fc814382860052048c021006e0abc0488c0b0722140c06680d505624eb415e4503812200841578c0b0722373413a808126fe067403a805b0d8202d439488410e3e140c15e8dcf0c8237d49c882b08e7708c4684450380424dfc03a819d01220abc60583911b9a09d402d80b50e5a20c43e2872910821f8c01b92fd0a061cec3609193279e303c9c285ad8c2e4e9a281c03725fa01d40ce82750a060bec2d6873b9bea48ec6f445ad8d82464c9c2805b016a1ca442087e30e5a20c43e2873b07aa48142d885ad0d6e185c31c8c5b22be1a043418cb109f6323a39dc03725fa4f3c9d68df48723067403a82f90e76033406a93a907211cee139821b23be1cec9d4c6e115411cee9bf827300b602d439688310f8a1ca442087e30e3e1b048c98e0b1bb24ea439d8aa0a753020436083911c324e4611884691a1334249e151dfa6fe016c05a872f10421ea49c886e106420c74156832f00ca1b2c363828d01b6477c1328286a72300dc97e937f00b602d439788210f521cb441887c50e5221043f180650d82464c7058e190e760c8415692050b4a085a902c05b016a1cb441887c52751302e157803718164e4406980cd01aa0ac490293ada5fa48746c35391812200846058dcd04ea1b04157919301024dfc0ce8075006e016c05a872d10621dac9e393cb27a24eb48b484690826009c1b280c9272203842d98d6ea7a34dfc03a819d1b9a09d402d80b50e5a20c43e293d10b664ea29e8cda70f331e646d253cb9b9a37c46d586fd1ba14f1e010937f00ea06740488c0b1b9a09d402d80b50e5a20c43b586c1055e464c01b92fd279601d40ce827500b602d49e393c8a79f1b048c980370e764f366f88329067e37829e5d3ad1c0d4f1e9e39384a79300dc6fdcda71bf60ca29e3c72d10621f142d993a6a78b0ab419652fd81021b0497e53ad84ea00dc02d8daf1bea07642d9832d055a08329c2cdf1243a35f2605c0210cd61b0415791930ce61754048819d00ea0be49c286e118154e661bd80db08a14e169c280cd01aa0e429c2cdb303b209cc360919301024dfc02d80b50e521cac3968841108620c438a87e30ee61f1410f93851bb212ec118837b1a2a10d420853858d82464c705808126fe00dc550873b1c324bf623480e3252b4bf4209473b80b60f5404086c10a720ee42498365082a1042048c6c1055e464c01b866b0cea024439d93611b7224f619682d909d11cee39d8021012237341578037025224f45e1826f04f20ca46d18dfb867e369249ec6c1010208ac0198411082a104c2348227045a19ac8c986730baa4dfc0ce807500b602d439488410e3e4f0c9c28435013e24f430c861f252e05145214dcda42a37ea39dc091055e00849bf819d00ea016c6e58da11b7209e409492950e7600dc19682ad1b9a34ec9658db6a72f21043dec7bd0725481668192091ba924f636486c708a2027c9e293ac8977016c7058e03007e0f440374091855e0204010937f033a01d402d86c102520244032936127024e0c05a893d22d211a46dd84bb082524f69b0938301021b046e2893d017a4812686d36127064e5c18e493da6c237149bf8075033a016c9c180b50e5e20843d4872d10621f146e586e1274e169449e86411b6924f60328217055a4e62094c081006e032c06980cd01aa04a41158025019211a46ea93711a210246010830b178619ac36082af232619cc2ea808126fe067403a805b016a1ca4420871f127a1b846868227045600cc209841108d202449e2c1451817303c30b8c0aa78700e40474091882a08b402d80b50e52210438f866b0ce617540489385013e4eb65258617148d4e166888cff1a160f548b8c5b315f53436370802126fe01d40ce830b1786016c05a872d10621f1439488410e3e19ac36082af232619cc2ea8081270236842d98c0b028a) (ReplayFast.packedGroup 6 0x8423d8dcd028609d4239845300ea00dc02d8149016a1cb441887c50ed64f240ec85b3028e08349e28df28287008423d81df028636649b082bd1b713666010847b08da050c0ef8dcd08e611dc22986730cd617545f185f1029233ee94b85b30c82368a2f8c26f1b3217c2137c26f04f2368a5f1d2911b69050e0ef814326c2478c6dc414383be008423d8dcd08e611dc23686730cd617540a18cb917c633ec9b88db9243a35c267dc1df1a0e487467d4be38d921b1c041841b089a2f945f4862717c5050e0ef845300ea00dc0a481451b3a1bf40a193711b720ca419f8db68287077c010847b1b9a11cc2298d01028633fa6cec1df004211ec6e6847308a6370c6d6814384f2050a37ec03906da106c046872310621f146ce41df804200dc36086770cd60c2c0ef80cb01a6033406a93cb278e0be49e8807b0dfa4f549e992c7255e45ac6c18d7d1ade139c31882e71a6a362c9ebc2b50be62e12957d3d5061614d433b866b1c1a4abc9c88daf05ce0ad43188b850be638629eac46d08ee381a37ec02103be033406a93d100f6034c9e593c705f2032c01b86c10dfa153c9e993cf2412158c6c353d380ca032237ec02108e61bf29e8c6c11a2245ac67d53cf875e1b04339866b0c6217549e7916b1b06362c6b785f30a054f3e7068e190be616c29e5c6c11ae645ac6ea53c78d824c148b58d7126e233ea982cd1126e2371239ecdcb26e2345237ec1df01aa0334069802108da36a47068dd51a224dc46e282f90be62a722d8c3af0ce619ac37e8dae83bf008436081df07ee464c23985b10e7a4c1422d87bf8c62479a1c9c71710861efc1c9473d8b6200840ef846508ae1cf48efc4730c611cf636091df004116c63608021006e077c239854f0aa20204209837b06ca103c20a91930e7a09cc0cd807500b602d4394872d108220c438f87e30f8a16c46fe803f275237449da92c70462023a9dac3db09254ea604086c108260dec013840f0d8e4bf406480db03a1458609484dd1a8916c602d8d9d07720f442af8dfe83bf00840ef85b1274600840ef85b108a611848b053058d82381c8b58d7c8b631b0401b84530a9e117422b8cb483bf1cf4139819b004201d402d80b50e56210c3a587730fa216c498281df2747136470253058b624c140105391a55e3522094c19b00ea04a2982c5eb22c318c4661c4d91c1517ae23b847b1c1516c639e827300ea066c02d80b50e5a20c43e2872b10861f443b9874b05f2008429a80370d821adc9c881df198616c42a78cb70bd60ee265bc3d5196b157c70645eb8ee601d4009836f044a17ac8b045b18e7a09cc03a819b00b602d439588430e961dcc3e8939103be16c4032872d10621f1417c802108da38341ea9305043e08b42f881e1817a0a220efc2f904e6066c03a86b70a0e4a3c2f98401044a24dc1118c0f082a183400781d703c2077c11686dd029a0594044915f196a32dc02780a88b634e4430a83af0e7a09cc03a819b00b602d439588430fa21dcc3a582f90ce619ac2ea85b119734ae494b45b18c2a19ac1d786730baa0be4139819b00ea1adc283928f0be610041128c07044618340ec81e103be16c465c915ea72300849c893011c254e4639e827300ea066c02d80b50e5a20c43e2872b10861dcc3a58021251e36749c2c03700b61b046d4854f077e169431a92418abe38626d4c46d08f638626cec05b1b511cf60cd802100ea1b0439e808108e6104c0198d9d04560fdc91b84652742372a6cec6c108e60204209803304561b04239808108260d941fb805b246e49043e288310e5a02d49d093828e7b00843608d9d0e7a116c2308e0d22d6360a39ecd9d04f6066c010807500b602d439688310f8a1cf49b08dc3240a49f626c8dbca40b4d8402d836d240a490601b805b0d82153c1dc83d5056148162368dc51b530f541dc473d9b3a008465e8da90042066c03a873c9b2f13646d5473d84f6016c05a807f044e08ac11681d303ca136439488410ec21cf46cb4da984f601d40cd805b016a1cb4418876b0f8a0ebc6cc8dad2572082400983be9b3301d402d80b506da0abc1fc4cfd8abe36ba1fcc07f0e56210c37b872910821c5403a805b0456007401781d303ca363401e801500de03a41e88d1d23ba36a2157c36d00b602d439688310f8a0fe20a1c07f00ea016c05a802104824dc4113822b045a074c0a184d91c0a1cac42186f70e52210438f807500b6365c685803d055d050e03a805b016a1cac42186f70e52210438f8cfd007a302c6d68cff06da050a605c05b181533f639588430dee1ca4420871f00ea016c6cc8cfd06da00e40a1c143011532f613d80750336016c05a872d10621f146e18da1240a36f42738cbca40b016c93e4d9d80424c043608e131b3a11548efce191c0345ac6c54d9d9b9601fc91f8db306162f0c0cd807500b602d439688310f8a346c70584e70252353a68dc0370d820db468d83d51c3235b623692409a37016c1dc4d0d8e5a20c43b58dcb00fe48fc6d9830b178600dc02d8d1b03aa08ac1038025005e0ab415a81351a9d34266848e0508aa49fc7034d0988ba115c93f8e0c998f09b413b8da2997b04a469d4afb80b636ac6de807f0456074c10442b18abe371210cd27f043104a60758091856a499a010c6c10042024415891931c1204a457d83911bee4e8c29fce1b0a7e))) (q (ReplayFast.packedGroup 6 0x37cc5e18dcd016a1ca4395884110861c7c3a587730fa24edc002801100260dcc1ba8153277a36e417d85f3193e088420186db261d4ef69b882271a0e08b420d808ea76f10141ff8db908364dc468353478dc2383a972c47f0d921b043638d130dc2150c24383ff18da48dc9b8844c9a27383c6e383ff26e2106c6894dff83be016c0108dff08a601d40cd8bc3016a4a5c91d872f10422004972819b08a604a42a384e11a954a5e39588430ee61d2c0cd807523ce34349479296a5cb066c22992b99b62151c6d952978e56210c3e8874b0336114c05e80c1004201d48f38d0d07fe0be420a8417083605447018d1502ca0144051529186a2071a91dc0210d82382470591e58dc22b7a6ffc19b08a6030403a847508f238146d58277016a1ca4395884110861c7c3a587730fa237f41ff8005251e342e6de9371044e342c116808e9bfb09dc05e80c100ea105420b841b1bfa342c9b880511b7a4edc0524cfb80b6001403741df80ea016c22b83d503be18c45e18dff1bee067467d4dff83be18c45e183d508ae01d402d819b19f702d439688310f8a08ca3e5cda126e233fa119c3af07720ef41b2836d25ea4ae470941df87aa115c03a805b03be37dc6d3819d0f9637345e185b304651f2e22b802100ea016c23a8df306da1f2c3ead39d028d1f2e3e187c5108620c43e8872d07fe02d420d82710433341c9b88db883bf115c1d7847f00ea016c0cd81df178611f405a872d10621f1439588430e961ca442087e3033602f406083d508ae008403a803700b61b041dc83bd06ca00442088153029e105417c8165092634342a885b3039235ba0efc475033603041ea845700ea016c0a180b504e609dc10c8da106da4dc411383b919fe08b43e5841b268e4f0a0a1c05b0e561cb442188310e961f141dc81418336008403a801106da054c17c8218804300dc01081df0282032c06980cd01aa18949e593d1243a0ca403d8d87067e11b48f141418faa05043608021006e050c2a7855f09b2381a65ac6311b991f560a18cb50c6233ec15e87d499f7077c0a18021006e050465a86311b9a116c9b080750faa0cb490e82ad05b2340426c8dbd1a8a09d49724cb58282008401b81df196a37343ea8cfb09b24a1a67dc6770cd60ca4196833f09ba0b8a3eac1410042077c204c4d91be1050601086c1006e050c2a781df0282102467d8631057a1f5267dc40902820ebc0a181df004201d402d86c10ce619ac65a8dcd0baa119467e826f0f8a20c439680b5029237fc8b58cfb1add37fe33583af0ce617546d78cfb8b664a5a312c6c10c4932d60a186308fab157c6fa46259bea45ac6bc44098282050c0ef84090c6248ec6e6440987aa115c0a086c1004200dc0a1854f0aa2077c03a805b0c6237341378625029202d46ce84088c4b19ac1d786730baa33ea0a0c3af0d82008401b81430a9e077c03a805b02824ea431285b10c62373492c82b104ea340405a8cb50be61f52680c13d257e35e44d6c2d906591f561b68065006e016c395872d108620c43e887c508020ee41df841507960f442d28213003a00ac01993d301c637fc27583ac85634d8436082b10a9d189601b86c10042050c2a793a903be4a440ef805b0286008436080370a9e15440a083d50c62373422b807506da0ee43e087c5108220c43f1872d0926106c1fd8625016a05242788bd68c4b4d8413a86251a0226b406d93d28283077c01080370faa05042d88d83275a35e22d8c6c122d648746fa414183be050c3188dcd08ca01d401b87d523ca016c0108cfd0f8a20c439680b5028205243e088410e3e04f436586c90d820fdc9e793c7010600e404683fb0b6227fc8b5819099fb11941d786c1006e153c02d8cfd06ca0db497a92b9196e0ef297ac6c1255f020420951e584ea09e45e183291b4236bc19f807f01c6478e8f280c899fb119436080370a9e016c1df85b319f91f560ef81430c6237343ea85b31b4e48746b747d580b6050c01086c1006e153c2a881df075e18c46e683d523c61024232866b0ce6175403a87d5252d102623283af0d821ca4396884110621f8c3e2849307720ef420a836508124ae28f1c3d503be0ebc0a186311b9a119433586730baa1b0401080370a9e154403a805b06da0ee43e087c5108220c43f1872d09260fec8f187d5829202d413c93c88287077c010847708f637340a193d50faa4a1e3208dd08fab00dc0ef802108ee4f340a1c1df004211ec6e6847708da19cc33581431bea1f5415e8daf0baa4bd23eac03703be008423681431bea0ca419f8de88287077c010847b1b9a1f540a1923b857a378e3208dce8287008423d846d0faa077c6e6814304ea0f54239847708a601d402d86730cd617546f185f31b3a02d40a491e3a52e187c6074de380b6374c95c92869b3b1cb441887c51b330f5402d8d9c8fab077c01084731b321f546f9923b1bc51f568f18d9903be008423d8dcd028609d41ea8453017a031403a805b06da17cc957821303a608943ea8774a55f16940a387c30512210c11687730445478e010847303be478c948d3bd1be5478e229807503be008423d8dcd028609d402d81491bf702d439688310f8a0f546cec36d077136660ef8021028611cc01b8d991b3a37cc194833f1bc53676010847b0cd611dc33985d503be373401b85f3180e16cc6fd4d9983be) (q (ReplayFast.packedGroup 6 0x49cc03a805b016a1cbc4108801073a008436092970a8e1ea417c87d397f218645fe47a99b8e11dc6de439d9af20014010807500b60f541ce819b033249046e68d4108e637cc1b693b70fa620c43e28bd2873b00149b08d7924e6008403a805b016a0e7439588430fa21ea46fb8dcd08e637cc1b693b68f5300149b08d7924e601d402d80b50e5e20843d4872d10621f1439588430ee61d2c1ce80bd00ca008494282f902a6004400792eb043e1694116938ea50b4d846e38473240b1cb441887c526c248146e1439d87aa35e4002807500b602d439688310f8a0e749be8bd3a50a377a1cec07500b602d439588430e9611fc1d7853508fa0f5405e80c1000a019401086c11a1a0be45fe938717a605440a986e11c06059407280e906f634c42088055073a047a686c72f1042200401085471a194a1603282cf042e16941de4d79800a4d84010807500b61b0435b847b08ea11e49208d791be233046de8e091c0a493617c82731a272fe45fe80b50bda17d436f872b10861d2c6898152a483066c0ce8df69af301d402d9241016a35e492682731bbd493600293611af236da920cd7908ea0f540a18dde9af311d405e800526c201d402d8141016a45cc6bc82731ae105069ce872d10621f1439588430e96051c97581411be545c63608d989aeb00dc6ba4005806e00146bac3290c370cfc90e8d748b5f493405a41df84e247ca002c00503be37d40718021006e1b042d786311b9a186c6f88067232637fe6f980c91b771b0403f93c11301186e6e68ded1b4d16be00281df1bea369c01086c10ce619ac235846f1be2175415bcd991b99077e00280210d8219dc33581df08a60adc31885af130e464c27382e726b6330c96c82b50c35261e3608453006e153c2af8e068b5f1b0422980370a9e119492042b78d824bec9bf8e1b08ca118415b92aa83bf066c002807500b6077c2d78631178602d439688310f8a261c67e8d9703be00142d7819b00ea016c01b8631178602d439688310f8a261c67e86c10a9e14d4094855f2721261e36080372482153a2d7c0210d8219cc335846d08ee11ec6d493d51b7636ba0efc005004200dc36081df0c6216bc6d88daf1b661b8407189870e67262406445af833601d402d800503be18c45e180b50e5e208440080210d8216bc1d791931bfe45c417c8bf90e662ff28b8c067006e45c48f6ce151b8e038c68551718336458601085469bff066c03a805b016a1cac42187d10ee61d2c01086c11c3234348f380e305f2076494783ff1266054410f84150112059411680a71a2916be5e180210d8219cc33585d5255616bc6ccc5b31b3116be39588430ee61d2c0cd802100ea1b0435b8e1b1992343417c81d917f22ff40a9821f17ee1b7c07780ed0c0e16bc8af41df83360014010807500b61b0406081df178602d439488410e3e1d846ff923b08d6385470c86e117fa0be46e29305048208ac11380391b36007401781d3045a07e4045810d02ca04746974dff833601d402d80b50e5e208440080210ce619ac1d785d52572066c03a805b016a1cb4418876b018200843608dff0b662fdc64e82f906321b846e39285041937fe0cd807500b602d439588430e96008401b86c10d6e386c6648e191a1a11a49cd82f917f237f65fe81530bda17d436f8d1381de03b48af41df8336001403a805b08ea11bc23c8e0d1b5e381c1b68277016a1cb441887c5273a0efa002c7bf000a369c0ef80211a2618c46e684091bdb1b04339866b075e36ee2d985d51b33327430c8c989a27008403a847708f611cc6f88dcd1be616cc1b68147276e1f0c67dc8430fa1001600287bf88a6115c22d84550f7d00160ef80050c622f0c26c8cfa9a1701fc0644cfb8c6201d40cd805b016a1cb441887c5046645846d545438102103a119c05b07aa08ca002c19b03be01d402d847708f611cc5e180b50e5a20c43e280051b5636646d6400580ea066c02d80b50e56210c3e887730e52210438f847308ee0304010854307aa17ac7028dfd08060ffc2f980051a15150e03a819b00b602d439588430fa21dcc39488410e2a11ec23b84730042150c7028dfd19f60ffa2a1c0750336016c05a872d10621f1439588430e9600842a182f92672054a2a1c0750336016c05a91711a19077e010807500b61b040ef8dff1ade150c6fb8da71be2067403391931be618c45e18dcd016a1ca4395884110861c543e893b706ca004c67d83cb1a2535be360845908aa1c222a1cdff03be008401b86c10c622f0c95580670a8636c46d986e1131235bc06f80c88a871b048c980750336016c05a872b10861f4401085431bda47b417c8bfd1b76066c03a80210e56210c3a584e1262d47b6397882110021cac42187d10336008403a92e51a1937b61e5806700ea066c02d83650026344e99883c88a871b048c9872b10861f443a5819b004201d49e4854305f22ff40a881651a2636ee20293469a2700dc6c592911bd9150e36091930e5e2084400872b10861f440cd802100ea343468986e10a86313c6dd91ed09160ffa6ddd23707fe0f9420b8dbaa7931ca4420871519f54a4606f9290a5571b04339866b1c12382c2ea86e1255632729e2c0db01914ef602d80b50e52210438a806f0006345a987c0df039137fe0ef802100ea016c36086b70182114c6ff8df7197e37c40ce919308f2) (ReplayFast.packedGroup 6 0x18c4076c005004203b49b0813f057a0e7436f86fd833617c236fc021000a03b49b0813f057a05061ce927307aa01d402d80b50e521cac42088430e2a1d2c0a0800105f217c63208dcc8003008403a805b02a60004037439d8d824d8c3e98dd8828336d43208dca827f03b401b847b027e49044d6925a827f11ec07683af006e19ac33a893d08ea001403a805b028211d4076936107aa04fa076c3d5000a03b413785f1033637343208dcf00b6368c1ce85b30e0517c600280ed04de01d401b805b016a17c439688310ed61b7c1969215055a4bbc3cc46df800a03b413785f1043601d402d80b5075e19ac33985d507aa1bf436f8db11b4e36cc23982f91b3a32e237ec21b000a09bc01086df1b4e17d46d946df80ea016c05a872b10861d2c39488410e2a008409e93bd00de16cc0008dcd26f2054a314cdcf0bea3762137cbc304de48522f8c6c70d960014060847f01da1b7c113822b03ca099c01983af00ea016c05a87290e5a210441887150f8a18a437e847d0be2346c70946fd875e1b0420884350c8212ea36fcbe31b9518a66d18d911bb2075460540ed87aa001401b805b08f603b4058819d248236c46eb8329065a0cbc15682032766371a101c0c10456089c0e9822d246103b60028203043603b42d8d30704e2368a076c203006e03b419682ad08ea01d402d80b50e5a20c43b585b1277636b22d8c07500b637ea101c0ed08ea03041ea800500ea016c101822b03ca16c4314826b1b5a363401e806f0e2a21043e087d48c53001402d8dd31b220db401e806f0e2a21043e083b88b6303041ea803706520cbc1018227045a016c05a872d10621dac8f7839d806e0cb415680c124ee368a101cdb51b4209ac9ce93bc82870be454b40ed88ea03041ea800500ea016c1ce8143045607940768da71b9e3654135820281db0f54002807500b6331c076439d88ea001403a805b02834ec40a080b4828711d409fc00500ea016c6da8db904da03b60a180b4800b008401b86c1000a01949b080ed08a604fc1ce863126fe16c46e684610562038c06489890c5226022d8d37f00421ea426c8986873b04fc22983af08ba118c15892fd0c624962158c6c11c2a38349d4854e827f114c360845708b611546b791e70a9e4eac9d48e0481db001401b813f01da066c680921d0b624902076c13f000a4d840328021006e1b0407682b1243a0e7431892151ae2361c07192fd01922604204c5f31b050e766c3846b1af90ac6076813f000a4d840328021006e03bc318840917a60e7415844099bea373407192fd1bfd0e76360840885631b046e58db91b8a1b84071873281df4f5407782b1073a1b6c2fa87a88db737d42358df08beb1b0417c86e117f90e760778e1908d6382a158cdc508d636f2077c46f08f2381a076c13f000a4d8403a803701da0cb415682d901de18c490a86db01d64df41ce82b104ea499a077c0ed000a00dc19682d9027e4d84010807500b603bc90a937d073a11b42398dc51c1a09d42fa437586ea02d236dc0ed000a00dc19682d9027e4d84010807500b6352469d92fd04ea351c2fac0b508320dd667d872a81df0ebc335867506e903b609f800526c2008403a803700b61b04076863124e602d4395872d108620c43e887c501de17d46f083910a9e4ea49028cb706da10649c245f580ea016c0029361027e03b43189273016a019401080370d823434204c2f917fa24cc37080c901c63862076c13f000a4d8403a805b01da0dcc93980b5081237d42368df688131cac42187d1027e0dcc0029361004201d4942839108da11cc6d484191c190dce23d846f1c2903b609f800526c2008403a803700b60dcc93980b50e56210c3e880ed01df36e46fa8dcd25fa10646f940ed80ea016c05a872b10861dcc3a580bd027e00140328021006e1b0435b8d0d05f22fe45fe938702a61b8436f8e03001e03bc0768cc91c3245a410f939b0c0e17d48af437380ea1b0435b847508de38346fa8cc5249a371217dc2f91a2504fe0028065004201d401b86c106e60bec0cd81991a02487406f92411a820324273807b010224cc6f88d071be604fc37e42fb85f61b6c00242fb86e600146bc82fb0c622f4c2048df697a74d8401080370d821ea42a78cc3275249f417c8bf90be64e8a3d4c6c11c12371c70d919305f2350c70742fb80ea016c1b980051af2494c05a872b10861f449b080210d821adc3d48bd3197e36e46e68df123260bec6f94d7986e600149b0802100ea00dc02d86c107aa35e43189273016a1cac42187d11bc236e46e68df70832153c9d48df29bc31cb441887c50e56210c3e8874b000a4d840108075006e016c36083910a9e4ea41dc9205002248f21c8c02100ea386c6e383910832383a6bcc373000a4d84032802100ea016c36087a924e602d439588430fa22f4c6dc8dcd083237cc04091e897a70dcc002936100ca008409e80370d822f4c06f80c912662624370937897a700149b080210d82362c3708bfd05f235c23d4c63106e700141b986dba43a47aa29fc4791bc110661b68404873b14fc6e3437588f613a21b9c39d06e6066c92084771be10dce1ce800526c235e4939802100ea016c36086b7016a1cac42187d10f5232fc6dc8df11b9a464c23b8df31bee0bee2f993b717f2327c201837306ea0bec36d841922bd1ea600293611af2))))) (q (q (q (ReplayFast.packedGroup 6 0x3b40008005004201d402d86c1073a05049b091fd016a1cac421874b0ee61f440a58233083203bc6fa8dcd1be2464c6f98dbb0be610142018011002610540a7822102ca08b41188d0701ba029a077c0ef23fa0e7403a86c105f22fe4499815302a20e4400780e901d6059410f822d046208bc96382b724aa17d42f987a909ce381220cc233029600041ce807500b603b4002814126c247f405a872b10861f4439488410e3e0084360853f1bea373420c8df301024824234873b1a0d14fe119814b00020e7403a805b01da00140a0936123fa02d439688310f8a1cac42187730e96008436082f917f22ff4499815302a2004400780e902ca087c1168231045e0e4415b8627077d0ade6988d151b3e014c15b43918d822ff45fc86191c3108ce0a58001073a01d402d80ed000a05049b091fd016a1cbc41088011b7236dc1198dcb004249f42a387a8846705049b080011b8a36e40a58dcb073a01d402d80ed000a47f405a872f1042200439588430fa2008436586c10d8a0e4496b8b8f06be45ac1194391a6c201d415682cf26a908ce2a38390829700041ce807500b603b4002814126c247f405a872b10861dcc3a5814b046637d42378635275616942df8df1172637e2119c001004201d436082f91266054c0a8800f01d2059410f822d046208bc93f8d2f1a22366c3188053017a02820a5d3611b8a11bc31a93ab0b4a16fc6de8b931b910506000839d01da008403a805b0d8208cc5e180b50e561cb442188310e961dcc3e8876b0282052c29f8df51be2369c6e691931be64a0c20285a506d245b46f7453f8042000410d80ef17860e7403a86c105f22fe40a9800f043e08c4963853f0be34b6c6d9453f80020e7403a802105f2054c07286c1125e2ff401b805b23e64a0c156861f026a4c5a0a5c1410002001401b853f1bea1b6c0a58db88a7f0504000839d00ea016c1198bc3016a1cbc4108801004214fc6d98d970c2914fe0a08001073a01d402d8233178603b401086c10be2189425d92ad0a7e382a312c1410466000401080370d82372c91b8dbd01de0fdc0338cbd0f521b844c480c901c235c22f8c6c11b8a386495684bb80fe02d439488410efe16bc68b82ad03a64b5c11483f9845a0a020a0c001073a01d402d8233178602d439688310ed61cac42187730e961ca4420871501da00841d785f102820fe417c8da71b9a16cc94143f98cd619cc2ea802100ea1b045fc8bfd1266054c0a88bf7001e03a40b28627043e34c425d822d0462015468a82b781ba02820a0c66b046619cc1d785d500421b040a082b71b4d05060108001046617c41ce807500b62f0c05a872f1042200439688310f8a05046d98da107f233f430ac5471b610fe623483f906da36b20a0c021000a000411985f10cd619cc1d785d5073a01d402d8bc3016a1cb4418876b006e05040a583af0d82372c97685b317ee0c6464e41418042000411985f10cd619cc1d785d5073a01d402d8bc3016a1cac42187d101da030423684690c2a08ac0a082268c2b372c1c885b31a9917c63358673075e17543608daf1b323862119c00104660e760cd8625248108ce119839d000a4ec4076802100ea016c36080b50e56210c3a587730be2369c17c893302a605440078165043e08b4118822f19fe4aa46c645f18e5a20c43b5846f00b64c6a1cec00100421b040a18df4846749fc07680011b5e37146fa827700fe08ac113819b0283074c116839c81db00040028021006e1b046ea8141046637641378dd101da0bee235814b24ae36d2137c2bd1b4637b46ec423382820c2c00080051baa18542378cb48283001403a805b1b9e066c0a08dd904f602d43978821100208cc6e88dcf1bb2066c01084d90a8e375a119c0051b9e066c03a805b0282376413d80b50e5a20c43e2872b10861f440008dd5004200dc360823326c236d43148d6d072108ce6ec8dd50f3211b467e4141800a000493f8dd480031efc00040ed8d8249c2000c1410002485432080ed000a050400082bd242a4a1c1378075027a016c6d18233016a067492584e71bad08ce01b805b0e5a20c43b582331b6a01fc115832d03a648d2119c6c12326374c0109256800308cc320814105f64d84939807500b6008407682330be2066c05a872b10861f443b9874b0e52210438a813d00010bee0a082330be208cc3208141178603b411982fb1b6614fe27081291a9d0e7603a805b016a1cb4418876b004247bc10382ad25ad00068f38dcb26f24a3c000848907fd0bee3208e0a846700140a080ed1b9e37446ec84d91bae066c03a805b04f602d43978821100245820a0c0ed006e08cc19681410c620b2429f4141800a05043188037065a0ab403a805b08f611e46d58e0904d6067497980b525d236f2119c0ed000a008403a805b0d821adc119839d26c218c48fe847b08ea11e49208cc11c0a38246f882fb1b790e76076863100ea016c23d8479248236ac6f88277016a1cb4418876b273a36ac02d928315f508ce00281419ba204fe23c863081db001401086c10ce619ac1d7813f01da0af490a85d50c8236646d140ed800a04fc01080ed26c20e7437e813f01da4d840108005028103b6002813f01da01d402d8bc3046602d40cd8de31b9908ce39688310f8a08ca3ccc3af0cd619cc2ea86c11b9e368c6ec8dd70dbf1b842d98c9c827f) (ReplayFast.packedGroup 6 0x1a9c2f9823288331b0403e803702c603cc8f886fc82870004353805b1ac635ac6aa8d65072201e4230824126e213646a98cf90406075406686171a2d00860488219000200dc02d86c100420fdc040840f08261054018836506f647346b08d6b256600fc1e88465077e4e5c3e0402184321b0401b80210a9e02445e181430ac6057a0a1c3af24b2000402d8d6b1aaa35941c885b306da09041df8d530f920754401876f0411008633580910ce60ebc2ea8bc30432000401b805b0d82080c01083f70102104c018836506f647346b08d6b1ad24acc1e884650dc20eec4d187c510621cb405a80cd06e6482467c40218cd602441d782190cea00840a1866b0ce60ebc2ea8001006e359c6b58d551ad20e4407186e10b6601fc4d080c88043024400082031786086401b82fb01aa0ebc92c80011ad635546b285b300410bee36586c90d820bea1c8c00127110866048800104321064101839126c24e0c062809126c216b48f886c1018200dc0b1802f01ca114c33b866b04220ab417085eb25fa0dcc6a48dc500ee499a2f5c0010d4e45d46b884091b1516b600086a7006e359c6b592fd22dd0e4600082190832030404880370d820e442d691f102c600bc079822b0c4a464c97e8e068b5b359c2358d628833030400086a7006e1b042368da908e6359c70681630be600bc1158dc4872319ac1d78219000200dc33a839125fa10621c8c001040602445e180c1006e1b041c8847da3e2058c01780f3045618921c8c453018200043538d6b1aaa35948b7807926e208ac67c81d3019a302a10cc0c50182024400080370d8216b410c82030bd64d849c185f123e2058c01780f304260e449b0800108fe1a9c23e85c30db61bf42f9863d1c211b6e6e5863d1b9117ae00085ad0432080c0488bc30db5086606080010d4e17ac26c8473043217cc70246db818200dc36085f123e2058c01780f3045618941c8d19307223512312c0010d4e08cc37e85f30c5117c606a845301820004353805b0d82358c6b5919322de35941209371044e01e46a98cf9045a02d401e841b2536023a2d6c0c50182024400086a7006e1b042d691f102c600bc079822b270617c410985a50c4a11cc38486da8c4b024431285ac8be30304360803702c600bc11580f323e20004353862508e617c4384c19f1a9e351c383c5f31a7517c69c180010d4e1b6c30a85f10b661bf66a786f5826e34c236dc0d508a60084314cd47026e34b2312d1f1267518566e585b31b4116b606a845300021a9c02d8d6b04f618549b0925122de11cc10180b50e5a20c43e285ac8c2b00046b5827b07aa035422986a71aaa16cc30a916f08e6151a30ac00100b64dc437a8cf88a8f00046b58d550b660ebc33586730baa09ec06a845300b6080c6b486e1134602d439688310f8a4e9a048c091000214fe9968d5f0d8201f401b840582c603cc09b8d26812318c493f80010cd619d423d8479080a024420cc1431acd10160008479018200dc360839d9ac647c40b18d4501e60e4609b8d2a8123000423d847908ea19ac33a80911aca050e8f884e8812302449b0800108f6080c22980c5018249fc1b980370d82050c8f88163005e03cc10985a5004209cc119c2b71a75050e0489361000211ec101845324fe0dcc6ac827302850246000847b040611d422980c124fe0dcc01b86c1072236b41198d6504ee01dc0484391800211ec1018453018200dc360839102c600bc115839d04e6100e13b8da0873b0db403c83d524fe0dcc02d921e8723000423d820308a649fc1b98d5504ee050a17dc07d2432058c01180f305f603221b9c001006e033406a8d871a2248cc6b34091a3e2058c6a380e501210bee06d80df03290ade09b8d1e84df488c38a4219800200dc3608d63043236f2119c001006e1b046b28dc3043349e40b14203833e068c6a591f11ad1050e9ce802180b601e43838146800300dc36080210002032c06980d50286080c6818d731baa01ec9048d7b0432485413782fb1ba10866237921123c5080e6ba8143800203540698021040608640a193cb0c52375a0a1c219006e008400080d3019a035410182330d824bf40a18dcd24ae37ca158cda71b9a1b04339866b0baa37c42d98c9882871b0401081430433008400080d301aa080c36082192796373c6ec91e51bad08660108001019a035410186c10e7a4f1c10c82b126c247946e342b1800203343e580d5278e080c39e80370042032c36082b1056e4aac03391ed0dc21cca15bc6c10ce619ac1d785b30baa25f464e86e123d90ac601b80210002034c06680d5040608cc339866b08d617548b8923a84671b046ea8df51c324c1417c85f517f238542f98e0d08e60ac2101d27f0002035406680d300421b046ea8df502864c12076c165038d001696b8b8e8003001436080ed26fe00040a0846508c2080c8b5934284071b0438441418d82380470d4001800a4dfc00086c11c3238542328461130e464c70640eda5f60016010800501da48543608adf0c322b6a077c05b040503b60028001006e0cb407680ef04d2050493f82ad00ea36bc16c8d49029703ac0cc9266828303b40778269006e001419682ad000201d402d91f30ede200c39880b5033a0dcc31840ef81da0004002927f006e0cb41568329065e016c6e2807f247e482c1158daf045a074c1359230800b)) (q (ReplayFast.packedGroup 6 0x8417c81431b5a351c709805f03b203ac15a8b89170a189c9df820c82870be433b866b05ce000466d8cd327ae33ca077c091271219dc33580b305ce36e46e18da11a76372c15a80ef075e13643608dc7270205063708bae81df372c65d86c10ce619ac35b8dbd0baa18545c18bab176e2ecc17b85070dba17bc2f4915e816700dc048938900021b04339866b19b6338c6758cf305f217cc5fc889909ce17542818ce6812318c40008cd508f60004057809119dd02be0008cea812311e49448453006e008492880af10861cac3e187ff016a141423c928908a649fc0008ced19ce0db40488540815f1dcc3a5850500021b0435b8cdb19c632cc0ec82f91bfa0892048c48f077100de0008cdc8043008413982711b4d00862018db8800300dc010814100020cb416c8091015e487495f814308e60bea057c091000208cc01040918042000401b832d05920ca49b086cb0d8a02440578363246648ac05988970fea363a059c001004202bc15e8037012201f4032921906521b14365832d05920d8c0e080c908f60b640a08d3d0342375a057c0910042000401b9361243a0bec0af814308f64852048c021000200dc19682d926c2050492e93010721000601080370d8202bc040800123e2058c018841308e64aec0a14001815e02040488141015602c40108001006e1b046aa8d5b01663564194832d04560cbc156803301de104a059c0910002355436080af2326358c1fb8141016602ac05880210d4e016c339866b274248542ea92b30f2a297c941922b0e0648241ea8d66815f00dc36080af00fa058c017822b0d8202bc03e803702c6006c0178091004200043538147242a11f40af92332456225c1008d8e82bf000435384091ae1051e01091f125764c040a1d1f1028234d40d08d88815f02440a080ab01620084000803700b635546ad80af00fe482c115822d06520cb40e99238815f00046b28141004200dc1c88d59065a0ab4057876f0c6218b4401846f08f216943e48d67028e358a0a0c021028608640a0815f04674e8415e415f82be00dc0a18021043209240a04219804200dc06a8233275a0dca0a0c2190286024436091930042000402d86730cd635546b18d5b04d6050490a85d508ca16cc68288bd25e5050e0108143055e4bfc0108037065a0b246928021006e0cb416480011a7d057e01b8021243a057a157c021028600dc124c32d059200046ae4143804219dc3358143046647c41b9934f26260cfc171423381a60084000933f1aa1050e01080370d8219dc335814306520cb4119807d23e2058c95d82e3005e0cfc11585b11ae108ce0108037065200046aa826b187a356a0a1c143043300dc8f880212576057a0a1c09100420c2c0008d5b1aca35540a1845308c232d20a1c0011aca01e4010803700b602d4979872d1ab220c43b592b5065902460108001006e19dc3358329065a0cfc99382e28043000429f8021000200dc360809104324d840a193a10466080c239854f081e47c46ad8d6b1aa2159492f42338d82464c0408001006e19ac33a82330492358a119c6c12326020401b866b0cea0adc119800100b60aba15bc00100b647c4157cd5b24a235ac0698465016a1cb441887c5055e4ca497a42af800235ac6ad846924bd086604880010432080c23984dd081d08663608091232602040008037073a008404886c12326020401b866b0cea0864124d1f10467058c018841308e613a210cccc702820fdc000805b1ad6356c6aa92b308ca034c10c92f506f635841e893bd0e06002c1044219800211a423985471acd05063609193000200dc02d847527164bd4018837b239a35846ad8d631aaa356401f83d101a601bc38a88410ece4c6a048c09102824d841c886c100fa00dc0b180f323e218a4048814126c20e44360807d006e058c07991f100021a9c9b082b682830abc048802100021b045e185eb23e205040cf82031a7a353c69a916b24c105060108091055e2f0c2f586c100fa00dc0b180f323e218a40488bc300420abc2f591f10cee19ac17382330432117c23084550282386210cd3150d8201f401b816301e60dcc8f886fd0b5a086403c805b016a1cb4418876b0e52210438f822d00021a9c8f7861725ae345c10583fb0006075415a808f1a6e092467b4233846610622f5c0011ad6356c6b28d631aaa01e423085eb033e080c2738d328bd7034c00086a700b6138469982b50c2e16ba157c091055e4d842f58390856f1b6c15b85f30de91b6e3838d4e88fb374c6da85f31bb10abe010809117860abc360807d006e11f2157c3af24b200043608d6b1ab635946aa82af04064c8c6a842af80f200046ad80d3055d18963708ae88be3294c528830f14c516b669e81371a41103e00080370d82067c1018d35080b158c2a74373806e034c93a8d02843334e409b8d1c812302443184143a76247f46da4091804211ec04891f10cd619d423c84e88123000423d820308de0dcc23c845300b6356c6b28d671ac609b403c8dfa8043000401b86c10042357c996807d0809008604880370d921b04363821900424d8417d85ad072211fc040840f08264e649e940218432000401b86c10042050c04091930826358c0188162828700840488bc3043200dc17d81428bd71b0403e803702c603cc8f884190c5208ce360807d006e058c07991f10002) (q (ReplayFast.packedGroup 6 0x1c643b5872b0ea2082405a85a508a60544280840f201610147e3448380ea05940be814d01d23cf2202c1ab0809103e06980b508a608cc2319009200203748b68ffd1f8e00fc03783cb1b25054603a815302a2039407481651e7a0e76026811c863f09dc02f831f1cd240847df807703b247cc80a876b026e20c47a48775261608b4110431f84ee017c03a853700f6430c7ef8ea301a640fc06c90c7026e3df40be804d2616028c309838d0a0e0c7c0e5856b0ae2111c2678126871b06ac2b181c886c30e341b08501073a103c84c90951d2a4074789826d00ee0be402d80d3033600e411882230ee61de442188030e561e9439280b52786022c0b2903b0a8e42ec241916b2171151e069805b04da02d4119853d21720c7429fc32f08fb15c40e5440f856a103c7df439d871a0e741c6836100ea066c23e9099212a3a547eb8f1304da0be402d80eb046214fc111447d833601d402f827708fa430c7f282f903b203ac112853fa4ca1dd223ec27700be01d423e853785f20764112877510621dac8f9447d84ee3f7c75180d3207e431c09b8f7d063e11f40d585630a7e073a23ed0d901a609dc81f847d0ae2435c22c8128863f09dc0cd8075065e0d3418f854721b10c7e075827700be066c18f82770a7a04a223ec277025214f429b8bb088331334093438da15643a481590cd1d8a3fdc794805f04d601d40ec80d3033203ac01c823104424a943ba87730ef21694418884310061bec38c872b0e4a005403780b5011e0e341d88485225244ac8b6912e86c311f41b0839da03a408c781902100be09dc039823125450d8623e839d00ea066c20c819b00ea09dc1b090c31fca0be40ec80eb0a07054c25dc41304490d8613b819b00ea4c7c197850301a60d8425d903f026e0d347be85070a8f16b42a3431f863e49943d345478ac606ac2a384e68b5b017c229847708f616bc86a85b321b9151e13b86d30302157429fc0e121ae1364094845721a9141e7be8a870a3e146c25c84ab03020482281c19b00ea3a8c72d82f9274a03ac9b6815289cf153c258851c897709dc02f80751fbe3bf417c91f304624a84111447d88fa407415a8fbe88fb01d40cd840f0833426484a8fd71e2609b417c80eb0462054c111841399ea1d3a207c19b00ea017c13b82b51fca396c7ef8efd01a60be40ec8039046208943ba87730ef220c442188030e321cac392806f016a023c1e58453090a10547e390090813038424e439da05244041b9839d2141100e40187aa86c309dc02f819b274a0d848f9439d84ee017c0cd8075218e3fb417c80eb23e6054c9b5876e87231b3c36b835a86c31dac41887a686b30d84368835886e7428417bc2b51fd90b663d687d885630244002833f269a0ca2124c71f02c721043a4414180e6033c11c804301150086418876503f500160028021000208346758ce300f2069490c817102ca48cc8f880010d82337c66992e319963344136805d033e01040b1808b0e42210c3958141016a33b422f916b19dd058e000822d04624c5466e4005800a019401091f100fa1b0433b866b041a06940b1802f042245d417040ef81b60a32002c02100fa1b0410681a502c600bc1158021041a47c433b866b05ce000467181a5246604f435391f1000a02460008ce0800b0d4400280010d921b1c66d8ceb19a6337415a83fb0be60244679927f089902460488b8a8043050c07782f705f20b64106802126c21b041248a9700024c0444c42498002337c3608cf30562092217bc02126c200da16cc20d01be0a3415bc00106a23382120c0b50e5e2084400854084074bdc112402182860084077409184060c3c5d040218042024410682b704810abe157821e856f052410f86c1056345ac157c00124c509260008cdd113217d4677424181220524000889919de1b843608ade844f01fc36586c7244e089a048d1910d8e1b2c010809100fe089c11581e504ce083406c8025198e066c03a92fb019211bc23d84792512087c0008cdb1132493c9ce84ba812300040488cea8467035c22c80b48123024410680370d8245ac000889905f21b0454b421f8002337a10cc72f0169024601080908283115496a4091998e066c03a800119b633b466e8cdf00be035c22a82f903b202d439588430e961dcc10f822d046208bc6658cd900f6013c106930b01b2334405080e902ca0532010c00119c6008404881ab0419024633b866b04320b9c04880010d82336c6698cf3113233bc15a8140843300840d3820d8002335a101c6c1170a2dfc1fd8b7a8293000467940218042050e0008cd480430084077c00119c5008603a8091004201fc1158025044e08b49b882410336050c0a4800101de33aa0a4c0e308d60322077c00119e6118466d805f01dd050e03a819b01224964944802100fe08ac0128227045a4dc412081490286038c0afc46d01910526048866b0ce6175400086c119b633cc67388990dbe33ba048c00119aa18c423c800119c601d4048927f004201fc113822d26e209049448d090285051e00a939f0e45050e0008ceb01df000466d8ced19b2332c13b804308360344059d369011d0086339866b004202449c4819b033249046f98da71b7237346a084e70be617546f882b10b66052460340918122357c980820281234c049204021800202cc048938901de338c33b866b05ce) (ReplayFast.packedGroup 6 0x1d923b9c84126411bce42086f28ee321043e7476f8f721eda3b5c7b90f451d9e3dc87908ebf1ee43af47478f721d1a3b1c80f10191d7640787fa8ea3203c3f7474f901e1f823a5c80f0eb91d26414881c8e7f20a43ef473d90521f32334c8550cd11cee42a88168e671eb440247318f5a1f9a37bc8430ded1cbe42187628d872144361472d909e1b0a395c8470d851ca642686c28e0b212c3614669905a19a21bbc7bb06ed005638280148df71bec00a46f78dee0052379c6f300291c8617c819b04e60c6a0efc05f03bd1c6634293188e13014c8ca440b8102102a054c07b0151029603d80a484230194108440d81021032208c08108210856032821484270194109421780ca085a114c07f0451146636085188a371b0428d451d8d82147228bc6c10a2d0f2603383c8826b018c09a40a380f6028a050c07b0141029e03d80a682bb01f40ae415b80fa056a0b0c07d02c1147e360851e8e0f0fdc158422b80fe08aa381c00125bd1bf60008cee8deb000467646e18002339a36fc00119c91b760008cda8db7000466c45b18002334a29bc00119a105460008cca81fb000467840b582a202d485580fd20b10fe63b88220876f118c0c6c4e1225503f635b8f9720563b1487490cd01fa041e0ce84dd226103f601d80d301d2076403a826b00be138426e912b062244c205ac15107f202d4811909921863c7403a819b04ee0be40ec82250ef2200c3a8818d0a6e410a05ac0fd202a40ec81f805f033601d4136806305f207642818225026a1dd43b987790176031c0da88311086200c38c872b0e4a39ec06980b501a6017c03a8107007208c403793c307961054240849d20d5041e79a846309c23cba07ec10720424254751819b00ea1adc7be81a704da018c09a80fd01f60edc0ea907b09c2138c26e90d50cfe4364961858d21b5104e1168200876f034c02f819b00ea00ec074826d09c2137486a90d90623118c05a8d170e521cac42088430e2a1bdc03783b30029041e35b81a704da018c03b83b71e9240747348f030076017c0ec80d3046208843ba87730ef220c442188030ed61e0439291f30502022c0838311026a00c42d843b78d6e069c136806303360be4209813504da01dc17c81d9044a1dcc421872b0eea20c43b587190df6017c0cd803101ca103c36d80d3016a4a0c22985a50dba059c01d801500de0edc1e583c91e5d1b762d284531dea00e400a806f076e0f2c1e48fa68db739240b38e30882701dc7898f71046203a40b382230826053235bc1a70d4f018c90643f982a20fe48119099218609dc0ec90430c43018c0d38135003603941b043f982a20fe48108ea30c4240fa314c43d093918860d380d9212a188419790c7039e13cc1794621834e018c09a80f11efa00ec00d80d900be066c03a826d0beb034c03d84e109ba435486c8463016a47bc394822d1082029438a806f07aa0f4486b843d21a50fe60a883f9207640540ec805f00ee09b4031819b05f208943b988430e5618842fa80f1026a06d473d80d3016a41b423184e120c91886136807703b20be4112877310861cac3ba88310ed61c6437d819b00be03a473d80d3007602d4941801500de114c2d2836507660f2c1e490648beb09b403b81d905f208943b988430e561dd4418876b0336017c72480d3016a4a0c22985a50c4218cc7d943f982a20fe40ec81a704da018c09a801b0062039407883611e9218542fa90288c2b068c26e90328beb069c2d68183030a39a401d80d303b2036403b826d00f6018c2d88221045a02942f5827f155917be22085748bd70d542f4c60f0db116c60ec805f00ee1dd43b9883110861bec38c876b0e5600540379283016a0ecc1e585a508a60f2481745ad81b201ec05180a1038e14fc309830504bd0d8606c807b081e059405180a103920d840e343f982a23a5480e82f90336069c06c8063026a03940788f7107f2151e01d80d300b6069c03b832f038e073c0b2814d0e9a20c438c806f09c215c485883d521710fe601d80e500360be40cd80d300b6036403b826d07f2075c83b853f02ca05343a6874b1062210c38c872b00de02d41e58453090a364c85c453f81b201ec05180a10392071c30982590dde456a1fcc0e500360be403b826d00f60894207877302ca210c050878107f114de03181a70269063603a80e501e205340b38f828317063436b818a8a0f184c12f402180421dd2281c0e501e2103c25dcf0902ce3d6a076c2210ee61de442188030f021c94140808b065e03b2207c07703360be425d814c86c31bbc182915c8467184c223415186c2054485590e9205643347628ff700be09ac03a81d901a6066409b90591f2e03640be9249071a08b489882210ee6210c395878104660a0429f912e880701d4281415186c2054484c90951d2a40747eb807705f2066c075840302a6053481d816500ee09b406c8405081e0e3485d440f8ee6210c3d2872b0a8d101603b807b044a088c0eb822d254e41da201c2f900ee09b43a788210eee089411181d303ae08b49229076863f03ac0cd80d300b60be403b826d063e054c0a68165064242ec81d80d907190c86933812f0a7a1cfc2018320863f01dc3a788210eee088c09b822d20764c2c7b8415186c2017c13b831f056a3efc7f28e5b1fbe01d40cd80d305f2076411287750ee61de441888431006)))) (q (q (ReplayFast.packedGroup 6 0xd040e785ef1dba1f340838e5a8f9b0d040ec805f04d201dc0cc85631dbe11649979207040e0ab417547c583b209a403b87a584420fe43ba832f25ce081c15682eb1d711e1612d80a488270764134822f008e104a3bfc441014909860d986a684bb098436a825c8e6b4c2c0be822d07f20cbc0e3472f809e036412c81830141001e003903a8e37037421e80a48b6b013409380a1015203748d045af86860c9a2a3c04303ae120604593450441041e16582ea800f02d40838f13019e08c4134807709023dc40b3804101161c7c95e8221000e3a5409b8fd709ba138485d90b1033a118c3b94481a1423c4c2409077019e08c40d4826900ee0d049008fd71d2a01740cc80390a8e038485c877f02ca022c391871f25c21dcc242806e8a8f00e402e80cf046209a403b81c7039e059404587230e3e4b843b9806f090a15c485c4481846209a402181d70827008411042238d861dbc19a4107820e02d411190a086ff0dfc1be867e85a3013c12d84450149088e0d48dad059616b47eb8f71026e3a52083d0a123ee02d600280b50446041c3ea423b85f2082e15685f483bb059c1724107820e16bc81f41db8ec6154a0e9c26b022f033c02182390f89041e00280b5044616bc81081071e2e104c8668ea3218e00e4067819b00ea09ac02f81170ed2481c95b871b265e01bc22983cb03a641ec3e9808d082a120420490d683a700e43b4872f03aa08e40fd41638e9e1cb208bc2c705a200e4067819b00ea09ac02f82ad040e082c0e9800f03ba076c0ea907b0fa6045c7be80f100a6048c254867f02c64d9495b85470115058e01c80630b0200d405b8784822f00e406780751b7e3704135805f02c64d9494992b70e6a48b4970808b011a05340a7806f04761c148d287ed0e32045c253838f0979058e01c80cf1b7e37043e687150e2e058c95b8735029a053c045823b0e0a21148d28719022e129c33485b50f491f363e6806e8fa705940b387d91ef9104e86682dd1fbe0ab40cd80eb04d6104c3b6820a88270ab4135819b01d63a8c09b8f7d0fc2075483d805303a6104c01c80cf0fce0cbc3bf816501161f4c391477f839613ac3bf47e7819e0ab414087cb0f051f86103876d8eda1f7e8c4812e8fb303c49d745af844607641358107000a02d415685af1e0608c4110877525ce077a2d7c1d904d616bc112822105f208c479441078446001405a81070fab0ab486181d921d209cc81182f90beb08942d7c77507634b9c10341078446001405a810720423a8c1d8903e8a8f08b43cc43b184d6034c2a381a701b243340cd807500be0ab400285ad1efa03a401d83b103a6075483d804f218e1f542d787cf039e0cbc2fa47d5809e0364069878525261f4e970806f079616942ed90db0fa31acc2f34785834e034c3e6806f0e361e143e781cf065e104c14047cf8ac615c486c845921ad1f361da87a48763069c2d68f7d0076034c135805f040e1da4903871b265e01bc37b83b10f4b138486a45ad809a05f42d645479fbe04dc7be817d073a0a8434f82e6820f088c00280b5020e151c82c4615844a4a7c3d2454783b209ac15681df0ed24a7c11282f92029063634f82de820f076403b826b00be0ab42a38ec52056034c0ef8769240e4b9c94f871b044208b49858f9701d200ec37b806f026e3fdc0c68107252506361d8818c8a8f0ab42a381d900ee09ac02f81df0ed2481c973929f0e36089411082f9045a39a498580d31e9200ec03787cd0c2a4a4a3e6c0d908a60f2c2428d9320611f2e935812e8a8f076413581df0ed24a7c112822105f208b47348fbf261604dc7a442e581d2103a16ec2dd0ce20b9218fd28b0775088e00280b5055a4074855909521320be4139819b063e3c4c11880cf04461dd43bb937b25c249ac9c687250e420cbc81d8e9500721eb40458165080a3f5c0d381c701c242e4244806e880b03ac097431fa156425484c8005016a0ab474a903b203a0c7c7eb81a703360be4202854702fa3dc22a3d01d05f2066c18f8fd7034e151c202c0d904e6071c202832f0eee4e3418d4547a03a03a406c831f1fae066c13982f902ca151c9b7432183460c82004c07900110fe613483f88f8b01cc93640b380e602ca3e0c05f1a2d16be02f85ae8f7f1ae495845c180ce17023ddc26b2585103e139840e8f7303549da412984ee04a23dbc06125dd1eb603993c28f5709c495247a98d7e46ca3d3c6bf26191e8e00088988f33014c10047958d72475a3c8c6b923751e0636091828eff014c093406f80b601ba2ffc6bb0bfd17ee35d85fa8bfb1aec2fe45f98d7617e22fbc6bb0bed143635e850c8a131af4284414d80ea0532103c05f040d023e039808e844301dc110414f80ea053a0a9c07502a50eee03083ba811701cc045440180f210021dcc06107710efe03083be877b01841de420980be0822105c05f041504be02e812e87ff01e41ff408d80e602323bdc48b22990aa634282a8854f1a1415342ab8d0a0aaa261c6830985130634184c0897f1a0c25f42a58d0a0a92112c07704491b8e35c86e285fb1afc17e450f8d7a143a285c6bd0a150c0e35f830286031afc18042ff8d7e0bfa354c6810d5112f634184bc8dcb1ae437246e98d721ba2111c07704451d0e41c87428e572124395437790920dda3bcc8490ef51d5e42487568df720c437d47659062) (q (ReplayFast.packedGroup 6 0x39a423e81650f4a0d143f3447d88fa3ae2145c19306120a2a3f0c00701be1f8c13881d900be1fec0578e691dba1f8430a828f838e073c0b2817d030205fc71882cd1d163ae4129c0df05ea1bac36c8253051d18561a28ec506e70be430a83728ff7001c3f18eb91cd20d4476e80df04e2076402f80770fc2071c0e781650f4a0c9472d81990ac63b7c22c85b68fc3065c0d481ab1d8a1f8476f47e38fc640ea3fac385070619fa3ead30b02fa013412b87d48fdf069c96747e38fc642823f3c1a9259d11f61a8847c8fc745d400347e188b2080a37fc07704e61bfa101c07704e60be410147d5831209542ba862103951f4e1a8857503951f3e82787c5867e1e12310c357069e1b62105c1d905f2082c31047bb88d60f223d5c1230a6206423bfc2570efd0a160c9830905091e9676282e51c911e16071828c8edb0f9c1e445658aca073a39ac7990e4b00bc08e434b86961b62388cf2303ba3e322dbc5b726c90c960d9833f05960c922f7c1991f8d16de142929f045a08822a3c351205112060cd905886e70cbc1a88721055a1adc1b943118a5e1b620a6c2f90336053216dc1b722fd00861b383b8800f001c01090e2857f015c1d64021800e008486340b585b60b5433f4021800e00848144007816a0c440039099057e410a166c2350a8d0afe86181d9204601d41388f1d1ba606a41a08ead019a00e42db8f8324023f940cc80eb0bde05940bf8181090208d48408053059a43b415f934b21f10afe13883dd00de0afc38a45ef83520764138805f0396071c2b88563017a43d487b82bf08b21c5494987c100de1bec2d283cb07660d941e490f08b6f0d0409b81071fc9120601c80cd090116d614a82fc807f10840464007800e09ac18880b50b6a4084781901503b208c406781a904421dd49bd92e10e4a39a401c806f0f5a122401f80e1206116d6003826b00be0c4405a807500423c5c81f80cf06823a8c2da8fdf0596137427090d921aa06743dd870121b516d61a081a900ea066409b8f7d25a23c5c01c834121ae16d43b9871500de0f2c1ed83df07aa434c86d90d500aa0de42679181075a183c8be45b58352370c22987cf08b2072c86c818109cd001e80e800721290c4605a80af06223ab482191f90b6a3f9409b8f828b5f11ac24d4311815e02d41888ea30b5e3df481f85b5835216b22d7d03f23f204dc7ef425b84b6096436c418981ba062421f80a286870d0c17a44138b4a179a1fcc3430db10dde9698844859b133c09180f701ea16442cc867f0db20b342d742ed855a0bb2188c0af016a0084734901503520d042d68f49020e04dc7df40ed833203ac3e54021800e07641348077016a0c2c2f780d3004203b46bf8d811e1208c411083f926f61c948cc87ac81db00842f78007016a03b407080d303b209a4908911b1e4608c401c82210eea4dec970872500de12243d642bf83b248bc10382ad064903b601085ef000e02d407681a901a60764134803f1e4606a40ec805f00ee0d0490081cf1dfa06642b885631e663cd422c932f240e1e92076c0b5035200842f7800703b200fc77a80ed1e4604dc1658efc81db001c0ec85ef016a06a401f802123ee3c8a01fc0d304d201dc118803901d900862f780d3000e07641348077016a0afc1888f5b209e48040108fc701ba0664075906b0b6a1924999906e80430afc05a807704d2001c0ec85ef01a60c447ad92011f8e06640758413018e06dc83685b5009a034c00080b50042061c0c485b7014a00fc835844106ed00fe069800103b2017c134807708b24cbc949937b25c2088411790370b5e1b64168905f007e0f6c03745b783b2017c1348077045a027c110929f26ca118c22c906520d60fa424e4413a4023f1c0758199082616d6156876d03bd104e02680d3000200840c38189082608b405285af0bd1104e0ec807707f20cbc1924021809a00040ec82690142104c1169037044200f4010431180be03a401d81371f8e138426e906520da0674188453f86ce4192209c04f0b6a028c093825b04b214bc1bbc5af0db10afe2f780d3000e076403b80b50352036415f873501b206a4069800103b2017c13480771f1a104c842804f0e5e14fc0c285b7039e15442b885630ae6446c88e86d9033a116412d82d10ee602941bb91088b6f06a4027853f030a1cbc06c8077065e0d241fc86d9045a183c05243778fc610543dc42bf81b206a4069805f04d201dc1a081cf038e14b40be8183057e041c2db804f06ed16de06c8001007604dc2b885630ae6402480586d9033a11641688ffd25260f6c2bdd2e100dd0dde06c80011e7a15c42b98faf0db21e1420a8551000206642b185731f621b6422c84450ee63e843f187b8857f0d040ec82690f8a06a406c8341038e05f40e7857101a60c2c3e980e9007604dc03787d507b60afc1ea822f1f9e138484642bf83b2017c13480770f5608843ba85db25ce1bec103857b07661a4c32085b7102620541bb8711057d1f5620990908fa7034c7b38faf045e00f43d5806f0b4a19041e583db07aa3ecc7d08fa708f21f361bc83c88f8b1c5491787a5a3f6081a2f7c0070bde1e940678e308f4b076413480771c6208c43d245ef9cf602d42f780d71dba3ae406c81a906824b3a2f7c0d9016a06a400380af0b5a39242098e8b009e1f1411680a51d721cbc05780d90352) (ReplayFast.packedGroup 6 0x20e63ab880890631d243f0482d81ba127a414c381079120863af816c903b184436c481b8e521c34327481781ba029240ac051086a204e1bd83ac901f1d44396480d8a7215523f0c6030fc1201625584d086030c3c18048038c121c12400c609081d1ffe1d284d08bf7181c422873b0bf51fee34f84e88fef1a7c17047ef874a16823f3c79d234a4c923f1c5350a311f8630c85fa8fa707141ae47d18e961cb23e7c73b0fb51f262c180348f8b14e428647c380ea01e41ce87a5894e1dfe3fb87778fda12fa3bac689235d1cde1cf84508e4320dc25f865b235d1c462458609084d1bee37d82a6836b160c0da46fb8cba46ba317c4ab0a2d17d625885188bdf2d6419a45b784fe08fa2b6c11502d9151e3a487288a7f1b0c32b91ae8a7b211414a92d30605140e14a830289070794114440f80f201cc2074481906e206a233d337235d103e2458426880701d4039816a876f20dc8d7439d894e143a005c05f0f924a349039293001608221b9c07b24410d8600d8200864b149428e431d80a2028a17bc543255e0dec0e842e5a56e1f0a137c3bb04de01ba0afc1ab01c2057a147c7370e3d0a2e296819484a711bc317423b8a9612c428b4225835a03e40ad420b8c26113a101c0bd0c6106e60d68134836b160401a4189896214842a48516830f03cc0d2817102b503be06880450842023a034c15b242e040428b4007800e01a481f9175218d032e06f8285250101a600387e301de032c0da80d500d203340dc906b1e12413c80a800104e2076402f8203009a1dfc0c4820b1f8e03c41ce81870db20d4c3c2420b84161f1482c420b84e2076417c82b50be9080e80a82531eb6080c1929058840703a403b82f9081e08940b2810d0eea4d043b286fb206e07e411680a100a2138429f905e837306e410190290406000410587d51e45082e101800106c2069c105910105ee4b3a105c1a72435080e000835104063c0c1058f49026e1fbc7df420386a2000413881d90406082c1458efd24021adc11d8f28851703ac2b881cf039606a40b2840f1e51082e985817d04ae09543e9420383b21fbc2b881cf039606a40b287e11e7a0b947fb41b99e66446c00083510372402409b8faf261605f412b8255039615ac0eec5730db106e6818827123f2082c89741b59cf603bc0038eb9019645ca077c0ef202a03bc14787e3000e07743e780070fc60a3c07781dd04e2076402f8077090206d414581b9040644c41db932f26f6088411682cc86370fcc3e842cd81c60a22101c1dd051606e424081d900be080c2709191059a119c231913c859b44ec232914685170b3424080e304e2076402f905905160a32166c48120b20be413881d900be01dc2018fc6836b03bc24080070fc60a3c0ee82cd036a0dca166c0010abe11b4071854f09ce149424f41dd863a077418d82cd2402413a166c5ef04e2076402f8077059a120a18dc4dd063a17bc18d81d904e201dc02f8483a65e4dec110822d2426413a1b9d05903b209c417c82250eea49ac1b98fc6863b120418e84dd20b2076402f82cd04050c76240827103b2017c03b905905f2080c18e87ff080703ac15a8403064241b218ec1d920b2120402f8203063741ac22b84d920c9077613881d900be0c6c3c2805f03b209c418d904f04a6041c129848120b2080c0ee81b5059b41ac22c906c83bb114c1298063059a0774784807b27890b3612984dd05990c6e8278253065e0cfc240905905f2080c1458225036a1ddc9c6831d0906114c318831a890703a4201853d20d90b364008fae85170cbc03182f9040608942298777271a1c84156813500524f1428142539f8e04dc7ad40ef851e00043f18271000e03bc1458f49090640c42a3825301be031c0d481a7035640ac7df9033059a118c2b884a107d240ba241c28b1e9200041388547090640ac0d482528907151c00082710906094e12990288907037c0d5903308b20b340d38fbe859b09c40ec805f00ee067c2db425381be071c0e7816502fa06040bf82531e060b3480c428b81be04dc8148fbf06a2069c0e785710ac640c4819828b064a40aa145c45904e2076402f8077034616da077c0070fc60a3c077934904e207641a2828a86e703ac15a812e85170d441b99100850b037c985817d009a095c05181270a5e1882077c0df050a1e941b081a709060d140e381cf0ada03bc14544838f4a0d840d3880301be000413881d900be440417c819b04060894229877724860bdc241871085ef076417b87108f4b0a1406f83510fce0d443fd81d9032e069c0d587a501d204dc7fb840f0ae205940e547a584e2076402f80771f2e3cf43d28fb08ff7037c967431b9f2e3ecc7d8819b08ce080a142c0df06360d140d481c7039e14b4077828486c3200c7f6431ba2ea0764880871122ea440406f80010ff60bde0ec827105f208943bb938d03360cbc18d82ad05ee3e340d3813501d2006c1b04803826e3e32400c4591f611fee13881d900be0be40cd8203044a114c3ba877725ce490c3fd8483034e06ac3ffd00908b2402a241c07b038e032403184828ff70ad40ef47e181d604dc2078f96851f0a3c73d46158a621b6223ec0bb06510a3e3f1827103b2001c06f87e108fa02bc7348615051e09c40ec805f00ee065c0d481a703563b1472d8edf0f4b0be407582b50642100a23ec0df03b2))) (q (ReplayFast.packedGroup 6 0x12842468f5c800f0a74252887311a226041fe808100fa01fc00380bf016e141468e48d191a213bc690821d017e02dc01480190392047c66f88890a722252468c0bf016e00a400c88dd09de072408f8d0690e70c1c43948cf8912192a439c6ed094a02fc05b832d05120d6a430c8611dfe105c77c4861883610747ff461d84e21dca043c533010d0ff60158210810f020403d808707e60fc42244087818202dc040807b0c1e332a042c071094a2474042808712260a7637684a5017e02dc66386d70a4e0cb40e4835c810f13bc043423d95f61552043c08710e623444888307122e030405b802d003213d4486823d0a66243c24d83ad0537121c1c7910a847b1a0c66886bf00f601f40c98105101e33f2043c0bf016e00a400c807d02ca051427789110392047c0878f42810b1294042896110e6051469388d0810b020467f4071894a330c04088cf047a239c4c88873122e34ac67f891119a21a0435f8145094e21148d4873b073a142c22f814519a2218403d807100fe01f448d821d07fa3c047dd8ce3010a021c0d08665053a0a6c2fc86f70c3a4d92695ccef12260514693c07f00fa407c10e891a9a371a0435f846693231afc346868119aa119a496d1570dc9214618c885091cf258448b88e712c2020403f892d0a66149c4ad897b1322266610e83fb218d24b6183807b0052006403e81230325239e14c8961060e01ec03e85310326041447e93250f0e4b4c4c8821d05fa0c644cc423d919e24b411e488d8c0e223211ec8e7047a1a0435f808100f6346c3b1855b08fe455441a872b0c0218344848d258a66113211ec4a511ce1a3434086bf00f601fc43891af106a47043958719047a08dc78a4d1f8c1a2422473c873060e239a496c4a5125a34944888cef122605140b285511a3d349646786810d7e3492496c8cf0d021afc4968d258d1a46bc41a860b0e5524b6668810f1259346e34086bf107a1cb48aa8cd0919f234468d88d1094a33bc46e88cf0a6214a4690c86b028a347a467ccef11ba233c435814509d6347e05f80b71a3b01f40e49012919f1a0403d807d060e064c0829153119e20d48e093249a37233c14c868111b604441538767107e454a68bc2a71a2b1d9c41f91ae91c318144704d1380f601fc30882629a230a4c08682a699ef0a4c1534961860e01ec03e896091cf1afc3408cd111ce33dc664482190421b0a686d1850e31342641a91c10e31129625282f09a0f22144c0821d19bf01fc66f8d0702ce3d3a683c07b00fe3c1267cc0bf01020cb400249618a5a07140c8492d8d021c8639687050ea21c82484c60712c1129637684a5060e1eac1a089091142020418387ab068200141a886ed00f601f4496853119de1b640c981050c020a4c34282a70ece469467c86bd0d8533e6300868512661afc382492d80f600a400c807f00fa048c0c986d30a66149c13188b7052633e44968d0582220a9c680ccf119f933e667c8d009a07044467e4d01a64a044445a4cf98d7a1a143b38cf90222255c46d860d0d8533e63c7875119fa22d2484c07b0052006403e890911ce1a1414a8cf7054e1e3c3b3875119f2048c48881930a4e12fc253891299f31afc04080050a621b6430086c299ef01ec03e81050222064c2988910894b13bc2524cef810201f42918cee894b00a400c811d11ee33e448488e712220a54153878f0e961d4468084bf010201f425284a712260c9467b4d0190e602fc05b8081039205a40a28cff8312244a47bccff021e043447b4cff90e204444414cf9916a219c67c88a699fb129c25f4cf98052006408e80b7017e01f467c84f3039222dc0a28f4299f3331c0148019023a02fc05b85210a4a072414c88a1054e1e3c3a88cf7810201ec2618eeb1eb610744584cf5897e33ce1538cf18ece1fc23d5c07b0052006403e87ab031533be255851c99db0064015820099d70a3412e45b98b7219fa673c685120933863768ce099cb1ca4386864a99c71afc03f807d0606355c1bb4827904e1ca2670c91d063226c266fc07f00fa404266ec263016e0a3266dc57f0cfd3366301860912c1335e35f872a99ab180c30588e0996f1afc65b4cbb8ece32ea669c07d20253346303891a999712842264cc9852a46c2663c08100fa3316258851c998700a405f81348e1f1c3c25f4cc1816e0a223bbc7770e0932fe40784bc997b1b5c1b14cbb907e1a8a0f5c1eb042532e602880a4996f181c10e884525a60bf20f8c1f103e619fa65ac07704d24cba659c05f03aa1bca3b6c3790ed93276230836d0b660efa61ec40d255e14942fa4c0b84ee068c9494c07819e38820fcc1d503f12ff606f81a901912f8e29584330db12f4e8b48519099615a427f4bc381be2ece0d580c890a7214c4194bb1894e142a5d7c41b082e3bc25d5c681266e45525d0c27f22cd2e4e3268b8f8e1a20ea5c5c4f3039d2e1601c841b01192e0e28283fe96ff014c0914b7b8e3e022a57dc7630e59294607f91ca935b184405249a38dee1c5a4d0c7b1066926262d0860f0c2202a24c3c4650b4e0eea414c471105125f63ae885b0ff21d2430c85f70cb21b8a49ec4eb09e20eb2497c2571133036c0524855a34a1eca428c21d0c32433a427c35d03021b62426c533013e0652425c76310b5212637686d8908f1a248e4484381e6056a090c12700360482420c6190dc9) (q (ReplayFast.packedGroup 6 0x1284859906722ea353c0e4817d21e60cbc0b281d31e61154e2e983cb09f6352c27f84cd1a9a123449180c50172019c012855307a2355c3cc82f50b2a0c1436c83550942419a6abc0c50172019c250908e8aa7174c1e584fb1a52123406280b91aae0f2c27d8d4b09fe353424689230b1a154c1788809121a470414882a91139355e250908a9a9b174c24683cb1a9a355c1ee84fb018a02e40338d29094244d26abc3cb018a02e403384a1227d353624683cb018a02e41e883d71a9a128489c4d4d8ba60f2c27d8d288ba712341e580c5017235342e983d71aa712847db4d51a3820aaa2e9c48d0796031405c80671aa1173e2e9866d0b9d35462508fa89a9b12346a64d4f818602e40e74d4d8bae13ec461919b0d51352e24683cb018a02e46a584a11f1d352e2468d4a9a9323cc6a44d4b879613ec06280b900ce13fc26784a11a93444c6a3c3d1221535161e588f29a87449c094902c9a83164c36c4d3f80ce018c7e281371eb134f6254852f0ffd34ee34d894e9a731a243714d378c26027c2284d358682073a699c30f238934ae06180232395254606183390655248e06280c30d82153c37e4919906a47041524863818602e40e78ce08df301cc03c88631c5610d475c44fb92321be469584fb0d66030c05c8023002e073c670895107aa0f348ee8eb4922b348475b490b891a245227dcd2b0d661be406180b900ca018c0118017039e3384082890b05ba048c18584fb1246250c4768d318e164c92485c4f501861be405c81cf1a561acc0328063121640e47e082b506564122695c6f9123213d46954d2f80ce3adc1e98ebe84df019c1374d2b818602e40e788ad1a56349a137ce4f07a6391a001c013000609ba696c06700c639841e98e589a57019c1ef83d520d1349e0338e8107a639e2673c3db1ff5228e03388a307aa0f6c7cf48a380ce391c1e68e448df3228c6738918825704b409586f89a430f541ed910699cf339c45c4d1d8e2a488c1dc42e585ca0232451c4f5114525a634c82e910a1228e37689190046005c4568d0711460f541e9889d09de048c4b488b29147228c0338023002e227427781231166044472348a380ce019403183df216e228c8034d078d2e1ad267fc3d507a63ba267cc1110985339e2f2848d1159338e44e811111653386031896b9ce63d4c09b8fc0923313d44b5891899bf008c00b812292d713bc26d8023002e23cc4b58cdf02463e3a66fc0631d7625ce09b8fee92d71acc4b5897311592466277891899a7030c05c81cf060e072248cc4f5123223cc88f491989ea1a5c033806309d219e403286b30ba224640118017024639fc66f8cc3826e3d7a48cccc3018602e40338023002e073c1a082e90246338476c8ee919a62462670c06719be04dc7cd8fb91f560ad448cc5ab1231337e0338063201e40141eb88ac99a7018c72f82b51d91334675e8ff1026e3e42661c06500c6008c00b8e991fb604dc0918f74936326c485e90b50b4e42fa4d8c9b1228216a48a149b18b5616cc8a4485b8d1e216a4d4c69710a1076e0ed878a90b7154c40391570c3e1b8a0edc1db10b52666199876f10b92136184884c932347041534985854e26068d2880a92e722740338023002e22cc09181111f520f5c7db496b80ce019476b8ee51d2e16ac4a788ba92d3044472748a385d2228c3598023002e04dc15a84ef02463d841a08f9c92c714cc0e4495b81720a324abc5270db1254e678932492a3019c826494f80ce019448ec57f0ba123ce06280b909410926068819d02ce141401f824911e515ee249857b0fc9246e8c383c888f311e41e44917818e02f40e74913817a18ca488c43506f6102a479c0e902ce053a288c511239522060f68210880b0664202486d89660e1c33f47f38fe621b408888808fe7043c08688f282d7142c3f9816a921f1a2c351490d8952242634f867e91cf1bbc8c648dd8cb6197467a48d98a5a15da3bdc4b10a2e20a427446638c0614e43bd86630cb617dc90186e28ef714e4301897d0ef50ff62bf83fc902716742cd805710252346306808908531ca439f84288ef714e4284416382c61dea465c6170af217da45fc3090c26027c13148a5872a0e8c01a488f86260cd2446c8a7094a030405f88a5117e0cb431a88cb0632187c88248898d0a3432441d093214217cc85448738d2a214637686b4853b3f8484b82b521c1021629a855680e31a042334007914e001c279808500e2030405f807f11c60cb44d8863110a226a2003c085053201c42528cf9010201fc00388e3053a33bc4c2887312c626644d448739352238c6738607043a14bc6778985196e338c6708145111e0c1c2f4429d80e2001c471808512e626a414e89b087fb178c2cd429d8d060a6414dc319196d021e11c8f14800f129406080b700f600b400c86ed000e0ff42778697053a13d435a808709360eb414d896b12a625ec4ad84a7071e12f479087e92352142420d910a8537129437684f5000e0ff4277802d00321a5c35a8087075a030405b849b060e1afc67c888310e60a6c46c890910d521ce46a887310d5220e46d894f12ae21cc24385531012379439548738c02458c68f486b8d0608f21fec4ef000e1afc1fe888909ea220c341886b111a46dc246887c87fb129406080bf016e00a400c829d09ea072408f8cd3028a25ec4b48951021e) (ReplayFast.packedGroup 6 0x33c19840cb81964c2c12685ac9147081400780671d6e3ad473983cd0ae23aea432c06700ca1a6c2e845eb8046005c2b485290a5a047c248454580c6395c1e68e5c89a70f4c6a644919146392a209c53500ce018c8c743538d9a1b4c1a9857686e32e3c325424b840a01944c98e3c840b092c1ee820506de14d41e58413092215c40338f59209a0dc483444919a8a104e12583dd07b608141b785350796019c8898fa906e244fa0eecd6d03b90dc6359806700c6008c00b8123098e179c34d84e886a7031405c898a857708e4047424b840a0004007836f0796019c03191071f3e3fec0d082bb226a035422c83df226e1acc1a9905d1ada15ac2b986d90496019c03290ad0ba643ac135837108260822125c06700ca42b401281d903aa4344844824b0f310dc60338065215a09ac02c92e7240e4a4c65a807321a23cac126930a86a7019c89a845901aa33340338065215a018c7fd80c30172073c0e4834102e2350a15dc3cb018a02e42508067001e08142b8905c84df15fc2cd4205840a0f541e8800f057608141e8800f0ae23d5c4c98205840a0f541e88001001e0f2c1a9826f018602e447990611ada35d42f581ce86a70f2c0338d488577264c7d1426f91e63e8a120c53504de019c031869b09d2131c66f420587aa0f4400783cb040a031405c849d1f4508161b7853504820f541e8800f0796019c031820522161acc4c984ff098e13a434d826f8d662192102c0c501720812120c3d707aa0f4400783cb018a02e47d29139040b264c24d400f8796031405c8027002e090400783ad099e081413783d507ae0aec7db426f8796009c00b83ad099e031405c826f1c960aee49e849a840b005c1e58027001e35ec35983ad098a0dbc29a806700c601ae274869f05e1003e011801723ba090415d806b001e08141eb8fb70ae23d82007c2bb00d6003c102ce4b0ae238e2007cd7b06de090415d806b040a0684295846300ca0d4c1b88491087a10d47b98f851f5e01e41b6800e89233bdc2b88eea86e31054295820503420d4c1b88571019a00e40d0806500b2165c7a88f4d076a3d2a1b8c4911f090d4e29b833f8ba60d4a102c0631e7e15c479b406b857614dc1b7824108c635ec1e5806500c60cfc1eb837111e63cfc7b981a109a63bdc2218435088a3ebc1b683531f0a01e4007c26b01a60164949806b251a04ac1df800f040a499a269c537079623cc20a84911f0a174c269835392b60d2e1a9834a89a7132c8c04491819a00e40328f7300b20ed42694371818a02e46a9433f818a02e41b842bb86de09042318d7b07960f541e98e4f074a0aec2a8918085770cfc2cb8e3b09220aea19fc07300f2387421a8e488577019471e81d50576018c71b81a100b20cc439985450f8203142d2861f0c663942120cd7b06de019c6c08cc31f5212340338e4707be3eb419f86b300c63cec0d0845901aa01947b780590482361c94992e70b2e3d940ea82071eb20ab415a82ef06823e52120c0671eb214040338e47067e018c79d81a108b2035402c8d890481362e1a68175038d362605c8067002e01cc03c80751de63e9c7a38173086a028a19fc06500ce3dbc13582771f023e5419f895a9b0f0314033807300f23bcc4888fa69b07019c03186790cda13a26c0cd451986019c2b88f589afb1d9c1554d7b9af635f466f4d7b9af60f2c06280b9094215c46704d7d9af60f2c6be4d7f8ae223ca6bec0c5017213ac2504d7b80ce35ec2678e411f160f547c74d7b9af6330c7c74d7b9afa0f546bd4d7d80ce330c7c54d7b99be39026bcc67d0ce213a26bac0c3017206040e44d738d46470c1534d71818a009c97a92110009357e06280b91abd35be429927a9adb008c00b817f023935a629583ac876b09ac0ea82390166023c1da872325ce08226b3cd57043d3586012822d04523584711822f1c4d358611882391d09357e21d849c9abb49bc01b4d5b88ae01646ad8e9f00ee09c43b9871f018a02e401380170c1e18442ca80a5081a3a247168ecd046a106c0474d5b804a18441144d57818a009c97a82b08aa73b7420e8e3286df0dbc4c985529a2b34549924d35804e005c30783ac999f41441ea904c999b41741ea90609987133c66f499389d6337a4c5c60f093921961e585e68cd3197415345b9906a470467b436f86de154e2a988b886df0dbc0338fab0ac63d621b7c55306de22e2269c5971ed10dbe1b783d500c6134c7da8f410ae2330a269c55f0ac63d721b7c36f09e613ea1b7ce4d0aa60dba1b8c4a11c950dbe26984db06de158c71c436f9c820f2c4c98d451c9609bc22b83d306e216e4209886506de262a2dcc0c30172035c71c8e3f06a2073a1b8c0631c6e030c05c819f1c8634d471c436f9c820aec66780651c7a018c71b8ccd0a6e01646ab80111ca20a442dc42bb80ca38f405c827704d6390c9b98e3e80234a4c94683bf00220dc41b79267057619a26abc5b304f24a4c94683bf00220dc41b7926705760acc334c6a30cd220ca2a9c5510aa535361e78ece8aa7154c246855910161d0c09d4d4b8afe1672694c5b30c663b9a491c5e70afe16822e9c0b90c220a22095c26b00b24cbc903812b040d154e24683cb1a96174c2a9892307a213ec69480c5018602e403284a120c242bc8ba8d4f039205f4877832f02ca074c7964923818a030c05c806700ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3441e983d500ca01642c985991d363b847588e8d083604b2104c4cb07aa083469386b30ac2164c10483b28ac311fc8d0440b801e045c0248431074a10cc2058027018a4bd40078117009210c4265804107aa039c27782090db20ecc242c3551a9d0ece0418d270b2e0cfc73682671ce208e446f848711ad082603983d500ca334c7378d270b2e0ec47368e7103aa09ac11c81fb0ec248bc65983b3041110ce062802708661032205c00f022e01242758430876b009c06292f5018602e420585930a32362c36c43b186960bd2096c1d504d60aec1da8723025a0ec2218c0d10082020c1ea847f0796039c062806500b2009c00b83ad1a6a105424292f50862174c30e86b30b2e18a47378e6d0c56158419f8e7f1ce206841da462b886204142bb85491a56062c3f94629804e031497a8415018602e42b9856317c60d340e3816502ea02341778723055a49ac202812f034239aa30ec3cb07aa34d401380c50106121497a8017075a10c42e9841501a201cc1e98457018602e40328059004a349c74d85730ac62f8c67f834d0342071c0b28309011a08a438f861d1d49174e1e584ff0d661ac46938cd30db112161e58d35004e005c1d6847f018602e4242917d0a6613fc0e486b31a4d12160138017075a34d4226401588ae039c06280591cf6349c03c836d0b2e39b402381d5002a4dd464e83bf0c563a0a209cafb0ab50bb62b4856f0db1086677383cd1da907e603284131d2107766ab83cb018a02e43c285d3094215a41a54147866e156c3b187b48093003c0828ce1022e0f2c03180491caa0f546bf89728093003c09b8049001e0414670811707963ad41e68d7f1d750126024800f026e04146708091022e0f2c06180b91afe3aec22b8d2f028e218c0e38b8f0ae6158c75e81a103ba105437c8d4102ca01947478059004a060c1848e2b04520344046898b1d39077601380171279051e032800f026e3a3c1e5810519c235fc75d82191d0e07546978049004e005c0ee8147075a132c2c981f883bb0cbc0078137079602440828ce11afe3aec10c811708ae01947478b8f0ac6071475e8911034238ac176862103ba3a9a176c4eb1a69051e0078137082a1be4073810519c2045c06180b900b207240b2853303f211142198e2b1d720344046836d028d086600781370b2e34ba0fcc065001e04dc747810519c202440318cd304321b62024c065001e04dc747810519c202441e580c30172018c0208049008e38ac75a8e87029a1cbc0fc82d10db23aec2b981cf04330d2416e8eb3056a242a0fcc0c5017218a20a6c027002e110c4c941298b2e421a08bc00f00c6019c08b8feb026e04a208bc3cb19ce003c0948cb512b600ec03386e100c635fc69486b30b2e04dc03690031fc63f343b48ff5022e3bec488814d02e603a47de411780c6019c03281371faa00ec05c805900e608e408b8165021a0e340fc90050eca1164605411783aa09ac08b8d49065e1c8c97382ed040d0536031806700ca3f5413583cb0dc235fc8018059122205cc0a68fbd248601d40cd84850431244606180b9002e071c0e480a1014615ac22288e6829b018c03380651faa09ac37080c500b200940b281731f7a01d40cd814d029e3f74280891104524004116824d08aa47bc1978cc28ed3018c03380651faa1b842cb8fcd03aa09ac35980c301720d046a181c7055a05941038769256e352477d85931985352611c808a9a870d041774d29826e019c031900307be401a035c53100d5339e094800f196a34a409b8ce69a7f09fc19b4ce780ce018c67390029a530f2c6bf4cdf99be0f6c1ee913e99bf44d41ef913692b70d444ad4cc3818602e46a781c70ad615cc0c186d8996b003c09481051a7d264e26583ac91e71494226412980ce003c75b8e7900ce018c72c80e70796264c09488f31dad04a66a7806700c639641a08ec3033e019474983511d5609ac15a8cb501ae1214933812900e6399c0b98e2e9327019c2b880631cb2158c76c81a1132632d40e282f4996b01940338e9300c6396406180b900460e340e381c91db20d441a085711d563b0c76b80d708b204a40ad8e66971f009c00b85291ad1264e0338ed70ac63b6422c85730ad6019474986e10796030c05c8059004e005c01286b309f2124469a83ad0db210541a681c702ca060c1848e2f045201cc02080d1011a3a844c5c61d0e3d092602482489147005c012825b040117ae2cd80cb8cf21342007c3cb018a02e406584a1001d0816297806b89521342007c205001e019c0358eb71d6a0f3475d406b801e081403584908b5b019c2cace771cfa0f3473c449180ce0dbc7658ed707b23b6a1b7c4d31da60f34772406b86de14d40318205001e124406583cb00ce1acc8c084c700d5104e1e68e96849738cc1e68e2c84833aa41e68eae83bb01cc02c826b019e35848f740cb840a003c1b780c300ce018c02c80250496228c2f582410dc23b2c73c8e591c8e15c40ee81a11dae032c22c8e2f008a034421091751d5609ac059822d046208a475042418bd6030c03184130482391472b8e77034215c40ee84d31d9e032c7698e2d01a2356c02185951d1109062d685711c720f3c1208e8086a714d41a945ad86ce0f3420984630bd6031406180590922151473e81a103ba032c71991751d5e0cc49ba83bf0b4a34a2198c07304d6) (ReplayFast.packedGroup 6 0x156c32383368cc7214c8d745ff8af2189c2ff462b8c321e52314c7510c061cb22dcc5b922a917be2f791548c3b0ea42fdc1ff0b4117a63ce85d3a34a0a9a2e7c6810d062d6a2d6c665060515ee18787a88adf1ae42b4c72b106a49ea2b0c00f11d9151e3f086030a8d157e34b867e8a8b003c43d4541898633c4155453d8ab620e40b4451187e60fa42e74503817608ac017815a89a72ffc3138c04898b12fc33382a689231afc29e44858d06045441044818d7211e6344846688674cdc354443181aa15ea213c19b0dfd081e23f82068577010c15d440f87ae134a205c6190cc50ffe301897c807f034401f427584ea1eda02cc45500b10f862998d36867f180c46541b986261e42062c0f90371030e06687ac80cb00043c0406380ea1b0403c8d652326358c03b8d5926c235549c58d6b0ce619ac19f40278d8205840189217018e4abc0d780048047009411580230186473492880630b62050c07580670dc2009c36080c5255e02bc22e8d6700ca1b741358199000a4aec96292dd065905360d8814c877f183447043b58a861034255837b09a10ece03a80770a050cfe2d985d5117908fe44f83b5047e0cfc300840f0766263a1dac73f047e1a1430087290d7226aa1d9c23f067e1804275896f076613c44aa43b380f201cc244838f084e1f743f68cf886a7071446c423f8c020cfc11f807900ee0d4c3f0861111c90d4e30086bb0d0a151a11fc6bb0d0a01e403b85fb00f201cc03b877d047e1904394873f084d0cfe342860100f201dc307895f0d76151c3f0896486631d3c415421583c60852176c481235d0ace33d85d0849719f417141b7836e153a120c053024908663058b04840f0f5466f41f983f2316430b8c5a83f3187c30c8c5483bb1a742bf85ca83a72af40bac5d9157105360808510829712ac28c412d8362210a059c0d108b602ca08bc587006902e634491d50dc501661b4841707fd01262de8478802f1a6c2e540118392239c0e3400f80c600442d88049022e0f2c007812d002e394c6bf848500b2397469682ed2301005e03185b10796031405c8027002e0f541eb814b093601647e4900d075a1214176414b8796031405c84a107960f441ea814d0296018c2d880591f92111424286d8829b030c05c80630a6605340e48fc8829b018c6bf84391f85052e1e580c5017212841eb83d500c616c406180b900ca01647ec8fc9201a3bfc2cb8d4f03920cfc7e8832f02ca074c7f3412d801e334c0318011022e394c669806307aa35147e4400f801e13ac671405980c615141e883d51ffd005629784d08023003c09b8015001e039c0248117079605340a580110ae215bc2af85691cfe07746c18e7106a6016445185a080b315c40ba4011822e00540078049029616b42b18059018a009c103840d0021016676883cd1dc50046007811700920054103814b0b5a15ac2b9849101ce13ac096814d00b2004434f87f3038a1c0202cc463034207e436c83b1069a0904661826b04960bbc03980cf25b9004608b84630342003c00a85ad03f201240a5855100b245d4120826b0766092c03980cf06624dd439985410d7a0ed408b801503f2068400780e708c601240a59267056616b42b18d8309a604b4033806500b208642ea85b3193a26746748010876b031431843b38172005c4d64207829616b42b5814d040d0dbe0b980a2840f183c2b986d903a20d3466141759c42301c103412d87961acc1b7847f1afe04b41e78e76829704141e580c5018602e40a584ff09521344298852f0392126c2d6414b87961acc27784fb06de14d423f8d8310ca052a00ac00f026e01240ba86b30bae00541c583e10e7a20ec35488c285db132c6a04209894e12f2103c0651cde09ac039814d05da157c73f81a108c6499c15682b512a239d20bac0150796012408b800f018a02e409b812d040e05d41048e7d074a13ac24d4209879601946bf8e970b5622ea0bac1370796081c07385a502ea0ecc6af84331cfa3b7422e836d09d6019474b8d4f06820efc76387c7033e0ad43ef4175818a02e40ba848504110ece1e58137040e132c0a686d9018a02e42758cd30413128473e42079a76052a0bac56f0ae639f20a6cd710419052e032812d029616ac74b8d7f1cdd052e4b6811111fd04b67728d7f1d01011e404855a802b045c1e983d50796003c0248105025a00540a5820d1a4e3884359814d067e13fc73880d71a7a0194737826b0172005c0528597045a39b402381d503f61d843b2922f0f06081c14082ad065e0bba0a5c0c30172009c00b8d710392334c242814b075a132c36c85930c22029471a414b9ae204ae29985e8802b04b408b83d307aa0f2c024800f171e00546b885730256052c71a8911088a0714661414b8b2e164c3598d7108ae030c05c80650db20ec41a681c719860c240ba8e251c520bbc6b08e1f01ae09ac156885f029504ae2b1857300920f2c5c7811707a60f540078027002e0eb427c82091c6a165c09580471c4508266b880b9002e244405281c50c22330a095c3cb004e005c1d684c5009235c408b845707aa01942cb8593076a1b6428b83b1069a34ac6618e1f1c6238947118e2900ea06641b681d501ae04aa00ac027002e24f41ea8e21086a019400a8e6e825b045c00780e700920104218840b09d6132c1048d711a9e334c24283510db2)) (q (ReplayFast.packedGroup 6 0x6948e54e03832a06440798b7e9c030a848e54dff998e36d401a4dcf9b9e30fa6b4c69f1ad137f62a485f4912f087c44b81509bf70a546f94df9845e0cca6fbc6bf0d76303a6fac39b095a13423b2c69b0ec911f60d4847d039d021e860808720f134be05b80bf1a5d375e0408dd69bdf1b046f74df3861e0bfa6aec21f000a357436d4df1861a2c826f7ca911211368e0ab8da2921312c44844ded8db24d5c0c844e789ce146a17ec21d05f935c605d8d709bc70c2c3ca4de180ae166a44bd20b112e08c401b403f808a00fa6ecc1af23950d8601783608047008c0c8819500fa374c07992ff00aa00146ebc37b006915be340856e9bab10442c0837b0b4135769058d5c9ba700cc01786c12396483c0638dd1a5ea00122e7c6850b9d364e13982f91b2511de23b83c89b9f30441868bba9b830c3c19a4ccf999e39ca6dac5270972055c6da8d570a3936d62938da90a3210340ab918696f31a74548867e955f36d46e04aa1861e2de253fca8f15420c3455748ad915a4ee453f4dcd87a60f7c75b4dcb8d3e1d92548c29f15211c6e028871a9b930b1c33f4dc789c6135c33f4dc5896236a2548c2a1006922b618983191521003e00788ac9aeb1a246ba4dc385ea02426d6cdad1a5537065e58319172936fe243855a992f31cc1fd8c9689a7134c6004dbd914a1a7c25a82a10cfd36ee04f8d2489231a142484db980aa048a6dbcbc106322e326dac313061e2e1a6d9c1330ff536c66188539186d1bae29686ea9b5f03d407b867e9b5b06ac0c74dab8a66082a6d4c5270a2d0e2625983889b07073c0c54d099a1249ea43dcd8310f5369e04981909b4712e428c4da1861e299a6cfc60910353106246848b1881367617883589b3718648cf4d8f88ea363a6ccc69d0b99365e35c86bb191d365617586b49b2703a49b748cb9ad6232a6c8c69b0cfe045e2c28116872f0e5c268450b8cce142a331c6890cc524b62598585121d005e33d8016904724b44114d8f81024a526c6c65b0a15362e08887b78e0a34b43f687b69b131cac6c3c7b11a7d360e8da898e9b032154153442587f610926bfc18f032201340914d7d852634126bdc111171d35d68d791590dc935c6063849a89031a042404d6d84fe2a9a6b5c4730a8535a6259867e9acf11a42a14d658c322e4a6b1c0510325358630c887a8c9b09fc32643a38746167a6afc1111a59356e41b91549ab31ae435d8cb09aaf11cc20647bd8d761caa379c6f30f7935562bf859e9aa7063c0c980d90149354630c864a9a9f007401983ac99a71aec66944678a7e1d9c15286610cba119a6a6c60b0d4935262ec8ae0813714cc307801f01360ea447642198c060862665c07b010202dc0608cca976f1a24346868b176d2d16245848d1689351624584128bf315e430b85f896c71af435d8b629a87122c3254d418352063a69dc5df14d510ce34084329a6f02dc05f81cf0f5534d603e807b032534be0e781909a5b1a148d848cba326150c46584e89a57063c0c980d9039d14fe41f853e91db23b42274d29889e03742504d27871200d267fc3a519e70dec2064cf18d12345a674c48b236d102e1fd840a997f177c3544b0f8cb6143a584c6030c162c22306c603197d181e30686050c0e2c02306cb0f0c1a31ea57fc60315fd339e3058af699c718b4891499993321b9248dc5830afe246a5c9cb9324f51f7e30787de86e30dc493d4ce1820a34f266dc6190bee19643724cd38d721af464f4cc98bbe15ba4a1c68d1285330e39587b1066d32fe3058b0e996b0dec2084aff8c12182c57f4cb38d121a345dc45d38ba6195c3308d16993b1a143ac875f234a1b0c33082a6991304343854c598d3a161c33f45d38d02174a352c6810d4911e634084788ba7250c382865d0ba525f6344868b18f1189e4be92030c4d31560888768980f1d9c6034c0b8d16250a313c6270d1e1b8a603c65d05492ffe08887dc97c703640504b8f99e6130a332c6650bed1f262d1859d07521f22582c69d05c52bee1ec8f60935b1a7c66d499d8d0632fa48cc91922a9264e34486b9128502a602780a8931f0a4c152498b9afa1b0a4bec5790c4e17da4b9c1150fb925b602780a292b709f412f47dd91ba1f72385c3130e15255609e85f492a31e3c3b387510d86197c26049438d0a119a407c80f098524f61c08471081924661498918922315fc487c69b0cfd242e23484a08ed31da48d748ff8d72104a476d2af08d21142195c0c706550ede3ce8689076d2396182884891c312342ad48df801e250a46cc3130bdd235e49185a29197031c09a433f818e0cfa45dc031003e048a44fc689113d1bae37586d891474d7c8d7489f8222472243dc69106261b921c3c387255d2196070819090c71a6c2ea485f8d7e214e3428cc8904311d419f41f3870e0dec2cd41e583e607942ce433f845600cc95742ed8d160bb419f47f38bb2243a3efc39f07f905760d680f902b91f768d787c7906a13168e087eb09891ede33384be8f5b0384250470b8e1633da334c72b0e0a20d48d286690d4509be2f0826e8f532064412864a8f071acc73947818d2a172a3bec61f19111da66a888348ecb12d433f44bd894e0e748d584bc8e9f03e4274473d896a04c43fd47338cf204c4081472f826212d4081470190aa0cda012c0250455128e2ad84a30d511bfe30b8c8c8df3) (q (ReplayFast.packedGroup 6 0x7b60f6821289c704d426b84e31b910f9e1bc83e6928b127429584a09267038c984490f8a024aba2e4d2af081a149428c45c58b8a172433f43bd8b4a0ef2480c0d501590b4e34e82d30b8a19fa47ec0d500dd23ee2158e6691ef1f9c72443e787ce0122478ce7b1ea5236e26f84d50cfd23565578dce918330a45088115168116ce54887f688cb2ebc7d1431f863e3ebc20e8ef6863f108420b8ef4824b0154092427588ca09d42d9831e916f28b408889de9163044408789e48eff129c3bf8508915f0c3c1898b8089cf153c27380c8915703fc0ad48a786262a8244dcba717e60c34615487d87aa0f3476948718952243a1f1c3e30b35199614c830d196d12fe245855a89770454696402b805622821dfc60f077d1296253810f097d0cf647d887111e224041fd808100f601f425d9014805700ac252833d003200a4091807b00fa062c47b85d30fba180c4b8433d894a177c677833d0cca0434276887c8ccb19942e94867821a174a332c60119b20efe29783a51c390cf6015807b00fa062c4bf81051a3e33546968295114d00ae01584a50bbe22bc30780bf016e2e841cf849712c63872015c8a111fa331c25280bf016e00ac0e3852d067a041469a83091a3e0efc2ef88670cca251408884f71291219e46a811109ee236a332c27f14ad0cf6663833d116e22c41fd88c0867b331c45b88b10d7a00ac4608605094a0cf452b88aa867b1294340863f0e5234b43a48664805723f40e2802b094a23dc27b85df021a21f2015c019005223f40e2811d00f601fc015833d069a0d4468982011cae3de47b18eed0472226a19ec019005223f40e2811d198e24cc19e83451a26219a499c0811f1a01fc7bd807d1e8a3e1c17c8933124e0fec49b48fd817e02dc0e788fd1142331c68f81c9060e01ec03f861104ca07dc2528cd91a1923f61df8cc7094a02fc05b81c9039e25dc47e4d1f8d7a1afc4994977860e006403e84810ba604140888d530a6225da47ec68111fa23ec47886bd1a8934363408d0d114d337e14a8d0494af1a046614867803200a408e807b1142219c458889b021a022477743bf9a3e0efc52b4cc7817e02dc663807d1bfa0722663c527198d2e86040807b073e1122273c6c1018202fc040807d09cd2e2e36786d11a5d269630991649337182c5d04799852a360227cc5d707ae337a252c8c7094a266c25285d7114e02fc05b8029003222844d2811d024613e469b81cf0daa1e624d2c0bf016e01ec03e89a510ce2e2c0c549a5817e02dc03f807d02ca04340e38f431e9e0be47aa44a58bae25a425288731119266e05f83288f3301ec0148019005601f40c5897f0f32048c26785a2931b183c665839f1c3925fe18487aa856719c4159495d931a266c4d2897f0816257272bc8c11cae087445347c98c1e1f22750c03300620a8a685c60f0b35032e29783a501961fba373c6bb0c0a1caa012c265004a342a192c031096e0c9437385169d3f1b045fc45fb8c220eac2fd4e9b84ca3a6606d80a29d2f160c0fe87ee9d2b1aec301807082130a5c08482a69c9b0c3c7268dc099771a3465d898e88bb10f418e42e581a2117420d82e49d2728c408889e29d2304445b7495b861a453c199821b12b518561848614825b04b428b4e8d8c2216726e5cdcb006911ee23d8bc286871ac41a14e538332394a745c6c10a461b6240bc04f102d3a266e8837b00093a1667e91b922f539ee73d8f069d07183c2d140f781e603dc28c4cdb8a62134242cc0cd00dd194e35d860310b21d242fb8cdb0ca6473a42cc8590e5219443724d8d8a72455c8d48d8d0dc539fe341872a9cf7059c8094e758c22239a738c0390115053e075814e9cdf0c1c0c84e6d83e208a2140d35d050139ae6d7811c9cd3009c0a14e6788d233ca3e0c29905fd1b9e0d8815a8777015c1cd8034802701dc134822f23dd00362bf86e68017002c1dd800d00261f02730c37b1aad0b0602e805f0581378e08784c2972718646f1835f04fa2e4a3d4c7a90bed397e02b8dd6905b10bc4164e5d8b6616a488b4ac78c0618245634e5b834a01f407091789cb306940ad40ad80b602b272bc07f00f6097444d445d88ba0db41dc434986920cf436c4e4d9c9a1ec20a5c5230295058e30481629ca344142d990fe9c9b1e6c724c29505fd391e09e87a69c8b0f4489c4e43826e3a024d1c9a300dd1c3e38786a29c7f184406585a09c0f07c41154dab813e36aa1a9c6ef06a51876309861c8fdf183c3f742bb819e0aea6fec5211bf9368e2938da29bef18447034bd38d7237da190c05d0641213e183884e88970fbc5e9444988961b4c22447018e024c92407c683101d38f614180c8823f01548cb811e9c7704349924e37822a4c921d6c055075938d607093089c67191419b4e2fa38e38a68d393249c4f0a54712c10d1a2d388e253810f097e46b48e34d819b023702710c6030c1231ea70fc22b04c934be03e807b1a5d387603d8081089d386e03e80810a39386641487bb088d385609882e29b972a446e54d8380fa01ec05b80bf1b05384e33e87f681db03b43a64e118b020e6c2cd423b8a4e08ea707c5a30b3a16041d64e0da43a00126ffc67b0cda0b826d4c5271bfd0a2e18381c5051508ee6d4851d047606c40644e0b8d3a1742257c4ab095e472a704c4110009381e2c181fd0b3907960f2822a9c0b) (ReplayFast.packedGroup 6 0x198c5a084f3115d198e18285e916262d0c184804505721a4418c86d70cc646bc29a88350bea1e6c723479185de043c7c345e9860a0c2402282b909621b5c3c883050612011415c82950bd22e544f38b8d09e604545c887e30a6a26142aa47e389ea1a5c18286d706123c5c368877b0bc236522f4c3050612011415c87e3162213cc61f8aaf0bd12c4636b87e30bea04f41848045060a0ae419381cb162230ac5098b7d822238a47714b11860a0c64453c2eb20911f8e184804502420c1415c83270a92072c17587e3063241223f1c1cb185604447a945e9860a011418488c1172a0a5436b85f5027a17a43e047918f22279c4b98b8c8f231a348d78d15106a20cc768879b22ae0c643d387e30f210ae636b8f1705722f345bb869117822c8c4f88115052604847128cf717961e3c27a84f3177a2f140e58b7d1ea61acc7b042b9864e0ae44538b3313a62ca45888313115f04840e5810f1ea9229e193812103963a944aa82ef09ea1acc4538b89180a2f6c67b8f6116fa1e3a453cea51eaa3d8445388af16fa1ed47194b7d8e8a1d8c09d83df0ab525560e58f5285730c9c27982ef05722c445be8b8710bb3a943ee42b985722ccc46c8b30857304841498ea51e723e1c15c83131e1e304226dc60317dd11de3018c00837321740dc42778c0629da139c53512a9093e2e282e2848f2d3c5f38c210f3231fa07bc27704e6424a022c0450dae0c2427784eb1e2e133c182830903960bd44b5406f8a060972022c4b106121b5c26880450cda136c07b40458dae13b418484ef096213442758f17008a01bc10ac3090d9617ec735406f8afe179a022c3091b920c140e584b10dae1b2c36886d50b46166c12d824f048e1c24336857f05ea1dec75b8477064e08548258f07208240f48268e73209240e402283d1019e01ba07bc5fb01ee047278ec2c3064d3c66187866287cb13a41f683e50b3534ce5968b3d1a662db278bc4dd044a17d23f1c13d0fc53c5635e8c411bcd3c4e33886770cfa381a787cd171665325e64b851c9e1303fc0b04c67891a1224633464d8c161932287c5310a1d21f61e9887c864b101c1924565835615926dac02f1b6910261f4840892c714ac4b145858d361612782c1a725a10e5e2978396912f48ac44b485980722162416c469105918be291862e814705f405141ad835a47d209fc66b0ce618b409f85d088bb037422e423b896208ea781c3051c3d119e34284668a7f1a0429f49518d0625426dac01b1b69008e365802292131b04484491b8b02246a62cc29f18b10e0e1bc838309a1102623584089e03036418e4eff8d021a145b2436f81b20dba738c05323790d1e1188e7086770cec1a386d8849719bc1254915922a444a24bc52b0c1e125c1cf84469d5f37045ac877490973abc40846f3909615522bec57d0de53bee30f8ce49df3084c8ed85830b393bde29c81da9d9f187c7674ef5a0e21acc8284d438c12350a779c57f2602172a0fac20f03e93bc617487d29ddf15fc3f7470f821e1c3a776c63b06653bae2f089689dd3180c6b24ee7822a130a771c11502d13b868658f270462439a76fc6190c3e32b2658ccaf0c2e32c276ec5250c1e101c1cc844e9db311bc2504ed581fe3962769c18d02693b46615811514253b3e411864a9d9b0d841204ec99222179a762c0df039d3b0e75087f482470154267919702453ade0f682e29d6318246a247778d061dda6cfc48b1b3d20be35f8299105d217642e8eaf8ede3702756c72b0f6237026c5c6851b153aae1f984989a4f046c2678d269d5304340888a089d4f1c641558ea5821a04444fb4d1d873e3a0a285d1c510ae0bfe3cd87890a160bfa64bc15b02c206c428b4c799d9e106c7664c6d90c23ff260cc0830462021a45bc8b7021e04345ab40a781b2029a607c4510a4a4abc224406f80de1c5491781df181e2f6c1898bbc981f0c3418c8c189707117c5c14b739292115c68e4aef832201340c741cd816e02fc0e647d18b361604476412d825a33122eec7d1238d028e06c804d0145143e28784ef15dd143e4e485230a5e14a42878ca918fa327c2ee88090eae303c5b991c68bbb36fc2768c5a8a1f272429184cb0a5e14a4369850f192e31e463684ed188e17743548835107a1d5c3b185550a0a14bc0b4810d16a131e61fd86050a46219c5b3450f9392143c2978c7909da18144338b4a98f313b4623450f8a46334c7528603099614bc2918c6d0d021b4c2ee872d0d4a1d7432d850f028a2fa22eec5d70bba166c2bf8c789d4b1a042918cd30c0a3a9424384129d4b14a45724ea3955e2eea4b1c66b12c50e9e0da859e802b0e9c00a43a38afe178c1d145858b0a0f142e54e678d122b7a72bc10d1a59373e32b84329b9300c400f811c9b77043c08889dc9b03354c514810d16a5354e087811113b534d61f685c310512ece0408473176525c64b88f1f1e1e08bc78c41d1892e0742697cfef1f1e04dc75d46398c72191c32190fa9a1b06c48e547d38dde0c1c3e94cd581c645da663c2931c4932de08a8baf92a6130a2fcc6030bf12e9e30885a097431d9c30586c2970303740504aa18c2636ea52bc67b0cda0b7a4efc45903461dca4bfc12112d510d621a8cb492ef0c1c1af497192e2431411a908292e308e4118907c928b10d465c449d893a251425089638c26239a4a4c3d511f9)))) (q (q (ReplayFast.packedGroup 6 0x145c49e81590d961dec62c838100ce386c45580ff15223c4c05d809d04ba12c427486d70a2e11c4250408f851e023a12ec3050dae1b5412e424f8d96093a12ec451051a397c12e415989621b5c28b8309044a13a449e82a7034a0c14184822500de0564276812105de25aa0acc30909620a9c0ac86d70a2e0894274838108e201bc36584d30b82189c151463986ee1e9a313ce9709fd134e36b8309044a1dec25882a702b2145c274838100ce386c36a84d28af70c343e044d38f9215fc6fb8e5f0b350a9e1828309039601bc1778843044a25aa139c3771c910216187830d13dd01be279830900de006c182827314ce0c14184801b00de09cc27784d3010a2fcc34283090dae13bc00d86b90e5a1d8c361875f17da3a942bd40858dae13bc13984d30962362c08a8c9d0d7219845f48c05054e05a43c7895102de04f43b18421010a1462269ca0313ee1ae46c542738dae09ca247cc1d071e3052139c4ef091e1afc31384f504e639fc3d88dc116a22d2c2698b6c84e71afc5ae830f1b82088c3d887af0ca219543cd91570f1609cc6f94627966e2cf459c84d309ea2cd2269ce7f101236fa247c4ef052a1a1435f84d30976123a269c6850d7e0c9450f8d4514550c9614a86bf1abd01be34b801b06120c1436b86cb0da21b5427a879109de1ad42798f1717a601bc19284d30a7622240fb800c8a771a0c73f87b1101214ec361875f0c4e2db46e08b3c8c4f1b5c087857b8aaa09cc0b4453b93ca37044ea44d3839612c42698b3916ba0c3c1118d77064e3c744d644d38d0a123e42986c30ede04345198dc114110c960e58121064a27dc5f98bc116522f444958bed1252043464486850826327411e8f37044605a42028459091e14ec18a9268864b072c090868304aa274c5928b2d021e104c57d880e84ab1a0c75287b680df0c24277801b09ea1a5c36b8f1709e61dec29a806f198a0fdc5e982550c4e0c94086868517a621143968d2d22ae1d8c32e82950aaa134c371432597a60c9431e857a8c4f29dc31386388c7b0a546af425584aa27946c58a3284ab09545ae8c8704b31a1411e42558d06091c11e8b6c80df1e4427986970dae0c2478b84f50ef6153427784b10d9622ac33f806f04b20954741843d0c5a0c1418481cb024218f2037c51306121b5c36a820b11e6164466a806f22ed18f631e87e39ec2390c7e5463d8c7a411431f90728c7b192431e90468f230c1418486d709de3c5c27986b30242072c4b546638cf63ada31ccb6910d62d5a2bdca2f0c4e28b2192c9ff0c4e27f215cc2951cad091e34281150f6d06e608a8852808b1a0c3428a6e8037006c27a82b90a6a0c240228609060a0c940dc86630bae15ec1238c1b0c722f72123c5d70af625cc3f141b9864a006c15c85490a6a0c240dc869f008a182425886d71c360c146fb8791048d13ee3018c60848f1f8c123897d235e20d441e91c10ec613ec5df8e3b166d1e4636586d507fa26b44a782a1114913ee27d855517c113ee3c88f190bd10c9618486d7003606e434f84b1060a1b2c36a8813073e0c942d0867b1e2e13ea192c01b073e1b2c36b8309064a0ae42a586d10daa096c1f98c0e90270c1418481b90572153400d87df0dae12c436586d51136204c662842b0b363c5c33d869f09f70bd427d48138d3e204a44dc01b0dae1b2c36886d5073e347412d84509027089445582f51d6d1f8e4fa8a0713b2289c51282950d123c6468b8bdd022a27d23c8cb271e322d4200dc2b90a92011400d84fe8cc72894123cc63169e045412346399d5e17a6513897318c915ee59b8b2716a22d3c1878d6e89f726b475b401b8dae0c2478b82b90a92011425883050daa04840e5801b006216041928c970bd2204a00dc309008a048415c85490a6a13ec36b8f1703721a7c30484b11c360c1436586d10daa006c5488def036a26b475b81030d6604f4289863903ee096c2c8844f0c0629dc60f8be50af631f231cc6d50b46383c1c58309060a1b54316866308fe23cc12a86388cc7180c53b933d0cc6283c5e48cb7184d198e33189ff0f32292a331c53d15c5006e36b83091e2e0ae40dc869f09621b2c36a801b03fe325c00686630cf63adc6ab86b307523a0a331c3050572152418481cb008a048436b8f170daa16742f4c6b312d50f962468146857306e434f84b10dae386c18486cb0daa17d428b82250ff6019c1c082b909ea1dec4d685e900190ae615c84b10dae145c0dc83090bea08943fd830507ca34d417a82dc87cb12c436b8517061217d411287fb0702019c70d86cb0daa0f944d68d4b0bd307fc54843e589621b5c28b83090bea08943fd847107021a7c18286d507920f9417a8dfe876f0edc6fd42b98dae17d4182934e837301141848305057217a433181b9061a0c3c4f7889b022a1f7475184f30242072c1758f5283730c1418480450572198c14a85e909621b5c19a87b10f6a47043cd8763054e392409e8dfd0a3214d42aa8791022a29040dc89ec8f23321c0dc8ba48cc717a41828309008a0ae4193866316420c3c3c889d1115e2c623c8c9d1163213cc09087908cc717a41828309008a0ae418685ef0bd20c14184804505720c3419381210cc613cc4f1879116b5198e184830503960c2402285e9060a0ae4193830d114d17a61828309008a0ae419385e916862c4c4ea8b390632) (q (ReplayFast.packedGroup 6 0x1d8c60583e38c8e156a1dbc3090a8a044c35f8085020a1a84340806700361b5c36584ff095213446fa8d3d07560f8c2bf83b710e2221454889ea87c728846a2860514850ede36b84a909a20eac6fa83090a8a0c1403381cb00361b2c2bf82f510e225ac78484dd09c2404c8298505209e02042258b79199e27a21b5c48d08250c8603383090226043418bceaf14810c5630184328227019c184811309da0b0418a810d13f50c56184811309da0b0418b85df06290c5e08689f2862b1aa441e8763021a156c24689f28583019c5968b25091a177c251423d901a2cca089c01b02262cac35e8067165a1a0411e8705082620dc245848d0fe62c9c59287df165d08f618484da82270c247524085860a0c2404280cf022623645014113860a0c2404280cf055a04342f788d90479042e3b78e32819f27c40868b22810b1a34340801b060a1afc14c8315010a0c5c1e58071235e3a54304883510661fac3c980cf0582042c08a8113167623ac59b84a704121f7c417836b0afa2cfa18bc30500ce0c54042868d235e3a5441e8763019e045459e88e11669033e1848305141d0216033801b060a0c2418a86bf0d1a041436b80710c1202142548321062d02161568c25184628240428db70a72033a190c68d235e20d43cd829906421e9c7128b42864305147128b3a862f28243ff8a06862b0c342f742b98c0639fa153c33516b249ea147cb65238e278a139c8b1146604345ae425d8c12461212cc0290239093e30c860319c9088e49d82230c0624da111c02b0ade25020dcc67b0e6505660a28b7c82130fac1f140cf828a142a042cc33168630ac768808480db22c4042406780360c2427984eb00ce06e403680cf021228ec1118a31010a2802084ceaf10ba27da067c6b913c6274c3448071235e0c3c41f8d750ede18ec9a9406d8372019c27984eb09e2006c03680cf02122cc40ac8b2a8213388c7578b64819f2d6c7578b2880db04343cc824f19120c5418b806d17e224ac5f58689235e33c44518835106620f433382970eae1e248ab874502de04e4067832124ce34e4230850880db0c5c18a8c89021a1e643ee88dd12722f645fd8cfd0fd21fc48ab87470ece04ec09c810900da0c8493386e308c21dfa127c10d04ba096419a8bfb0f621fac67e41b989d613cc00d81b9049e09cc08a87dd1822388c6504273821a2fcc7178c8484bb043412c8bf11c5e320a12cc3350f621ecc8e088370df5093e5ae8b331c462d9a0dcc30913ca13cc18484eb003628cc0dc8a3b13f2399c6a98d14837306e442e8a00837302145ff8222810b254c67e406789d613cc00d8309060a019c0dc84eb168602144b98c2a810b13cc61f4067860a0c24033808516762ce45a08159821e211a042c067010a30c46148e23179502160338689021a3454037c7dd1781019e5058a091422227c4ea401b86120c1400d806f00ce13ac04281590373284c50889f113aa0a547548cf082b313ac0ac86b90b9e1c148d2848104b905660dc88671685021603384eb1bfa04f4184801b010a0564127810f021a12045ae424f849e3a9408883b714650566042806700de13ac2e7801b02b1093e4f28eaf13a5056627585d309022ccc5ae86bf0e410216184806f0dae019c27584f11bfa08942a48305003612c40dc80850d3e1fec3bd82f502b1088e749810f021a2d6a0acc121044a093c76a896a810b048419382ef155e3e1c1128fe9026e3aca033c085060a0c2400d806f00ce1a7c2408158810b0c141848085142609645a14085860a0c2400d806f00ce1a7c0ac8223047a09640428a0284b3019c34f83050612006c037868702b2346c6638b88847b37c459942238d020c9c11e8223168508f612c8bcd047a2e5a12cc681064e088a11ec6bf1285088e11182ef1bb905660ac8b75187e30445dd868504b1056655786b9064e056411e827314220ae45e542738d72088a11ec223168105661778dda80cf01bc18283090036056403381b9047a219c5018325146508f65998b5d0d7e14ea033c1590dae12c403385190a6a331403783050612006c11e8681051e219c5b6827316650a3e34083f7148227945018a130d7e35145138a4b19c24c943808d150f1a1e3c32c87490ec617dc320855884b31afc1868222847b14d426941598dae12c4033851900de0c1400d815904b21ae436b84b10a3214d4037830900360a9c187823d0ca21a143c586f316d508f635c87bf0cba08f45b58e57147d096635c8535186e09645a0425d851e2f2a0acc6810d721b5c25880670a3214d4182801b02b209748e78d3284bb1b5c25880670a3214d400d86810d7208f20acc01b1325019e033815900361202033c1590612006c033825d1665019e00d81590d021afc395880900ce14d4313855516d9189e35f81590d020c240338535003608f44338a4082b3019c29a806f00360564269ccab16ea304434282738d7e08f20acc30900ce14d409e806f060a006c35c82a704e62d0414a815884e709cc5b5884b0aa909ce18786b90d0a09ca153cc0304b22cc2147c8c1264a2d020dcca4d16ea304464886bf0371019e184822500ce13b418281cb00de0bd44bf425d90ce280a0acc6b90d0a21149698159142237ec50041598d72395a033c6d7061208943bd8159096213a4037830500ce0bd4127406789620c2411284e90dae) (ReplayFast.packedGroup 6 0x19c54f806700de006c56e81470215019e085806706120c1411684ef019e01b408986bd021a051c0e581211ea60bac1568a951b16340c3f887eb0e8e1d7c3b38809011e3a9a089c10b061213bc03689b719be26f2036c01b061226fc277801b159a01b400d810b022a0b02067c01b00ce0c240858ad909de2a640a3811280db042c037806700360c2418286d70daa01b45e28c2d141a30dc0a284ef184a13d471b8115094e1e1c3c791a90e961d441ce856d09820fdc041838b089e123a036c06d00360c14553406d860a01bc03680cf02d630a461c86bd02161a142768c170bb612340dc8ce50c2e30ea0dcc603187505ae18280cf09de2a92067c22d060a0c240858cdf019e33f43f887eb0e8e20246be86bd0d0a340c3f887510ebe1d9c3968111264a0aac04789f08217042c277801b02d629c45338e2314dd05ae18489b282bb058490b815d020200c406383c909d1042e033801b061201bc18286d70d961b540858b3113c62d940a28b6b037220242ab847f091a122c5a48b4f09da2d6c253816b01061cda0dccb3113c62d940a28b410eae1e6c3c4828f0af62ec408281b916b5042e033806f00362d9412a8b6a80db01bc033801b021608545b58b6500da095629c8b7480db01bc0858215166201b400d8b65028a0c145a0825505fe2682181c1b1242d09565988b41061e2dd210ac06700de0c2400d810b00da0c1412a8bcb1862051410a88c118520c0c3d28bb0860736c461f4215860a01bc0858255179601b400d8c31028a019c61b869b187e0c0c3048c21042a34f2181c30517961afc34284910e5a21143ae8d8d0f8a17cc61d425584aa01bc00d810b00da2a7c992878f23821d2c3d88169028a37046504255821a01b20a3c10d1c5d042e181806d02160c5c717806d021a0c5a085c31700da0c0c0338309060a1b54190810d028e178435e84ef02422fb40e5825519fa1fc40858f60828f1a1435e84f50bc213bc09081cb1ec2051c5e884a504aa042c3f8414786d612340a34321819e003413784ef03ee0e2c2a08bc0862f299c03683031c4613bc537430380360c14553806d003629c4177c10d05832a5c3cc8ade80db006c18489bf00de019c18486d500da277451f800d04de13bc0fb838b145636ec2a0406d80de01b418489c680db0c2436a89b300da13bc4de406d80da20243f58209071609ba036c5550a7201b450141598ec62382089ccdf145502163468d7280df044c042806f264a1d9c41f8cbf022601bc042801b0612056416082ef09da4c948e087b1066a0c3c50e42efa64a47043d8878f0e9637048e384ed189d0b06089808500de0564992878f0e96006c17791c705810bbe042811306121f744de42c18fba4c948e087b11b82321211ec48b0c9d056600d830506120564089806f010a08f42768a0505de304a11ec7dd264a1e1c96991a9052a1afc6968c23141205141814159822601bc033801b06120c1411e8c15185a28342768159184908f6089806f052a021400d823d058205147338d168583044c04280670612285c27687dd145508f6089808500de4c943c392d300ce0c246fd82c1047a2902160c113010a01bc992878725a60a542bd80671172006c625897b1cce2ea46b983211a9108f6089808500de4c943c392d3052a37ec3c7874b23521afc0338d2d02da020c62984ed047a107c1ce8c86847b044c042806f264a1e1c96982951bf646a400d830909da17a436b86d5073e1f4410585d707ee2c3c6b9406f847a044c033806f00362fd435e808509da2f542ef84770d0219a211ec11300ce01bc04287dd17d901be0898085047a0b040898085060a01ba160c113010a0c1416083170b722dda18bc309010a044c18282c10ba627c411682ad062e2f1c3458769235e20d441e87570e8a1d8c047c13b027205a40b7855b01aa00f42028423011d0c5e34f83050612019c04286a10396085417a8f52842b15fc10a42c18226021411ec23d066e228c3d8865d132108f62e986450ba61aa441e876307c5044e033801b02262cb459582c1101608f2160c11300362cac04287ed19fa0b042768b288227044c033801b060a021418b8b3d16be471c3a587b51b822db218bc11300360c1404282ef16763abc5b341478c8a051a177c6bf0d02471c2ee87590ebe20dc40886a90c86156a089c3090036276c03389dd13a60c141db4085810a006c184811305de3602089c317010a044c1828b391d5e2d72177c3170612019c04282ef02260c1408783b793aa0edc4f242ef9b762d52042c6cb0dae0c14184801b00ce1a84082808502260c5c0dcc1cb09da158425484d11bea34f41d582ef067a06e2177c1cb09da2c7458a8b1b162e0bbc4e88487028a404c8288d71242d0c5e042810500360c2418286d70d960c5c25184a909a213b46fa83ab0896237c0dc810d13cd112e0868878837312a4548890d135a06d40dc9217018e06c41e48db286070c0c230844b0a19128e182831706123aa2230c5ed184d112e29c8c2a862f043418b43eb8bc6352a190c5e308c10c5e089806706120c5c184801b02260fac1908085076e224444a89ef08961aa48d785d70d16291c230c6cb0daa37dc1fe857f1b79112e08986bf0d0220d441e883f0e561d8c3b786f887d73abc51e43b78a723c62190c321021a044c35f83b70d16228c34591af107a))) (q (ReplayFast.packedGroup 6 0x2b9c3ef8ac689f72f4c5d5425184a2226227cca5904fe2a9225dc1151a4612ea272c105094d0df635c86bb1771040e1be8102829b0e940a644db8f66097a1cac115171d0df61ca85df0bae15fc74681f706fa34ea233c2f10121103e06c826287f314d43a343958bbe0dfc29d8bab0bbe0e52188c61306210f8e27c840f1d960f6476b43c39b9a3aec1eb9112878312a429185170a3a1dfc2a688aa87771a2437243a388ce07dc2ac838b1aa90e560378a8086ff180c3058afc86fb01bc48c8a80851f266c527427186122072125c3991a15083e30484fa835f013c029819482eb0e94685414d8a62175c30783e31d0604643db413f9212160c2f641098a5a1bbc8d140718c06182463a406f80de13ac038810309e201ba038c06f09e204242bf806f0d4200ac69d807105ea1bbc09f86010d8e1b4c36a860f0c2205d48e98361038a380c6bf8817009e15dc0a6863a827f01bc350807105ea1bbc084857f0bae166c02b813f1a9e080410783050d82148440e413f8212175c2bf859b00ae1a7401583990bc6083c09f827080e334ec2bf85d7035e01c42cd41af821202442bf869d00de175c0d7837d06f60de445d837f123a0b5c107896b0a42158c28b420f9a76177c5598ab503c7337c549413f8afe1a740f184db123a04fc46d41af8056015c2f185d7012218ec0d7820f051d06be272824a8213175c6aa8d4b0d8e15fc01581af07460e542f18109051d06be69d80718c0201c20bac5df10ce26e2084c20f078101c62ef8993157d01be037810309da01c4084838b00de06bc35d860302e904262eb85a30c0201bc0d786bb021107762c8828e80e301bc0d786bb03ee180c03841af8bb22b9a038c071090214fa0bac4810cb5042624080710d162ba2081c5df02e901be084806f0d3a00ac2eb83c3123a083c1fa85d31de61cf2037c1dd00de1f042eb857f1d1a07fc01586111c2212a431d85e90b360e9420880051bee00d409886c90bc61a7426783bb0f22040c3fd81af078e0bec31882bd0b990eee26c8ef283bb15fc34e802b0bae07741b091d30f8212a41fc859900ae0eec31d81e30e6d0fe601585d70b361b1c369865886730ce41fc41dd8afe00ac2eb859d1aaa1b1c3e0839b10e20a7c0ee47c18d4213fa0eec57f07561d72084c57f0d42175c3e487c10c221f443ef8109093e080c0ee47d18bae15fc308859b09320e9427f47c18bae1f243e087df093e080c1e181dc8f9311ac23781dc8f83175c24c860f1a9615fc68580570402136c3dfc2031db11e963d287b78bae3844015859b0cf219cc33686588ef71dec002465b80e2196c345899d191914fe29f865d0d161d9c1528b708f6725b413147a78bc62432171c67b05c51e9601585d70b4616743c9c3ab03690b8e3368ef905c51e462f18035051e12d401381028f1707c412f47898a421b620f6ce1303d9052e0a58473025905560dd83070a4e055457780a51cdd1e1e0dd835c825b12ac291812c8eff1b04255867e8ef70ac444b475d8afa18ea3acc67d05ae13a23a8c01b04c90ace16e82df09c20aca272c67909ca382a32cc65909a11d1e1fb862e8e6f04fc26d47338e3221549a943c18d3a173470583c10c611c86259864e8e2709f437d47018c32350a37dc30b0dc51bce38987868dd70c2431cc09f0a6606420a2c1450c711b8e37781c512ed01b60368d568b831fd42e04553817a031c0e3441d883a154c20d84171e41154e88484211e45134e2698553082e1084718441d9e4a446c20e910a8a17142c0c94687a39639ba334c27d094515261848548858308e452a41af835e3502007c00f05810856007821484e3003c138428f801e0a3a32cc00f1ce119560078d26874f003c1d34653801e2eca08bc00f022d193e0078d908c8f003c923463d801e24ca2d9c00f0b6518ee0078b78836b003c0da44e7801e139a1ddc00f0775189e0078e3c8bef003c71a45ef801e396a23dc00f08f517b60078da88477003c11d45eb801e375a2f4c00f1bdd178e0078a908bbb003c3e445d3801e22922e8c00f1785173e0078bfc86e7003c1b9415f801e057a16dc00f05b5032600780c8806b003c01a457d801e45422bdc10d1a61158629d84328ab3267432d80708aaf184c47245498c26027c1324545860a0d8a29dc6bb0d72316a286d1bf0ab5142e70281948a1306940b881c689b7083c6cc44d398f238b2007c4d309ea003a269c00f118622742768bff116513063778307253912de1e89066894f148c40244a58c221852186c30d1bf2453a042c2930109128e184809f0c26099a247c3090c221baa23bc4cf1b71118630186170c95112e0e08da6884701546b14207840e3b94722913e883f19ec33886770cfa22042e84207840e21f476d4405891a122c5e743e38c1e0e9429785ea876f19b42cf43b58c12233a0f1c58303c616721b5cf0b02ce3d7219ac83f24f50c861178f0c862f1afc304888885ff186432942c1a2a21342147cd691b9509c6360867f097212dc01a424190c231b477e84212011049612081250b410886267812083b30764138822084d3394c73142558d0a04544c5421580fe45fa0dcc0bb018e12820c5c18b032a149c6ec416b826a069c828411380ee09a4949410b81c61282067cedf1961023e04f861311d901b66e483b480cf1824422401b80de0c2403389c700de) (q (ReplayFast.packedGroup 6 0x36c107827700e21f1c34586091d2a288a035c06b09da061a0f2c6790f52336a0c3c10309fd055633c86730cc5036e6e780da827f187c52540db886615bc29040b587560e6c423406b85060c1c13488cb02061a84264853100d6184446b83ab073602d46ea80db00f6090c2f1813f0262055428187f282ab179c07e834b05c504fe46080351d1a07d42f340db8c22099416f85e703c902d630888d707360eac36084ad19de12ac460863b11e501ae3508283099209a446580b5027e036c65c80a5023601aa09fd39303c204fc0aa81ad095e380417d89ad0d3e3ada0aac5311cde0704144413f8a620c1c1a88e6f032a04648e540b59982211409f839b11ae24bc66081e102aa04fc255839b095a21140da85310c5e0e242cf869d11ae1b346fa86c124160c1c271858f030e144c1ae80b509d1163e73785d10be904fe42285e3027d138e2568845036a12ac360853106a20d2c737858f0b3e1a740fa863b09c618bc23285130711140e30d800489ff2f4c34344c98d420a0c476861111ae465c27f8611060e14b40e281090f12008c21a8005241e35fa141c2691196140c2bf88ed05062e9c18e87a705bf1844182826500fe15fc5d3869d0bf60e6c2f18f0326c21dfc6ea82b103e2132416f47a791da184418285030afe2e9c1348283063a19f413246878866083c5ff8276824b36bc092450384d21a844768611060a0a0c46b85e7063a0794132426991961a1c2bf869d04d20c1c476861104be099c5d38d13013219f41cd85e30efe32d428187a7012224323d3c355068200142524503841a2432134c8cb0d0e15fc4768611060a097c1338ba71a260c740288f01017a19f41cd8cff0bc6140c10188710002087c00291d9259609a4978467d9a9e08aa096c12d094d07d614f81f488cb119401a867d078a13a22c7c6c707360eac2c787a68d0f1a844768611060a1a1c12f48f38bce3a32476c10311cf2bfc27d48df8b3a19cc36c48cf8bce235c0288e0e8d0f179c19dcdf704550b8e171859c85170714296828b0d0d0b7e19d834b05bd232e465882f06fa22ca465cbd30d1a040c56386a4918714c45d387a91c7d23063088583036a026478148b9838a1bbc18386a105e2214a3e3c11511ba1f1c35148b3820610ca417c603105d22c63018609144508f6304823c862b0c5453b472b8c22099a096cdc9025909e6340872b0ade1aec63e40b384f202ca457c6d704cd167e2f3859e8f131bbc3c448ab8c06339a432c09310c914563c28515154107be0f7821284a301fc03d80b719d5013e0278250904f1a044134387820a003e3ff800e811f14cc04740a191da01345c080a1088e02f41c34595807a2522269c6810ade1a94345897d1a8a329225bc4990d7a1afc78a8bf4863f165466683db096d090618f84d3026e09023bec90b089d157e259855e8dff1bfc30c877c914f1b044ab46ff8dfe323a452ce9b04bd22468a5889091470e0427447898d821e22130c68f1d9d06de13092c9036e13a244fc6710cfa0fb4274489d810201ec20e894c90f31b2436086c7000a3a2443c489b83c2042a3b2c69b022e1752317c4d9127a18ba390c8cb0062104208fc4cf023d11963b2872100690c7e18f84651f410f1e1e380c891330d040024895891a12245624891988a122c628488991123a3a2d5c1371fd516a629488e68b4f169c2d485ab2231169e84f85a72151222684f83d52145221683a8f11046a424a43cc4510a8521560dc832c87c711ac085420787c6081a1e6c6f50dbe0f3437043d990aa21e41ef83d91d6921e675f83db221d0f0e1e1887890cf24544338d471d7521f61d2849890f33afc89083d5222d21ce2f0887290d7185c94c48679a420f3475a4861a23242a42d5912490bb462c3d64855a2423aec1ee910a90a70d8c1ae939306591e0e3c18e8090971b04293881c908f06d43d348458756046c253400f81960efc1d2852f0c1e37d4476804f001e3a5c05080bd01ba4abc8d048439c0e1522417c6091739205e03f807b19b9204e06583a51d2e07fc007481180fe01ec132480f8d42179a3ffc3a5094d1fd630789231d051ede301856e861b1edc546830d0f6e040c34686a3106a470453b8d1113890c363ff87f502061a34351883f0ede20d43cd91c10f6e29dc4c78a61061a2a723ffc7b70ffe29da402c3271bbd1ffe08187b70d1a1a8c3fa8835238220fc3b7898f03ee0c243cd861112b62a723fac7b715591ef630187bc8fe715fc43847e98b2e0f823e8d34909451f2637884a48f8339fc53747b782060c5635d83148f67032c3f787a9823604640da479181961fbc08d8119077e06d23acc3e10bd62a823a3c6030e091cde24684608e1f0f4475f46e7821e04444eb46e58d0a1b9a32dc6710eb1112e182844a868f03341a345dd849617722b2c0e10ac912b60188db480471b24011424b8b02092a1cbc4ad072d19660c084cd0241195636586c71c3d17b63428cd68bd3131c32a45d980b6268a2e9c6030f5116663408cc88aef0f545b9440d84fa30620a5c6bf111104b6096840d018e210c0a54559878a1752290c65f0d76365c3878a4a89f72f4c21943a38de23a2a145c1c50a5a0a2c0798e6e8207176427d806f151601bc27d837d0206175c2ec852109da2a141d18a648a7f0c6442044fb8206176429084fa82ab02ec0aa45218c06) (ReplayFast.packedGroup 6 0x55e299898d035a064448b92af25ea055a0d8c1910bca1eb43f487d0835b06443c987d082af064404f85330612055c25c8da3032615940d580f50d2e0f84762867f0b22128a0c8c2370322165c6d583e108d206b40e283eb0f5906b60c882370b2e0f846d58469063614cc04f83090c22213431c80f30f263b741f591cb035a376405d81b10ac212744b187d30cee080c37e82c905cd064618d8533013e128c30d83330612027c0c8868a86670c2430886210cea19ac33986770caa374c31f802f1b72064a11bc2370637020405b80c112c208ba11bc24b0612198c11b884d01e618e211bc5330c2206ec19d88bf0c420d5c1a88627086619ac33980fd0292383435a84710b960c6a117caa11b560e7c2504067981232bc5b780670e3247043d886e280cf08dc1a58c390d22019c13f8b0c80cf0d2c61c830f045e16d411b92d303ee09f434286bf0946019c63b422f83ee08dc13e821b045e2c3434883090c22097a11bc34b18720c3c199876f0d0a0d2c61c830f0d7e0ccc39987b103ee1e6c2da821b0d8608dc58687070a921a42383c60918ed1b8e1a58dc118711a461a58c39061e2dbc2bd8a44890f14bc409434b86963022214c6030d2214e46cd434b96de32bc34286bf06962ed465686030d220c6476f91d086a734b430088a68697302435f8b6f0d0a0d2c99291a50e0a180c656434b995e04147488c8b06a614c425484d10dc6328c2148c9b16de1a1429c834b074a31da1a5cc090d7e0d2a214c6e3194604147488c8b18122dbc34286bf094e0e2c3838c770e4a020c2768c57090e18242144725820a3a4464583530a620c1c0c98157094e1b044cf80b48e0f041474887ff19151b8e74884eb19150d4e5228b6f18120a5465686bf0c06395a164c52d0a6a0b243778307038a1b8c1a982cd041a207231fc5a10d8e19fa2acc6030c12310a1e6c01d0e490c6e08180ce8533070406441af835e0802108c29505322992101c0910d82080c1088559003e1b04339866b006200cc31f82b10e0e464c2f587030baa0f3436f83cf063518fe1088559043e18fc002832710470d04106463f82921b04339866b003e00c401991930bd617541e6863f06370c6c07e4211806608422acc03304221b042ac8203a60646441018d8f00091566339866b029215640fc48158a5a380a406c6c3180e1a923e3c69526a11e9e30181031ac91e565a5871917b51e4e0ff81fd0069192e06c896c8b7f1b34006444d80f6020422642879d723af42828e6483a71e4c1e783dd1cf102e6342898a80170a1c0e98abb0f4e175c1438abd0b4a180c55f927b0c32359441d905701721e54136870d0b7a16fc0d1864b209a40e422c80d700151e9e1438abd02064152143c287137213bc4068ab2850f13cc3e38d070dda1e9c1438415045a027c7838e7309931324061480d821e04847a947c78bc21ea2143c28715451ea655c8abf0c3e18b482b4287850e295413f904083a7179c0e990548f4f2adc5588499091641423cbc8ad14fd1e4e82e83d71ced1e1e48b87ac8eff3d7473e81371f911df61d28e8280e3032c03847378d9e32f2231d09f08c64292397c06f0f2909ce139861f116d1b563c288be8a9f161c38241558cda0552259c4b3071213a4239854e8d1715f433e46878612184c04f85331bd90dae1b590168cfb184470f435b86b60d72331cdf7006a07fc2ee42798d3e178c13c80348cb7084c290464d8c2207fc1d588d68afb18442c181fd0b41136e33c85fb0af9103e20784da8c771b0429285568c5f20348dc8cfc8a431a7c290461b874a230a2f4c2a10e5d09462ed82508b33182c2cc45c3874a1fd21fcd1b707f2058a2cfc79303c9163e299860f1bd9161e305860314c115be1cc83a90bc50d6e987835a8ac31df424c41ed8d3207b416e452185423852289c1330356384c3fd45039b920e5a27fc6cd0daa0d8a211c5310236108c66d4323860e0c8c3c344f190461932271c6b91df5134e30c8a76895701fc03d82628323027c1848533109a12ac0c844c9a6b22162257c32d06b912b64898ed8895703cc6dc4433a32218f49d08aa087d70fc41f983e083b34dec0ec43b58d721c120fac58703e90d7e360916b000a383444b93110f450d2e3048ce8828b1afc0a2406d88e601b217dc1190bd10b8e3018b9285bf05946c0428d85260a5453e4283a3c20d7a128c61f0769024e18388a680d71a84465806b00e223b4049857f0bf62e9c1cd82510bc6370c3f9409380e215fc4768ba70c220fac035801b1a9e387c028867d114a097c049828c83130c24425418790ce227206dc5c30cb501c606d806b031201c44768309030e0e8469b88c284f304c475b40718312036c03586a10de201c447685310c220c242f388de80e31a840c4806b0206036c37888e70612212c35488350fd6334c308843300e21a2c13c838b11ad09e610782091d2a1824635418989d613c406d81030d42239c30888d70c220624184852d232e36e4467850a83130c24308852d0312212c2b988d7024620540ca40db81b613b416f806b0206036c14186a10de21aa441a82790d5220ec386860115fe01c400d8e8b05c631f46398737188d0b8e3018c6f18861e5c635428385be040c354883d0ec618242b082e30506134a171c6b909a50b7e27580da85071aec6df8ca884d319cc2d040db8206))))) (q (q (q (ReplayFast.packedGroup 6 0x344039806509b2427c22b84272126085432990a9214209ec9b48b84805313847889039034e00c4021813500520324068909f00c240e40d386a71eda031480d8167026a039401780412136109c05d4041834e04d401483450656173a018cf11015e4274021808b016605947b6804101a201cc23f90391d1e016c27084d709ba427c44490a508c60b94850808106f6031c90e909b0062068c07b80570ee622145bd40c78d3e369470340b39eda14841569039034e01940e3832f068a426c7698e59053e406c0b38d930175022e05780c32139010e23f80b31fa6010c27088888087010c0b28f111d1e00e484b808b20ea05049ac88fc8117010c0b28f11015e42747478039212e034402b88590e2e4adc1a380c7011502ce02181651e2202bc84e8e8f0072425c0689039026e3db402a817f0166429c1ef88fd0e2e4adc0a08347011641d4063d093045a4d9a059c0b307e211fc44490971e22165c2c9907504ce0b02021c0af213a3a3c84b8f1108fe190432490a9214e0f9c84f888907e2010c7e981371eda047c20a85970359010e1f8903900ca069c0e480c31eda13ac02140c381e211da057c0c71e2210841c5847f207202bc06c921d0185036681c80c91d1e016c21080d100e6369490e909b01b208b40778727256e1cc43dc855126920d5c1a780f9261e065c0d393651fa603dc09b82451eda196436c40f9a0720d3c1ab822d01de1c7c84d80c91b4a06ec31380f901ee09ec12290a90db2213c23d847502ee3db485290a10492406a07cd09b01a201cc81c80650ee6277c0cf819b214a3f4c80d847301f208ec70240d980ca0a22061d09b00fa01fc040901b2126112417c8926815f3a3c84b8f1101b2108439180c3057608b405740d982a23a3a06bc7410275032622d8459215211ec8524021a51a008205dc22b2125025e2708fd280cb035c78880972146032484f80bb017a02dc74790390ba2425c0c68157035a0364032836710b200e41c941ada12e41d407093590575063620a80bb01ae3c4404b90a3083642842108e612139032626c80bb817603220c4c3ed09be13542e04157812e428c32490a68177025c851848b017602f481c83731e22037c84b8157045a08e4057c231015e41d20abc0bb017a40e41b98f111d1e01942644151a5c2216206cc5972139032685280d71e22036406490a081b33a3c01c8097214611640328431012e428c05e841508420362070ce8f0b2a41d206cccf32139035e06c903881933a3c01c809721461164032841b086102ce1f390970c8242a2032c0972146019485383df1d1d01960598097017a03242de80648193032484b80df2071032685480970c82428a063c3db1d1d02ce04b8888815f120c849409781c240e2032ce8f214622241ed876d2139018e34983130c3e2662024c1f70cd1010e3738a15021a2d1a019c611004e00946a58e830efa00cc45b89e10d76006c36c844304ca086c30185f90e920114394403d937a043453740339d0618446fb802700660c1436c84431e0500ce3088e8d1a963a0c012877d02420e2c3368033055a010c3088d4b1bee3dac727803d045a084c7bb81d503f61d8491781df04563dfa021c04517a6010c031804915a2176c55940639372176c4e14049996e130c3148a7680872a4c2ed8a9a80670484175830d0d6a2a7c53c8aeb15aa271c1088603097500c62f1818c804f19cc0128611004e092c746859b073e00c49a0843d043e1bd432480fc80631b04339866b01fa1dec1fb919308564abc38186f508ea0f4c2e581f90291009e018802703fa08aa013c03126c2009401380630d961b0433b86730cd619d420a8611045a18fc1cf83991cd21b6c36e805f0066099c0a882b1008610ac41080650dea05240ce80b280674d8436e805f00fe1b0420a8435012e10f41218005015e1bd410f845501ae09ac320814900920b6c37086fd06da2e0c0ce8374806319cc30e86cb0d820094308803104ca26242838435056100c636586c90c22165c70e80310066098c105845108d2038c06440338b2e1b040128415045a4d041068033241245ac00286df1cd200dc05786fd24fe0af41b48b83242a1b743eb85f303b100ce30886c90b2e111c06380250065031e9d0814880674d041574031818e00cc0188dd103520832019c6110d92165c70e8793041a06a40d581a70cea19ac4518004804b0c2404f8191004a213431c80f3006626940c4858f1bb2374c063887904561b52019c025109a0c2431c80f300fa064404f803302ae1b14012884d061218e4079807d013e06b43c983991dba36ac436833f14a106b6012884d061218e40798191094606b42518309004a18e40ab86c50322145470341578d8a009442683090c7203cc03e866f0ce219b430e81570bba2e9c355839f0c9e179a0d6d34d2395055e0ab8025109a0c2431c80f300fa027c3c983991dba36ac19f91ca82af009442683090c7203cc03e8191013e00ce2a488bf0f264d3476e91ca804b055c01280330062007c2b88758804b055c04f83090c22009424a8575263a3742012c09f0c2234940ab8533089a00941848191272a22fc1138573025500960e181bd0612184417b88a70ace368c3c9802482af064448b81ad013e055c37889a508fa4bd443c824b07d61e1a0abc191122e06b40d8824b02ad06b655080e1045d) (ReplayFast.packedGroup 6 0x36cc8e5419d82660b54163835a83370a945394197989a2d245ec8147143506462b781dc831b16041c441859e26098a0c1cd2d052a2a7a0bbcdc70fed059e71080250c1905760908b7f06c2009c4d24157878e17520a8c43b0931053e9928a988143140c05040b18d7e02c20a0c1710241049e7e18e77026e3d5a078c0f102e6154a08fc2e90121044e3018478807b00f40878111136503e62c58dae819707dc08280cb00d5022e0e9808a81ef340467b40f1834a0dca077c1a90a2503a62bf81ee81cb0c2443240e18332053a06cc3bf090d035634d846481a70c0c0ae40cd8c0a1092064c60b0b6d02be13e8d9e8017002c55180af157e0c3c549400b94d6002c064853b0dda0c1c2778a9315660a54682811106a62ad2057c0c9019a29ac005811101a62ad429380af0a6a2afc549932511ba1bca069c1e314d502be53585f5015e2a4a066c4ef1565031e36082031c11002e06989b901aa0334064853b09de072c559800b0d6629ac1238601018e168a06ac4f30191034e06484f3137229ac0698ab3022a2afc064853b156e18bc55a824706fe18ec2ac40cd937229ac0fb853b01a6033455940d389de0322066c0cd04a90346340880c819b180c55d40c9957a040c55e8abf24f620dc340853b0e8e2aea063c38b0c0628646248cb717ad02ee09b900c81671a4c30f831309e102c6305872c815f04f447b40ad913e179a055c7e30596416a053c5710f0d02961258662812f1acc7c7408d8222293a045d06920c60f44740407f89161a146ac8c0d07f20a541c584e51a5901963f7806a80c30ae453b405b85e20b0c9bb405580a61cd2028cde10b3901362c085a08087030431a404182ea0e941df81e48077180c30c8370807301bc397927b107e1dbc77640318c221d42014c02b00f601fc660897111c5008600d872a8027000c72e88608023187c30c8ae6801322c44ec814b13e9000e0018f111d1e0044851903900ca00241c6801307960fa41f7909f08c642741b383b926ea1c7442c4013a072019400890a30ae200240dc81c8801340e400890a30ae2000c7888e8f00720334032816500121e1c250849908a611ac234846f082a427c850808d06da1c7c3b884011106064490540098022428c1f7909d07d2427c1b383f3214e0f2c0b290390ae2000c7888e8f10b2000c7888e8f0072033400890a300ca1c5438b9223256e261c04690a9082a11bc24f40039d1e00448518003085e428422084152072004c0b9901b02fa3db4074818502ca369409b8fd31e0a013426e83490c42429484d909708be141413680d30011000e01080112146126481c801302fa3db474781371fa600448518f0509ba429420481a700f60fcc85380030c7a0d1485485a70a22189484d40038022428c81c801302fa3db47478409213e0fbc84e836707e6429c1e581371fa6137423181732036069c01d807501d201ec84b80d30bb2000c2fb85a6804340e400885712145004e00890a32072019400985710391004e747805b0022428c22e909d207236940cb81a5035606a40d3901b214a426c7e98075026e3db43ea80a3212e105421780d304da42841b4845f06ea2e0a008ce8f0022010481c8065002615ac0e440138022010401490391b4a06a40d380511fa6072c09b8391050a3db2008c0410062427c22b802908fe40e403280430aa201440e38013111202ac0108065008240e40218051038e004c05580b10dde0cbc6d280290062427c116801104b6095c84b828101c1014681c81a71fa6010474781371eda13ac0904013808615440208031213e115c014847f20723a3c44480d5002600860538be3082a0144249909d00421f92009cda500ca40e40148041008606fc74780d50dde0cbc018909f08ae018412d801120ea093412b8012808700c484f903900ca01040e481a71fa6069480d80750352426c0cb918b0396115c030802908fe3694747888901aa04dc7b68285212e190413690a9252618cc94683bc808300c484f845700c200a423f903900ca05f40b981851eda406c7478889026e00ec7e981a70082073c0268043213a0d9c01d8576809b067426e90a480870cbc74780d500ea369402183490c42426c84b826d1201010e028806505a2111483a8cb9125e0934009d0970026424a020c02920723a3c06a81732036060c0c28031213e115c03080651b4a158c2b990a50db20674020909d00a20b44222892f014a038484b824d25c2044c8494041805240e40b9901b02fa3db47478563214a06742a881371fa6069c01d803108fe22240748075213e0d9c06a8457015a10c42ec841700060dcc85084750c4642a2018c02908fe40e40328da51d1e00c40208f6d014605f49858613071a010c1c0843708e200440d28c3c80874c2c026817d01461064119404180823a3a018c029207200c47b68041826e025a018c17d044100a681c803100523f4c057909d1d1e04dc7b684cf008604840dd93488063010c0148fd300ba3c44068903900ca369474781371eda487484d8031038e3b14284816502fe06042b1857320361b6485280eb008100c681c80af213a010c0148fd31d1e04dc7b6921d099e015401887d3024d00c6021903906ae00a47e980651d1e04dc7b6921d2136067c02e8f1101a236940e4816502e2213c80d80eb00624294020c459084e424c122920a8063)) (q (ReplayFast.packedGroup 6 0xc453b89070bfe09bc45e408f91f213bc4b3811112621f9c1d94081805a26544bc84ef14e62b3c018c1110f8500b601886ed005a24fc35c8081011e024e277892a811f23a403a8073090a08fc04988748103182c30488d30c762492016c6ed00ea01cc040823f012600b4539886f09ea23bc08788e1107205b2016c07500e601dc1d9879f0f421cfc3a5856d110e2004248860b0059020603c807700fe0ecc3cf874909de25bc3f0897480ff13bc47a407d90621e7a03dc07900e601dc38887cf0fc100c64818685135e1ae403c80770a8e269a016c87f0c7621a200cc01904b1006e3428412802b053c5394013801213bc009807d002a14c400d80310326027c27684a919b6063c27584ef005a18442bf849901221884438807b01f601fc4488d2e80ff01ac2cb81031d7e3e4c09b8ff2805b13bc016407d89de002417880150a62006c0188193013e13b427584ef0932179c00588950786010e2708d2e80270bcc0488012806300240218031064d010e02180318c2200c42678119001201f42bf88710afa0a8a03ec015003612a42118119001222340da8009111a133c018811909de12a400d8015084613b4004857d0b3600d4151892d0bcd01ee004801b09521a6c43882a303ce1e2a021c4cf09d613b42988015095200c408284ef00120bcc18688d521fa3acc02183db07a2440c87f80e50b5e11ac26f84d91d8617246d54043982e31745cc870b169100c627780150a6213b400484a909d6133c01882f3061a235440240318d8219cc335844b006206dc00287210dd6023c0dd86b7096500c636f81430d8205941d784e109b2464c38185b10f4636ac07085af0ea61bd416c8058802b13bc00a81790232046c03e8009095200b4021869b022e024443882a303ce07c40184043808601ec016801502e213b403f87a880f713ac016801502e205e408c853109da002400d81b9093201ec8e683112626069203fc4ed0086179c01683d880f7038c24c86130ac1010e2678014805b002417840158952336c1cd84ed002a12a466d84ef09d60024062807d004a00b424c80430f26165c2c880ff05e2024446d805b8786002a021c02102e64c4c6ce402d8a6213bc00482f101221844310896a802b002418684ef05e60c9c46a8ddf002713bc27587c880130054276802d0c22006c4088009026202d402140098036002400a890d0026160c25489110d3e016c265881d04260d0c173405b89da00b4308804389de235a016c009002a24342c884eb0b1a07fc27680130b02160c25489110c2213bc00d8043005a34f4253805b0f26461c48d80b70056347c255849b040e09f466c819703f2209a02dc69f01a617a2021c5910c2214c40f283b1095500b600984ef05ea002400a84a91222184434f87d9099a0ce48ed82e6802713b40048015121a16042c184a9122213bc34f801b1d6e04c400985290a5e00b43268278805b184400c80b70182204448d849b0b22061a009c015003600242548911121a160c2c0861109de193400982791cea205a009c69f001212a400a89111d6e04c448685830b0213bc2f3864d04f203a448d8cef131a25740218012802b13bc00a802d09da009c360861109de10442f381f2805b19cc01386c109de1a7c2548091002a020420883811ad6150c6d984e9017a11d41678156802b0244002882305e9002627784ed0cf601ec308859b0bf6005427582a10cee006c2f38009102e211c1e2818d0746016a004c07b0cf618442d084ed0b36179c2fd85d703ee0054275802d05420a4433b801b0952002466d87ab020a211c1e2818d00b6027405188911c4229e4154878d0e1a354463d807f194d028e354883523820aa45398a77168a00ea04ec499013a1aa441a91c1063e1e5204ece2116ea052c608405b9ad6150c23a80a2801301ec33d86110b4213b42cd85fb0bae07dc00a84eb005a0a84148801b095204b408e816109a21b3c02d80090a1d016e367805b0e6d002613e8e99013a1aa4344883510764704386819b05c608f453b8e250011027624c889106d6289451f8a49081628ea00ac07b05420a7c04e852f0c26387400a8205006a04741c08daa813b01ec01682a1053e19ec254852f0c26387400a8205006a04741c486eb080e067a03dc2a10cee027403d80b4813b133c69e829f054202b42f5867b0d3e00b400d84cf099606541e0867709de19f430881f7016a00ac19e84ab19b2052c13e894112763ba449b4015803612a4309809d002a014c70f402d805a02b633d85fa805b13ac308802c81470a7c1508035078a161406d8764805b028c33b802d0c2a072a051c67b0c22028c1508677016a168400d802d06221294325829f006a3844277922901be15740ce80d50159028e0168677003602fc0518611094a4c3c25540a38cee006c0168529103900b627586cd003600b42f184ab06ae06c2016c6cf0d9a19dc00d802d0c42028c2818f13081d028e3678df50d9e1b3433b802d0c421a7c00d84a902fa381c131402d853e00b40d686cd054219ec33b801b0396028c0c2817d01e204cc0d581a905ba03548ed41858d9e072c0d686cd003612a41cb8383034603bc1b780f19d8a0612051c6cf053e072c36686770d3e006c2548e1f1086028c0788383034506c669b81cc835b0d5499541a586b21bc20d1cdad1b6634aa0cfc2a11a1a) (q (ReplayFast.packedGroup 6 0x3b434280df0b4a25a42eb800b18ce2b7c12780ba81db011c04180a1010a047c18386ed0256037c4b485d700162d34304848915be0984128830b10563bc43b18dbf14e5037e0238083010a047c4b482e90dda0c8c183812b0bc231a45b08bf70d0a1afc7588c9301971304145848f23fd0216553808514e102fe27780828113176c0054085810613cc042808915b2011c0098047004a2b7c0508c410d721a142ad8eb11012020462f40bb8c5a326406f91228113020c04484f500150226583832f01120f92050c4f501050216305827f15be1ae43428cc28107028456e8083010a0c32050c08301122b7456f87a715b5021656e8073106a4704023802500d607dc5388719152d020e56e8adf020649ec41b80830d022c241da408395ba2b7c023802500d607dc08180851a12020a042cadd15be040c93d883322ae20ec3868689008e29dc5a687011dd221043898a7281072b7456f810324f620ec3868611008e0094042808314e629dc3808b4c810b0c1c37781c502120b8c74f4083808e00945ef8a9915ba2b7c081927b10761c343808047004a01ac0fb868900263154640406f820602fa023c06f010a002c27b8adf01761a0435c8a710142011c03581f717fe0aac12e8c5e808f021405d806f0016011c24b87df07ee28dc1768a38808f29c4050804700de02ec0428adf00162ffc6448ba3073e183c03981d1106a020c3ab816e808f011c56f80bb0d72044c61740bb810a002c03784fd16ca2b7c0238c31147604343cc8bfa81271f2c3a64085812602ec042804705be032c59d8b651cce46bc56f8835107a3abc46c87570e8a05a409c819901d603b2065c0bb01960e2c0788e6715be1dd471388350fd63b9c5f540f181960e2c05d82df010a320c5c78081196e3b9c14982970e821fc409c875f02d20664076c0ed02a5032e04280cb15b9036630180d0819702ec16f8e67010a1da40fb83cb0fea01aa05dc08513b628ec04980a10fba28a2049c4eb00dd0216279806f808e2a9c56f808516562d8c6e0830f0f5e455c0378eff16ca3ab41538637077501be0428b2b00de37043da808f8ec613d4096408585de26fa037ca73008e2a646168a3515be0c3c2bd40658206032a023c065008e2b740428073106a3bfc3de4065817601bc0238add15be1ae40428073106a2c2403280f080df024c0238add15be1ae40428073106e3bfc013806f10062d32037c04715ba024c013806b03ee2b7c344808500de023a049c093008e3bfc0428add00e620d43de8c9480cb011c56e8adf0d120214037808f03ee019403540938176024c0058085008e2b7403981591079024e0238add010a01cc41a8eff0f7a13b4023809315b902ee0238add15be1a2435c808500de09dc352404789ea13bc538800b159a011c07f40a1821a0444514408581762b7404280d913b602845a940d9810a2b7c08186890d721a943018092810b043c56f86890d72040c09480d9004e04143528603029602145d6414b95be040c93d883d0ec629cc276812d91c2002a094c06b03ee1a943048b4d19762e6a08bc61108ce16a2087c10315be1ae4087860b01763bfc2b4410f821e2bc45ff8b02821f2b7c08784ed0015043e34486b90bbe043c0658d4d15e9043e2cc8af0817713cc56c84ef14e226fc27a800b11c202ec4048081174503fe2798ad881e339fc64040e98bb6177c03340e5959e044453940df8c3e327a06dcb4514e5032e65d80cb010902ee688898111c1028608189730629021e44a800a80fb021c03e83211e3501c605d8ee480cb183c77780650a5e01c41d280a081ab1a0499b8072817f182405f40d384ee246445540d19a5a199c3bb40c9959e29cc54c8111175d009e29580271ce903060fb80bf81a2195c33092c0805b00b437b40bd805a47ba05bc129221502d62028a98815b31ec580821d17cd028e34e86310b95027e887870f222d02762df87c6812728e44b98c80811f1a8c41a91c101260aac1c3808e81271a8c41a91c10e3227e44b98bea811f040c351883523821c645fc86e517bd02266b68a5a808f123402380818222131203fc60b1b1101f6043840d046a41fa03dc4e1222501e630b8aea80ef07dc18b4075969e278c0448af280630d040e5402d805a01d4018868d0d12247a018c02d006246ba03ac02d006201ce03786a8806320d4018881900ee01e43f088c8806320d43cd8a77076624d2016c02d127e00b40188893005a100c3aa92d3010100b6018807900ee00b4445807d00e500b603a807900ee00b4201875b0eaa1d2496987e1060224d2016c02d00ea01dc490894b0c0601ea039c031005a01d403b8875060221da018c8c5005a13cc464803100ea22a403988d31c9a2332039cd8700e601dc3bc80c880630094277807f006201d403b8959132e2a6456786090d720c04341837681030ecc483407f80ea01dc4a389210c1201ee24888ea806300c403a807900e601dc38887db25a601ec49a894b060226aa03dc07900e61c443ed873b25a6182403a807700f617f42d6893e806301d403c8077128e25944af87e1103e1dac1808924805b00b427988c4805b00b40408031135e00b40408031130601d403c87c50a72269c03c83fe8063023c018807f00f201d404987c509de25d2049c7fd0ed60ecc0494031847e01d403c8077073a12f43fc838b0e92) (ReplayFast.packedGroup 6 0x316406a875c803f044c01d86bb00ce179c0448e1700f2339200dc01f09d6007434f8009095200a403780990da6183c27684d1023a39ac09880f30afe01b4736801b029d026625480090d3e007400f802909da235a037c6c704d100a61b08201023a07a436484d0803f043c02684a919b6041400e801f03ee02e4032401f89d60024276804d0952336c08281190d3e235c3fa86c70932044c736801f0b12179c33f81f501da00d401483c501fe0b1c1628d7923be218a014c119006a0f1417d401f80520e9a00ec4a907560264276801d00120434082803b0d760454032400f81fe432449e841d001d0076004801d045213ac1d5801f095234f426884990da61b240a1815d003615fc3f985a100de02a420e82c70481006e01d86bb021a179c00d814a80db12a403680bc81ff03fc88541038122030207fcebb030a444a05dc68510be1b0c05d818d01fd03b6081885f0445034e06980ec829700ec089849921be45141fd800e8073474c01c414983760a62078c12d008e05240a584e6818f03b40788429018d04fe09f8a42833f0fec01d41179c8206147c540cd819a0cc408b419d811215fc033419b8dc2002c37a401b81122b8453a81610035034e46880d2832f0e8443e419381122a2a0c7c183224106363b78d3e830f04b405a400b87a6002a0c2c3d10015060e1ea800a82f30f6c005416f87be002a0b6c3d7001505a61e7800a82cf0f740054161891a002a0aec50108210566280921682af14048e540478a32011a0a9c51b008d053e28e8046829b147c023414b8a96011a0a4c54d008d051629380468287148c023412d8962011a094c6c1008d045e3018d5081bf156c8dc8de280eb1a1403a8d0e81b71acc826408b8116002a06cc1e9054502b6090803d1f1101ae06c80db00d6199406f400f801e02b203ac00f00e901e60078078822b003c0c14029801e00a2033c00f00cd044e0078890819f003c067410f801e3562086c00f0c19042600786068207003c48240ff801e2f2a078c00f173d03b60078c7081d3003c51240df801e2d0206dc00f166103660078b1e81ab003c46340d3801e2c2a063c00f18fd02ee0078af880ef003c54f4073801e2932037c00f159101ae0078af280cb003c53c4061801e2b52026c00f02cd00ee0078aea8073183c1cc804c805f37140234027805e196a007c00f17a62bb430188b2801f0184081800f0f6e13b4569400f804e00e408180610016123401d8ad30012003a030c775106e1a040308ac7076901863ba88350d7201944b9806080cb00e40128775106a1a0403540398b0e1202013c039004e01cc41a91c100ca29cc4e0810d00290196275806480d71ef44e2406580ca009c03988350d021ef4569406597fe2f4c0138073106a09dc3e0403980ca009c03988370d0200e405f8bd30a9d00e601c8025158e2f4c06a802680732f4c340802700e620dc382860b14a6298c2f8803880cb009c03988350d021ef45714027861a009c03288b914e629745448a9915ca0a3418c8d5b0f3a0bf45714065804e1a040328a6514f6293c5338211053629da032c28d00ee01ac276806480d701ac57f806e80ef002c05d85df03ee0a9465d8767066a2a3a032c7df176e040c01e8d72804f0c3403b8065060a2f4c3408611004e1e24035804703ee031c5328a7b136629b453386090289031e340828d054a1d9c56386c280cb019403bc30d017e29cc54c802500d601dc562406594e62a244e08065159e04542dc406f83ee01bc5368acb13762a0c35c806504aa2b0205ec93d0ff502d628b80468133046c66d405f871e002a01bc0370d8e0c1c05a825f26c2099c04c84a3045a087c04886dd00be09ac10686c1065e0d041b780050286150c6b592cd2482114c05e40b5856e083201bc09103ee009405a80371046001201bc3cb0d821b1c1fb8d670a8624f465a841108ea1c0c1fa83fd06ca052491291db0bca0bc401b86dd055a09d205ac0bf09321bd406d80b50e321d9c41f8823018e0ba40398890817f14b40e2820d1ce9027e88691090a0a409204dc6d3115d010e35d80d88033002c2cd83d9013e16042bf87ba801f13ac00c800f15fe1a8417881030d02126404d86a91bce4cda00cc6a105e20244186800f017e02ec00581170932034c2cb85e710ce006404d8042803307f400c870909b616ea069c4990206026c890400f817e02ec350800b0c1e0e9429785030206003c38484c705e2024448885e71c32027a04dc0bb03ee036c08186a9106a470448c809b06fa20bc35240c199da08042f381e70c9d02fe00980bf15fe040c18680c114ee29ec354883b0e1a3ba46a8862b04fa1bec06d40c1817e2bfc05d8103018102fe05d81f7004a053406984fa817701ac05d8eef101e1df205dc06b0c1e040c35088d7071602ec05f86bb0d520ae441a40bf82061a84035860f11ae0e2c05d87b715ad02ee53b8ad3020632cc35188350fd633e2050c525008d026e32e86890d1a0a94590409581d2002a042c6990d69020e3cb9048808f021402380a10016020c1c7809514e1020e04184ef1599025605d8d7b05262a1a023c0830dda011c18380bf158614cc09580250c1e026c33980910d66166c46f815d06c208042858dd3012a251444c8d7e8197219c00540bb808e020c0508085023e0c1c376812b05d20c8c0658499096e)))) (q (q (ReplayFast.packedGroup 6 0x448a02ac9a90011013e00484f5001201040e281c122ee1bb424c84a10a6611a40c3830706be04aa026c157096a1d3a020c009060e1bb41b1804d00520104027805f0932002402083070dda0d8c026804f00aa017e1838007102901560268029010e4142020c00900aa02fc37680291a0e175c0268499010e010202ac0090dda0c1c1ae8363009a00a48ff800700aa465c091818a80ab002402a806f10e60c1c376836300520b340f091ff000e017c2d086d3032a22ec030c3c90195017e00483070dda0d8c0f08029059a19ec0c480ca80ab00241db8850809b00243768307012204aa01bc4f30011004e00484f309ea29cc0b08012805f39040c18f8a8027002400984dd09e629cc0178129000a29ec29c86b31bd500be00484f314e6004c0178a7b006e29d4003885b0a720ba44b48a6f09c213d40268121136600f408b80de809b002437683070256007c24c859301fd00de7758008805f002400984e109ae00dc53a85e1005d00de0048a77002603140038a6f006e137426b84f50c2e15e423085d3104a0fdc3f5814d19fa0824026803c806f00242eb8969000a004c27084d709ea00dc017c41f1221004e004802f0bae001400984f5009a00242798a73005e004c2ad88090fd61d8c00485d7000a001c376804514de08240a28271149e02c4533403182ce130c537402f8012004c18384f509e61bb4017803100820154359809106c6226c4d28eaa80ab002400388bb060e13d43768005009a418c09583ac809b00240038a6f060e1bb402f812b14d9010677a8008806300bc082801302e2060400481c1000e29bc2798a7301e23a1453d402f801213cc5398697005e25ac697803108d611b453d84e919a200d629c812c8063002427a84f30f5900be00486b30fc6004c0dd81c1000a0ba4450800714de13cc5398697029229ec017807102be17dc23584e9009a04b401a8539136229d2017cfb70c5e057c323802e80270024279804109ea015401886b3000a0ba400381210d2e00f4532885d1f32004c79f82b509aa22047b94055801201043598007024213d43bf87e300aa00f471c8167024d015600486b309ea13cc24c843b08720052020c007024225ac0048007024213d4279885d1a5d00de0448a748047002434b85350a7213a40a28829016900560048007000a2394424834d005204844b4803d004600544de89b5136623740408857139214fc4e240158d7e001c022803714ba2e8400a4037800e3d8471c816702de05b47ab8f5d1eb2126426a84d908563d7c05a8e23028e14e45ae40238012001c01e812112d226dc54a8a67051a3d8471c81670729001600484f5025203f402a8037000a010437081690dbe1c6c47d835f004501560038121007a14da002c00912d219ac42883af02521b2c36484d90e061bf41fb85050f4600147348dd325f20d0401b81af1ab9014e6948498809b002410b88810cf21e02020c19b01f900d6004867924fe1e0200dc01b013d002e0058035222d00ee567804102ce00ea020cacf0d0a33e43f887ed0ede02240208c35194a0cdc32283b4808300242a081f7013900ee088808101ad00d60b79112805705c40e5401b850e061400d402989ea00260038065001201841928076803f0c1c0a286d8803b060c2d58f8a8037445481385052221003615f800c8017006c0b6800b1d75006e0c78ebe8033045c7c440098c0600ea003c4ef00120bc400340139c963edc0b68fa8800f13bc00984ed000e13ac69e8113093244846978ebb02da01ea009c4ef00120bc42778007002612a4268858b09da13ac69e8113093200246f48d2f1b8e03ec0b5401389de13b400384eb1a7a044c24c80090026165c1788d2f09c203fa009c6d30bae13bc27680190026235a00cc00709d634f4277814309da044c00480c70075004e00e85d70032006c1c584ef09da001c0a186bd09d634f40898609002629cc34280d3103609f404d401389de13b400381430d7a14c42758d3d02261264009806501361a1405740138d7a01d4009401d89de13b400381430a621b4c2eb84eb1a7a044c07488d7071601cc066803a803713bc27686d311ae001c36b85310d9e34f400483ab1e020c7474c8282803313bc27680070a6213ac69e81130932002400f4013833e058a003c4ef09da002400d860f074a001c00982f10031004e00d8007074a13b468584ef0339001e00380130e1213bc276800909520bc40488ec88027006c277800700a613b400484a90026046402082f10205006e2778007099a13b401a8119099e007401587a50b3e1b1c00d8094803b13bc27684eb022612642548035023200a40038053003a44846f480c0806b001c02a802989de001c276800909521844009870905e2024448880670bce02242678018800f13b427785c3000d007e179800f83964142003c4eb09da13bc2548499022600746f480071222007a003c007079a002407a82a2800f1e4427784ed0026002401d804d09d6001c17984990f22044c0828de50d7602ec0354007823604640098009000e13bc27681b509d61ecc24c8113099e01bc00e8029006a168436683070952007c34d81f110a64c2c007402989de0024750892d003f033c671401d80124cd200dc00909521a6c3f98daf01b1002627780090952007400d84eb074a04241cd83a1032e044c37a801f0afe) (q (ReplayFast.packedGroup 6 0x44342708007003e008c06440018052002c0b7801d09c21f3403a8000803b00a400e818302da00bc0054001800225ac0069054805f006c0008029000a01bc0179055093210ac21c800d209e25ac26e813320a6061c282804d2025007601984dd003a006c826401d800200a4005805b0196003400e4033806618b488c4033800a1cf40148007006611dc7c5827300fa021400284771f1600042b783a9036a371c2d540338052010200dc00501de01c2008c005013201fa002c01b005200dc00281b90d4e03140368007002200e436786d100e60272008c01b005200dc00281b9026a126404780070066027434380610021001600d84e10052024402d80cb0b16371c07d81350366069c002401186c2026c316801f0022021a020c0cb011e00ba01ac8090df1008e011805e803700a401b804114e600d45448085052615fc01080a10c1e166c1c5801a808300a401b81610016023c42a8004806b00a401b80410109008e01a8022808300dc04f804114e62a245708089003e013c30f80b300c621ec0248a5c808300dc04f809102c2002c045885500f6085c1298003014a00cc4d2808d1ca2010487040a58116029404a9054814b027c0448193004a010414e407b8f760e14750807a813f001c04f40a18afe00840ba409f806e017e02f897e813b048402f803d1ea5010652f827f0081021e0469104810b021c24c800a81070b142e24005800a020a004c0850011026e04e8008813300148ce4097800a13e204ac005014d024e002847c811f00143c3408d800a1e5a045c0050f0901fe0f6800880fb00146c1407b8abe002203cc005171501de002934e80eb001448b4073800a34aa038c00525a101be34c800880db1a5c004406b8d2a0022034c0051549019e0028b3680cb00141944061800a0c9a02fc005039501560028a6880a70014556404f800a2aa2020c005155500ee359800880731ad400440338d5e0022015c00505d5005600a89bc80330024015801900623e6427a80331d8e44b409b84e11ff100c60028da114d100ae0158005020e002a015c019007600142a8847d0efd0066082803b00323a1453740198072006409082ad02ca041401d855b10161d0c09c802b033203ac04980e080570024005803b0ab6202c3a1813b10121fac359903509ea00c200cc121028a04a401d855102f600ac004800b0d621b64300801880570014015403b806e29ca01cc00505d6002a019c00900161acc899816d1d8d00862f08008801f0f2400388ba801b11dc00486ad01f1002e00490510052008469786591bd2001c279800f028205fc019800b0d5e1b642c980cb09b2135488f80470a72007a005c00500120084697905109e6001c007817d122e22ec0a080290cb23aec890800b1a0e059c26c84d507921b348858047001a243c6924033800a002427980071d7600847f78137005229cc019803b224100ce002800920a2008469784f3000e003c0bf8917117600a432c8de90d5e1b643e3859300c1008600480050052138407f80c31f1e0e2c75d800b20a2069c279891706e63c9476290e5000e02dc2cb82390042023427c400f800a003a017c0090116175c35980db0f060614825401f803e2f4c53d8aed0c06362a00fc00715ad006e5678a7301ca2e3a00ccd8511fd00560048015116a2a14022803d09e6001400484f502422a9400c8acf0396058468c853d1eba01fc09e84990d6629642f480a48033002400284f312a9005656b8005154a223c3d791571ac22b4a009c1610a19001600a8007152a0024003801500321acc002801b0dda0c1c095820f002617b44048009002a0064359800500361bb4183812b000e2b0401b84bf159d006e0048015000e00dc567801905d2004c01e8a8519ee023c3c740158026005408886610cbe33d4009401580260444004801905d2006c3058603006e00bc57b80090c020064359800500261bb407b801f15fe028400a402f8012006435980050c02239400986030c1200bc07b80a1158d00be009802f014233f43f88767055607dc00480190d661bb468e8032805f002400c82e91739006e06880128033002401c8041000e0484376869709e613d435a8f532316006c00c8096803701040038121003600bc72040398082001c01e402f82f200bc3b680ac803300642b8804110b9006600484f300121bb40dc8019095e2154182889b06b1006600484990032054421c8ccb087a06e423f80410d3225a408f8557009e042c2c5856f0cfe482c01c810102b5013e00480410932006421c811f0aae25a434c842b087a05440dc847f08da482c034889b007300242eb804100261a1400385970b1601f409288f1139a273c30184e310e6272a00cc019003721cc0044019803211ac1f188290e6e13fc02940198012006c02781b909320104376860f089e15841fb846901c6244c2a2835900720cb4905890f0032168433c8155044a1374023401980120d6418580410dda15140038ecd06c200640ad8e7b00aa273417f89ce803706e424c8041085a028439b815919aa006a02acee110d604fa027c1b90932010421f8441105a0374029917708d601a400d81528083002402088730c5901060278041038a2b94004804f000e0c1c00986ed012204ac56b8081101212fc565404f80aa00240278041038a0c1c37685e510e6024409580870022) (ReplayFast.packedGroup 4 0xac03a857f00d6024c051863109aa0f142e68dd1010500168b3848b00cd000e0158001806e0004003809c8003000c048800100160024002800d05ae15fc0bb8004801b00140378a5709c21752004c0010006002c010800500de0b846ff8009002e1b3403c83c500a216ca005c00b00521efa005c0010042000c000800b000a01bc159400b8002171c014805a800700a4001800501220004005800900b61b3c368800d05a6138458282a1012601dc0038d7e801b002c26a805a80170084000400383720192000c0010052001c0068e41002200040148003012a39ca001c001000a00a40018091001a01f4007806f09aa07a400d8eb5055a39042708e5501ce136475e81a1025e1ce495b8cfb10523ae40b2800b00b200fc1438e2b02e639ca00dc00706f2015c0c882be801f000c014801b0002003a00dc0cb0b2e016a006c0050006001c0138b7e800700040148003001a016c007c01b1ce5003600180910052003c00680408023039413981611d8212b4005400f800239040008007003e18b476084d302221bfa001c00109b213840148e87012200443e68005055a003c1e483651d6a395475e8e41009601740d080e7025e1ce401681d503ae000c0f58e9c8003007401480010f76001c45d84e1012a25aa000c01d0052002c0bc800109b2))) (q (ReplayFast.packedGroup 3 0x600f80070612003c01b8a73020a00040018ef703b600640a2812d0a6a011c05a882d0bde0652001c037002229ca000c0130d1e194401b8a730a6a14e40a281870002002453a4001800e1ae4184800f006e000c5398105109a06544168001003219243218004802700dc5398555100e455c26986e8801f00a40078055001e007c533830f001e00dc0098a72801f001c00780690086014a007c007006e003c567804315c5003e003801f0d721a147588017066e003c04b8015004a2b0200bc7b50ec6156c008c02902c1003e6c58081006900060558000801b00ec000400980420022005c069012e330a004c001006e) (q (ReplayFast.packedGroup 1 0x2b02002c007001e000408880030d721a1410c800a8007001c000800f02222b5a000c0010062007a000c007001e00f4000801f0d72001c022828f00a9) (ReplayFast.packedGroup 0 0xd006e001c002800f0002044407280030d721a1401e80251d62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38433 : (runProg 6 (evenMask 217) (s38433,get4 s38433 0) p38433).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h20 h28 h30 h46 h56 h64 h68 h76 h84 h87 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s38433 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,Z7272,(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4977 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,(R (R Z5568 u93 93) u117 117),Z1894,Z1894⟩,⟨Z2772,Z6620,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4082,Z7516,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z5090 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2031,(R Z5764 u117 117),Z2031,Z2031⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6791 u16 16) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4300 u90 90) u117 117),(R Z7735 u28 28),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),Z5266,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2295,Z6056,Z2295,Z2295⟩,⟨Z3325,Z6920,Z3325,Z3325⟩⟩,⟨⟨Z691,(R Z4636 u117 117),Z691,Z691⟩,⟨(R u65 Z1698 65),(R Z5424 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6327 u16 16),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3546,Z7121,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3823,Z7337,(R u65 Z24 65)⟩,⟨Z1046,Z5007,Z1046,Z1046⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨(R u56 Z2831 56),(R (R Z6716 u16 16) u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z294,(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7591 u28 28),Z294⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2081 u120 120),(R Z5837 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3071,(R Z6822 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4371 u93 93),(R Z7761 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨Z1579,(R (R Z5326 u90 90) u127 127),Z1579,Z1579⟩,⟨(R u126 Z2377 126),Z6128,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3373,(R Z6993 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z723 7),(R Z4706 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1752 114),(R Z5463 u127 127),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6404,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3595,Z7146,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R (R Z7434 u16 16) u28 28),(R u1 Z40 1)⟩,⟨Z1103,(R Z5041 u127 127),Z1103,Z1103⟩,⟨Z1966,Z5655,Z1966,Z1966⟩,⟨(R u56 Z2888 56),(R (R Z6738 u28 28) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7633 u28 28),(R u71 Z326 71)⟩,⟨(R Z1365 u28 28),(R (R Z5138 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2161 u46 46),Z5926,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6847 u28 28) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z603,(R (R Z4420 u93 93) u127 127),Z7830,Z603⟩,⟨Z1638,(R Z5350 u90 90),Z1638,Z1638⟩,⟨(R Z2423 u43 43),Z6200,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3433,Z7050,Z3433,Z3433⟩⟩,⟨⟨Z798,(R (R Z4914 u20 20) u84 84),Z798,Z798⟩,⟨Z1797,(R Z5511 u93 93),Z1797,Z1797⟩,⟨Z2647,Z6471,Z2647,Z2647⟩,⟨Z3642,(R (R Z7192 u16 16) u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R Z7463 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1125,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1125,Z1125⟩,⟨(R u7 Z1993 7),(R Z5713 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),(R Z6762 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4240 u117 117),(R Z7688 u28 28),(R u71 Z369 71)⟩,⟨Z1390,(R (R Z5173 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z5992 u28 28) u68 68),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3231,(R Z6872 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R Z650 u93 93),(R Z4540 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1657,(R Z5392 u90 90),Z1657,Z1657⟩,⟨(R u108 Z2486 108),Z6264,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3488,(R Z7080 u16 16),Z3488,Z3488⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4948 u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1844 u44 44),(R Z5535 u93 93),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u114 Z2694 114),(R Z6544 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3677,(R Z7238 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3759,Z7278,(R u1 Z11 1)⟩,⟨(R Z940 u20 20),Z4981,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1918 u117 117),(R Z5579 u93 93),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6644,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z267,Z4096,Z7539,Z267⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5095 u20 20) u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2042 56),(R Z5779 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u57 Z3019 57),(R Z6798 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z446,(R Z4316 u93 93),(R Z7742 u28 28),Z446⟩,⟨(R u126 Z1546 126),(R Z5288 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2316 u46 46),Z6072,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3331,(R Z6940 u16 16),Z3331,Z3331⟩⟩,⟨⟨Z696,(R Z4648 u127 127),Z696,Z696⟩,⟨Z1706,(R (R Z5430 u93 93) u127 127),Z1706,Z1706⟩,⟨(R u114 Z2587 114),(R Z6340 u16 16),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3564,(R Z7129 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7356 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5013,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1950 u46 46),Z5615,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2839,(R Z6720 u68 68),Z2839,Z2839⟩⟩,⟨⟨Z298,(R (R Z4139 u20 20) u84 84),(R Z7596 u28 28),Z298⟩,⟨(R Z1312 u28 28),(R (R Z5120 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5849 u117 117) u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6831 u68 68),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z493,(R Z4381 u93 93),Z7770,Z493⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5330 u90 90) u93 93),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2386 126),Z6140,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,Z7003,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z739 71),(R Z4716 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1757 114),Z5481,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2620,Z6420,Z2620,Z2620⟩,⟨Z3610,Z7153,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R (R Z7444 u16 16) u28 28),(R u1 Z44 1)⟩,⟨Z1108,(R Z5052 u117 117),Z1108,Z1108⟩,⟨Z1972,(R Z5668 u117 117),Z1972,Z1972⟩,⟨(R u56 Z2897 56),(R Z6742 u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4187 u20 20) u84 84) u127 127),(R Z7647 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1372,(R (R Z5146 u20 20) u84 84),Z1372,Z1372⟩,⟨Z2167,Z5950,Z2167,Z2167⟩,⟨(R u126 Z3198 126),(R Z6853 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z615,Z4432,Z7852,Z615⟩,⟨Z1642,(R Z5361 u90 90),Z1642,Z1642⟩,⟨(R u107 Z2428 107),Z6216,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3441,Z7062,Z3441,Z3441⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4920 u20 20) u84 84) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1814,(R (R Z5517 u93 93) u117 117),Z1814,Z1814⟩,⟨Z2659,Z6488,Z2659,Z2659⟩,⟨Z3649,(R Z7197 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4055,(R Z7472 u16 16),(R u12 Z152 12)⟩,⟨(R u7 Z1132 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),Z5727,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2948 57),(R Z6773 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4259 u90 90) u93 93),Z7699,(R u1 Z392 1)⟩,⟨Z1427,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1427,Z1427⟩,⟨(R u107 Z2241 107),(R Z6005 u68 68),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3235 u64 64),(R Z6881 u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4560,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1666 1),(R Z5398 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2491 108),Z6284,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3500,Z7090,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z847 65),Z4954,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1849 108),(R (R Z5541 u93 93) u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2722,(R Z6552 u28 28),Z2722,Z2722⟩,⟨Z3707,(R Z7248 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3764,(R Z7295 u16 16),(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z4989,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1922 u117 117),(R (R Z5586 u93 93) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6668,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z271,(R Z4118 u127 127),Z7552,Z271⟩,⟨Z1235,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1235,Z1235⟩,⟨(R u56 Z2049 56),(R Z5788 u127 127),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u57 Z3031 57),(R Z6810 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z456 12),Z4332,(R Z7748 u28 28),(R u12 Z456 12)⟩,⟨Z1559,(R (R Z5313 u90 90) u93 93),Z1559,Z1559⟩,⟨Z2334,Z6084,Z2334,Z2334⟩,⟨Z3339,(R Z6961 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z702,(R Z4660 u117 117),Z702,Z702⟩,⟨Z1734,Z5436,Z1734,Z1734⟩,⟨(R u114 Z2596 114),Z6360,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3570,(R Z7134 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7383,(R u65 Z32 65)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨Z1955,Z5630,Z1955,Z1955⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6725 u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4148 u20 20) u84 84),Z7612,(R u7 Z314 7)⟩,⟨Z1353,(R (R Z5127 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5871 u117 117) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u108 Z3116 108),(R Z6837 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4391 u93 93),Z7784,(R u107 Z535 107)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R Z5338 u90 90) u93 93),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u126 Z2393 126),Z6168,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,Z7017,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R Z4732 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1766,(R Z5493 u127 127),Z1766,Z1766⟩,⟨Z2630,Z6440,Z2630,Z2630⟩,⟨Z3615,Z7160,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R (R Z7448 u16 16) u28 28),(R u65 Z68 65)⟩,⟨Z1114,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1114,Z1114⟩,⟨Z1976,Z5691,Z1976,Z1976⟩,⟨(R u57 Z2933 57),(R Z6747 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4196,Z7660,(R u7 Z338 7)⟩,⟨Z1377,(R (R Z5152 u20 20) u84 84),Z1377,Z1377⟩,⟨(R Z2187 u122 122),(R Z5960 u68 68),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3203 126),(R Z6860 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z623,Z4484,Z623,Z623⟩,⟨Z1649,(R (R Z5372 u90 90) u127 127),Z1649,Z1649⟩,⟨Z2454,(R Z6236 u16 16),Z2454,Z2454⟩,⟨Z3447,(R Z7071 u16 16),Z3447,Z3447⟩⟩,⟨⟨(R Z810 u76 76),(R Z4937 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1822,(R Z5522 u93 93),Z1822,Z1822⟩,⟨Z2663,Z6508,Z2663,Z2663⟩,⟨Z3663,Z7210,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,(R Z4060 u90 90),(R Z7481 u16 16),Z194⟩,⟨(R u7 Z1141 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z5736,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R (R Z6782 u16 16) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4272 u90 90),Z7712,(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5200 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6024 u68 68),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6893,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z679,(R Z4576 u117 117),Z679,Z679⟩,⟨(R u1 Z1675 1),(R (R Z5411 u90 90) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 Z2498 108),(R Z6304 u16 16),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3517,Z7101,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R Z4966 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1858 108),(R Z5549 u93 93),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2732,Z6576,Z2732,Z2732⟩,⟨Z3715,(R Z7254 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z7314,(R u65 Z20 65)⟩,⟨(R Z969 u87 87),(R Z4998 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1927,(R Z5597 u127 127),Z1927,Z1927⟩,⟨(R u56 Z2827 56),Z6688,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z290,(R (R Z4123 u20 20) u84 84),Z7582,Z290⟩,⟨(R u57 Z1248 57),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2077 u120 120),(R Z5828 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3048 121),(R Z6815 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z473,Z4350,(R Z7753 u28 28),Z473⟩,⟨Z1566,(R Z5317 u90 90),Z1566,Z1566⟩,⟨Z2344,(R Z6111 u16 16),Z2344,Z2344⟩,⟨Z3353,Z6980,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R Z4672 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1744 114),Z5452,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2605 114),Z6380,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3589,Z7140,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R (R Z7413 u16 16) u28 28),(R u1 Z36 1)⟩,⟨Z1088,(R Z5032 u117 117),Z1088,Z1088⟩,⟨Z1961,Z5645,Z1961,Z1961⟩,⟨(R u56 Z2881 56),(R (R Z6733 u16 16) u68 68),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4162 u20 20) u84 84),Z7618,(R u71 Z319 71)⟩,⟨Z1360,(R (R Z5133 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u121 Z2128 121),Z5902,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6842 u28 28) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R Z4415 u93 93),Z7810,(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,⟨Z1633,(R Z5342 u90 90),Z1633,Z1633⟩,⟨Z2404,Z6184,Z2404,Z2404⟩,⟨Z3424,(R Z7043 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z754,(R (R Z4909 u20 20) u84 84),Z754,Z754⟩,⟨(R Z1787 u43 43),(R (R Z5505 u117 117) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2640,Z6460,Z2640,Z2640⟩,⟨Z3620,Z7170,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3884,(R Z7455 u16 16),Z88⟩,⟨Z1119,(R (R Z5063 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u7 Z1986 7),(R Z5701 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z6757 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4212,Z7675,(R u71 Z362 71)⟩,⟨Z1384,(R (R Z5165 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5976 u68 68),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z6866 u68 68),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨Z638,Z4527,Z638,Z638⟩,⟨Z1653,(R (R Z5378 u90 90) u117 117),Z1653,Z1653⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),Z6248,(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3454,(R Z7075 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z823 1),(R Z4941 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,(R Z5530 u93 93),Z1830,Z1830⟩,⟨(R u56 Z2671 56),Z6532,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3670,Z7222,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4072,(R Z7502 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),(R Z5746 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R (R Z6786 u16 16) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4283 u90 90),Z7721,(R u65 Z424 65)⟩,⟨Z1461,(R Z5233 u93 93),Z1461,Z1461⟩,⟨(R u108 Z2280 108),Z6040,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3320,Z6909,Z3320,Z3320⟩⟩,⟨⟨Z683,Z4623,Z683,Z683⟩,⟨(R u65 Z1689 65),(R Z5419 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R Z6316 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,Z7107,Z3524,Z3524⟩⟩,⟨⟨(R Z885 u20 20),(R Z4971 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1876,(R (R Z5562 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2741,Z6596,Z2741,Z2741⟩,⟨Z3738,Z7260,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,Z7273,(R u1 Z6 1)⟩,⟨Z917,(R (R Z4978 u93 93) u127 127),Z917,Z917⟩,⟨Z1895,(R Z5570 u93 93),Z1895,Z1895⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6628,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z247,Z4084,Z7520,Z247⟩,⟨Z1222,(R (R Z5091 u20 20) u84 84),Z1222,Z1222⟩,⟨(R u56 Z2033 56),Z5766,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6792 u16 16) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z436,(R Z4307 u90 90),(R Z7736 u28 28),Z436⟩,⟨(R Z1472 u30 30),Z5269,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2308,Z6060,Z2308,Z2308⟩,⟨Z3326,Z6926,Z3326,Z3326⟩⟩,⟨⟨Z692,Z4643,Z692,Z692⟩,⟨(R u65 Z1700 65),(R Z5426 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6328 u16 16),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3547,Z7122,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3826,Z7347,(R u65 Z25 65)⟩,⟨Z1047,(R Z5008 u117 117),Z1047,Z1047⟩,⟨Z1940,Z5609,Z1940,Z1940⟩,⟨(R u56 Z2832 56),(R Z6717 u68 68),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z295,(R (R Z4130 u20 20) u84 84),(R Z7592 u28 28),Z295⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5115 u20 20) u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2082 u120 120),Z5845,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6823 u68 68),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4374 u93 93),(R Z7762 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1585,(R (R Z5327 u90 90) u93 93),Z1585,Z1585⟩,⟨(R u126 Z2380 126),(R Z6131 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3375,(R Z6995 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z725 7),(R Z4707 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u114 Z1754 114),Z5465,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R (R u114 Z2612 114) u122 122),Z6408,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3596,Z7147,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R Z7438 u16 16),(R u1 Z41 1)⟩,⟨Z1105,(R Z5047 u117 117),Z1105,Z1105⟩,⟨Z1968,(R Z5659 u117 117),Z1968,Z1968⟩,⟨(R u56 Z2890 56),(R Z6739 u68 68),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4182 u20 20) u84 84),Z7637,(R u71 Z327 71)⟩,⟨Z1368,(R (R Z5140 u20 20) u84 84),Z1368,Z1368⟩,⟨(R (R Z2162 u44 44) u46 46),Z5930,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6849 u68 68),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z606,Z4422,Z7831,Z606⟩,⟨Z1639,(R (R Z5351 u90 90) u127 127),Z1639,Z1639⟩,⟨Z2425,Z6204,Z2425,Z2425⟩,⟨Z3434,(R Z7053 u16 16),Z3434,Z3434⟩⟩,⟨⟨Z799,(R (R Z4916 u20 20) u84 84),Z799,Z799⟩,⟨(R u107 Z1799 107),(R Z5513 u93 93),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2649,Z6472,Z2649,Z2649⟩,⟨Z3644,(R Z7194 u16 16),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3931,(R Z7466 u16 16),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1126,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1126,Z1126⟩,⟨(R u7 Z1995 7),Z5715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R (R Z6764 u16 16) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4248,(R Z7691 u28 28),(R u71 Z370 71)⟩,⟨Z1391,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5996 u68 68),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R Z3232 u64 64),(R Z6875 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z651 u93 93),Z4548,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1658,(R (R Z5393 u90 90) u117 117),Z1658,Z1658⟩,⟨(R u108 Z2487 108),Z6268,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3489,Z7083,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z840 65),(R Z4950 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,(R Z5537 u93 93),Z1845,Z1845⟩,⟨(R u114 Z2695 114),(R Z6548 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3689,Z7241,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,Z7280,(R u1 Z13 1)⟩,⟨(R Z942 u20 20),Z4983,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,(R (R Z5580 u93 93) u127 127),Z1919,Z1919⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6652,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z268,(R Z4107 u117 117),Z7541,Z268⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5097 u20 20) u84 84),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u56 Z2044 56),Z5781,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3020 57),(R Z6800 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z447,Z4322,(R Z7743 u28 28),Z447⟩,⟨Z1553,Z5296,Z1553,Z1553⟩,⟨(R Z2318 u46 46),Z6076,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3333,(R Z6941 u16 16),Z3333,Z3333⟩⟩,⟨⟨Z699,Z4654,Z699,Z699⟩,⟨Z1712,Z5432,Z1712,Z1712⟩,⟨(R u114 Z2589 114),(R Z6348 u16 16),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3566,(R Z7130 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3831,Z7364,(R u65 Z29 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5014,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1951,(R Z5616 u127 127),Z1951,Z1951⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6721 u28 28) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4140 u20 20) u84 84),Z7599,(R u7 Z304 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5122 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2115 121),(R Z5852 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3102,(R Z6832 u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u12 Z496 12),(R Z4383 u93 93),Z7776,(R u12 Z496 12)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5332 u90 90) u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u126 Z2388 126),Z6144,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,Z7009,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4719 u117 117) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1758 114),Z5483,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2623,Z6424,Z2623,Z2623⟩,⟨Z3611,Z7155,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R (R Z7445 u16 16) u28 28),(R u1 Z45 1)⟩,⟨Z1109,(R (R Z5053 u117 117) u127 127),Z1109,Z1109⟩,⟨Z1973,Z5680,Z1973,Z1973⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6743 u68 68),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7651 u28 28),Z334⟩,⟨Z1373,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1373,Z1373⟩,⟨(R u108 Z2173 108),(R Z5956 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3199 126),(R Z6856 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z618,(R Z4455 u117 117),Z618,Z618⟩,⟨Z1643,(R (R Z5362 u90 90) u127 127),Z1643,Z1643⟩,⟨(R u107 Z2438 107),Z6224,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3443,(R Z7068 u16 16),Z3443,Z3443⟩⟩,⟨⟨(R Z807 u76 76),Z4932,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1818,(R Z5519 u93 93),Z1818,Z1818⟩,⟨Z2660,Z6492,Z2660,Z2660⟩,⟨Z3651,(R Z7200 u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4056,(R Z7474 u16 16),(R u12 Z156 12)⟩,⟨(R u7 Z1135 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z5728 u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2954 121),(R Z6776 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4263 u90 90),Z7705,(R u1 Z398 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6008 u68 68),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3302 126),(R Z6886 u16 16),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4564,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1669 1),(R Z5401 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u108 Z2493 108),Z6292,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3501,Z7093,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),Z4958,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1850,(R Z5543 u93 93),Z1850,Z1850⟩,⟨Z2723,(R Z6560 u28 28),Z2723,Z2723⟩,⟨Z3708,(R Z7250 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,(R (R Z7297 u16 16) u28 28),(R u1 Z17 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z4990 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1923 u117 117),Z5590,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2818 126),Z6672,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,(R Z4119 u127 127),(R Z7568 u28 28),Z287⟩,⟨(R u57 Z1239 57),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2052,Z5818,Z2052,Z2052⟩,⟨(R u57 Z3033 57),(R Z6811 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z458,Z4340,(R Z7749 u28 28),Z458⟩,⟨Z1560,(R Z5314 u90 90),Z1560,Z1560⟩,⟨Z2336,Z6092,Z2336,Z2336⟩,⟨Z3341,Z6965,Z3341,Z3341⟩⟩,⟨⟨Z703,Z4666,Z703,Z703⟩,⟨(R Z1735 u50 50),(R Z5439 u117 117),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2598 114),(R Z6364 u28 28),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3572,(R Z7135 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7385,(R u65 Z33 65)⟩,⟨Z1080,(R Z5020 u127 127),Z1080,Z1080⟩,⟨Z1956,(R Z5631 u127 127),Z1956,Z1956⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6726 u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4150 u20 20) u84 84),Z7613,(R u7 Z315 7)⟩,⟨Z1355,(R (R Z5128 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5874 u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u108 Z3117 108),(R (R Z6839 u28 28) u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4392 u93 93),Z7789,(R u107 Z538 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),Z6172,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,Z7022,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,(R Z5499 u117 117),Z1768,Z1768⟩,⟨Z2632,Z6448,Z2632,Z2632⟩,⟨Z3616,Z7162,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R (R Z7450 u16 16) u28 28),(R u65 Z69 65)⟩,⟨Z1115,(R (R Z5060 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1977,(R Z5692 u127 127),Z1977,Z1977⟩,⟨(R u57 Z2935 57),(R (R Z6749 u16 16) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4199 u93 93),Z7661,(R u7 Z340 7)⟩,⟨Z1378,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5964 u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3207 126),(R Z6861 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z625,Z4488,Z625,Z625⟩,⟨Z1650,(R Z5374 u90 90),Z1650,Z1650⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6240,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3449,(R (R Z7072 u16 16) u28 28),Z3449,Z3449⟩⟩,⟨⟨Z811,(R (R Z4938 u90 90) u93 93),Z811,Z811⟩,⟨Z1824,(R Z5524 u93 93),Z1824,Z1824⟩,⟨Z2664,Z6512,Z2664,Z2664⟩,⟨Z3665,(R Z7217 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4064,(R Z7482 u16 16),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),(R Z5737 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),(R (R (R Z6783 u16 16) u28 28) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4274 u90 90),Z7713,(R u65 Z418 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5206 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6028 u68 68),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3317,Z6894,Z3317,Z3317⟩⟩,⟨⟨Z680,Z4584,Z680,Z680⟩,⟨(R u1 Z1677 1),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u108 Z2499 108),(R Z6308 u16 16),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3519,Z7102,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R Z4967 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1861 108),(R (R Z5550 u93 93) u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2735,Z6580,Z2735,Z2735⟩,⟨Z3733,(R Z7255 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R Z7322 u28 28),(R u65 Z21 65)⟩,⟨Z1023,Z5000,Z1023,Z1023⟩,⟨Z1928,Z5598,Z1928,Z1928⟩,⟨(R u56 Z2828 56),Z6708,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z291,(R (R Z4124 u20 20) u84 84),(R Z7588 u28 28),Z291⟩,⟨(R u57 Z1253 57),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2078,Z5830,Z2078,Z2078⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6816 u68 68),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z484,(R Z4356 u117 117),(R Z7754 u28 28),Z484⟩,⟨Z1574,(R Z5319 u90 90),Z1574,Z1574⟩,⟨Z2345,(R Z6112 u16 16),Z2345,Z2345⟩,⟨Z3357,(R Z6982 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R Z4696 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1746 114),Z5456,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6384,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3591,Z7142,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7417 u16 16),(R u1 Z37 1)⟩,⟨Z1092,Z5034,Z1092,Z1092⟩,⟨Z1962,(R Z5648 u117 117),Z1962,Z1962⟩,⟨(R u56 Z2882 56),(R Z6734 u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4170 u20 20) u84 84),Z7620,(R u71 Z320 71)⟩,⟨Z1361,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1361,Z1361⟩,⟨Z2136,Z5906,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6843 u28 28) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R Z4416 u93 93),Z7820,(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,⟨Z1634,(R Z5344 u90 90),Z1634,Z1634⟩,⟨Z2411,Z6188,Z2411,Z2411⟩,⟨Z3425,Z7046,Z3425,Z3425⟩⟩,⟨⟨Z787,(R (R Z4910 u20 20) u84 84),Z787,Z787⟩,⟨Z1788,(R Z5508 u127 127),Z1788,Z1788⟩,⟨Z2642,Z6464,Z2642,Z2642⟩,⟨Z3623,Z7176,Z3623,Z3623⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R Z7459 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,(R (R Z5065 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R (R Z5704 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z6758 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4216,Z7676,(R u71 Z363 71)⟩,⟨Z1386,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5980 u68 68),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3228,(R Z6867 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R Z646 u93 93),Z4528,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1654,(R Z5380 u90 90),Z1654,Z1654⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6252,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3455,(R Z7076 u16 16),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z825 1),(R Z4944 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1831,(R (R Z5531 u93 93) u127 127),Z1831,Z1831⟩,⟨(R u56 Z2672 56),(R Z6533 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3671,Z7224,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4074,Z7506,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),(R Z5748 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R (R Z6787 u16 16) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4284 u90 90),Z7732,(R u65 Z427 65)⟩,⟨Z1464,(R (R Z5234 u93 93) u127 127),Z1464,Z1464⟩,⟨(R u108 Z2282 108),(R Z6044 u16 16),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3321,Z6910,Z3321,Z3321⟩⟩,⟨⟨Z684,Z4624,Z684,Z684⟩,⟨(R u65 Z1692 65),(R Z5420 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),(R Z6320 u16 16),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3528,(R Z7108 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z4972 u93 93),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1879,(R Z5564 u93 93),Z1879,Z1879⟩,⟨Z2743,Z6600,Z2743,Z2743⟩,⟨Z3739,Z7265,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,Z7275,(R u1 Z7 1)⟩,⟨Z932,Z4979,Z932,Z932⟩,⟨Z1897,(R (R Z5571 u93 93) u127 127),Z1897,Z1897⟩,⟨(R u62 Z2780 62),Z6632,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z261,Z4092,(R Z7525 u28 28),Z261⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5092 u20 20) u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u56 Z2036 56),(R Z5767 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6794 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z440,(R Z4308 u90 90),(R Z7740 u28 28),Z440⟩,⟨(R u126 Z1541 126),(R Z5273 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,(R Z6064 u28 28),Z2310,Z2310⟩,⟨Z3327,(R Z6934 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z693,Z4644,Z693,Z693⟩,⟨(R u65 Z1701 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2547 121),(R Z6329 u16 16),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z7123,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7354 u28 28),(R u65 Z26 65)⟩,⟨Z1049,Z5010,Z1049,Z1049⟩,⟨(R Z1945 u46 46),Z5610,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2834 56),(R Z6718 u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z296,(R (R Z4132 u20 20) u84 84),(R Z7594 u28 28),Z296⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5117 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2083,(R Z5846 u127 127),Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6827 u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4379 u93 93),(R Z7768 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5328 u90 90) u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u126 Z2382 126),(R Z6132 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3378,(R Z6996 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z4708 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 Z1755 114),Z5466,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2613,(R Z6412 u28 28),Z2613,Z2613⟩,⟨Z3608,Z7150,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R Z7439 u16 16),(R u1 Z42 1)⟩,⟨Z1106,Z5049,Z1106,Z1106⟩,⟨Z1969,Z5661,Z1969,Z1969⟩,⟨(R u56 Z2891 56),(R Z6740 u68 68),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4183 u20 20) u84 84),Z7641,(R u71 Z329 71)⟩,⟨Z1369,(R (R Z5141 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u108 Z2164 108),Z5934,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3195 126),(R Z6850 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z609,Z4424,Z7835,Z609⟩,⟨Z1640,(R Z5352 u90 90),Z1640,Z1640⟩,⟨(R Z2426 u43 43),Z6208,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3437,(R Z7058 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z800,(R (R (R Z4917 u20 20) u84 84) u117 117),Z800,Z800⟩,⟨(R u107 Z1805 107),(R Z5514 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2655,Z6476,Z2655,Z2655⟩,⟨Z3645,(R Z7195 u16 16),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R Z7468 u16 16),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1127,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1127,Z1127⟩,⟨(R u7 Z1996 7),(R Z5716 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R (R Z6769 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,(R Z4251 u127 127),(R Z7692 u28 28),Z387⟩,⟨Z1392,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1392,Z1392⟩,⟨(R u107 Z2230 107),(R Z6000 u68 68),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3233 u64 64),(R Z6876 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z652,(R Z4551 u127 127),Z652,Z652⟩,⟨Z1659,(R Z5395 u90 90),Z1659,Z1659⟩,⟨Z2489,Z6272,Z2489,Z2489⟩,⟨Z3491,Z7088,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4951 u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1846 108),(R (R Z5538 u93 93) u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u114 Z2706 114),(R Z6549 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3691,Z7242,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,Z7285,(R u1 Z14 1)⟩,⟨Z943,Z4984,Z943,Z943⟩,⟨(R Z1920 u117 117),(R (R Z5582 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2792 62),Z6656,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z269,(R Z4108 u117 117),Z7546,Z269⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2047 56),(R Z5782 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3022 57),(R Z6804 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4324,(R Z7745 u28 28),(R u12 Z452 12)⟩,⟨Z1554,Z5305,Z1554,Z1554⟩,⟨(R Z2319 u46 46),Z6080,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3335,(R Z6949 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z700,Z4656,Z700,Z700⟩,⟨Z1713,Z5433,Z1713,Z1713⟩,⟨(R u114 Z2590 114),Z6352,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3568,(R Z7131 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,Z7370,(R u65 Z30 65)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨Z1952,Z5625,Z1952,Z1952⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6723 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4142 u20 20) u84 84),Z7605,(R u7 Z305 7)⟩,⟨Z1341,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1341,Z1341⟩,⟨(R u121 Z2117 121),(R Z5864 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3105 108),(R Z6833 u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4384 u93 93),Z7777,(R u12 Z499 12)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5333 u90 90) u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2390 126),Z6148,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,Z7011,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4720 u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1760,(R Z5484 u117 117),Z1760,Z1760⟩,⟨Z2625,Z6428,Z2625,Z2625⟩,⟨Z3613,Z7156,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R (R Z7446 u16 16) u28 28),(R u65 Z66 65)⟩,⟨Z1112,(R Z5056 u127 127),Z1112,Z1112⟩,⟨Z1974,Z5685,Z1974,Z1974⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6745 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4191 u90 90),Z7654,(R u7 Z335 7)⟩,⟨Z1374,(R (R Z5149 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u108 Z2175 108),(R Z5957 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3201 126),(R Z6857 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z620,Z4472,Z620,Z620⟩,⟨Z1644,(R Z5365 u90 90),Z1644,Z1644⟩,⟨(R u107 Z2440 107),Z6228,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3445,(R Z7069 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z808,(R Z4933 u117 117),Z808,Z808⟩,⟨Z1819,(R (R Z5520 u93 93) u127 127),Z1819,Z1819⟩,⟨Z2661,(R Z6496 u28 28),Z2661,Z2661⟩,⟨Z3656,Z7208,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4058 u90 90),(R Z7476 u16 16),(R u12 Z159 12)⟩,⟨(R u7 Z1137 7),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5731 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),(R (R Z6779 u16 16) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4266 u90 90),Z7706,(R u1 Z404 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6012 u68 68),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u126 Z3303 126),Z6889,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4570,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z5402 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,(R Z6296 u16 16),Z2495,Z2495⟩,⟨Z3503,(R Z7097 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z851 65),Z4959,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1852 108),(R Z5544 u93 93),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2729,(R Z6568 u28 28),Z2729,Z2729⟩,⟨Z3710,(R Z7251 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R Z7301 u16 16),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z4992,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z5591,Z1924,Z1924⟩,⟨Z2825,Z6680,Z2825,Z2825⟩⟩,⟨⟨Z288,(R Z4120 u127 127),Z7572,Z288⟩,⟨(R u57 Z1242 57),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,(R Z5819 u117 117),Z2058,Z2058⟩,⟨(R u121 Z3046 121),(R Z6812 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z459,Z4342,(R Z7751 u28 28),Z459⟩,⟨Z1562,(R Z5315 u90 90),Z1562,Z1562⟩,⟨Z2339,Z6100,Z2339,Z2339⟩,⟨Z3351,(R Z6972 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z704,Z4667,Z704,Z704⟩,⟨(R u114 Z1741 114),Z5441,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2599 114),Z6368,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3574,Z7138,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7390,(R u65 Z34 65)⟩,⟨Z1082,Z5029,Z1082,Z1082⟩,⟨Z1957,Z5633,Z1957,Z1957⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6729 u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4152 u20 20) u84 84),Z7615,(R u7 Z317 7)⟩,⟨Z1358,(R (R Z5130 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5878,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3119 u122 122),(R (R Z6840 u28 28) u68 68),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4407 u93 93) u117 117),Z7798,(R Z540 u76 76)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5340 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z6176 u16 16),Z2401,Z2401⟩,⟨Z3413,Z7024,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4906 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,Z5501,Z1771,Z1771⟩,⟨Z2633,Z6452,Z2633,Z2633⟩,⟨Z3618,Z7164,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R (R Z7451 u16 16) u28 28),(R u65 Z70 65)⟩,⟨Z1116,(R (R Z5061 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u7 Z1981 7),(R Z5698 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2937 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4208,Z7667,(R u7 Z341 7)⟩,⟨Z1379,(R (R Z5155 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5968 u68 68),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3208 126),(R Z6862 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z629,(R Z4499 u117 117),Z629,Z629⟩,⟨Z1651,(R Z5375 u90 90),Z1651,Z1651⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6244,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3451,(R Z7073 u16 16),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z814 1),(R Z4939 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z5525 u93 93),Z1825,Z1825⟩,⟨Z2665,Z6516,Z2665,Z2665⟩,⟨Z3666,Z7220,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4067 u93 93),(R Z7491 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),(R Z5743 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),(R (R Z6784 u16 16) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4275 u90 90),Z7718,(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5214,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6032,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3318,Z6895,Z3318,Z3318⟩⟩,⟨⟨Z681,(R Z4587 u127 127),Z681,Z681⟩,⟨(R u1 Z1678 1),(R (R Z5417 u90 90) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2500,(R (R Z6312 u16 16) u28 28),Z2500,Z2500⟩,⟨Z3521,Z7104,Z3521,Z3521⟩⟩,⟨⟨Z859,(R Z4968 u93 93),Z859,Z859⟩,⟨(R Z1867 u68 68),(R Z5559 u93 93),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2738,Z6584,Z2738,Z2738⟩,⟨Z3735,Z7258,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,Z7326,(R u65 Z22 65)⟩,⟨Z1032,(R Z5001 u127 127),Z1032,Z1032⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R u56 Z2829 56),(R Z6713 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z292,(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7589 u28 28),Z292⟩,⟨(R u57 Z1254 57),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2079 u120 120),(R Z5831 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3059 121),(R (R Z6819 u28 28) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4364,(R Z7756 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1577,(R Z5320 u90 90),Z1577,Z1577⟩,⟨Z2346,Z6120,Z2346,Z2346⟩,⟨Z3359,Z6986,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),Z4702,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,(R Z5460 u117 117),Z1749,Z1749⟩,⟨(R (R u114 Z2608 114) u122 122),Z6392,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3593,Z7143,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3863,(R (R Z7424 u16 16) u28 28),(R u1 Z38 1)⟩,⟨Z1095,(R Z5035 u127 127),Z1095,Z1095⟩,⟨Z1963,(R (R Z5649 u117 117) u127 127),Z1963,Z1963⟩,⟨(R u56 Z2884 56),(R Z6735 u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4171 u20 20) u84 84),Z7630,(R u71 Z322 71)⟩,⟨(R Z1363 u28 28),(R (R Z5136 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5910,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6845 u28 28) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z599,(R (R Z4418 u93 93) u127 127),Z7822,Z599⟩,⟨Z1635,(R Z5345 u90 90),Z1635,Z1635⟩,⟨Z2415,Z6192,Z2415,Z2415⟩,⟨Z3427,Z7047,Z3427,Z3427⟩⟩,⟨⟨Z788,(R (R Z4911 u20 20) u84 84),Z788,Z788⟩,⟨(R Z1790 u43 43),(R Z5509 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2645,Z6468,Z2645,Z2645⟩,⟨Z3632,Z7181,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R Z7461 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1123,(R (R Z5066 u20 20) u84 84),Z1123,Z1123⟩,⟨(R u7 Z1990 7),(R Z5707 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R Z6759 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4224,Z7677,(R u71 Z364 71)⟩,⟨Z1388,(R (R Z5170 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5984 u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3229,(R Z6869 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z647,Z4536,Z647,Z647⟩,⟨Z1655,(R (R Z5381 u90 90) u127 127),Z1655,Z1655⟩,⟨Z2484,(R Z6256 u28 28),Z2484,Z2484⟩,⟨Z3456,(R Z7077 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z827 1),(R Z4945 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1834,(R Z5532 u93 93),Z1834,Z1834⟩,⟨Z2674,(R Z6535 u28 28),Z2674,Z2674⟩,⟨Z3674,Z7231,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4076,Z7510,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R (R Z5088 u20 20) u84 84) u93 93),Z1182,Z1182⟩,⟨Z2024,(R (R Z5749 u117 117) u127 127),Z2024,Z2024⟩,⟨(R u121 Z2963 121),(R (R Z6788 u16 16) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4288 u90 90),(R Z7733 u28 28),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R Z5254 u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 Z2285 108),Z6048,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3322,Z6911,Z3322,Z3322⟩⟩,⟨⟨Z689,Z4630,Z689,Z689⟩,⟨(R u65 Z1694 65),(R Z5421 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),(R Z6324 u16 16),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3531,Z7112,Z3531,Z3531⟩⟩,⟨⟨(R u114 Z897 114),(R Z4974 u93 93),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1888,(R (R Z5565 u93 93) u127 127),Z1888,Z1888⟩,⟨Z2744,Z6604,Z2744,Z2744⟩,⟨Z3741,Z7266,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3758,Z7276,(R u1 Z10 1)⟩,⟨(R Z938 u20 20),Z4980,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,(R (R Z5577 u93 93) u117 117),Z1902,Z1902⟩,⟨(R u62 Z2781 62),Z6636,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z264,Z4095,(R Z7526 u28 28),Z264⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5094 u20 20) u84 84),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2041,(R Z5773 u127 127),Z2041,Z2041⟩,⟨Z3018,(R (R Z6796 u28 28) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z441 12),(R (R Z4311 u90 90) u127 127),(R Z7741 u28 28),(R u12 Z441 12)⟩,⟨(R u126 Z1542 126),Z5285,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2313,Z6068,Z2313,Z2313⟩,⟨Z3328,(R (R Z6936 u16 16) u28 28),Z3328,Z3328⟩⟩,⟨⟨Z695,(R Z4646 u127 127),Z695,Z695⟩,⟨(R u65 Z1704 65),(R Z5429 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),(R Z6332 u16 16),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R Z7128 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R Z7355 u28 28),(R u65 Z27 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5011 u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z1948 u46 46),(R Z5613 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2836,(R Z6719 u68 68),Z2836,Z2836⟩⟩,⟨⟨Z297,(R (R (R Z4136 u20 20) u84 84) u93 93),(R Z7595 u28 28),Z297⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5119 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),(R Z5848 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6829 u28 28) u68 68),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4380 u93 93),Z7769,(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5329 u90 90) u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2384 126),Z6136,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3380,(R Z7000 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R Z4715 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,(R Z5472 u127 127),Z1756,Z1756⟩,⟨Z2619,Z6416,Z2619,Z2619⟩,⟨Z3609,Z7152,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R Z7443 u16 16),(R u1 Z43 1)⟩,⟨Z1107,(R Z5050 u127 127),Z1107,Z1107⟩,⟨Z1971,(R Z5662 u127 127),Z1971,Z1971⟩,⟨(R u56 Z2894 56),(R Z6741 u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4184 u20 20) u84 84),(R Z7646 u28 28),(R u71 Z331 71)⟩,⟨Z1370,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1370,Z1370⟩,⟨(R u108 Z2166 108),Z5942,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3197 126),(R Z6851 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z612,Z4427,Z7841,Z612⟩,⟨Z1641,(R Z5353 u90 90),Z1641,Z1641⟩,⟨(R Z2427 u43 43),Z6212,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3439,Z7061,Z3439,Z3439⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4919 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u107 Z1808 107),(R Z5516 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,Z6484,Z2658,Z2658⟩,⟨Z3647,(R Z7196 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4052 u20 20) u84 84),(R Z7469 u16 16),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1128,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z5725,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z6772 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4256 u90 90),(R Z7696 u28 28),(R u1 Z389 1)⟩,⟨Z1393,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1393,Z1393⟩,⟨(R u107 Z2233 107),(R Z6004 u68 68),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3234 u64 64),(R Z6877 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z657,Z4559,Z657,Z657⟩,⟨(R u1 Z1663 1),(R (R Z5396 u90 90) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2490,Z6276,Z2490,Z2490⟩,⟨Z3498,Z7089,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z845 65),Z4953,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1847,(R Z5540 u93 93),Z1847,Z1847⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6551 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3696,Z7243,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,Z7290,(R u1 Z15 1)⟩,⟨Z958,(R Z4987 u117 117),Z958,Z958⟩,⟨(R Z1921 u117 117),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6664,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z270,Z4116,Z7547,Z270⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5101 u20 20) u84 84) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2048,(R (R Z5785 u117 117) u127 127),Z2048,Z2048⟩,⟨(R u57 Z3029 57),(R (R Z6808 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4328,(R Z7746 u28 28),(R u12 Z453 12)⟩,⟨Z1557,(R Z5308 u117 117),Z1557,Z1557⟩,⟨(R Z2320 u46 46),Z6081,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3337,Z6957,Z3337,Z3337⟩⟩,⟨⟨Z701,(R Z4659 u117 117),Z701,Z701⟩,⟨Z1723,Z5435,Z1723,Z1723⟩,⟨(R u114 Z2592 114),Z6356,(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3569,(R Z7132 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,Z7377,(R u65 Z31 65)⟩,⟨Z1077,(R Z5017 u117 117),Z1077,Z1077⟩,⟨Z1954,(R Z5628 u117 117),Z1954,Z1954⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6724 u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4144 u20 20) u84 84),Z7607,(R u7 Z311 7)⟩,⟨Z1352,(R (R (R Z5126 u20 20) u84 84) u127 127),Z1352,Z1352⟩,⟨(R u121 Z2119 121),(R Z5868 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3114 108),(R Z6834 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4390 u93 93),Z7782,(R Z519 u43 43)⟩,⟨Z1606,(R (R Z5335 u90 90) u93 93),Z1606,Z1606⟩,⟨(R u126 Z2391 126),Z6152,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,Z7016,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z745 71),(R Z4731 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R Z5487 u127 127),Z1765,Z1765⟩,⟨Z2629,Z6432,Z2629,Z2629⟩,⟨Z3614,Z7158,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R (R Z7447 u16 16) u28 28),(R u65 Z67 65)⟩,⟨Z1113,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1113,Z1113⟩,⟨Z1975,(R Z5686 u127 127),Z1975,Z1975⟩,⟨(R (R u56 Z2904 56) u64 64),(R Z6746 u68 68),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4192 u90 90),Z7659,(R u7 Z337 7)⟩,⟨Z1375,(R (R Z5150 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u108 Z2177 108),(R Z5959 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3202 126),(R Z6858 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z621,Z4476,Z621,Z621⟩,⟨Z1646,(R Z5371 u90 90),Z1646,Z1646⟩,⟨(R Z2451 u127 127),Z6232,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3446,(R Z7070 u16 16),Z3446,Z3446⟩⟩,⟨⟨(R Z809 u76 76),(R Z4936 u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1821,(R Z5521 u93 93),Z1821,Z1821⟩,⟨Z2662,Z6500,Z2662,Z2662⟩,⟨Z3661,Z7209,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4059 u90 90),(R Z7477 u16 16),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5734 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),(R (R Z6780 u16 16) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4267 u90 90),Z7707,(R u1 Z405 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5192 u20 20) u84 84) u127 127),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6020 u68 68),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3306 126),(R Z6891 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4575 u117 117),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1674 1),(R Z5410 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u108 Z2497 108),(R Z6300 u16 16),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3505,Z7100,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z853 65),(R Z4965 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1855 108),(R (R Z5547 u93 93) u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2731,Z6572,Z2731,Z2731⟩,⟨Z3713,(R Z7252 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R Z7302 u16 16),(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z4995,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1925,Z5596,Z1925,Z1925⟩,⟨(R u56 Z2826 56),Z6681,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z289,(R (R Z4121 u20 20) u84 84),(R Z7578 u28 28),Z289⟩,⟨(R u57 Z1245 57),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,(R Z5822 u127 127),Z2067,Z2067⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6813 u68 68),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z465,Z4344,(R Z7752 u28 28),Z465⟩,⟨Z1563,(R Z5316 u90 90),Z1563,Z1563⟩,⟨Z2342,Z6104,Z2342,Z2342⟩,⟨Z3352,Z6976,Z3352,Z3352⟩⟩,⟨⟨Z705,(R Z4671 u127 127),Z705,Z705⟩,⟨Z1743,(R Z5442 u127 127),Z1743,Z1743⟩,⟨(R u114 Z2602 114),Z6376,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3579,Z7139,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3860,(R Z7405 u16 16),Z35⟩,⟨Z1083,Z5031,Z1083,Z1083⟩,⟨Z1959,Z5636,Z1959,Z1959⟩,⟨(R u56 Z2879 56),(R Z6731 u68 68),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4160 u20 20) u84 84),Z7616,(R u71 Z318 71)⟩,⟨Z1359,(R (R Z5131 u20 20) u84 84),Z1359,Z1359⟩,⟨(R u121 Z2126 121),Z5898,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3124,(R (R Z6841 u28 28) u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4408 u93 93) u117 117),Z7801,(R u12 Z548 12)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5341 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2403,Z6180,Z2403,Z2403⟩,⟨Z3422,(R Z7038 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1777,(R Z5502 u127 127),Z1777,Z1777⟩,⟨Z2634,(R Z6456 u28 28),Z2634,Z2634⟩,⟨Z3619,Z7165,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R (R Z7452 u16 16) u28 28),(R u65 Z71 65)⟩,⟨Z1118,(R (R Z5062 u20 20) u84 84),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z5700,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),(R Z6756 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4210,Z7673,(R u7 Z344 7)⟩,⟨Z1381,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5972 u16 16) u68 68),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3209 126),(R Z6864 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z632,Z4516,Z632,Z632⟩,⟨Z1652,(R Z5377 u90 90),Z1652,Z1652⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6245,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3452,(R Z7074 u16 16),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z817 1),(R Z4940 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,(R (R Z5528 u93 93) u117 117),Z1828,Z1828⟩,⟨Z2666,Z6524,Z2666,Z2666⟩,⟨Z3668,Z7221,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4071,Z7495,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z5745,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),(R (R Z6785 u16 16) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4276 u90 90),Z7720,(R u65 Z422 65)⟩,⟨Z1459,(R Z5218 u117 117),Z1459,Z1459⟩,⟨(R u108 Z2279 108),Z6036,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3319,Z6896,Z3319,Z3319⟩⟩,⟨⟨Z682,(R Z4588 u127 127),Z682,Z682⟩,⟨Z1680,(R Z5418 u93 93),Z1680,Z1680⟩,⟨Z2504,(R Z6313 u16 16),Z2504,Z2504⟩,⟨Z3522,Z7105,Z3522,Z3522⟩⟩,⟨⟨Z864,(R Z4969 u93 93),Z864,Z864⟩,⟨Z1871,(R Z5561 u93 93),Z1871,Z1871⟩,⟨Z2740,Z6592,Z2740,Z2740⟩,⟨Z3737,Z7259,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3809,(R Z7333 u28 28),(R u65 Z23 65)⟩,⟨Z1044,Z5002,Z1044,Z1044⟩,⟨Z1934,(R Z5604 u117 117),Z1934,Z1934⟩,⟨(R u56 Z2830 56),(R Z6715 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z293,(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7590 u28 28),Z293⟩,⟨(R u121 Z1276 121),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2080 u120 120),(R (R Z5834 u117 117) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6821 u68 68),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4367 u127 127),(R Z7760 u28 28),(R Z488 u76 76)⟩,⟨Z1578,(R Z5325 u90 90),Z1578,Z1578⟩,⟨Z2347,Z6124,Z2347,Z2347⟩,⟨Z3372,Z6990,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z722 7),Z4704,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1750 114),Z5462,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6400,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3594,Z7145,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R Z7428 u16 16),(R u1 Z39 1)⟩,⟨(R Z1100 u30 30),Z5040,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1965,(R Z5652 u127 127),Z1965,Z1965⟩,⟨(R u56 Z2885 56),(R Z6737 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4172 u20 20) u84 84),Z7631,(R u71 Z324 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5137 u20 20) u84 84) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5918,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6846 u28 28) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z602,(R (R Z4419 u93 93) u127 127),Z7825,Z602⟩,⟨Z1637,(R Z5347 u90 90),Z1637,Z1637⟩,⟨Z2417,(R Z6196 u28 28),Z2417,Z2417⟩,⟨Z3428,Z7048,Z3428,Z3428⟩⟩,⟨⟨Z794,(R (R Z4913 u20 20) u84 84),Z794,Z794⟩,⟨(R Z1791 u43 43),(R Z5510 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2646,Z6469,Z2646,Z2646⟩,⟨Z3633,Z7182,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3907,(R Z7462 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1124,(R (R Z5068 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z5709,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2943 57),(R Z6761 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4226,Z7680,(R u71 Z368 71)⟩,⟨Z1389,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z5988 u68 68),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3230,(R Z6871 u68 68),Z3230,Z3230⟩⟩,⟨⟨(R Z649 u93 93),(R Z4539 u117 117),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1656,(R Z5390 u90 90),Z1656,Z1656⟩,⟨(R u108 Z2485 108),Z6260,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3458,(R Z7079 u16 16),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z828 1),(R Z4947 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1837,(R Z5534 u93 93),Z1837,Z1837⟩,⟨(R u56 Z2683 56),(R Z6536 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3675,Z7232,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4079,(R Z7512 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1197 56),(R (R Z5089 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2030,(R Z5752 u127 127),Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6790 u16 16) u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4294 u90 90),(R Z7734 u28 28),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R Z5264 u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6052,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3324,Z6912,Z3324,Z3324⟩⟩,⟨⟨Z690,Z4632,Z690,Z690⟩,⟨(R u65 Z1695 65),(R Z5423 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6325 u16 16),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3545,Z7116,Z3545,Z3545⟩⟩,⟨⟨(R u114 Z909 114),(R (R Z4975 u93 93) u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1893,(R Z5567 u93 93),Z1893,Z1893⟩,⟨Z2745,Z6612,Z2745,Z2745⟩,⟨Z3752,Z7267,Z3752,Z3752⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38433 ok38433)
