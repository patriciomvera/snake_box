import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31521 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 109963377696822) (lf 155659) (lf 155659)) (node (lf 401445) (lf 9150638997438796218412) (lf 401445) (lf 401445)) (node (lf 130306155323589) (lf 1053962166686400596) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023603) (lf 828759099197227040) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1117004866834595916) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1117018059967332404) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 1103500666699710496) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244303) (lf 1044943977012838448) (lf 3244303) (lf 3244303))) (node (node (lf 729111) (lf 981870486713958428) (lf 729111) (lf 729111)) (node (lf 102816351084699) (lf 1008916280176803898) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288977) (lf 6493929530858903093260) (lf 6510288977) (lf 6510288977)) (lf 3293515)) (node (node (lf 4362346525) (lf 94563771777068) (lf 4362346525) (lf 4362346525)) (node (lf 1026932878448541828) (lf 981896882375311436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 999900282278887444) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 819740903416971292))) (node (node (node (lf 1335435) (lf 102263641767994) (lf 1335435) (lf 1335435)) (node (lf 8633913991695816810634) (lf 1035930175722176564) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 1117012562409111638) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 7969741127546529169444) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027071633) (lf 125353386082390) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 109963377279030) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1103496269055787046) (lf 8120967257) (lf 8120967257)) (node (lf 3408169) (lf 130857454469230) (lf 3408169) (lf 3408169))) (node (node (lf 120409073885339) (lf 7527109337371195686940) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893667069982) (lf 981886979388653626) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181475939) (lf 1044931879968833548) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 1008911880453062800) (lf 837764094328520748) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 119310502125765) (lf 126457259802710) (lf 119310502125765) (lf 119310502125765)) (node (lf 1630363545429098538) (lf 7969714098252183502870) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1026906483658555403))) (node (node (node (lf 1138699) (lf 105562445086784) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 123158724870196) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858317001) (lf 9150639022727563657306) (lf 114912858317001) (lf 114912858317001)) (node (lf 9187586568371679461560) (lf 1044953871812329508) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161207443) (lf 1026943869403299936) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 1035927976699134006) (lf 34638307680279) (lf 34638307680279)) (node (lf 122060489244874) (lf 134704671424600) (lf 122060489244874) (lf 122060489244874)) (lf 3506485)) (node (node (lf 88521223397525) (lf 1035937875927810076) (lf 88521223397525) (lf 88521223397525)) (node (lf 869298094524989600) (lf 1026930679088971840) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 195719848542244) (lf 8781325800401094754324) (lf 195719848542244) (lf 195719848542244)) (lf 3285391)) (node (node (lf 1351717) (lf 1035937877001551916) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 981896874993287244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 7969786155846221561878) (lf 15906726093) (lf 15906726093)) (lf 981879285827190828))) (node (node (node (lf 112710479126669) (lf 123158725189728) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 119852807929908) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933395) (lf 1103473178103300116) (lf 5704933395) (lf 5704933395)) (node (lf 3318163) (lf 127554489401382) (lf 3318163) (lf 3318163))) (node (node (lf 5838659603) (lf 6862963500321660567580) (lf 5838659603) (lf 5838659603)) (node (lf 1107986675685179542) (lf 8486529194683838267446) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690001951) (lf 6051198665889813790732) (lf 53332690001951) (lf 53332690001951)) (lf 3440961)) (node (node (lf 4228128799) (lf 1026906483659030556) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1008911876090413120) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 6494001592850987663380) (lf 131407277777123) (lf 131407277777123)) (lf 3424633)) (node (node (lf 1368103) (lf 1026915279752052780) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 8412724216084984234060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 8781623039076013375510) (lf 16040911023) (lf 16040911023)) (lf 112159246352436)))) (node (node (node (node (lf 548883) (lf 100064618528822) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 100061195714612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936861435992506508) (lf 1053965465221333076) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1108019663920054450) (lf 882806692772347936) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695883) (lf 123154362794068) (lf 1695883) (lf 1695883)) (node (lf 401455) (lf 837769591886659638) (lf 401455) (lf 401455)) (node (lf 52232641372183) (lf 1103478676735262756) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 1071984266475061296) (lf 3227927) (lf 3227927))) (node (node (lf 729121) (lf 1053928081825628188) (lf 729121) (lf 729121)) (node (lf 846779546229620890) (lf 918836584202731578) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12986944728738332016672) (lf 6493947545257412608012) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244369)) (node (node (lf 10625756967207516225564) (lf 1116987273641361452) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1468229558850871362) (lf 1053954476413370444) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 128108608659657) (lf 1044943975133790228) (lf 128108608659657) (lf 128108608659657)) (lf 109961632866332))) (node (node (node (lf 1597603) (lf 1008908580172857402) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 105558753935412) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1053967664244621398) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 1044928583044513828) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 136348502523990) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1026930678417883190) (lf 3959873587) (lf 3959873587)) (node (lf 16644833497) (lf 1103512761730449446) (lf 16644833497) (lf 16644833497)) (lf 3244331)) (node (node (lf 8043618172539944263818) (lf 900825489059872796) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028272) (lf 9150566947541339553850) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772459235) (lf 1044953870201716748) (lf 15772459235) (lf 15772459235)) (lf 3424613)) (node (node (lf 2886000675) (lf 900825490133614636) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906183) (lf 1026940575230492762) (lf 128107668906183) (lf 128107668906183)) (node (lf 131407546245291) (lf 6493992586751244533782) (lf 131407546245291) (lf 131407546245291)) (lf 94561490010123))) (node (node (node (lf 614411) (lf 981890277923356683) (lf 614411) (lf 614411)) (node (lf 130303739125901) (lf 112155958018100) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 8634112177562782056544) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941693) (lf 7969786164642314584102) (lf 1941693) (lf 1941693))) (node (node (lf 1220629) (lf 1053965465221333003) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 1008906378532274230) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 794715) (lf 1103512763743715396) (lf 794715) (lf 794715)) (lf 3522871)) (node (node (lf 103914386186381) (lf 8043699236229295472668) (lf 103914386186381) (lf 103914386186381)) (node (lf 5570601027) (lf 918839882737614912) (lf 5570601027) (lf 5570601027)) (node (lf 130307766132933) (lf 6125039689778361270292) (lf 130307766132933) (lf 130307766132933)) (lf 3441009)) (node (node (lf 3557138469) (lf 8043699245025388494892) (lf 3557138469) (lf 3557138469)) (node (lf 120410416455883) (lf 1053954470104957004) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 891813891356016662) (lf 15906480301) (lf 15906480301)) (lf 1026915282100977708))) (node (node (node (lf 112711552835717) (lf 126457260105830) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 128649974693940) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 134705744871444) (lf 6107586579) (lf 6107586579)) (node (lf 3482023) (lf 828759099868315690) (lf 3482023) (lf 3482023))) (node (node (lf 10256777044239291965458) (lf 8043555121041219354652) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 136352328261814) (lf 9150620988537844842550) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913153249393488019486) (lf 828743704692031500) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3178821)) (node (node (lf 6375596059) (lf 8486484144393913319452) (lf 6375596059) (lf 6375596059)) (node (lf 1459221259950268482) (lf 8412697187890150195264) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 131407277777095) (lf 6494019607249497178132) (lf 131407277777095) (lf 131407277777095)) (lf 3539321)) (node (node (lf 10847144912193109418018) (lf 8412697176895033917484) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535388921869) (lf 9150611993433217990732) (lf 44535388921869) (lf 44535388921869)) (node (lf 24696963120) (lf 127555698114586) (lf 24696963120) (lf 24696963120)) (lf 9328820276)))) (node (node (node (node (lf 1138821) (lf 1026920779659116598) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 1026920777309929524) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 1117018059967332436) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 999900283084193824) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433759) (lf 126450682986507) (lf 1433759) (lf 1433759)) (node (lf 532529) (lf 8633913996089433210934) (lf 532529) (lf 532529)) (node (lf 66526426882133) (lf 134705745002532) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 127556503666756) (lf 3195163) (lf 3195163))) (node (node (lf 85231410240267290920763402) (lf 7527091322972686172188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 9150503897146556252218) (lf 12685107357) (lf 12685107357)) (node (lf 123709622460577) (lf 828753600296828940) (lf 123709622460577) (lf 123709622460577)) (lf 3359063)) (node (node (lf 106113677893777) (lf 819749695953223724) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007083520195) (lf 123158724870228) (lf 127007083520195) (lf 127007083520195)) (node (lf 136355080093924) (lf 1044949472692011028) (lf 136355080093924) (lf 136355080093924)) (lf 85767544340491))) (node (node (node (lf 13221601413) (lf 1053944576446644282) (lf 13221601413) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 1026926274868150324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 8486511200076538052698) (lf 14966972619) (lf 14966972619)) (node (lf 25233924184) (lf 8191147092427720228900) (lf 25233924184) (lf 25233924184))) (node (node (lf 1812127763) (lf 1026940568519524363) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 8043699250522946633782) (lf 12550824099) (lf 12550824099)) (node (lf 6107586635) (lf 1103489672657010736) (lf 6107586635) (lf 6107586635)) (lf 3391789)) (node (node (lf 18143888236557) (lf 8265006121918684200988) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 9150593969139103825978) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 6124994653782087483412) (lf 15504007363) (lf 15504007363)) (lf 3408231)) (node (node (lf 12013838499) (lf 8412580083304722071596) (lf 12013838499) (lf 12013838499)) (node (lf 128107668971721) (lf 1026943873765376096) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407411765419) (lf 6494001593950499291158) (lf 131407411765419) (lf 131407411765419)) (lf 837764092583575563))) (node (node (node (lf 1663115) (lf 1035933476472012864) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 1117004865827602484) (lf 130304007577741) (lf 130304007577741)) (node (lf 941365585509941392) (lf 9150639029324633423974) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2015470) (lf 882806693175001126) (lf 2015470) (lf 2015470))) (node (node (lf 46732801187861) (lf 1117018060974129252) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 8265123229802647207990) (lf 135802102669479) (lf 135802102669479)) (node (lf 794709) (lf 134705745363024) (lf 794709) (lf 794709)) (lf 3473723)) (node (node (lf 103914386137229) (lf 85767679016988) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 105558888316992) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 6125057704176870785044) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359091)) (node (node (lf 125905692565667) (lf 981879282807242796) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314784459) (lf 1026932871938097228) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449960495) (lf 999900282413105174) (lf 7449960495) (lf 7449960495)) (lf 1116987274648551468))) (node (node (node (lf 7527046280383705464964) (lf 112155823800331) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 1035947767908483124) (lf 7449468971) (lf 7449468971)) (node (lf 5704933445) (lf 1103478675795738646) (lf 5704933445) (lf 5704933445)) (node (lf 3178765) (lf 127555698245674) (lf 3178765) (lf 3178765))) (node (node (lf 100065692762246) (lf 9150359765465805717532) (lf 100065692762246) (lf 100065692762246)) (node (lf 16644571321) (lf 864793388674187322) (lf 16644571321) (lf 16644571321)) (node (lf 15101321423) (lf 7453151215494289850380) (lf 15101321423) (lf 15101321423)) (lf 3211591)) (node (node (lf 10805829787) (lf 8634085118581622439964) (lf 10805829787) (lf 10805829787)) (node (lf 125907840344261) (lf 8412724209487914467392) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 7969786154746709934100) (lf 131407143526599) (lf 131407143526599)) (lf 3383707)) (node (node (lf 819750800901554310) (lf 8412724198492798189612) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 123151745466452) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 828752502127362080) (lf 811059) (lf 811059)) (lf 125353386082356)))) (node (node (node (node (lf 1204359) (lf 864793387331960843) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 102260219002932) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 1008926169741606998) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 1044949473497317408) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 136348770959444) (lf 10805715085) (lf 10805715085)) (node (lf 105564995961004) (lf 8265006136212335362102) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120901719) (lf 134702523793446) (lf 8120901719) (lf 8120901719)) (node (lf 3211559) (lf 127556906319946) (lf 3211559) (lf 3211559))) (node (node (lf 102815008792731) (lf 8264961085922410414108) (lf 102815008792731) (lf 102815008792731)) (node (lf 864795044787617948) (lf 1026922976333430842) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123709957996704) (lf 1044928581433901068) (lf 123709957996704) (lf 123709957996704)) (lf 3318163)) (node (node (lf 864779649745649808) (lf 8486322023603420708908) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1035937878814244998) (lf 136352864600148) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925227) (lf 6125039690877872898070) (lf 1925227) (lf 1925227)) (lf 981870489734168604))) (node (node (node (lf 882795696851353733) (lf 918839886160166976) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1351104630041640972) (lf 112163608428596) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040845519) (lf 8634103167064992415834) (lf 16040845519) (lf 16040845519)) (node (lf 136904835801273) (lf 972878685588357156) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013707411) (lf 1053962168632688730) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 100061330178102) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066955) (lf 1103500667773452336) (lf 122610245066955) (lf 122610245066955)) (lf 3375413)) (node (node (lf 18143888187405) (lf 109961632464924) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115490054320) (lf 109964048367680) (lf 106115490054320) (lf 106115490054320)) (node (lf 8634112179769926238370) (lf 7453160227091591118868) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391851)) (node (node (lf 15235080355) (lf 109962706206764) (lf 15235080355) (lf 15235080355)) (node (lf 1044953874766045382) (lf 1053968770064531558) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1071986469458493610) (lf 6494019608349008805910) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 918828891043889196))) (node (node (node (lf 1207006483456303114) (lf 13422460939) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 8707709976289488486564) (lf 125351037141044) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 1103512759985618956) (lf 1728595) (lf 1728595)) (node (lf 3162371) (lf 972878685722574886) (lf 3162371) (lf 3162371))) (node (node (lf 10000416900) (lf 1117019160754192486) (lf 10000416900) (lf 10000416900)) (node (lf 828762948696850582) (lf 8412724203990356328502) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 696349) (lf 134706148212846) (lf 696349) (lf 696349)) (lf 3309887)) (node (node (lf 846763051944411276) (lf 1035913683047972892) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 1035933474257272896) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 738671706910261268) (lf 1892455) (lf 1892455)) (lf 3539315)) (node (node (lf 1026915284114751620) (lf 1053936877918912556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8043708269824413548682) (lf 8412697194487219961932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943847) (lf 7969903249436533407766) (lf 16040943847) (lf 16040943847)) (lf 105562176487476))) (node (node (node (lf 1216014783430770698) (lf 1026932871938015243) (lf 1216014783430770698) (lf 1216014783430770698)) (node (lf 11879702699) (lf 1035951066443415604) (lf 11879702699) (lf 11879702699)) (node (lf 5704818709) (lf 134705744887830) (lf 5704818709) (lf 5704818709)) (node (lf 3293453) (lf 891813893100847152) (lf 3293453) (lf 3293453))) (node (node (lf 188437) (lf 109961632186396) (lf 188437) (lf 188437)) (node (lf 1414164371814629418) (lf 918844287629230138) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1008928926708908190) (lf 1044916486805815308) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342663)) (node (node (lf 14966579355) (lf 864785690750517292) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878649893058) (lf 9150620994035402981440) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143297191) (lf 891813891221798932) (lf 131407143297191) (lf 131407143297191)) (lf 85770967089180)) (node (node (lf 8486322024707295297670) (lf 8486529189186280128556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 136347495612500) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007251) (lf 828753601639006240) (lf 2007251) (lf 2007251)) (lf 136348502523956))))) (node (node (node (node (node (lf 286731) (lf 918834388602028086) (lf 286731) (lf 286731)) (node (lf 162730942447652) (lf 864791188308672564) (lf 162730942447652) (lf 162730942447652)) (node (lf 114912724033677) (lf 1117012562409111636) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7305703374689027883040) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 9060401236) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 1117019159478976564) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 134705744969760) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260687) (lf 7969930285327948841008) (lf 3260687) (lf 3260687))) (node (node (lf 270357) (lf 1008892084880834588) (lf 270357) (lf 270357)) (node (lf 103366643826858) (lf 1026930678686318650) (lf 103366643826858) (lf 103366643826858)) (node (lf 6510288929) (lf 828744804203675660) (lf 6510288929) (lf 6510288929)) (lf 3342667)) (node (node (lf 6509830173) (lf 981879282806980652) (lf 6509830173) (lf 6509830173)) (node (lf 1026932878649892996) (lf 1008918480139583564) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266164902) (lf 127555698065428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 837755296490422283))) (node (node (node (lf 1597579) (lf 102260219002891) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 1116994970222805044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 1053965465221333078) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 8191102056431446442020) (lf 2023655) (lf 2023655))) (node (node (lf 14027202705) (lf 126452897726550) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 109963377295414) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930377) (lf 1103500667102363686) (lf 136904298930377) (lf 136904298930377)) (node (lf 3457321) (lf 127557845057598) (lf 3457321) (lf 3457321))) (node (node (lf 120409073868947) (lf 837755298235498524) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 1008908577555529786) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778806339) (lf 891813890684928012) (lf 6778806339) (lf 6778806339)) (lf 3539297)) (node (node (lf 1335331) (lf 8043618180232095678508) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 128656283091030) (lf 128106595147973) (lf 128106595147973)) (node (lf 1630363545428901930) (lf 1044923084546768918) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1053928081825431563))) (node (node (node (lf 106507) (lf 105562176667712) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 125357748158516) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 8486529217773582450784) (lf 123709085573325) (lf 123709085573325)) (node (lf 1121530463204868280) (lf 828755801064947750) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12013756563) (lf 1035951068658057312) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1053942375477051446) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244826) (lf 16443572408) (lf 122060489244826) (lf 122060489244826)) (lf 3522869)) (node (node (lf 88521223397517) (lf 1053952274437324828) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 1035937878343729216) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 6125012668180596998164) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309935)) (node (node (lf 6778298403) (lf 1053952275511066668) (lf 6778298403) (lf 6778298403)) (node (lf 99740291179273090748661770) (lf 1008918473160163404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 1044931880639922198) (lf 15906726061) (lf 15906726061)) (lf 981879282806915083))) (node (node (node (lf 112711552868493) (lf 123158725222496) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 123151745466420) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1103478675661520916) (lf 6107619411) (lf 6107619411)) (node (lf 3326211) (lf 7969930279830390702118) (lf 3326211) (lf 3326211))) (node (node (lf 3691241495) (lf 900814493943431196) (lf 3691241495) (lf 3691241495)) (node (lf 1107986125593821334) (lf 8634103147273783115830) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909938767) (lf 6124985642184786214924) (lf 52232909938767) (lf 52232909938767)) (lf 3473729)) (node (node (lf 6375612447) (lf 1035913683047989276) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 1026926274868330560) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608643271) (lf 828753600833699860) (lf 128108608643271) (lf 128108608643271)) (lf 3449251)) (node (node (lf 6912532515) (lf 1035922479141011500) (lf 6912532515) (lf 6912532515)) (node (lf 1679437) (lf 8486511192379956658252) (lf 1679437) (lf 1679437)) (node (lf 1076488969238724782) (lf 828753601236353050) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 112155286732811)))) (node (node (node (node (lf 548899) (lf 100061329932299) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 100061329932340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062963875027697804) (lf 1117015860944044116) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2040053) (lf 891813892027105312) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 125353386082388) (lf 1302663) (lf 1302663)) (node (lf 4362477613) (lf 837769592020877366) (lf 4362477613) (lf 4362477613)) (node (lf 103367511432038939215151126) (lf 134702523777060) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 108863999754302) (lf 3277079) (lf 3277079))) (node (node (lf 1261056276323024916) (lf 1116978477548339228) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 102816283967642) (lf 8043699252721969889338) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025179345) (lf 7453223273088327909388) (lf 123710025179345) (lf 123710025179345)) (lf 3342673)) (node (node (lf 106113677910173) (lf 7084369473998944649260) (lf 106113677910173) (lf 106113677910173)) (node (lf 1468229559387799623) (lf 1117004871196672076) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 136904835915977) (lf 7674755343157132083220) (lf 136904835915977) (lf 136904835915977)) (lf 918820094950866972))) (node (node (node (lf 7158066364012550996100) (lf 1026922978682372154) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 105558888153140) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 1053968763756265558) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161176) (lf 828759099465662500) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812111379) (lf 136347495612427) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 1053952276182155318) (lf 12550856883) (lf 12550856883)) (node (lf 16644776136) (lf 1103478677137915946) (lf 16644776136) (lf 16644776136)) (lf 3260715)) (node (node (lf 8043618172539877081226) (lf 7527136358968959959068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926223028256) (lf 8412724206189379584058) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 5682272796012252938260) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 3422871587) (lf 864785692092792876) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013061) (lf 1035947774485250138) (lf 119311039013061) (lf 119311039013061)) (node (lf 130307900137643) (lf 828752501456273430) (lf 130307900137643) (lf 130307900137643)) (lf 819749699241558060))) (node (node (node (lf 1155211) (lf 1008911878707740736) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 981896874993221684) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085556881) (lf 9150621011627589025888) (lf 123709085556881) (lf 123709085556881)) (node (lf 16376496316) (lf 1044931881713664038) (lf 16376496316) (lf 16376496316))) (node (node (lf 3557007381) (lf 1117015861950873696) (lf 3557007381) (lf 3557007381)) (node (lf 101717107957927) (lf 1026920777310191670) (lf 101717107957927) (lf 101717107957927)) (node (lf 745557) (lf 1103496271203270726) (lf 745557) (lf 745557)) (lf 3359035)) (node (node (lf 88521223348365) (lf 8265060165114212745244) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 8043699256020504772672) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 828750302298767380) (lf 128108474179749) (lf 128108474179749)) (lf 3457393)) (node (node (lf 6778363941) (lf 8265060173910305767468) (lf 6778363941) (lf 6778363941)) (node (lf 129206509478091) (lf 1117004865827668044) (lf 129206509478091) (lf 129206509478091)) (node (lf 1067481769849749676) (lf 909828289865531414) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1026915279751708683))) (node (node (node (lf 112711552966797) (lf 128656283328618) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 136347495612468) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 1103469879702585366) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 7969786166841337839658) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 8264916049926136627228) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 9150639002936354357302) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 666609714825691148) (lf 123710025195727) (lf 123710025195727)) (lf 3227973)) (node (node (lf 4228112407) (lf 9150566931048665137180) (lf 4228112407) (lf 4228112407)) (node (lf 112713432342723) (lf 8486484164185122619456) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 828755799856988180) (lf 131407277777063) (lf 131407277777063)) (lf 3187075)) (node (node (lf 100617059360931) (lf 8486484153190006341676) (lf 100617059360931) (lf 100617059360931)) (node (lf 5167996997) (lf 9150621000632472748108) (lf 5167996997) (lf 5167996997)) (node (lf 24696717360) (lf 1044953871141240858) (lf 24696717360) (lf 24696717360)) (lf 9060401204)))) (node (node (node (node (lf 1204357) (lf 1035927978913873974) (lf 1204357) (lf 1204357)) (node (lf 129204227498147) (lf 1035927976698888244) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 1053968763756265556) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 127555698163744) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 128649974677515) (lf 1695903) (lf 1695903)) (node (lf 106114751783085) (lf 900825490804703286) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973401685) (lf 1103512761596231716) (lf 5973401685) (lf 5973401685)) (node (lf 3277083) (lf 936857586492899398) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 819740899725983772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 102260353433658) (lf 12953559213) (lf 12953559213)) (node (lf 123709958062288) (lf 828755799320117260) (lf 123709958062288) (lf 123709958062288)) (lf 3391835)) (node (node (lf 123705863938193) (lf 8043600165833586163756) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007486189767) (lf 125357748158548) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108541542600) (lf 1044953870738587668) (lf 128108541542600) (lf 128108541542600)) (lf 85771235786780))) (node (node (node (lf 11074183301) (lf 1053944574500093963) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458404) (lf 1035933474257109044) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 8634085152666482901082) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456473) (lf 1044931881579446308) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3422773267) (lf 1026940571136852058) (lf 3422773267) (lf 3422773267)) (node (lf 12550824083) (lf 8265060179407863906358) (lf 12550824083) (lf 12550824083)) (node (lf 6107521051) (lf 1103490772168654896) (lf 6107521051) (lf 6107521051)) (lf 3440941)) (node (node (lf 2214830107) (lf 8412580074508629049372) (lf 2214830107) (lf 2214830107)) (node (lf 106115557171361) (lf 9150620990736868098106) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 6272568606372032331796) (lf 15504007331) (lf 15504007331)) (lf 3424615)) (node (node (lf 15235063971) (lf 9150449846254446313516) (lf 15235063971) (lf 15235063971)) (node (lf 972891882211819716) (lf 1053965471529648224) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 129207851638955) (lf 828753600967917590) (lf 129207851638955) (lf 129207851638955)) (lf 864785695783780396))) (node (node (node (lf 1155085) (lf 1116998269764829248) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 5772050484) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322190992) (lf 1103463281961631756) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2015454) (lf 891813892429758502) (lf 2015454) (lf 2015454))) (node (node (lf 85771907383428) (lf 1053968763756265483) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669463) (lf 8412697182392592056374) (lf 135802102669463) (lf 135802102669463)) (node (lf 794701) (lf 1103512764549021776) (lf 794701) (lf 794701)) (lf 3211583)) (node (node (lf 720662262378037388) (lf 981870486714220572) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 981890277923520576) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 6272631656766815633428) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391859)) (node (node (lf 125905692565637) (lf 1008900880974118956) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416439491) (lf 1035940071327055948) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449927759) (lf 127555698081814) (lf 7449927759) (lf 7449927759)) (lf 1116987274916986924))) (node (node (node (lf 7527046286980976582794) (lf 112159514853452) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 1053962166686400564) (lf 4228243495) (lf 4228243495)) (node (lf 5704933397) (lf 134702523662358) (lf 5704933397) (lf 5704933397)) (node (lf 3195149) (lf 7969903260431649685546) (lf 3195149) (lf 3195149))) (node (node (lf 100066162565254) (lf 819740897712701468) (lf 100066162565254) (lf 100066162565254)) (node (lf 1531963) (lf 8043645209526441345082) (lf 1531963) (lf 1531963)) (node (lf 15101321375) (lf 7674512144379207122956) (lf 15101321375) (lf 15101321375)) (lf 3227975)) (node (node (lf 10805829783) (lf 9150593952646429409308) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342661) (lf 8486511185782886891584) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 1044931880505704468) (lf 131407143526567) (lf 131407143526567)) (lf 100064618266635)) (node (node (lf 1035923583015338118) (lf 8486511174787770613804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436448781) (lf 125351037157460) (lf 5436448781) (lf 5436448781)) (node (lf 1666396739890462770) (lf 7969732118148251156512) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125351036878859)))) (node (node (node (node (lf 1335431) (lf 918836587625283642) (lf 1335431) (lf 1335431)) (node (lf 129205167022243) (lf 102260353220660) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 1026940568519524438) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 1044953871543894048) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 119855827861590) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 8412580088802280210486) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769429) (lf 134701314981926) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 999913478834339920) (lf 3227943) (lf 3227943))) (node (node (lf 120407194837147) (lf 8486322014807327686684) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 1035930175722389562) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709555343520) (lf 828759097855049740) (lf 123709555343520) (lf 123709555343520)) (lf 3342687)) (node (node (lf 1008894837821505680) (lf 8633895976193365557292) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035941177416278150) (lf 119860189937750) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076604459) (lf 6493974572352735019030) (lf 61030076604459) (lf 61030076604459)) (lf 981870486713761803))) (node (node (node (lf 1237127) (lf 918839882200645643) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 13422460980) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1712209) (lf 9150612001129799385178) (lf 1712209) (lf 1712209)) (node (lf 1121531563521933528) (lf 127555698196516) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161191059) (lf 1053962166686400523) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 981884780365381686) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 134705745100848) (lf 122610245066907) (lf 122610245066907)) (lf 3391797)) (node (node (lf 2214830101) (lf 981894680399265820) (lf 2214830101) (lf 2214830101)) (node (lf 106115490054304) (lf 109964048384064) (lf 106115490054304) (lf 106115490054304)) (node (lf 1876069) (lf 7674521155976508391444) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 12013887651) (lf 981894681473007660) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874766045380) (lf 1117019164847833190) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1062978719843958954) (lf 7969759134248457289750) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 918828887084204043))) (node (node (node (lf 1207006484530044938) (lf 13422878806) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 8707655931444491223180) (lf 126450682986548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 1103464382010146836) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 999900283486847014) (lf 3195139) (lf 3195139))) (node (node (lf 85771907383428) (lf 1117021359777448042) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107986675685277862) (lf 8486511180285328752694) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 630813) (lf 5534689831825006821388) (lf 630813) (lf 630813)) (lf 3350935)) (node (node (lf 846764701413179532) (lf 1053928081825890332) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161633475) (lf 1053947873035190336) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 7305649324896429572116) (lf 61029808365639) (lf 61029808365639)) (lf 3252619)) (node (node (lf 125355399856260) (lf 1116987273641623596) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634004080183119200394) (lf 8486484170782192386124) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 7969930271034297679894) (lf 16040943823) (lf 16040943823)) (lf 105557411659787))) (node (node (node (lf 1187979) (lf 1035940071326973963) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 1053965465221333044) (lf 11879702695) (lf 11879702695)) (node (lf 12544182333624451366932) (lf 1103472079396962336) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326221) (lf 936849889374634032) (lf 3326221) (lf 3326221))) (node (node (lf 5972877333) (lf 918820090991247388) (lf 5972877333) (lf 5972877333)) (node (lf 1414164371814629402) (lf 109963645714490) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1843297) (lf 8781316788803793485836) (lf 1843297) (lf 1843297)) (lf 3162443)) (node (node (lf 14966579351) (lf 109962705928236) (lf 14966579351) (lf 14966579351)) (node (lf 918844288368394372) (lf 9150639008433912496192) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 909828289731313684) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 85765396856843)) (node (node (lf 3288653861) (lf 8634103141776224976940) (lf 3288653861) (lf 3288653861)) (node (lf 130305886871749) (lf 1008926169741606996) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007219) (lf 7969741125347505913888) (lf 2007219) (lf 2007219)) (lf 136347495333899))))) (node (node (node (node (node (lf 548875) (lf 100064618512438) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 109963377033268) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 1026943867054456916) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 7969786161343779700768) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 9328836692) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 1117021358502264884) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 1103473179177041956) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293455) (lf 1044949474571059248) (lf 3293455) (lf 3293455))) (node (node (lf 5972959253) (lf 1026906483658752028) (lf 5972959253) (lf 5972959253)) (node (lf 103366643826842) (lf 1035937877941076026) (lf 103366643826842) (lf 103366643826842)) (node (lf 6510223393) (lf 6051225687487578062860) (lf 6510223393) (lf 6510223393)) (lf 3178833)) (node (node (lf 53330676293661) (lf 1008900880973856812) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687883331) (lf 1026932878649098316) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 1071957876316946452) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 837755301926486044))) (node (node (node (lf 1335443) (lf 102263910203450) (lf 1335443) (lf 1335443)) (node (lf 8633913991695749628042) (lf 109964048203828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 1117015860944044118) (lf 7449862223) (lf 7449862223)) (node (lf 2023607) (lf 1044926384021225508) (lf 2023607) (lf 2023607))) (node (node (lf 936845490254913676) (lf 126450683002891) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3959857203) (lf 981894682144096310) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007624) (lf 1103503965637296166) (lf 136354476007624) (lf 136354476007624)) (lf 3522857)) (node (node (lf 6862900449933387776138) (lf 8043618171436002656284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 8265123232001670463546) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 999900281742016524) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 2617548835) (lf 8264979109117012951084) (lf 2617548835) (lf 2617548835)) (node (lf 119311039013063) (lf 136352864600150) (lf 119311039013063) (lf 119311039013063)) (node (lf 1630361895557480490) (lf 6125057705276382412822) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116978478555529244))) (node (node (node (lf 221195) (lf 105558888153099) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 126457259802676) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 8634103170363527299168) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007277) (lf 828759099599880230) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 1035951066443415563) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1116992771199762486) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489179290) (lf 134704133701694) (lf 122060489179290) (lf 122060489179290)) (lf 3359031)) (node (node (lf 103914654638235) (lf 1117002669220626460) (lf 103914654638235) (lf 103914654638235)) (node (lf 4765294659) (lf 1053952276853243968) (lf 4765294659) (lf 4765294659)) (node (lf 195719848296484) (lf 828747003763834900) (lf 195719848296484) (lf 195719848296484)) (lf 3375473)) (node (node (lf 55528357404707) (lf 1117002670294368300) (lf 55528357404707) (lf 55528357404707)) (node (lf 99740291233317385788735498) (lf 1026932871938080844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 101165136592918) (lf 15906676941) (lf 15906676941)) (lf 1008900883591462956))) (node (node (node (lf 95118293049477) (lf 125357748445284) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 125351037157428) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 134702523645972) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 1044949473899970598) (lf 3350935) (lf 3350935))) (node (node (lf 5838725143) (lf 7527046286976412385308) (lf 5838725143) (lf 5838725143)) (node (lf 136902151184567) (lf 9150611981338590085174) (lf 136902151184567) (lf 136902151184567)) (node (lf 105784551419033653416149022) (lf 6272559594774731063308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522881)) (node (node (lf 2080595991) (lf 8265123215508996046876) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 1116998268757917760) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 7969741118750436147220) (lf 128108608643239) (lf 128108608643239)) (lf 3473785)) (node (node (lf 6912598055) (lf 1116987273641639980) (lf 6912598055) (lf 6912598055)) (node (lf 44535388921925) (lf 8634085144969901506636) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449747505) (lf 7453250302382673575962) (lf 7449747505) (lf 7449747505)) (lf 9060384820)))) (node (node (node (node (lf 1161964990027153418) (lf 981884783385329718) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 90068884532267569981440010) (lf 981884780365135924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062962225558880396) (lf 1035953265466703956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007269) (lf 936849888300892192) (lf 2007269) (lf 2007269))) (node (node (lf 1433735) (lf 125351037141003) (lf 1433735) (lf 1433735)) (node (lf 401453) (lf 8043618185729653817398) (lf 401453) (lf 401453)) (node (lf 1777753) (lf 1103496268921569316) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 122058139484222) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 7084369465202851627036) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 8265060181606887161914) (lf 12953559227) (lf 12953559227)) (node (lf 123710025179297) (lf 7969732107153134878732) (lf 123710025179297) (lf 123710025179297)) (lf 3391829)) (node (node (lf 123705863954589) (lf 900819992575393836) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736550504854511682) (lf 13422477396) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899593) (lf 7969903248337021779988) (lf 136904835899593) (lf 136904835899593)) (lf 918820090991050763))) (node (node (node (lf 10000375941) (lf 1026922976333217803) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 981890277923356724) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 1117019159478976598) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 7305703376888051138596) (lf 25233924214) (lf 25233924214))) (node (node (lf 3422724115) (lf 136348770959446) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 1117002670965456950) (lf 12282388643) (lf 12282388643)) (node (lf 136354476007624) (lf 134702523875376) (lf 136354476007624) (lf 136354476007624)) (lf 3309867)) (node (node (lf 1286173) (lf 864776895999770652) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 8486511182484352008250) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 5903633724897170210836) (lf 15369789603) (lf 15369789603)) (lf 3539301)) (node (node (lf 11208532131) (lf 8043645201829859950636) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035269) (lf 1053962172994764890) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411962059) (lf 7969732112650693017622) (lf 131407411962059) (lf 131407411962059)) (lf 819749693805658123))) (node (node (node (lf 1269899) (lf 1026926277217255488) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 1008918473160097844) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085524113) (lf 9150639026026098540640) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577847519) (lf 8781442903887011250214) (lf 16577847519) (lf 16577847519))) (node (node (lf 5704491029) (lf 1053967666190827620) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957911) (lf 1035927976699150390) (lf 101717107957911) (lf 101717107957911)) (node (lf 745549) (lf 134705745281094) (lf 745549) (lf 745549)) (lf 3391803)) (node (node (lf 103914654638229) (lf 8412634117704157593628) (lf 103914654638229) (lf 103914654638229)) (node (lf 13356277955) (lf 8265060184905422045248) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 7969714097152671875092) (lf 130307497435301) (lf 130307497435301)) (lf 3482023)) (node (node (lf 6778429477) (lf 9150503889449974857772) (lf 6778429477) (lf 6778429477)) (node (lf 120410282221763) (lf 981896874993303628) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 936849887629803542) (lf 1957999) (lf 1957999)) (lf 1035922481355735084))) (node (node (node (lf 6346382602072256233604) (lf 136352864723064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1008926169741606964) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 1103472078725873686) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 1044931881982099498) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 8412490002516081475612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644513974) (lf 900825491073138746) (lf 16644513974) (lf 16644513974)) (node (lf 15101321435) (lf 7231790286609372577804) (lf 15101321435) (lf 15101321435)) (lf 3342661)) (node (node (lf 6375596055) (lf 8412724189696705167388) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 8634058116775067467840) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288199) (lf 7969759133148945661972) (lf 135805324288199) (lf 135805324288199)) (lf 3219847)) (node (node (lf 127005875298467) (lf 8634058105779951190060) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 9150639015030982262860) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 6125057710773940551712) (lf 974947) (lf 974947)) (lf 119852807651339)))) (node (node (node (node (lf 1335429) (lf 1116992772206690358) (lf 1335429) (lf 1335429)) (node (lf 129205167038635) (lf 1053942375476805684) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 1117019159478976596) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 1044942876427452448) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 136348502523988) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 864791189650931766) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769431) (lf 1103475378334548006) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 999907981276201030) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 819740899860201500) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559197) (lf 981886979388637242) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976446263456) (lf 7453250294686092181516) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244383)) (node (node (lf 123708011454621) (lf 8264961094718503436332) (lf 123708011454621) (lf 123708011454621)) (node (lf 927851487757353094) (lf 126457259802708) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136355080093896) (lf 8781623037976501747732) (lf 136355080093896) (lf 136355080093896)) (lf 85770967367708))) (node (node (node (lf 13221666949) (lf 1053944576715079738) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 1053947873035026484) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 9150593986731289870426) (lf 14966972615) (lf 14966972615)) (node (lf 136905775456441) (lf 891813892295540772) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 1035947767908483083) (lf 10134659219) (lf 10134659219)) (node (lf 837769598262853778) (lf 8633995060882726027318) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232909840411) (lf 1103492971191943216) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 15944730714125) (lf 918844285615964188) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557105825) (lf 9150639005135377612858) (lf 106115557105825) (lf 106115557105825)) (node (lf 15772442819) (lf 6493929535256949604372) (lf 15772442819) (lf 15772442819)) (lf 3457383)) (node (node (lf 11476983971) (lf 918844286689706028) (lf 11476983971) (lf 11476983971)) (node (lf 1044949476249747652) (lf 1117015866312949856) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1071986469458690250) (lf 7969741119849947774998) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 109962706608172))) (node (node (node (lf 42334217805837) (lf 112163608428555) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 119852807913524) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322158224) (lf 1103473177566429196) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1949918) (lf 909828290939273254) (lf 1949918) (lf 1949918))) (node (node (lf 85771907383428) (lf 1117019160485757030) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 8634058111277509328950) (lf 100617327796375) (lf 100617327796375)) (node (lf 794653) (lf 134705745428568) (lf 794653) (lf 794653)) (lf 3244351)) (node (node (lf 846764701413228692) (lf 1008892084881096732) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624729795) (lf 1008911876090396736) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 6493992585651732906004) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424627)) (node (node (lf 94569074278532) (lf 1026915279752036396) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 1117004865827684428) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 891795194289569814) (lf 7449927727) (lf 7449927727)) (lf 100064618266676))) (node (node (node (lf 7527046286980775231620) (lf 981896878013235276) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 1117012562409111604) (lf 7449468967) (lf 7449468967)) (node (lf 5973385285) (lf 1103496267982045206) (lf 5973385285) (lf 5973385285)) (node (lf 3244301) (lf 1044953872214982698) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 837755296490618908) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576115755) (lf 8265006138411358617658) (lf 34638576115755) (lf 34638576115755)) (node (lf 14967070927) (lf 7969660049559096819724) (lf 14967070927) (lf 14967070927)) (lf 3260743)) (node (node (lf 14966595743) (lf 9150620974244193681436) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 8634085138372831739968) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 101165002375188) (lf 135805726941383) (lf 135805726941383)) (lf 774704906874748956)) (node (node (lf 1035927981061849222) (lf 8634085127377715462188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082885) (lf 126450683002964) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023669) (lf 1044925284241145888) (lf 2023669) (lf 2023669)) (lf 128651921014836)))) (node (node (node (node (lf 1597575) (lf 918836583665713163) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 981886979388424244) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1035947767908483158) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 828753601907441700) (lf 2040055) (lf 2040055))) (node (node (lf 14026940557) (lf 119856096297046) (lf 14026940557) (lf 14026940557)) (node (lf 105564995960976) (lf 8633941017687197483062) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510288981) (lf 1103489671985922086) (lf 6510288981) (lf 6510288981)) (node (lf 3260711) (lf 127557308973136) (lf 3260711) (lf 3260711))) (node (node (lf 102814874558611) (lf 8633895967397272535068) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356211743) (lf 1053944574500307002) (lf 35738356211743) (lf 35738356211743)) (node (lf 1859683) (lf 7453277316283856453644) (lf 1859683) (lf 1859683)) (lf 3408225)) (node (node (lf 1008911880453079196) (lf 900822191598682156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177349128326) (lf 123158724870230) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830516477995) (lf 828750302432985110) (lf 58830516477995) (lf 58830516477995)) (lf 981870490002604060))) (node (node (node (lf 1368199) (lf 105562176651328) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 13422477364) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223437) (lf 8634112174264247173210) (lf 6510223437) (lf 6510223437)) (node (lf 1121531563521933496) (lf 1044943976207532068) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403111059) (lf 1117012562409111563) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 1008906378532257846) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 1103512762401538096) (lf 122610245001371) (lf 122610245001371)) (lf 3424565)) (node (node (lf 2214830093) (lf 1008916278163537948) (lf 2214830093) (lf 2214830093)) (node (lf 106115489988768) (lf 981894682815184960) (lf 106115489988768) (lf 106115489988768)) (node (lf 55531981545509) (lf 7969669061156398088212) (lf 55531981545509) (lf 55531981545509)) (lf 3457387)) (node (node (lf 15235113123) (lf 1008916279237279788) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1117021363871088746) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 828759098526138390) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 94567060373548))) (node (node (node (lf 112709673787525) (lf 13422477323) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486540) (lf 128649974677556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 1103469879568367636) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 127555698212902) (lf 3219847) (lf 3219847))) (node (node (lf 10470203524) (lf 774704901304713244) (lf 10470203524) (lf 10470203524)) (node (lf 1107986675685277846) (lf 8634085132875273601078) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826911) (lf 5682263784414951669772) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 1302559) (lf 1116978477548601372) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1116998268757901376) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 7969732111551181389844) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 1026915284114751620) (lf 981879282807259180) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058124478226456714) (lf 8634058123372137234508) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943791) (lf 1044949472826228758) (lf 16040943791) (lf 16040943791)) (lf 13422878772))) (node (node (node (lf 1187975) (lf 1053954472051294284) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1117015860944044084) (lf 16040468655) (lf 16040468655)) (node (lf 52232775721031) (lf 1103478676466827296) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162383) (lf 972878686393663536) (lf 3162383) (lf 3162383))) (node (node (lf 270359) (lf 85767544537116) (lf 270359) (lf 270359)) (node (lf 1414162721943142426) (lf 109963645730874) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690018385) (lf 6051207673089068548108) (lf 53332690018385) (lf 53332690018385)) (lf 3195211)) (node (node (lf 999887088878043286) (lf 918828887084269612) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8412634141899923931268) (lf 112163608494156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 936849887495585812) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 85771235524636)) (node (node (lf 319525) (lf 9150611975841031946284) (lf 319525) (lf 319525)) (node (lf 112713566560397) (lf 1026940568519524436) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 1044926383752790048) (lf 2023651) (lf 2023651)) (lf 864791193073483830))))) (node (node (node (node (node (lf 286739) (lf 100064886947894) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 918834384642424884) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062963875027697860) (lf 1035951066443415636) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1728691) (lf 1044931881311010848) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 119852807913483) (lf 1433739) (lf 1433739)) (node (lf 3288719405) (lf 900822192269770806) (lf 3288719405) (lf 3288719405)) (node (lf 65427317907527) (lf 1103475378200330276) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326223) (lf 1044953872617635888) (lf 3326223) (lf 3326223))) (node (node (lf 729109) (lf 1035913683047710748) (lf 729109) (lf 729109)) (node (lf 103366643761306) (lf 1117002671233892410) (lf 103366643761306) (lf 103366643761306)) (node (lf 53332287299617) (lf 6125012663782550487052) (lf 53332287299617) (lf 53332287299617)) (lf 3211601)) (node (node (lf 6510092321) (lf 1035922479140732972) (lf 6510092321) (lf 6510092321)) (node (lf 1468220762757849154) (lf 1035940077903855692) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 136904835916005) (lf 127553281441812) (lf 136904835916005) (lf 136904835916005)) (lf 864776894657298443))) (node (node (node (lf 1597587) (lf 981886979388424203) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 918839882200645684) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 1035953265466703958) (lf 14027448523) (lf 14027448523)) (node (lf 16577781943) (lf 7969759141945038684196) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 128649974693899) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 1008916279908368438) (lf 3557187619) (lf 3557187619)) (node (lf 15034163400) (lf 134705745018918) (lf 15034163400) (lf 15034163400)) (lf 3195179)) (node (node (lf 8043492070650799079562) (lf 8264979100320919928860) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 8412697184591615311930) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 127555697999884) (lf 15504023779) (lf 15504023779)) (lf 3391845)) (node (node (lf 2885984291) (lf 8412553061706957799468) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 1008926176720978010) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407546245323) (lf 6272631657866327261206) (lf 131407546245323) (lf 131407546245323)) (lf 94567060111404))) (node (node (node (lf 352267) (lf 981890280943468608) (lf 352267) (lf 352267)) (node (lf 103915460059277) (lf 112155823800372) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556937) (lf 9150612004428334268512) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007229) (lf 7305703377987562766374) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 1053965467167572064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 981884780365398070) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410617757850) (lf 1103496271069052996) (lf 120410617757850) (lf 120410617757850)) (lf 3408183)) (node (node (lf 103914386186389) (lf 918820091528314908) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730115) (lf 1117002671636545600) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425541) (lf 6051252713483388846100) (lf 128108474425541) (lf 128108474425541)) (lf 3408241)) (node (node (lf 55528894275619) (lf 918828887621337132) (lf 55528894275619) (lf 55528894275619)) (node (lf 113813212455107) (lf 1035940071327039564) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 882806692101259286) (lf 15906676909) (lf 15906676909)) (lf 1008900883859898412))) (node (node (node (lf 112710479093893) (lf 126457260073062) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 126450683002932) (lf 3288719399) (lf 3288719399)) (node (lf 6107586627) (lf 1103500665894404116) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 1071984265803972646) (lf 3449251) (lf 3449251))) (node (node (lf 5838921751) (lf 774704903452196892) (lf 5838921751) (lf 5838921751)) (node (lf 12886417590) (lf 8634112154473037873206) (lf 12886417590) (lf 12886417590)) (node (lf 12913153249393756454942) (lf 6493920523659648335884) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3547567)) (node (node (lf 4228112411) (lf 8412697168098940895260) (lf 4228112411) (lf 4228112411)) (node (lf 1459212463857246274) (lf 8265123235300205346880) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 135805726957799) (lf 1044926382947483668) (lf 135805726957799) (lf 135805726957799)) (lf 3506553)) (node (node (lf 6912663591) (lf 8265123224305089069100) (lf 6912663591) (lf 6912663591)) (node (lf 5436448843) (lf 9150593979034708475980) (lf 5436448843) (lf 5436448843)) (node (lf 24696963152) (lf 828759098794573850) (lf 24696963152) (lf 24696963152)) (lf 5637570571)))) (node (node (node (node (lf 1106053) (lf 1008906381149601846) (lf 1106053) (lf 1106053)) (node (lf 102816082665643) (lf 1008906378532012084) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062963875027648652) (lf 1053967664244621396) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2023543) (lf 972878685319921696) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 126452897726548) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 8264979114614571089974) (lf 4362477613) (lf 4362477613)) (node (lf 53332287348821) (lf 1103500666968145956) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490073) (lf 15570763838) (lf 3490073) (lf 3490073))) (node (node (lf 50031738740763) (lf 900819991501651996) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 8412634134196832010298) (lf 12685107373) (lf 12685107373)) (node (lf 123710025113761) (lf 1044925282898968588) (lf 123710025113761) (lf 123710025113761)) (lf 3490133)) (node (node (lf 123708011454623) (lf 819749695819005996) (lf 123708011454623) (lf 123708011454623)) (node (lf 113812943986883) (lf 119860189937748) (lf 113812943986883) (lf 113812943986883)) (node (lf 1117020816129425608) (lf 1044946174157078548) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 85770967351324))) (node (node (node (lf 11074117765) (lf 1035930177937129530) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1008911876090232884) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 8412724223781565628506) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 7969786163542802956324) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570207763) (lf 1026940570868416602) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 918834385179476022) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 134701986070576) (lf 1794139) (lf 1794139)) (lf 3375405)) (node (node (lf 18143888236565) (lf 8043645193033766928412) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926222913568) (lf 8634085135074296856634) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772475619) (lf 6051207677487115059220) (lf 15772475619) (lf 15772475619)) (lf 3359079)) (node (node (lf 11476967587) (lf 8265006130714777223212) (lf 11476967587) (lf 11476967587)) (node (lf 128107668906181) (lf 1117012567778066522) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411962027) (lf 1044925283570057238) (lf 131407411962027) (lf 131407411962027)) (lf 837764097751072812))) (node (node (node (lf 1400971) (lf 1026926274868150283) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 1035940071326974004) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322191048) (lf 9150621013826612281444) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16510730462) (lf 101166210334758) (lf 16510730462) (lf 16510730462))) (node (node (lf 5704687637) (lf 1053967664244621323) (lf 5704687637) (lf 5704687637)) (node (lf 101717107859607) (lf 1116992771199778870) (lf 101717107859607) (lf 101717107859607)) (node (lf 745501) (lf 1103512763877933126) (lf 745501) (lf 745501)) (lf 3440955)) (node (node (lf 103914654638221) (lf 9150503880653881835548) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 9150503900445091135552) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 1044923084412551188) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539313)) (node (node (lf 55528894341157) (lf 94563772039212) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206375243971) (lf 1008918473160179788) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449960551) (lf 972878684648833046) (lf 7449960551) (lf 7449960551)) (lf 1053936877918584843))) (node (node (node (lf 7526974222789667537028) (lf 112159246417996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 1026940568519524404) (lf 4228243499) (lf 4228243499)) (node (lf 119860928987282) (lf 1103473178237517846) (lf 119860928987282) (lf 119860928987282)) (node (lf 3383707) (lf 101166478770218) (lf 3383707) (lf 3383707))) (node (node (lf 86871553228934) (lf 8486276978811053899804) (lf 86871553228934) (lf 86871553228934)) (node (lf 136352328261814) (lf 7527136375461634375738) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195679) (lf 7305577262904345001996) (lf 123710025195679) (lf 123710025195679)) (lf 3162439)) (node (node (lf 6375858207) (lf 8486511165991677591580) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 9150566950839874437184) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 828759098391920660) (lf 128108608413863) (lf 128108608413863)) (lf 3416479)) (node (node (lf 127005875364007) (lf 9150566939844758159404) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436448837) (lf 119852807929940) (lf 5436448837) (lf 5436448837)) (node (lf 974899) (lf 6493992592248802672672) (lf 974899) (lf 974899)) (lf 123154362794036)))) (node (node (node (node (lf 1597573) (lf 864793392096739386) (lf 1597573) (lf 1597573)) (node (lf 129204361715875) (lf 109963645501492) (lf 129204361715875) (lf 129204361715875)) (node (lf 6376005711) (lf 1117021358502264916) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 7969930276531855818784) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842271574581133446) (lf 136347495596043) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 864788446912544912) (lf 8043645207327418089526) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288983) (lf 1103478676869480486) (lf 6510288983) (lf 6510288983)) (node (lf 3178785) (lf 127556637884486) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 8043600157037493141532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12684992669) (lf 1008908577555513402) (lf 12684992669) (lf 12684992669)) (node (lf 123709958062240) (lf 7969759128750899150860) (lf 123709958062240) (lf 123709958062240)) (lf 3277151)) (node (node (lf 123708011454609) (lf 8412535047308448284716) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486430125394151096454) (lf 128656283091028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136355080077512) (lf 6051252714582900473878) (lf 136355080077512) (lf 136355080077512)) (lf 85771235803164))) (node (node (node (lf 13221798021) (lf 109964048785472) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458380) (lf 1116998268757737524) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 8486529214475047567450) (lf 16040714439) (lf 16040714439)) (node (lf 136905775325369) (lf 936849888569327652) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 1035947770391609434) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 9150503894947532996662) (lf 169328347856932) (lf 169328347856932)) (node (lf 12765570287405265141786) (lf 1103496269726875696) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522861)) (node (node (lf 1946378261) (lf 109961632448540) (lf 1946378261) (lf 1946378261)) (node (lf 106115288670369) (lf 918844288031883328) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442787) (lf 828744804740546580) (lf 15772442787) (lf 15772442787)) (lf 3359083)) (node (node (lf 12013854883) (lf 109962706190380) (lf 12013854883) (lf 12013854883)) (node (lf 1044953874296258756) (lf 1117018065336205412) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1071986469458690218) (lf 1044926383081701398) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 109962706640940))) (node (node (node (lf 1206988891270258698) (lf 13422878804) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 6936768500368374268044) (lf 123151745450036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229187940496) (lf 1103478675124649996) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16510730462) (lf 936849888703545382) (lf 16510730462) (lf 16510730462))) (node (node (lf 10470203538) (lf 1117019159478976523) (lf 10470203538) (lf 10470203538)) (node (lf 135801968320663) (lf 9150566945342316298294) (lf 135801968320663) (lf 135801968320663)) (node (lf 696397) (lf 1103512765085892696) (lf 696397) (lf 696397)) (lf 3277119)) (node (node (lf 846764701413228684) (lf 1026906483659014172) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161600707) (lf 1026926274868314176) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041038983332) (lf 828752501322055700) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473779)) (node (node (lf 125355869642914) (lf 1035922479140995116) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314768067) (lf 8265123241897275113548) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 1044942875756363798) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 102263641554996))) (node (node (node (lf 647215) (lf 981896874993221643) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 1026943867054456884) (lf 7449600047) (lf 7449600047)) (node (lf 5973385237) (lf 1103500666028621846) (lf 5973385237) (lf 5973385237)) (node (lf 3260685) (lf 882806693846089776) (lf 3260685) (lf 3260685))) (node (node (lf 2214780949) (lf 864776894657495068) (lf 2214780949) (lf 2214780949)) (node (lf 34638576050203) (lf 9150449853951027707962) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 8191020978444014092300) (lf 14967070879) (lf 14967070879)) (lf 3293511)) (node (node (lf 10671579287) (lf 819749693805723692) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 9150593972437638709312) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 882806691967041556) (lf 135805726941351) (lf 135805726941351)) (lf 774704900767711243)) (node (node (lf 1035927981531652230) (lf 9150593961442522431532) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323595) (lf 128649974693972) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007267) (lf 6494001599448057430048) (lf 2007267) (lf 2007267)) (lf 128649974415371)))) (node (node (node (node (lf 1204363) (lf 918836587893719098) (lf 1204363) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1008908577555300404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1053962166686400598) (lf 7449731147) (lf 7449731147)) (node (lf 16712130791) (lf 7305658340891777351716) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 123154362794070) (lf 11879587985) (lf 11879587985)) (node (lf 105564995944592) (lf 918844287360794678) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120901717) (lf 1103490771497566246) (lf 8120901717) (lf 8120901717)) (node (lf 3309863) (lf 127557845844056) (lf 3309863) (lf 3309863))) (node (node (lf 120407060603027) (lf 900822190524940316) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 1116994970223018042) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 7969786150348663422988) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 1008911880453079184) (lf 7527109346167288709164) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455614661) (lf 125357748158550) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098570) (lf 7674566193072293806102) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1026906486007955484))) (node (node (node (lf 1630343) (lf 105558753935371) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 119860189937716) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513262256791076940) (lf 9150621008329054142554) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1121531563521802424) (lf 1044949473765752868) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013723795) (lf 1117012563684425818) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1026920777310175286) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 134704134553680) (lf 120410684874907) (lf 120410684874907)) (lf 3473717)) (node (node (lf 1946329101) (lf 1026930676673052700) (lf 1946329101) (lf 1946329101)) (node (lf 106115221553312) (lf 1008916280579457088) (lf 106115221553312) (lf 106115221553312)) (node (lf 195719848542276) (lf 1044917586854330388) (lf 195719848542276) (lf 195719848542276)) (lf 3539307)) (node (node (lf 8338730055520019054755) (lf 1026930677746794540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 112155958083660) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 7305703369191469744150) (lf 15906726117) (lf 15906726117)) (lf 94563637493771))) (node (node (node (lf 95118293082253) (lf 13422911574) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 136347495596084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933443) (lf 1103472078591655956) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 1071957877524906022) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 6715389547731715719196) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 9150593966940080570422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 5903624713299868942348) (lf 53332690034775) (lf 53332690034775)) (lf 3408193)) (node (node (lf 2214846491) (lf 981870486714236956) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 981890277923536960) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219110) (lf 1044925283435839508) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408249)) (node (node (lf 125355869642884) (lf 1008900880974135340) (lf 125355869642884) (lf 125355869642884)) (node (lf 8634058123378647646346) (lf 9150566957436944203852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 1044953870872805398) (lf 16040911055) (lf 16040911055)) (lf 13422911540))) (node (node (node (lf 1302673) (lf 1053954470104891403) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1035953265466703924) (lf 11745452199) (lf 11745452199)) (node (lf 52232775720983) (lf 134702523744288) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211535) (lf 127555698294832) (lf 3211535) (lf 3211535))) (node (node (lf 5972959255) (lf 85767678754844) (lf 5972959255) (lf 5972959255)) (node (lf 103916399648939) (lf 981894682412531770) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332689952801) (lf 6272568601973985820684) (lf 53332689952801) (lf 53332689952801)) (lf 3244363)) (node (node (lf 1318945) (lf 94563637559340) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 112163608510540) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8781695141208057757862) (lf 972878684514615316) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 819740903148535836)) (node (node (lf 401447) (lf 9150620983040286703660) (lf 401447) (lf 401447)) (node (lf 130305886871693) (lf 1035947767908483156) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 7453250305681208459296) (lf 2023635) (lf 2023635)) (lf 864791188308672523))))))
set_option maxRecDepth 524288 in
private def p31521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c2f946638ea217ca006c6630019197e32f800c8cb7196c0064fd185ee059c137831e9f4f10a47d34f55807a3d5277fc04f1dfd3be60278ef88c83182c3204ef580663bd2768c0a11da10f6602883d880eb012c03a4071809601c22a8c60d0aa107c601e81f087b701441ed43df80a20f7a0fcc03d03f107d601e81f483e700f40f941f7807a07da112c04f04490876027821c843f013c10f4221809e0882760c04f1d81088e02782228c77182c31d4397807e0e5a07ac03b01e901be025806e80db012c0364073809601ca077c03b01dd153e306854e8aaf18342ab45538c1a154a2aac60d0aa918f6305863c8c7f182c31f4eb1809a3ac2093c04d024d04960268124873300fc1cc439b807e0e6a770c3551dc13aa601e8ea89f9f1714325469d80761a727e6c53500553f2e35f86b58e9a1ad27e4c5c9062609627e3c17301e53f162e482589f870c4c75c4fc18b92101a7c5c64b06260662271c4e31f160c8a7dfc14b005a03727b4c1750a1a066a36cc50d03390e7601f839c8d273da434946d58e321b6234dc69b0eb61b52381c6db0e053ef612f809b05393eee01383809f7301340bc8fb09f6f073475f40ed807a05cc16780ec9f6b05cc04b4f4f835a076a353c6a704193b0e0278ec280f3139c03c8f4f0e2d1a0e34180789f67028c21480969f63028c21580969f5f3ccc02d4fad812e007c0774fab84fa0a72332c0490cca3e627d4c74f0dce1b941974fa7807a0e9c2b7839a9f230d2c7c840d5806a03527d2c6f10dfb1db437e4fa3809e09e404b43dd80a20f727d0c09b1f3d0f8602883e09f3f00f413d80969f37059c0228f9a9f3b020c04a829a9f3702c41618f2c9f33104c1a583889f2f144422a46878d0e01e27cac07f1f27024414d4f918b360f1233ec67d00f13e2e7c580788ea71dbc3a985f29f1f0d341bd4f8d8066034a7c5c6830daf1d0436b467f801a01e433f865a8d5b1c643564f89816a3e1a078c03b01e13e1e01d817b01dd3e1606680cb14313df601d80b51ef91bae3ad86ea9f0706bc12e4f81867a0bc27bfc03b1efb05cc07746f98db61be27bdc0b501b106860a581a09ef33c6c7a34f339e6601e27bbc02f04863dd60d781d49e530bdc03c8f2902213dce7ac832e84130bdc1044f6781223d9a7b8c04704111aee3b786ba9edf02dc0ad4f6d85160cba7b5c6e50c621b9c3b446cd8ede1b327b4c7410d553d9e03f829c9ecb0a9478e4f638c720bc27b0c09f05393d7e38586db0cf53d7601980d88cf31ab438c86789eb709ec14e4f598ec21b827abcf5714ba03344844f578196033c4ad4f5584f607c27a9c6bf0d471d343514f5181a22b0a7a7c7410d051c3e01d80b501e119ae335870e8e271dbc3894f4d874e11427a5c29106511d863b187608d0b1a1403c470d8ede1c3236ec2a505711b2e19486dd0d953d260ca833c9e8f0a9415b474b81321d2a337c2a50cdd3d1621680969e7b0a9479e4f4384161a9e03c867f0d4d3d060d4855d03d13cfe3ad869a81e700ec0794f2d80f23cb40744f3d856e3c4417d4f3b8ee21b2a79cc0a10a22067a79bc2b71e3618b235dc6bb056d19ce3b686729dbf17cc76f87249e6b1db43534341832a0d02799c67d0ed619c2332c6f900f2199434346818d0201e2798c07907121a04379c75b0de53cbe0288427012d1a263ad86889e5b1a243ad86808e97012c0a5874a9e571d0434946918eda1a42377c76b0ddd3ca6348867f8eda19fa32ec1130d221974793c67f00f104a602681288d3b02d4076468b8d161d0434e4edf8ee21d4234fc0511dbd1986330869e8e731dbc39c41df8d3e01e4330868483af075c00a81de8e9700b403646698cd21d2a792c1ff0bd13c8e01f834d07311b2600b802903a904ae026812a8cdb19b4364466f85f61b2c337875d0c593c4678886ca9e4306dc0dc86089dfb0c5477e466b8cd61d9a78fc061081d3c2678486ca9e3b0ae478dc75f1e331dbc35d46678ec2199c37083289e2f188430582e50c7d3c56771802a8dbb19bc36e4f138dba1b163b886c49e231dc435c4f0f93e213444ea4f0d81ce0b1a3aac7550be53c2e30e86508d1f19ac3474f098ee21d72783c1950a351c463b887109e0b0c1418382b1043d1af63b186bc9e07009401385389e0301840c981569dff06f4140821e9dfb064403081569df717dc7624ef984fe087a234c45d08d219661b3800d0dd21dac32c44578b820f44203444f889e020c22b4ef78026009c1bd4ef58172034a766c3551d993bce028842f06aa0f82778c0d3004a076a777c30f06113bb603f808309f13bae189864a872b00fc1ca46f58dea3ba63a0868a9dcf158c2b686089dcb0224047802a9dc706c40d986089dc300fc21783949dbf10c41f04edd807e18ec30f839c9db718e42564ed9817611ba76bc17509f1190630f86409dab009c06d41a1816a03520cec1a100fe0672321c60b0c853b4e305861d0c7d3b46287842b08a93b3e04f833705393b36028842f07b13b2e214803f073e0d341cb4ec9862e192a763c5f91d8b0c543254ec385020882760c1b504393afe31685411d7b1d7c393c76f0e4d3aee2fc8eb98b92192a75bc0bb018a055275ac445089a025a759c613093218ba758c0c5024d3abe30a862e9d5b0a3c2f54eab85520c6c17c4ea9836a09fc0fc4ea7851e08ca752c1e70405) (ReplayFast.packedGroup 6 0x111c1bf50db8572436636187690c5d435e0258011009e00840ed825ea1ab0c4c869c60d0b8e192a868c04b009e097412b85c721953cde30a8ebe9a671504695c72b0d7d221615180cb0571209615182b88f030c54025804d0f01201e0e487e985463cda3cbcf191e8d1e4e29085408f0b014402684ed09891e060ca8156858f0b1c18a877d8096007c008804d01b20562163c77d058e1e0426c88068efb1df406680cb0fd11df63be80cf0f250b1e028804d058e136426587850efa1e7415482b9098e131435c84590f2e1374388861b01ce124c24542c7803e004406990d1009e013441287e905520ae435c86c5110a186c07382c71a660bdc6954f0d8c363c320a9c04b003e004402680d902a54346042801f01e9433e2b08608a19b0c4c0258011009e00847758737a06a097a368c20705fa168439b86d0a197004401081da8cdb0b1c336862c8d8f1b34363466d8cda1da2864c4550815036e00f801101b5431e043807b0535431613f81b503e5430e13d90be837706ec0de8608a183011c1328684a17f06b40f950bd8146114a85dc55d071542e6024841d0cf942de139816f0d0142d619b8298a167027c858c175012d42be21b839aa15b09e414d50ab88521142854c279047a429e0d7821ca14b1514851cebd0c59150e29085429bc30fa41f28cec9b77412c2d04d958bd235b633487649a83147c2928ae286b30d646a080f9020e37842cd8dba9a8335b40808d330b3635026b6cd6d0b363652850ccf50202336a84fc5bd0b820f62006c703001918fe173863ea13b028404c8cf2a1370fa402c5099896a0f0284bc22b00ae19e47b840a9815202c466e5095880a114a849c037005514c629890918c4e1822847c265034e08a4105508d82ee02f407a507f885e41fa845c251053f026c0384299853e020414c46e18d7a1b82844c2ab0605421e035815aa10b147c2a050838e361c92840c51f0cc5035e06e801301ad41fe1aa8396870714fc37d873a86f30de400b8382a0fb0274038507b80d604840ac50798c0615442a7803706a20dea83bc72f0d5d41d636786bd0db941ce10a8eeea0e3018c205506f8a5216d2836c195067541ae1e884c0a0ab048426148c58a5a00aa45ac371081d22963068fce912314b4295802a90f741544628891116a13b44529055118a224445a84ed10f541a62ff84c0a0cf0a3411b50658092011c2d15063861e192a830cf590655417e0c9818d012d21ee46b905f10f5416e147823691af0f44469d05d098112de23184b69123132c44848a591a6194c307861d114a235c44884910c5e1d7c39c905aa0bf135c448505d8bfe194a82dc049008e168c82cc5cd0ca9415e10a85b6a0ab13444485053842a0c0a828c2a505f9413e0d7821ea09b01240239048a0971d8439d50498a421692823c049083e19f2822c04b0132025a821c01303a9410677e8315012e012c0ab503f869a0e841ca47518abe1cd43a8503d806201ba81dc2f7064540e61ee83e1069e103a81bc03303b540d630681daa06714bc2da503184d20c9c34286d5063d40be13e842d0bc540b602684f109da025c00c8126a05705dc05e8124a05317242064eb189763ac2813c54b0701409605b817102820492811c3f100b53fe62df8ff89f9b049409480c50981376614d809508a1363601680d89a73028c14d45378a6e3f322b8c5710aea18221acc35901f2041c6ec43599a7204046c6435786b20d5c3044f29808e09bc79446a7808e09bc17b86a6a0430cd4325501f829e192a80ec429072d406e051829ca033105c33e50178a1e067a80ac3310c95404e15f80f2a02317042dd4f139e260ca2807c5db0c9d4036294854ea01709f414b500984fa0a6a7dac03b1f69401e04881989db7144476d500585ee059c08841b3849e16ec0d9852903b5400e1a28386a003170c12f4fff86a60dfa7fec43507393fee21a839a9ff314a42dd4ff7886a0e527fac2a505f13fce1f880589fe30dfc2e2840a9fdf116c7eb4fed88520e527f5c2b71e321b7c1944fe98ad20e727f3c09903313f962a586390b2d095612a82530c953f8e1a683949fc318e42554fdf8c16192a7eec48901d13f6e1a6839c9fb3006c0ea4fd78cc61ae212dc3450711095e12d864904ad3f560ea81b30b753f4e382843e9f67053c0364faf8b82192a7cdc3710b8a3bec2a74f91804a036a778c5c304b93b7602b867904150d4e1a983510c111dc60b4867c8edf1b1435c476d816a03ba3b5c3a907351d8e31c859485c300b47bd42d985b21804170475b809219723acc0171da919be0218fae88d31854337446788ce11a2332c41b0cc9082602382088eaf01247c8475584e63e6a3a6c60b1db91d0e0198ef08e8300fc7d9473d882a0e22399c03303a90446022811080b7010c02d420b808e082a089c0450225045e022811680af010c02b43c380920f0a08ac04502290f0602483c080b3010c02c420d808e08321e2c04907891ca63b187548e431d8c39946fb8ec61ca2358c76f0d61197e3ad865e8cfb1dac33e46e78ed61bea372c6e70dc91b0e37386c28d6f1b9c35b46a58dce1a9238fc7210e3d1cde3a6873c8e6b1d3439a472b8e9a1caa331c7710cc51cbe3b887368e371dc439746db8db61c6a385c6db0e151bb636d86ec8e331c643a147178e821c5a32dc76d0cb517ce3ac85f28ea3)) (q (ReplayFast.packedGroup 6 0xcdc717486790ce398e1738ed290cf2284310863b011601f40cf808d001e006c6fd81fd03fe45fc0ed858d10ce0a747024d99807a00ec08081091b3122864508509087600fc7319155077218d47694e639e2e18ec8aa916522ed2286284843b011601f401f800f0036067c8aa9183077222842c681db2302398a8c1c7ef092e1faa450c43b007e0ee42c688c11116123c4505181839a01f4046829d007607fc0808da89fd70a8c7f5517585220cba6d2c4811b49459e3ec81cd1099387e70f82011c8d42f67eb82b69c2f07346cf4ddb8b0e16348b34d9fa10a228e69582b68a13022c451807d033e14248ba8ddb007604040848d9f217a368a6edcddb1c2e42f470d4ddb807603f46ed90bd1bbd45d6451808b00fa067c284800f0036076c731917503fa45fe01d8dad01fa37ca8bac08b00fa067c731800f0036076c046801903fa036414e8e8383fe041c6aa4e63801e006c0ed8dfb22e645d424b87ef039a23026fdc03d007636d407e8dfa914718744518509007a00ec007801b05ca18ec74191771cc636d485e81db1c4203f46fd917d866e45ee1008e48a17b023c03e90bca2f300f401d8101020e34c28b9c03d007645ca8bbd1550b1a45d4007801b03b600f401d8497101e1fbc46080e7039a36928bac00f0036076c01e803b0fd622840e6917382023692741c5090c3a18ec45182e51d0645548b2c58b22ca20228aac85b092e2182447c88f03ce201285ec58d08a93a0e4518509217a00ec6ed81ff1d060cdc07e8e16a17b14248aa90bd22e3187431d50bd801e006c2c681db217a45be0ff81fd1c5d459624b9161901e079c46148a38a123b4a404c8a303ce202284ad09501fa040c69b50959a9603e46ce468b83d21a2c07450878032003c06c4e1181fa3842742c08b00fa067c18a819a9ccb374407c8d809c6f0c5c8434e0d8242055269dcf190571219e4308187106d1c8e07e81031a75142670686390a121c8c172861d011e01f422a88669bbb039c42d4867801e006c71b81db22ba00f4400886703ce3992391c60b011e01f422a808d00fa00f471b8e6503fe3a1414b871d84964562284ce0d0c7212346ee83ab0a111b06046807d053914266ee861d0c16023c045807d0032003c06c871d05ca42f43608509061a194c19e84f903360c34047807d0242443484a81588d831b043914f9b861a0cf2391c019001e036401d889f1112203c3f780cf01ce34fa360c6c10032003c06c8f9b02fe060c39180cf22c13e6e01e81fd1acd1c8e3bc871f862a0cf2360c17f067a006400780d900360c4c18a81d5222e357a284c61d1bba1c7400c800f01b23e6c39191650fca22248b08f470d821c7c2845161838207240e687bd22c2222a7cdc60b011e022c03e800f0036353c199819b0c96114c7cd85c903b6357c88987a71c3307240e687c88e3b006400780d9011601f40cf82e71c7e38646a787230e3a45b642587d789a220f2391c821019e1f5a38ec019001e03646a791650fca2224284871d0e463c643728f4704020cba8b2c0cf09a21fba70cc019001e0364046807d1c32134442587ef019e0a741488d729c7f00f401d82ab05c53866444818710793776046807d007a00ec00c800f1cca37740ff8e85053a0cdc06c8e1901ee364271bc03d1cca07f471f4e0d8c3a182c046807d007a18f425383b122ca395c0ff81fd1cf638dc14d9159066a38328b5c03d1c8a080470e516983fe07f471551679002079c4335165807a395c046807d053a07fc73d4e0d8076373407e8e0ca2c7227c2688882a2c3171c2ab515f89a220128aec03f007a456e2938580a2b3093c3255157801e006c0ed5155811e01f422a5153807a00ec16c50bd8c16023c046807d05363f0c85e47378c8e1cda8a8c6030c0e06fa8a7c225043e4536155914b861e0c128a4c17701dd451e37586fea28b3b941cb5143886e0e5a703c56f217d37f670381ff1bf945061fe913f869e0f6289ec6250ca144ee79081f0a12f0bdc115913b0222001c84b513b9e5619dc02b51398622192a89bc4b5022d425e1329096a26b05b4342513386ba1822898c07d00f60d3c01a802aa25f09b40f4512d830e4184318512b832e112c28c5129812e417c04e9127862e44960ab815b016e04aa891c4330b5a0d741ed5121a0be146288fc72f0d71447607782e2a2370c348445119a232032c0678956a23324140668a58a22f44543bc80cf0f1d445606680cb0fc9444e0e581c90fe1356e6ad8d5d090234ba7d6c03b1f59444601e81f30042025a887c75f0e4e14fa886c30d0c95442e311864ea213184431551078a4214fa882c6250ca5440e881872b0a8217b42f8862d1e360aea881c6bf0eca0aec880c5ef0c593d263248f48a1ff0f4420650eb8a4e43aa1c1c5210706167a87ec5cf0a4a167a87dc3170b9201ac12e4f01889601847808649081543e61b6837500553eee0098fbaa1ef072c145823aa1eb00c403a50f39c8639542cd8e5ea1e31bec3a450ef8d7a0ada876ce711a4e08ac73f4ff180a2012c01180111fe21022875c5890a9d43a60e58544a1cf00840f850e580a2012c87283b1075e1022872c08900f60144025802300224394044807b00a2012c2e290c8a1cb11541bf8408a1c70ad430450e1888e146a86ec051009e3fe402580230022170486e50df89f2195286ec40d0816) (ReplayFast.packedGroup 6 0x49f61aa842f07b547e68fc8652a4f747a412c4f6585463d9293cc5830c5d49de1f08427081d49d60c18932a4e70c4c7ef52718e761bec883526f88aa4592936d1810aad49ae13c8224a4d300940138225012a0f82926c09101264932933c6cd24cb04348285263804e005c06c526189922d5215cc15901920ae292fc449012d497606782b8a4b70a141974f739ee618ba92cc72f0e89495e1ae83e0a30b14943089184a4ab188c2938584a4a710cc140924ca4a3188c2c2524f86ba0d3c2a741bd837a06bc2a8524d844a00a41f0504b8c22412c87e524b89222e8a924c37121d5491e0e08554a48b028422a52439eca18c2920c75f0c5948ee2c38527247546be2c391aea47f1ce43a385e6a47b148429f523b8c3e15ea91cc6bd057948de35c82b69ed73dac19745838b061d7a91ac6e1065d3d667ac862ca467005c0ed52318bea192a917c171067948b600d808d04493c468288f111e8d48ae22384a30a25420630b9080a453162c2be522786e21552912c037081d488e2248373081d488636182b8a3134624757521fa0c23aba90ec37703a6155290dc171012d486613c829ca42f35f46a584ff1b0148560da827f0449484e32a86530c464762908c3a7241f16142c8520d8c3a194a905c49b091e2e92904c1af03b544b6250912ca04f00dc8134f2982ce3ca2353c1670d4d1cde3228736a07709bc81d502d82f240b28f3c60523cd47262e191c8a26f05a489b50bb884642ea855c0a3215541ee188907a841309bc104475788361d5a7a0c2711e8147960db91e4a39b104c8e651bd82f246f28e2c09b2389481e13e8ecea29302f48a45205861a0c12837c5bf20dd471e2b291c69d6305e47584eff8b5e3bfa760c27f1d81480e09084c4a4030484184c4c30c0e0c228ffc045008e41428fec4390502025a8fdc435207d47e63008302a3ef073c11c47fb8ff61f2c2df87ce8ff7171c2e188ce8fef065428c46af835a07c22d1c2ab05b514fe0e68540846b168c29f82348b471f8c26b87e68a7f172414687a8846b14fc3fb85c30b7e170411a87a90fe61fec3f1453fa3ee1cec37d85a30f52171c2e487f30fc61484357853ea3ef41343f985c70b461ea28fac6230ca108d6021804704691fee35986fb21d21abe1b287e6846b170c2df87a90fe6072c11a45a38092010c02385a30ff608dc35986af0ec21cbc31685ed0b4947ce2f491f18b9a44f22d1c043008e168c39f86b7046d168e02480470b4643f42e6887b0c3e19428f7c7470bd147b60e59084a3d709ec0fb51e9804a004c0ed51e7860a0c2c1878efe9f6702647d951e5859607d28f1c1ad03e947861ec8ff8a097412c31751df8a5216fc2a8509fa13e16da8eec5eb1ada18c28edc09d00e5476621982810b62178a897c1a9225d475626591d4a3af3a64750859b1ce1475626c84d71291474e31385270af5474687885e8a39f06bc0ec51cd868e0f941e04ef98ad2450a716c1b51df1387e70f81ff1c5923b62e08535079e16d216bc2d711ba073447642d78392072c48242d580a200ec16b82d51e4218241ae802aa397472c5aa849116ed472e247849516b907e60d681f8a393085412c51c78bfa17dc3018f2104f607ca8e2c23f006201b28e1c493092e126460540e5868a10541f890230cde19d407286f3070d443e308851f221e18b28e0d1c11112125444151c18936124444f5185a30a18b28dfd01505e146f625e8126a1833dc435690c0a37711bc30451b98bfe181c17143f587ea1142716c1fd1c593f660078fd8827304e402c51b7808e06a432d42678086099c34351b58c6246ce6b685e6a36308bc02d51af8a4e153a8d6c7650c6146ae0ff8ce6a34f469c01e91a983fe08046a851a7807a35866b081fd1aa9469680a86c0a347081c755466b8cd618c28d0c311024d3c7678e862ca33f39640ff8e7ca33b192c1998516a337122444f51999a5615128cbc3311d720a6a8cac3312035464e2e183daa32304848c7c2ab060938fe3128e3ea31b436436e518b839a1fba8c4c75f1e3220928c3c62b230b198c3ae51838a4e15428c0c5970b2a149c2aa517f8a3e14fa2c1cf19057915fe2c185fd0afd45f6045807d033d38266e380fd1c1145ae8b4916aa2ef0f442da51658b9201ac207515586960f02468c7d10ff2073c4684f658d761d7a706c1cd1e8d37767b286309b6f073c2a24867811601f40cf850883cb219c6db863903ca022c03e8019001e067c6e1c0d90a1136de6db80f901fa022c0f2807d033e006400780d91a9d36de04581e500fa067c01d8da300760064007810301b234fa33fc3111c19142601d909483cb142443381e50c72454a31bc4d10fc914260f2850910ce129c2c5888f09a24582284c86703ca18e401e803b0032003c6d980f901b2358a0f2c8670a1200f401d88a11bb618dc33f81e51b6d19fe45088670a12376c31b867e8ee7171c775467f8032003c06c803b03fe07946e18d3f066e040c6d141e58032003c06c803f0cfe079407c8d888cff00f407c8d6683cb006400780d9003607948ae81db01f207f46af41e5882a202407380e501c21dcc40981e503c60e1433f4ddb8c3a18f2450c62105ca18f2433d17110ce3c5c450803d0076459440091551bb637746da51658b1a455643388a1007a003c00d8ed303b645546fd917d1c4145560fe81ff22fe))) (q (q (ReplayFast.packedGroup 6 0x116c9614543a54e11d423b854294c73c1498093cb0622298c8c781212581298e9808f052796298c22d93bb0922184c53d8521130a283c757875f1fde472c3a953bba6020c4462689f7184a29f40e793bb15be463c090931ea797302460589d314ae4f345f851cb85424e22782c4d12602472c9e58f0509924d9c97b92db17de4f360e785210c263afa9e5c31113b6297c0e793c9051e4f1a9e4c12126754f1e8c78ac525361afc18386b5278b081411951cb96ba2d4451489ab16b6472c30993c3839e4f0631593bf9d7a1e4a9ded309012d4eee151852108b63f5a752c72d0d4a3a929dcc4cb185d4ede341871709c9474614891d10f254ed6393874725f142f60e782a3217934ce0e78d32a6430c449904fd78c363f5c94d53b38996279a7f7d2c10996073c60c8ad12536186c7f753b1894e45c29d7c61b05463f5a9d6c06702b54eae1738ddaa4bb0a8c92e53a98546186c39453a7839e3a9a9d2c0f91b814e8e26484d113a148e629085a08473073c91c8238a7430734695539f8f261adc396539d89a229629cdc4d109922e3a9ccc4d109922ff2695d29b1a561e4a995c1cf1147228c3c94fa99f5217aa991d0f10bd54be697c8f0a9e0b0c449918121255a4cac82a82b309ee3c149c1539789a229729cac5250c32173c9c9c1e70abd4e46785843924194e3e27a83c909893c160cf80811e094e3621884f8a4bf10cc89983e08883110492f530186224c02699cd33056d4ac60e792b0a7174a744e3538982424caa9c3c1cd0546367a9c2c35707394e0e0aa8d8d02ad4e06141913aa6ff16348b8537d89ba122a371c6690dc519ae064866aa6f713749505379812a0a0486f5377852247729bac43909f14dce06080f0a6e31734785536f852226a29b6c43107b94dae14685e8a6d3109c1ee4a6d94da4d9e26884c914a929b652b84cb14d9190e2538642a55b048418892aca6cb4d149b1c03102b14d8687c854ea6bf0a442f4535d851e17a29adc025005211ba980d31302424c029acc3750aa54d5e38d8744a61700a4985535594a2135c52f466b86c219aa9a9c4d109a6291a526ca5709ae29325f3d35317cd4d3e9a7831102424c4a9a9c4d109a62f2a5f3cc0b09ae2f9a9a8c43107b54d3e97f92bea69b1734327534b83923a9a9a4c28303e14d1e0d3865f0d523dc298ac1af26294d062938552a5fb0c449a04bcf89222f3a95fd2bf25f94d068c78119023a4d029a2c15502b202640385343802a00a41bd5341a23638b4312911ca5fb4bf426984c917814246306852721214cfe5be84d3172136ee6dd862ca5b30a3496c533d851a08ca335c66b08f54c7e268931e96cf13442658b66a193012c028807b0112432298fc4cb18694c2e012846f26154aae98f8302a4174aac90584a123862fe2955cb9125562ed299dc4c918054ce60268304a66f028478f53018c3a194c785843909f20214980533587ba4cce218843325414cc629285cf0b414cbe30a861314154cb6250849914c54cae1888304a6530c14183804f263d4c9e026804f060d4c9621c8ed6a64701ec042819f02a54c8608e8304a61f0c448c7811d0622463c987811901dd4c7e15882b300554c7629681bea6270c1c182804f0c024c4a940d2810ca54c6e26984c9156149de93b840ca633103404e8454a62f0a3c194531584f2087a980c17926014c4e782830726230a043284ac98c261854564530f8556189497682e29dff0c0c77f8608a61b0d3c1ed530b8c1a0ac42968608a613064419e511d85564472983c1c9056d4c162c0857d260710dc1ca530181223c12924c5c524914bfe30685c522714bf65fd84cd17854bee56884cd156548e691c86b2a20708148444db7839e36dc23c910292e3072494d495b92b625c297cc5cd0bd1256e26884d512b525c660484d912e1484e90992f789a21324600521398663022852c30d242647e235dcebf0ebe17c435d4db7839e42946db92f58bde228a2c1c5830c614bce6959084a5e327bc94e8ad6a5df13544b552ed9c5a0c0a975d2eb169a13345b352eb8992134c5a552e98c0a0c0a973cebd0c554b9601a837c8a874abc2a152e39a660af2970cbff099a2f1a96fc60b0556188430452dd9576132455e52db93a213244e952d9839208ca96bc463139d4b5696a84c9099e255296acbfb09aa254a333c6670c594b4e155830aa147428c88352a3850a4a8a968c46317f14b3e2658baea59b116c61052c789b24b1a965c4cb09ae2f62964c4cb09ae292a93cc0cf24f130ce26584d118654b1e26584d112c94b1601b837ea5870a8c8c352c18996134453652bf8996135c2688bd6a57b009410f52bb813201b27f7c2a31fdd4ae62688918a56f1c6c3ae52b58a3e184475f52b38546186433148c58aae15441bb88c4a5634a6c56152af9a560af2956c60706094aae2488b9ca553073c7b2cf651d5d4a9e317875f0e4e3c642a1847905794a66188812125314a9637082bca54705fc19752a18c3a193a94fc6110c594a760e7929b85460ada900c311240144ce1ad9132a533130c94bc5f90c954a562198096a5270c348c752918bfe130a947d28f2522251c2698954a523135426d8bc2a51f135c26884d912954a36017806ea5172d2426d892ca513109c2895287813a01ba942c1c1056d4a0e0e69084a5031804902527f884e0f6a298c2ab0a61) (ReplayFast.packedGroup 6 0xabc0155409850607caa03ce751d460bdc6f554059cb207f471c4b65a5fa2d92a01ce7f280307fc72e53ff80d6102a9fec60705b54fee8b48e44a7f30ad41a953f7806a03629fac11b098d4fce05c80bb0c114fc6173863ca7df020c049819ea7db161c30f8580a7d70abc16d53e983521a9a9f3d05f012e017c89353e5852220da7f5c31b1fd54f8e2e183172797183432553218c1a4c3e2e18eea96cb2d945ae52fd893e4c823a2c49f0e89415682a920308d60f6a158c2b125fa0714158848d0a86065428d844b06220cf49e5930ea7c309f432853cba0123c2a9e3c4350771492e24f924aa64312645a8474589322fba158c1c5091a0ac43a24f379732124c5d24b6589262d92158c31105564ce42a19089227a4f3414082b0878f102c81c83c70d3d1d163a281c51e6e4ac624f8499139d3cde24f8f370a42492e24c8bf69e6f12645298ab9039e3cda699c9b7092226e2610d24b172d1d160e2874513ca1d142a181c527964f8c4ec897f2742263a3a2c1c50e8a150c61084471a664ac430393d9259d4ac62a18c21088e34cc9c492ce984334cc2a1848d0a2613b42658c209a670c4452f8b5d039e0a3c9e381211a651d162a181c527961d149f092b08e8b150c9e587452642181c15093d926564f723a2c5210a864c8430382a127b21d129f1c49313714f862498ba293cb276c24989e49843300c2498c20a333466415b45a5840a16929efc121098d16961de85a4a7b70bc416c53d393fe073c54142b185624eec9e4c5130a3613c482f534f8a42167a987c543062206546db52d7850a17346ca86308563006c10f41c58a8607140ca82b10c520c4497e8db785da0cea0e2c2b11b6e0aac0e292d7269e4ebc265930ea75f132c52e4a0d8996135c55841c5838a36dc15582a105624ebc9e484cb14194f2699584cb0a42264c30a8c2308e2428a506c521141a185475790a30ebe11c43a953af9b6e4b5e30393d90a85119e0738dce838b0ac46db81c50bf60c442e5864a838b181c15082ab07c614842a193d9038a27444bf898f25ae308a0e2d3af265614843f38a090c2a3abc9e090a30ebe0714233875297bb132c26b8bdca75f29549548abaa69f4d3c539530f93b24aa45614db7a7120ac49d793c9261e132c5398db713d94c3e29084cb27a6260c318875f0e4e441c2388c23261e264a9e9c521051e4f4c2658a610c2618ac3b286690bd217342e791f514e14f269e48a5d13b2073c92185f126014f2629093c913a225fc96b8c23261e263a9e4c521051e4f249e9c1cf26014f2652986130c561d9433485e90b9a173c8fa8a5aa75f0ac49c493c9099628b45b693af13594f265148b5b13564ebe0e78ac8a5f3189c2be52f188ba116c5af463f86ca2e2a158d3af056218fa7ebc121270518fe15586070a864f6431f8d3327a618fc69985210996308422d92f09a672fe44ed8c17158a3f5c601463f94ea132c52f42b1a79234cc2a1831105560acc15886050c02181c9ec93db0c7e4ac42658baca5632d6c4ec8a5d051e4ac435f866925f134ce2a1831105560acc15886050c0234cc9edc19506760cf47aa93daa7bb132c51f53dba7863c2c9c8827d0bc60a6c030844b02b6146c06c8639002e4c12699d3db1a6518fe251863ea7b7150c155860727b24f2c26589bb147e073c6958aa4a7b313b482a4d3385560a849ec85211a66274496b89cf12fe263c30d86630e4a14fa699c5210e8b4f6c6998a531452282414784630c36198c3a292f8a7b714846998a549faf118c7eb53d98a860c447ef82ab0c02181c0909055098e0ffc0ab850d0c7d4f5e26589aca7ab305c9e9c4cb18814f4630f84a3279f162c31d53c3894643829d7d389275e4f249dfd3bf099613345e553bf9806135c5ef53afa6424efc26592d1275e297a9dfd3891806308422d8c410a424c3c9788a74a6434e242a1932106224ce43058305277e0c44305861d27853f5e2908fd69dbf3b7c84253cd8622046418253af97f2276c60b930f0a423f5c56252f195ae4ebc97853cb8946398a9e4c3110b963f7a96bc45d25ad4b4622e92d0a7873bfc32853bf82320c442ff846f003a0d4c1ad93bf26234c4418153bfa77610240a180610a3213c404b53bb8896110c04b536789a2303a9a7cad5255227b297ad2f50a814c067828540a5ef125424d89cea58714847db52c1851e3ab4282832e9faf073c1518fd6a54f184c30a8ac6a4e31ac436f4543a69e0c442a19271180a4c4c09093b8a4e34d3c2a18311262604849cc51cb988e134460851ad9ebe10fa860d39f1d4d42f637386709e0b1cac8d64c33a4e248e25fdc1cb15934efc31849df84ca43022a1cbfb06224c4c09089df0a86132c60c45438a864bf44ef8311262604845fd8f050922116c5648c331fdf132c5684c33984614846194ac997f6150c188931302424bf44ef8f0509222b2453d898503964f02782d301263d2fee1888543262604844ef92fd2602302460589d317e22fec55e85211592118c85e8a5693bf13444ef4c238c2a4b0a531c2050b9a16824efc311262604844ef93671846298c97b4c2389922fba531c613092a4f0c26489d093bf0c4498993012791150e782930106224f2c9dd8a6313be463c09081cd1866132c2a186131831277e4ef89f518462b740e784911ec9277e56485210a86073c4ef89950922)) (q (ReplayFast.packedGroup 6 0x200e01f803b1b8a122474547c183fe3dca3d5ce111ba11e662d883da8f1f1b3444f463789a220821ffc7990582212c31b91c10116023c27c83ff09a213543c743ff8c1e188c312862f0ebe1c9c2fa83150c960ffc40987c10f56134c40185c51022073c84247c18b92134c40143ff8bea0c54325864d0c1e188c317875f1e3218042ff83ff098e4f7c08687c110361724406481b8f5e4aa441585c5101b134c40d47c18d9a17f4828820509a2134c2de87c1101a21f410387b8901b17143de92a9040e23323e0c5c910dd0ffe18a808f00fa007400783bd097a48143e086dd019205641ff919300e11f063e0882e8f330b0431b86230bea17fc3cc84c10986203c43086548f83412c41885c30b7e1ebc954882a8f331f0418a84c909aa1e623e0c6250bea1324269864b101a21d415185c10b8a172445c88af26561f02461c0d1104923062ff90a50981227e15282fa90c3023c04685a70bc518de31b82c090971874414c89509a20b02407c08b00324434325831502491fbe6b6862c8f8b0a943314485807634fa162c2a906360b12160c4850fde21843e288cb113e212c2c488c1039a0b0446385210f263edc39686150d86203c7a38e3f10510b0624285d90581227e311848491130c3c829484b8f8a232c3f78485007e00f42c0915d0a3a23040e691c126011f1643087ef090a00fc01d800f003607942ad858b1182076c0e68daf233638f22bfc3e5269d156e293803f007a4fb2242c4851196230c43087ef0ab6230428f81cd0a7e1cb43618f47105238fc94d880e8ab71fbc0f2803f00760064007858d113e222406c80cf1b12122469f448591860b042e686110c5a1d94334848526be212a242c2c1011e02342f188c30c2218b43b287350b9a1d7c78c848522c2157c28f88c10b7e18343f7855b221a20a22adc60d282a3bac3e244859c7e3a2441442c19d0236fc047808b007a18a42bf88c30c2218b43af87650eba1cd4362913d101e458465485cf118e0b0416282a1055220a490290df1cc2195425e906f0b210b062e788c71b7e44f440786510bea227c987808d00fa00fc01e803b05361f141468e471b62156c24282c10ea532a689e91611186023c046808b007a006c733855f1952164428e8525118e41bc2df865121be19542db8601097a4814775821c9d131fbc36e80cf11113936701821525d1380e2e190568aff218401e803f0afe16244609251227a1474407861528a536fe01e803f1b7e4954460857f10c2162c46591c128aa462c4074dbf909601f4046829d1186380c72688cb0c2218b43b286691b7d380e7018e81919639369bd81e49c07230c03e808d053a00f442582911c9a173c463803f1c8e00ec6d88e030902227a701c84b1186184431687650cd21a8c430807d011a0a741488e81007a515c46085290b7e36fc7248203075e491a6dfc291007e00ec7448dbf22fa03f47014e898aba17a2740c03f007a3a24740855d1c95515e314803f0a76443c2c8937706c210ec1da545590960a4403e808d053a14ec314803d057e5154463945722c216447255457807e00f42979250a8ab185429094539f6e1fba8c5c03f007a00ec313918b0b0a1814171518b8bb2231c290918b260151468e08895091e232aa19c579281140ee0b3903aa5ab01ac81452c7a58e4b5290ec5c92439494e2d89252a3930c3c8e450ff8b8243fa855c3a7215548d62e39432a063058481841b3847a06ca741c1fd1d0540be91a86dc956b0a541498096923b2ad448e4ae78b920c5c7ef4ab595ce2ad42238aaa9ea3179c6b68eb295cf135c5614ae38c4617843284ad5a05e195248ec91d15852a7601a837a923b247428c84ed1539266e2798518923b266c48e8652953b132c56a4a918ca20a0498883070186049a4cdc4ed15aa132c561491d8c3a2baca288a9d0c462b9c30785f502fe18b43af87691e321b947b6899b15c6192c18b9063123a2a4450a8f510db92b8e2e385c915c62ad4a29910ea0c34184316545386ca2b0aa28c195123a1364561544f87921302a26c339289709f485954498ca209f47a4544789da1462a22c30d0675510e6bf80f91b9d5106130825f05260892a1fc5b71d821612a1ec04b00a21032a1dc04d00a2131aa1cc41d096a4552063c5ff0c02031a98bd3171696135c5a954378aae1544295837a8aef15dc304533f862a06540ad4b83a67e134426b8b82a86b189c2c054338a5a07442a841bd837a0892a18c171025550be0ad8157016e3d72a16c2af02550476015811d26512f0e2508bc2a857081c11954239c76349c1168e70a5934b2452a84cd148d4c5e26584cd1691447e88f85a08dc307243704e2784520ca268fc205262d345e02894229a1b34347358d1f045a38ba686cd0d045208bc68b4d0d9a1a08ac71349af935613444d7542984f209f42db540d8a521544a069427806e153aa12c1af0445410e0129042a8470d3c0154d4d9b42353407e8d3c9b4303e40818da0a843166c105541f86b60f6298bc5cd0b6d1b8698b86e11e8d4b46236811f25a24d4426352d18982130c1ed811f1dc94b3696892cd1805507608d84c2a83717fc98254198c4e502c30453fb830e3db28b4d3fb22d23872a0bc1c9040550560e48f46a8270b7ca08c0c10c11503e4de849b136d503629485bb1eea1542a05c2ad28154fee10093faa817) (ReplayFast.packedGroup 6 0x179467954df859e33a2a6ec43106b5536e7708cf0a9b3080467054d782ba03ca867c567219d53561d18ef89c83127c2508c049b3b08047204d2d9c1e04046ce4d018202041c0848d2c99fb33f411682291a0133f667e822b1b5121864258860a9a7534c47380cf11b9534e06580cd12fd362ea698d8b07da33caa69c3f107ca33c2a68c413299b0f948a34f4f8c1a3d3aa40c0370701311e018860d188d51ce38386fd078551a615f8f40988f0d3ca34448fa8ea182c6239473091e125452f5473988e182ca669472988f1834305948128e612440e68c46a9031834305848f092a5202a67c437073953362488a7ca9974314861825ea993182c1748cc2801300241c354c79c7607f472e54c592b2033c48354c3941e26540e78ad89acf35cc0ff8d66a983030c09254bf936e13644714f7b806a3deaa5ec39f0a9d21ce26984d110e552ee30384c69e133abc7848eaaa9730bc416e54b78096013c77854b58046007c23754b3845a08ac6aa54b1861a4ce2a57c5c91d9152b6011839c8af71804302857aa95703e46ba54a98302032c6a350c98b8a43241b8943ca94f0aac99c54a5809e0134a5054a3809e01341878306a9430c3418348c58b8a231215ac029004e0ad2a4fc5c50a9d488688390a30e5a17bc910549d84be09849168fa2924f527449384d11245527626a84d9162d526e013846b1cc3131c73084c0a93314fc47b549796aa135449652e7a5ce441a4b9c95d09a225caa4ac4d509a2255a9dec3172779524ea4984cf0996248aa49c92509b22c52777c3c909d61302701c529004e08541598e031ff23bbc219812307b1524602780511ff1523e10a830f2392523612f948b813601baa44c3010c1151ee306947aa90f297c1b28a50a90b17ec3239339058d520e25e8ed6835706940d582b6a903073460847e98c2a1fa2a3fca7703962612a3ec1cd039227c2a3ac47728e951ee12681d6a8f317c415b5475a8ea294c3068bf30c161aec5fc54778c1a182c2cb54758c1a2fcc0e68a52a8e7183460281cd14ad51c60909292a77b2ad49de46ef832a145a374c6ef0dd151a61fe838088070edc1dc9469080640f2a37c67300b1418630a9060a8db2574067890aa8d7033c5415469813a0ee2a33c62705c55196152820705f9518e10a821b03b1518688293f922794e4e30c9392a49f493c1ed545f9cba374c1618e8e9b7714942e78dba9ea73d4ca0b528182ea05c49405445a7224834785830d288951761808eb11dfd5136151861903ce4c1c2af871b0d715116a269444a8b717642db539fa73e50aaa2cc28f2769430610390c0a8af072c3c9435b86b612e41f054558b9a1942a29c1cf0d7551460e686baa897176489e53fd8b8e15429fcc43928954fb62ec92a0a6474c8c2a24e4b82f20c12712ce2503fe07f47194e259c4a0804725418989fe06229c4c2650d054dee3248156a6a300a4010801b002a0c4495552f5835a40da8a3c3470786451c1b452a9805e41f2944c6150c5946f62e18215060e0c0c30280c3237a16ea92ac5c50aad491e6168493182948fe2ff93fca3830584343519b8bc610e43295193850208928c5c61903ce0b128b6c4290735458e755831b0d95458628980a10a2d350e6718d4302623522540c1c903962a028afc7ef0bd5265e8af8a110392265a8afc1cd039625da873d0e7012d45760ff8db49b9f042407e8dcea0af042407e8dc0892f042424b505383ee07cc1688f209fbb4fcc0694f73862a055a745c1bb04393a261a5841b07113a1630a861315453a0603f809308a10bee15482fa9ccf3e8c88d82ec9cc305e40924e4782f603ca71ec029004e4fe2708ce5305863a2a376c6ed0cf536fe2e3854e9b430c5c2e18fde9adb149c2c385509a7706d413f81f0995310bc1aa839c93cb0fcc11d48d5875e1d8a31bc5bf0c6d233621285d691970f4426348c789da130a45cc28303ed22be0678d3a913f13ac94484c08d771aec2f692f48d771aec316488b83da075243ec9cb10eb13444e3435d8c06130c263835d26a121864ed849d13ed212e250849f13a520c695889e4905f17047ef482ba47e167a410c4a30c75206e0b88124902b172414c47f5a3ca0e749c2802905a207d23f8c41b06960e1a3f0c0bd23791ef60b68fdc8f1f040c07e8d348c6f14a42db457f8f1e1b7a1ffc3ff22c5125e07e8dac87ff0ffc31b82c10afe125c07387e10afe0afc01d82ed1b9d18de0f284dd0ca515fe160808b00fa206c26e81e50afe067c254803b0032003c24b88288aff206c26e82c10fc2457c0f283ff058200f401d913d0b9a0b8c2fd86370ff23acc3af87650e4e1ce433484d50ef20c542bf4637858238fc31b83ff007a00ec17185fb0582134444a82c1092e00ec75988210ebe36840678f191d0a3d1c0e681c90c96222c2e387bc8fc3206c26e88148aff192c41587a70b8e170c2e487f10fea1f842f3857f220d20ae39384d30fc217042e287f50fe2444c3c9482981b23532410c6132319206e1ff8652902b079425448138a5e380a408c2bf05d90ffe30e83ff23820ffca2888a8900718049c443ff87fe0794408882887ff20441ff861d11510ffe30e88110c4a0ffc31188d505d2205401f803d0076204c6e48e530586200a409c03d007612240f38db290230ffc8b68811030e0b02408c60f0c5e1da4406c6e522e9)))) (q (q (q (ReplayFast.packedGroup 6 0x2f466e80450aee059c37a8ce329fe1a1c38186850e32198401381a519ee0b4c2ae8cef19f232a41cc950919e20e8c67984b5239a33b2169c6f519c602fc05e8577004a02a4466859929be3394809912e834b53fc0138ffd19de33a472386f519c6157405e8cdd008a15dc0b386850cc2030405f8013004a314c15f82d3225e07a43048ce5034a07fc8a78ce119ce14a4a3190a8a9ff108c20f94fe8d5702a4355862701e51aae67d80bd19ba059c37a8ce3008a030405f8577014e009c0128c530c1214bca6f8ce503520bdc355820d0b3633c4a8286831e56045c25795178d3e195aa82c0270032007c05484110832108c1ed8cf319de11047f646ab808a15dc05386ab1e6a3cac79381170846107c2578cef1de633c2a6fc2252296087a37ad4df0de9400605480f29fcb00940f946f5804a07c22bbc577200233ea074c0e90dea1fc22bbcfe504c60094a8281f28ae715cc2bb5515a29638b41854fe58a2a338a2b1c03f09fa123420b80a918a619f4382843f1fca42841f1805106aa10bc76684af073a54540798563002611b4a0c551589fa02a49db847f2a1b03bc66d5473883210ec6788d8b1fca166c1a394729bc300a41ce8ca9299e0e64208843519e233ec67b950d19c606d4672859b19f20ea41d18cf519da378427e834728e610faa86c43519ee104467c83a9074633d46768de109fa0d1c21f870703fa1bf467083c3035e166c6725509874e3fb2a7ac59119f153c613e809708724412a74cce7050633e42b590bf29b151a62b590bea84333ac0b58cdb02ce53c28dbc0a901dd45662ae838886b7042466f42d580a210c48ac8cfb236e337c6778ced087602a462983b5284215642ae8ce3218609ec7cf91c7007243148f581f3004a00a4a81835b05aa336aa10c345082a0e2407e86f919b654348a48ce319ba09d46758045238146de21d80a9013e0ecc28694e7033d45666778ced087609f41da915929d2337a8accc5322b203f466d803b1f0e391c009802701821584a0c5159868a10548ec8ce519d6011c0b0826f1e4e03f466d95091f0e338c05391b6a16b15a46544fe5887633c46c58413087d3d1613e8f449dd3042466f8fe519c63ba48d54fe5868a108c2ac83890de6123485082cf19d634eca6b94f719c93ba66298ce303fa33a4670871d21690026004876b82de33aa004c42304e2011c34186871dd21be43b58fe50aba338c8f582bf2a12336c24480090f793f96023827108461dac34286610d0e1be4054951519b65424671946901e51dae34386f901521564a8a8cdb01de03cc15780c129ea42448f48ce08ec709c4a1046a78ab21a9c671827b23d60a7414d83132996171c2c882e519d11a9e2ac84150152157467d843904fa178c2cc8ceb0eaa3e8c04b8ce5009a06a43538cdc8eab00ec66d8ce9240e540236bc0fd19b502a60548cf88a2b09cc67544258e1610fa054c0a919de109467d856919d21dac1d4876289d30ea467c40a9a2b233cc0548ce302ba10543aa8cdb02ee05ec0b98ceb19ba33dc66f8273008a13fc34086830cfa1bcc36b8705087e13a428a847d19ea109467d8fe50ab233e41d78ced1b1647640f395129fcb0e241a28cf9075e33b228ac0a919c61d5466d8ceb04e605740bb8cdd008a456467984150d021bcc28a9517071207f41a28ce119d233e47f28cecaa2f1d5466d817b0ab233e4906859489d302a4671875519b633ac139815d02ee3374022915919e605cc66f817b19ee1054341871709fe13a228ad15919e61d5466d817319be05ec67b84ff19ea145423e8b9c8eab54048ac8cf3082a02a4671817102ea337467b8ceb09121d528cac1ff19c545660548ce30122314c0ff81fd19ce33a46708d39232a4562a85c1bb044950ce29785b10af93e5e2b781f2815302a466d8091084a33ec6748f97059e1aba054c0912a160afc21280fd19f6337c7cb817102ea06b485f80a919ee50cc2ac8cef0f7a1224210868d0df20e2aa85c09103e206b42128f9719f5538e2118cfaa00309dc6754f9799c2080467c900119cd1096212876b99ea4284084817319bd10962128f9719bd109604880fd19b633a4212950b19c51096049842519f203f466d8ce90c72545c677815d19d609dc0bb8cdd008a1a04379876b09560ebca718388aa2f0ea4255476b8ab215743b58cee9f2f33e47cb8ce8884b1094a8b8cf702f64282a85c2cf2a15545e2118419083e33bc6798cf1074a3b82a8ac4890715544e81d8ce49f2f024c03f80911d9e339c2f28cf307623e5a800c09300fe02442b59009053a178c862831320010e360028ce5071a15648625511847a0a6aa87ccf301460804673435b8972427c1ad550d882a452466e80452a1215642b5838919f61bcc675827702ce1a02a85c1f1004a03c2a84c27b218607dca7a8ce09f6b027c7da550788260d1c1e1468b8ab209fc67294f70de633e42b7838b19dd001e17b8116800705ac16180010d023cb479f800703d1000600080030d1554162b58cf8a82302fca085503813e540607e8cdea9ff33c46548ceea9fb03f4a7554fb99e60e9c67c54f982c209a433e54f7808e09bc34054f583fa33a41678ce2a1270d4c84954f3817a03baa78d14919b953be2f28ce6836f06dc0da94ed861e0c0aa75c0f519b553a67b094e7866e33a2a72c5e519f5538e1a28ceca9c3) (ReplayFast.packedGroup 6 0x42e2088c0a31e89002e088800b19ce00f46718ce9011a01f462981fd19c20a6c12791a482230444054800704fa3ec2088c00100420044011805119e233e420d8cef0ad20e9c8a2400b807a4652003cce703fe53a4671400198a6009c1e28cef0222337406180c5000210442118421083633ec67b8cf1097a404c1f04003a13a5402000c00319f60694671800119ee006400f800719be4fe48d54007800e1b5a001c00b000e336c0d28ce30aee0f14677855d0005002e0038cdb0016045e0b58cea801733ac1e28cef000e336c0d28ce30aee0b0c0ef820d19f6045c793800b070a069467180a703c6196a005c5770d023cfc37981a519c60f140058cee841b069467183c519de15dc2ae820d0d021bcc79f800a841b0f1467781a519c615742e6800119ee044466e8027008e012443d8ce519e210c425e83e10b6649420efc1df19ce06948ca41df834a338c1e28cef0aee09f413c8cfb19ca157402381df225d06960008cf7078a33bc0038cdb0aee02a4169809504fe0a0c6728ceb19f6011c0b586870e060b541068cdf034a120427c850d19e906960d2800719b60b4c675816b0d15083616981a504fe3394023857704f6339c0038cdb19d605ac34286d5064e0c7c34541a585a609fc67280470aee09ec673800719b633ac0b586850daa029c01281a519be0c9c106831f82d6039c19042d5822233741e28cef095e12f43ab8cf0834b0b4c13f8ce5008e15dc0038cdb19d605ac3438703050633ec04a800119ee044466e83c519de0b542408cf50a1a069476b8cf1095e1d5a16ac2d3000e336c675816b04fe33940238577014e009410642d38222337406280270026006400f802518a607c40f994190aca33e20d2c4312905000667583c519de029c0038cdb034a1ef434686f90d120004671816d091215dc79694f7071906960008ce3057e001c66d816d078a33bc244802503ea1a2c0f84001800e336c34183c519de069467d855d000e336c0b684890aee029c0008f2c8007000c67541a583fe339c0038cdb02da0f1467784890aee029c13e81170d063cb208bc11119ba009c01280470092339408b8cf0824716c48c94117886616c4112812307c10446088811719f6001c66d8019003e02a413e82d3022e33ec0038cdb02ca01141e28cef0aee104421984390d0e33c467b86f9069612241c3411199ce04448ca4117800e336c0888ce30d060f146778423000e336c0b28577008a1a1c37c86850cc20444671855d001707a400583888223044408b802505aa09fc13d8ce519d6339c0d286f485ab04447f24117878a33bc00c801f0152108c210841519f633dc67982831f6253a2088c55919d633e42b2856b022e0f146778cfb0846001c08680c719b605940228577014e006400f802501521a143438f2d0daa1be4244848119ee33d4355811119ce3ec47aa8cf3055e0b7431c8f99095633c41d782d48223001c66d855919d633e42b58cfb0aca045c1e28cef084605942bb80450d0a1c6437a8ce502220bcc90a85990bad04461e28cef000e336c0228165014e15dc796848119ea122467b86850daa3c9c3489031063e044466f8325025a1b6237ac3c519de001c66d804502ca029c2bb8f2d090233d42448cf70d0a1b547938691200a0bdc7e8812d20620c9436c8cde8d5709fca894117878a33bc67d8423000e336c0b280450aee029c0138025057e07c469d8f270d0a025467286910e320bdc08b84af213e0f84678859b0bad13a62148cf2878b13a40038cdb078a338c341c2c319d50f161e2856f19f10f160038027078a0e62274c00719b615dc05380270d06104421a842f19ee33c40b680491e5a11fc67a86ab09d20e62355c683086a33dc0038cdb082205b40538577085e33c40248f2d08fe33d41c98ce91fc233e2341c027072a001c1e2c4e921410b4ea818096841b3cb40d2c2bf03e9001e00381a519f60a0c671827d235506960d280bd19ba011406080bf0aee314c10682d319f20f147738cee878b108c79342d3841a02f466e81a5008a15dca7f8f26841b02f466e800705a6339c675827919ca0bdc13d8ce30352069404a8577014e009c79a8691041a045c2cc859b095e0f8467842d383fe338c67482cf2001069605e8cdd02ce33aa003cceb017a337402280bf0aee029c0128167034a1a0c7958007082210dc21c84330d0e33bc67b8cf10e0612d489b834b05ee0b4c1e24007834a030405f8c53000e433c67c40078d063cac0d280bd19ba059c37a8ce3018202fc0538027004a1aac854914319e24fa4a6f869f19ca12bc0035143804e069485480bd19ba059c37a8ce3017e030435586831e56029c012914329be339417b84b3022d450e62985990c9a18242d79142a153069405e8cdd008a15dc0b386f519c6009c05f80c10d561a1c38186831e56029c0128cf728c633c425a913705ee3394a6f8599078a0d2c854546399ba4fa426183e0a7d316642d89143a7d23392355c6ab19ee1084854d4cf19dd1aae62994cf19de42a420d8cf08d07069405e8cdd02ce011406080bf0aee314c34186ab082a104c6778cf10ae232a2355c027017e03040d280bd19ba059c02285770dea338c341801f003202a43558cf719e63ec48d550a98bc6404e2d688cd8c9a1822355cc53082e1084677857129f6450a169c59929be33920d2ccfb0d56)) (q (ReplayFast.packedGroup 6 0x108c2108cf319f6002c67b4003835a001c04081f319f2381c2b594e319dd00060ef8cdb000e000400140a9800e077ca818cda8003000410081ff015233840d68ce28153001c04081ff03e2338a000cceb0152338c0ef8cdb000e0004001d50319cd0006000804719ca077c66d8007000633e408b90c48003077c66d816b000e020434086f3036e068c0008ce719da080467c8ce11c0e42fc677855904b506de0ef8cdb0006001a000c00700fa01ec0008c530346339c67482cb05a253640d6909283470f1400340a983be336c00380fd19be027c8d54009892a126c5a84007801246540048007050633eca708007050633ec00480a90402338467c8ce9074e0ec41d68cef19ea33b47748384815333e40548fa719dd02a605480090346478ca6c41a3815200241c68cdf040233846748edb0709043e28884ac8153001c1418cfb04fe33940238ceb04c602540878cf105ea33b41a280a8821f33ec6728047069602a62ac8423000202a41c486f301de1a040b58cda800f00f400480a9021e33cc7978cf10092068c677841b069608040038ce119d233ec85f86af059e09ac2ac8ceb19b605ac79841a3821e33cc01e80a90852025c0118cf90ade0e9c80e410f99f2002408781178ad65392087c1b719de002414280a929de07cc0d191108013339c67c810f022e33cc0048ce304f606de2b785768013045c6798ce7021e00fc05481e3001210642098cfb19e209f402880968013339c00481b719ca09b4a1080470d023cfc89782bf000202a41d18cea83c706dc67281a904da339c0878095082210d4217843719ee33c467d876b008e1a143568482836f07f42ce411799ce02a467c810f085206dc6718117007e3e8c67281a9074e001c67d90ab00120a6440a822703c61a6479a876329b5078e14c81fd225e338415f824b19d23f7c17441b784f615bc888411799f2043c214800719f602a401f8fa319ca09c485583e300120d6c1fb840119e233b420f859b068e0f0c38087190bad043e0048cf918a633bc0db810f000e33ec08b81e308a20e3c16983e3084609e4672835b07ee33c42cd83c31f4a0e221c7c34b068a33c417a8cec83c70ec40f1431f9f86114208bc117090d0bd61d683f4822f314c0fe82990e3a3382087c1b719de00240548cf305ea33c40878ce5009e3e8c7cf8ce30076336c08b85150cc9043e677800919e60bd46788f990dee19840878ce304da44bc1c78665057e535c66d410f872e0814677800919e60bd46788f990de21bf40db8cf9015200f48e3827b21ce0c7c7cf85bd223633ec02682710b361d5c66e8665021e20d21cbc2f519e233bc6798397090f3d6c6714397801209b4a10866485eb33bc6798415036e000405480511f3e338c17a839719ca3eac67d8ceb284253dc79f8f41057e0e8e16194ea872f02a43608fa285eb06dc05480511f3e338c67782f519f609f43aa8096871f10546759421058653dc79f912e85eb105400080a903fa3384674833719be33ac0b0848719ca53dc79f8f41057e53f20dbc0950536104404a80010152089c1c786490482093c6728ce1008e069c0fe8ce319d23b3c66f815b19d605841c6826f0d0a3d5435681b704120bd21c7c095053a0d6e629901519d100260048ce30ab233e41ad8fab19f61574677838f20fe0e5c67990ab1d9640a414c439786b6486467c835b1f5633ec0048ce30aba33bc2ac838f20fe33c467283971e4633b21cbc59b0876107c6c591470a76164a1c7c00919c633e41ad8fab19f609d41d383a9074633cc676838f015200fc7d18ce519ea15646548cf3015251cc27d8507033e337a1c7c435085e33dc67880490ac50d6e0048ce30ab233e41ad900919f61574677838f1e1616521c7ccf90752078e67a810903c50d6e0048ce30ab233e4054829309d233cc1cb835b19de00fc1c78ce5008e09b42b18cf7086a52b404b4563874633b41d48cf50ed6158a1c7ccf9074600fc00080a9047a3e8c01c838f1bc23b921adc00919c60a4c2748cf30ab233e43538cf706b64834a7a435b99e6105467c8001015207f4670854b047a33b46728345008e33ac85b86f306b60e1a1cbc00919c60a4c2748cf30ab233e42ca839719de1a9c90643978ab2002467184e919e602a483f8397086a1a0c21b8cfa8d0733dc678841300920c9413a8ceb02de1a1436a81e706410e5e01f8397012d13a62ac8cf90152001c67d855d19de10a43a083a7072f008c1cb40098ab233e413d90c3218a47ac0048cf320360a6c189825f0b8e164ca7a83b11e2d00262ac8cf9218a3394054868319f609ec88884e919de00243538cf68d0709ec888808923d600f4a7844e984f615dc27445b39e4207ca2cecce719c2121e13c951089070a6c113876285eb049466e425b882a096a0d1ccfb086633c421c8cf7069601240d1841103c206b40da8ce119ca0994114876b0d0a1a044ef86ad0de6423c1c383890b3a121c241875105ea33aa2bbccf91bc23e5a2b2c0a9086a15dc13d8565222115de21a8ce7073a00a4a0494e48acb47ac1e2c09f19be0e3667482cf0dad0e168ca91e3059e4282106c5290aa9001e106800686b71224a86431f850615ac88842d5869a5352106ccf9085a314c051827d041a1144169cce90146465c80d420d876233d4674920706b5078ea738cde83bf00048db41a582c6) (ReplayFast.packedGroup 6 0x42c626d84d7126d42b68568493093e2b3a856cab909322b12855d4b3000142a632893f90ca5428602382650d01427610a8636a1330734706d2f31c19425e265896aa1271894838c4ed0ca541b62ee85b6a06330742c2432b821a0caa814d1df06e21652789c31b1e26462a346c6490d1940760bc8128a02f185478e501386e23ba2806c5d9206515fe2c49182865715fc195500986e20832803c04b04ad3cfe1d394bc826b04d479f500587d2104c3375001a2c2066428b4fe5a8da03340658a5e85f70c6c17d4fe189a2240a6d1cd4f01f2368a7edc2a51fa307344514fa5854a228a498d49709b213444984fa18c0a0abc9b04bc3893e2f0a7cfc6490aaa08341ae426f84e609bc7214f978c0a180430381bb242a464c2be4db999d636e2371c2af0dc53e461e6949a9eb70c3c8de4f55862a4c227a8c04727113d160ba90169d9f00947674ecb8c063b2a7a1c5c511690ac629d82b0838b14ec0e24f4181224de279fc167212d106e20d91549e6f0f94a834f2d882a400a790c4fb0ac53c560b98f389e1b012c7d047bd82961ef2774c5bf20193b969088596823b0c4408e4edb855e504a76bc31328813b3e00992d09d9711aca0d4eb39a1e3cda736c30d2625017602e92229c53026481e4515897a1452703c0331e2937de25e869e9bdf0a042d8904e9bdb17142238371080d3786142843b0bd5373e2638149081528d618d8a349b73150c6d3c5c92271365629d8590950b0a1450a4a7b835e464a539c61f2476456c8c182830d5d29a635a823a94bb0eec7ed83b88fdf1fbc9cb8a7a837f07b40df4a3585523c323f7c7ef09da4ebc5394a159b2a18b2484c5c920c51fbe3f7920d15091fbe5348da70876146482c87ef14ba123475987650ece19a434785e9146a05fc8828195142a242407380cd0215369e6d38a150c4a193c2e68f5114d1369e3f786550b9a12348d98eae946b0a4451a412f86360bec097921e8fdf144c21d87ee88cf126423347efa41a194c32a8a850c1e17343f74d8b80c60f1a696c587114134868b084510a2534660e78d9e881b17141e6836f0819195e27b84c10bfe195a687c499093e2e3267fc0471e8533f601a837e98a7314c67e8cfe833f027c0cf4cfb8bb23c2a67cd2af210933de0e692e299eb37e407e8db299e70a4473f449d89a21272675c5c12271127624e8ceb136e16342c589d513ae147c67985010bd533ce3a387270a7e25fa678c4d511cd127697b849c86770cec329449d893a276a106c5bf041933ae24e8cea99df0c3419c4ced85521d4a390c7490e424e4a675c48d136e0a444d58ceb0b1a162c78b89d513ae263c28f861903ce25fc0e6853f05461c9439686c50d860b2407d82ba99d74bdc4ed47ef8fde179a1b3c3670dda0162674c1cf0e4e3c64673d4790a81339616986031195338e25e840a8be7147c30b85f299c30a948cc42d18a520b4c2e2820d21fe06bc017824305a1337e2b588b899bb188c27885df0c9d336e1b8925486770cec19c93f90ca11a16218868498a7014c67e8da7045e36e260ec3570729306600a8f90979b020480348c5804a00a49a188c506fd2d7ea6280cd0196296a039c09900e52b1e31186529567109c1ec4a71883a42624efc157005a05524b9c033005e0562476c207266122762e19272913702dc0934835805a4a1a3dec0990ed700b40374763812a09f413c909e8eaf16ec12f843322811d56277941c8ea317048bb47418bea3f0a38ec029043a088c14088ec8e331c6410081fd1bed1c666f781ff1bd91c0e44885528e03170c10a830f04bd1be621e85e68deb29bc4c191ed14e11b8e949911b017a431417146d98a4e16249ac46d78302032c81745638ac6183c32846ab862e0552341c63102161a3c3b345638c26158c2eb868318311a9e2e4825704c20c3c929840a8d1b103c2058685869e0f82341c5cd0bc2177c34187450c621d94334935e8d07184c30a8ac71136227460f8b5f220a13cc04b81970d1a1d143098b21113a226c30a8ac7220a13cc04b860f0c6229843af8f190d065054342468d861a4a4c88d82ab067a2ad48a48e2d28cd1a2e8d083028d131b8c2f446858ca613cc44d889d13ba4eec8948bcd09b6257a341c6130bda18c43af87650e7219a42cf85a10bce0ef410383e713ba2f342e490708baf184c3088c1c8b7b136449d45638c2618442ec8c1c8943470c2b1849f09422fc22cec051007a0a0c94a457780a210c4858400b8016348468782291a31158e8e1856318491596223840e8ac7470c24e8bf88abb373407c8d7c8a2b05e49c6450782f204aa274c2ab2859121ea218101020e34da241d4090b6d100618a906c87eb14bc294858e878b18848a482dc8747172422843979b9e34b21c7c5c70aa90e362e68636870b2acc26b8abc86b70a8c457875f1d650bd62e182150b750b4e1e8901085a301b4040809d08ae087a11fc97309b2135460541e38b8217242a141dfa63e4cec60541b7813a01b20d1c5c927fd045e20b816f0cf902a61f484b502263cac33b80588017002c736822d1c65002e117822b1c51001e0008003813608fc8564001800233ac13480a919cd0006000800b19de001c041800319c6045c20c841319f633c41aa8fe919f1045e0038cf3014646aa001c00700063384a87800b19de105c20c8cf719f615e42b2400b882a))) (q (q (ReplayFast.packedGroup 6 0x7960f2808d007a37ec7108f6122f507960468297003a3d8442681ff040245ca00ec01b003a003c0ed884303ca001a14bc01d1086001c00d8733052e20e2399c6c1007a0d660848718852f40dc0f2c58d05e10076360801d000e006400d81e5052e03e49f2884d1ae23e3481b877105e10a5e01e803b22ba37020f2c01d03ca0a440808109020e001c01d801b109a34d46cd9037108e0bc200ec1e5011a01f401d82970f6a0a2c82b801d1b360404702401d86b207943da828b00fa023414b801b003a1ccc426c03d109a040471781fd1c91213601e803b0ab736a40fe8db086b307943da828b00fa023414b803b001e006c0ec8865039636a40808e2e803b022c03e81990f6a023414b803b001e006c7ec801d06223ecc10e808f9a1a0404629401d800e0234047803b003a006c178855b1fbe17142df83db043e178c1ac886a9087006c0078843007a01f4046829703aa3892421c03d011a01f414e800703ca00ec148884305e2211c6fe90870f1d211e045807d0ee20662421c03d011a01f414e91571c491c562e7935c88f70c448c8445f8996139438a86f320060e1c22f847a907300ec68048378636389c75548178c520bc23fcc5911c491f9630885cf14291f6615190168fab0c5c03585c904c11dc618b85c71fbd001e3ec877103ca022c01f803b0032003c3f280d9090e42544338f390a1a001c3fc88a9019e1f0669b8d7909123602003c03b001e006406c8487212a143401e87c10faa033c6b184d7000d1f5601d803d0fa91f0601d800f00320364243909502fe123401e86151d5e1d7c78c925d0fd6039c3e08db28fcb00f401d8019001e205c3f280d9090e123444182d9100a3d9407381fd1b651f5616c87d4902f1dc444a448b88c6122a3ecc7d90ffb421c28447d9807600f416c817f0ee221b40f288010fb21f7475787690dca3d9419781c1050a45aa3ecc85b0922215a341c03f007a00ec34147718c3a3b4c01d83ff210e4254391c50d0ca51c6e25183fe8d0738446ea41e5906e0794046807d007a003c00d868310a6376c2c6829d03b645a2341c7d90d0621440f2808d00fa00f414e929f22d21d7c0e08f191e8e205c38d8e3f0ff91c6e94d87d88d071a0c0f2808d00fa00f414e94028d07023403e800f0036162414e81db03ca45aa229c45b230d0b062e785e683cb0bc4421883705820794251937f109a4f44428808d00fa0a7430b845309da211c23187d90a3e14fc392866325660a9485d4453906e0794251937f007a003c00d81db22ce38c40ff8e228583023403e88370d06214c26e829d2542023c85b85e3007a00ec00c871b109a4dfc3b8858d094645f441c845323be37f4160843d1eba1c8a38dd0b710a2147c29d84dd0d06214c95085cd0fb2459c29f87250e5a1c6c36193931e8e42ee3fe8e3f102d42de41b868310a64f441ff483d8a5e176492847d78ea2180c8354683908642dc26e87d705821a0c07391050ff91a0e41e868309ae20e2341c837088e14640bf87d9019e1a0a85bc491107941fe01a9362a0e7170c83985fb0c953a2e81580bd211a05dc88e43018c120c047455047861a4c9c19d45818c362e922bdc6050c02181c2c093810af540ee71586391c5d404e0f082c89ebf391c9064f3186e2527a77cc0c526893bce9ca93570bd11dbe3b782c89de314b40d685509b77126c4bf4d8587d2016a6bdd47d28fd35de026921a97170dfc1bd85c523051ba626b8b8a89730fc41a2825b0dd20da2217c4bd085d10c625c8431283d10be274842f0255069627f81a48847108c1c5459b8b363cda6bac41307d210fc7af805a8da7011c02180491a291a461a284231e6104560b3903b05ee1b4c34881149aaf118c5a94d458c12298e236846b0055251e2e485648f3347544a340e982ca120407447718b1a404a345c51b02ea144a32ec6492112298c32843eb8e4e1ce488383eb21f915d63088dba8ae300bc0ed420b835209b410544bf861e0854778442f8d160c2a13ac4330f31057602791fc800f12fc6c08d7d02ba001a0d9c0450ee105760ae83a91b0505760ff8d6f082e35fc27e843f0e0a057404f803f1b0606cc6c28275208e121c33e8d7b02e6011c2178fa31ad505760ae816d02d234dca798d44800f35f46bc8571000e007e0ff8d6e800f105c00f843f0cba15d43798007216e35d2003c0470086001c6b5465d89f6027c24484e109be34dc7bf8173014e02f40cd8d751a8a04b413980450cb9007e38487070e0a1bcc37e8575091234dc7bf801f017a351402281690cfa098c13a8fb51b0a10cca1c8d7a8aeb400c6bb83af1b0515c620b8d7f08fa13f421f870903fe1bcc6b790bb0fe236146bd848704fa01442198fb4897f12fc1398d74897f35f490b8d81082e352c21f87050e121bcc0b181a50cfa35ec00284bf1b0a45646bc8d83075204246bf44bf808a35140238d6b000a36046be841718ca12fc6bc83890ab2476225fc2810b623bcc25f8ca90aea15c4180950a834b104c0d28fd2836706cc6ab8d6e83670b542b4843704fa178c873820d22520ea477c907f0052005c0d981d4a25315a421b90e70a7609f42f1859905aa35dc7698595074e35f465494d11af5439e2c9859107523b4a6abcd5703fe358a6abc2830402360ca348d56a19f01fc04984549ef33de431550c3861a0c0a85ccf8705c5) (ReplayFast.packedGroup 6 0x11a43558b9309da136449f84ab0ddd11a65c984690d5713445d844698e66290c15d8b9309b224fc8498bb716822aa418d8615054a3c74234866720c20324086828f02fe1aac4df47c99726135c5c247338e662bec15d87c109a22c023e0c4ed24191ebe2fa90708e672c0c3998b068f17073428f82a3256648da399d451142d1ca68c986508b0314bca1f42bb8e66160439482bb15f62e4c51d8b8f0f4a26dc3c5939b17211e2e3c584cf126d1e2e0e782a5062a3f7c3bc8b9721de1acca1582851e911de618a882e85771ebc39987790f16132c51f89bb054a033c0e782bb0d7e1cac35a9085175648f429f933d175a147410287b98b82516a3daca4127422eca3d7c7290b021ccc3d2c5c924e51ca62c0860b0e661ca45c78afb17262ce451d82a5099e24dca5789b7039e3d1c35f81cf1b3e2e544518b970b8217643d247298b021ccc3bc872909962ea459e8a3f13760a940e7828f0f5e3fac55247af839e033c9958cf9175a512c5d547ab8b824032394c60b295e16f626585bc8b031e9c3d592ce85f30aa417c86cf0b021ca23d5c78b0996514451f47a78f3e2e4a3d2c6b50e563a9c2a082050a3a16da3cfcb990f2b514451d478f8b9201ac12f478b89962ea23c4c00706751dfe2ff941f0862403a3bcc4cb15fd1d9e85887668eeb116c84047338e661d9e5c084cb16f91cce26684d7171d1c6e26b89348e1b0c3c83946c1842a4ba417a42ff800e16fc89c94910a523ebc17f82d08d1f1d1c9ae42ff85a60ddc10d82ff1a8918fe5cc863f176d1a0e90192990b56480233cc6090a6f001c29b450988d609d423844858bb2204a238c4ed0c9d117e2ee8650871b08141c643ff9182194a1cbc3d10b8241ac2628ec708da04921a0cf591ed908262768516834f170c325410b86220c5c4ce408da862056a01ec4ed167d00ee0b881410331007611681a700ae19e4104401b813e486200cc1ed25f1003ea0880ee800f00f41a0810b000e007417283ff0032003c06c801b22f200ec24987330b16215a01dc3ff003a216c9e888088037003c003801901b20d041ff801b007635340468195222e469a01ec341000e007408582e507fe0064007863b0c3e0364399803d0fd62024067878a807b0d0400d803d0032003c24980d9011a38921a0c10b000e00741728019001e1c6c31c88570fba216c40080d9019e039c242410b82163b4c00e410b803a1c6c28440e38a3e44243af872719da11c48bf408d800e00ec24383371a9901f618a8340803b0074436801d00f9022e067918c80fb215c24f8007095613643c4807d032a0ffa03ec03b0032003c414403f887a477200dc00f00360e5c0ea401d87fe038c00e803f222e023403e829b03ca001a01fc01b001e0754046807d0536001c00c808b032a036401f803d000e065438c831500fa003c99f810b02aa117c0388e190b8a203a045c01b001e075400c877501a61de40e4810a803b0074003803d0076022c360445f807a00ec3c780fd03fe31ba045c00701c6006400785c70116094422f80d9267d117e3d2879f28a21de2045c007003a0e5c04581e5832a1c7a045c5c7007a38942c886270b92170c045807d0032003c0378257223a48b200ec01d01c61dfc003819505da1ff2071c1e505da038c0f2800708be1a3c0078019025a034c01d91150d06042c697833701fa351a341c00f000e006409680d300fa00f4341806f0b923bac0fe8c608d07001c00c812d011600f401d870d0b861a0c092911b05560904a3387f88d07003c0038019025a034c046803d00364a4c112868304ad1c36003803d00761b0677585fb0bea0b8a341c3370d051a3e86a80068d0707f46a1445f81c60e5e00d800f206a001c3b981da83cb00748a984d91009038e046807d007a0a6c7ec91691fb2038c09681e5011a01f414d803b0032003c3e888d1072d0796046807d05360794889803b0032003c1cbc28d1b52034c07c810a83cb1e9ca2887c881c700f4046807d05363f64071800f025a01b4003801b0c1a15fc325910d0666087438c81e50fa21e9c3e687af0c220a940658f1c81c7023403e829b025a0064007801b03aa034c07191170215038e07181c91c32171426d87b8821700f46a881ff1aa900fe046807d053600f401d800f0036075401f878f0e31038e0969117025a023403e829b007a0064007801b03aa00fc0698d60807f0a343d3401d9022023403e803d00760e5c01f801d1152039c6d981ff03fa36f46d58dd3053609341d883af128e340c6e68dc707e2220201fc019001e14346e1401d891a3abc003808d00fa00f401d801d01ce36cc6e981ff03fa0ec41d78dbd1b561fdc6e68dc7053609344a38d0307e21b0200ec7670d1e1d7c38684fb007e00ec44187b508be038c00e8dc905861a0a071c0e31ba2058c085445f800e00ec06480cd212a06543ca401d89f6001c01d8019001e117c6c0801d0f551ed601f803d007636cc7298e5b01c603e422fc42108bd0e5e003800f0076121c00c801d072d142642b885b000e01f401f803b0032003c06c87dd07fe142424380cf032a3da43e04733911e220c39988048f1700f48bc8d648e67001c01e803b0032003c0738db522f2366400ec19501a5001e00388431ec60072360c86f09b21e2a0f2c03b01fa314a00ec01d03c90a5e9d28d7083cb07940ff86c11099)) (q (ReplayFast.packedGroup 6 0x33b621c885098a717842ef80969843134c2688bc4977b017440442df816a0b7a5dbd49509b225b25dac30f1c99290626a8a4096fb4f7451d413d827a08ea18fc31f21622df25d8cbb309a62e22471c8e3099e26ea5d4c06b02ad022e24f808a96032c042698af8826704cc83045bd8b7a2ea449b4bad899a2df25d4c4d9099e2e3a19dc33b206506ee0dd8222973b0aac0bd81792a2a0b8a5c9cea523d92e461868625220a44f4a2e911a896712cc8244b85840e1fba5a3d19b0ca12d06392872f24712cfe311886c954f0a4436b490f921e13545534b37921e133c5524b078106024c0cc4b03823220a232ec6250cb9125e24b8df30202365a521c1c90396290a55ac2a526552ab628f8cf695531944550c27d06792a7e27985e30ca9298e2798652811b02340ac49bf8ca64c94328494582563dca4a1c2ed00f924fe40787b4927b37848b24935a53620940e089098192230246bc2ab231e4524a5c48d1840e173c998925926b9231671e837c8f570f443d548c19c6e4a8c3ea48a9850a1f5244fc6bb10c72b243f7478f862e1e3a2f9cfbd04b111a6301860720610c262e682911429038e2f9846901c6529443182e506122e4c51d8aa1039a0a8c6cf93a1172a33ec5cb489580da1022448c65326ea1942447c1970a350ace758812705663bfa1ffc6ef0f6a13cc398415d89da0ffa003c00702b9220e0038d769103001c6a2486f800e298a436c007208d21ae0038e0690cf001c8544865800e3e82431c00728891c0e00387028aef001c2bb485b800e231242bc0071e5d0446003811090a7001ca784851800e4ef2426c0072831211e00388909087001c7334839800e5182417c007255520a60038ab49027001c9fc411d800e0472408c0071a2d203e00393ba9013001ca054805800e4f9a220c0070881200600393288ffb001c87c47eb800e3e8a3e6c00721651f2600390448f83001c82f47a7800e41023cfc0071f711cc60038fb0812f001c04b46ab800e3ad2015c007005516a639c873088d30c242348b910f92038c3d3860b0d5511a61848b931672038c234879f0c1624dc0c08a3b019642c45be8909136e073c9528f6c88d30c242f980e306223f7c5c98a3b08d236842d489b71542073c1518d9f19f62e52234c60b0a122df42668469171d17ce3d383098be60c243f54185830a3db2184c5f306121f042de471b85221ba60c0832e8be70c242f9860b01c61aae6dc8b828be70c24071860b0be6142435587330d0713b434145a9a11216a478546ab8c161424399846989da480c999905486130c243f583090f9a0c245c186ab2416038c0f18311099613445d38bb50242184c9c7846905622ecc03592e702ae0d8499b926e88d311a4465907f08d60dfa184c0e30e360c243fe86e9100a200422d84d90b7a25144a184ed09221484882890f184623e2402c30f09b252fc4a2945311f120062e0864b0bf216f4276906a8ffb0c7c184c0070e36038c18883090a1217ec2fa9339279a4c449dd84ab0f6b001c9e44509921233ac158430981c60c4439984ed100604849ec92030a120c22399c4cb09ae2e0238dc5f309b224fa2f9c0e309962ea495693d886773b842c2431f89b21c6a15dd06908e1038e39982bb01c60c7c19d8b930be61f045c887c90f4a26dc3bc8b97040e28ec15281cf21de1acc99e45f386762e4c18f80e30e660aec2f98b910f6a1f2626a89368f6b2ce430594af136e0a3c3da8b971476073c9cf47b5a95e26dc1e885c11f5e40345c68b951476147c15281cf0f92150422c87271b9e1d1c21d8eac86770aec07187c106761faa234c5c107a24c6422b433b800e0c7c07187b50ef20c5415d87c10c3a13445d8886306760b9423447b58be61ed43f5c4d909a224f23dac5f30f6a134459f47c98a3e185c76f47b58be6038c18f860b295e1aac26889bd1e1617349ae8a4119d21d1a374c4d9127117ce15d87c101c511a63da8aa687d73f34262431f8f92038c39982bb170613b418f8b7d216228ec15283eb1b424fb44db8d1917290fae7e88b96863f13b426b8b7f1472116c15280cf0dba1b0c56385f3170d0be600380931d024482071c733057611a407183eb17320be418f84ed0fd50c7e5cc87eb220a2ab4154912b0f5e2b1c5dd86e90a3e110c329831f0caa17fc4e285cd118e41ac08686d117790be65cc82f90fd713445da42f997320be426c894485f32e648498b47155a0c6c3f589c50ff22ef417c845b17491fe627688d685f3148410382f88fd713b4a5787dd8bea194a3e8c329040a0a1487d47958a4233b21f5c46907d61e54268945114811f362688b9c87d711a415d80e309da1ba41f586530e8e1d242ff860f0caa1ce43b0906b0982173431583bd269e3082374c4ed0956144a1f5c43b20b2179a071cb8301c62e645be83eb057613b43e69105091a2a8430a862b0eca19a48588315032a1fdc21d85eb050a0cf2071cb8305761f3424684ed220a11a439986e909ae2a7c30a80e3158e2e1a3e6c4ed0fa10fae23482bb0f9a2e0c27683eb091a1f468388d210bfe227a1f5cb7d173242c42768a3b28a618c44db875f0eca0c5c3938669158e2e541f5917f172e0fbc2e185e70c9617342fa84708f9b2e0c15d84ed08d21ccc37484d7166e1f348498a9e8f9b185418d906102fe145c563848d01c62e1a234c2bb1726) (q (ReplayFast.packedGroup 6 0x2f140bf8ecf1fad060630a862b0ebe1c9c3c9818703021d9433487350e7251441489377272a17a42e681c5140e0c720e2d377087651440e581c50682261a18ec6150c561d7c39391070eba1c4431482ef1206039c19684d706390cb652d8a4712de442c66e83e507ba391c6e5431d8916293a0c3c9f10c2a18ac3af8727220e0d843c981c10a421ce478c8c090b4a0734513418384be49ac13041818c520bbc0c3819d0c2a18ac3af8f190e4e035c0c181811b8644646a541818c2a18ac3b486e50eca19a43af87390e4e18a4883904d28a206047098e0f0b2e16441d485591c160a442f4832d0ba20c74348418381ae067449989a70a42526491e8183145203346a5418786b6061c1f3945108cd061e30a862b0ed21b94148832f030e293477f8c04949b18ac3af873928a2281c52649f193e22d5a1adc6150c561d7c393835b247a119a4d3cb71247a28ba1f3c6150c561da4372854307ce269c9fd8b2a88cf1854315875f120618a425484669207240c52944678c520bbc233507391ee417e26c8a28981330244d88971146130263c98b63839a072c4bc4a27944e135c514435b86b62d8a49ec93d0fa92f265e484d31811415e92e89d89e1313445a649f18c2a18ac3af8f1924ba28c21f3cf09063644b44f842c1a1fa0f9c1604933946222144994c01979213346005055a8a6263a823c0cd019e23e250dcbcd0f91281e9e0852125ce07041b085a492071ce436693c10a424b9c26b81c106c229242d281c514350d6e5ab835b1461119e23380f30e1e05cc6bf41818302240a4a9c5a5140d0be604882f89293254c4a44dc39b86060493a8b709f2f17ec7cb485b8042216a00cc53300311b0618786c09e8b02847a24ecf804e3b3a733c52b1ccd1d5e3ab85b6878b0b941e24a9181222a42539c58714e5216e00a885aa033058c80c40a982d202a2822c5c3291d41066ea92468313058c0c450378b7e50324e2d40f138920be993882e8b4b1e3c2d292d489174cbc524896f158e039c52584dd091540ce06b8d8308f223f409d813f026e384c6938de9179a2c1c0b887c89b8724cc0c3896c9207061c4814c1f8fde462448e4b138b8a154224fc49f09322c4a5fbc5ff08d125464a884cf17dd2d9626484d512cd2b6656c84d90996245a56ccabb099e244a4eec62d0f2b1d94334945526b912ce55f84d115b10d0631190710c2a0d04315875f0eba1b1438884b309962d945fb8795135a28d44ee4bf7983e28d45b64b659642116c5b247958d9a468c978879516d112ce30a862b0eba1c44362875f0e721b3481990371b8612cc5ad8a3517ed12ce15491a3040e0bf42598b52a06f2c4c58a846316cb039c9be8ac686831854314848d16ca4ac428d817f068140ce4d589a1146a273a818cb1509922c5a7f7d2dd09a23fba80bd3991809403e2548e9e9aaf263c26c88de96a3355c5a84fe1832a4cfc05b8f729df318249f98ef89fb3048433f938301720c1277fc4d11dfe29da5e7c4d7179d3f3653c84d114b52af63118abc9d6f293c26b8a5a853f093414f4bc19f7a3adca23846e957b17842be496f8c4641c224acabd0936125455c4799a3aa1e6426d84cf178125664ac84d109b225ba4accc0709aa25624a9c4c9129523ee4a988fd09ae23ea4a9c4d909b6291a3ccd1d512a61e6256acad506793ef656384f315c61aaa515c6130c2a2b2a2bdc5fb0af5286e3f78a2b143626048d18a0a9f4314943684bc5a5962f142668bfc961f2c6426b8b0e9b932dc42688b56929b25346e44dc3957e303c4ea91a316ad30863088fa0957b127c55e4be19842370c5f04dc99b92255a7dcd35314990e167dc838495bb2b742688ac29f73134c2688aae92574a2c26c84d71255243648684d915293cbe7978fb3957a1354489494d89b2135c4a644ef831e13ba7d8c01700d93e8e7d18aaf09b6244a7d1c4d909ae24425dbd495176e30126f0d1db1bc13e86309861515993d8e4da84cd13753d6617684009e930c343118e6d02ba194c32882b382f20aca68ac3bf040e015468a4ab189b6133c5584f39957613345574f2f89b24ae2784c2071e113bfe30a82a3019e127c86d4eefa29213a41714edf89ae3ad626689d09d5f0c5c8694ea5a7464ecc96d4e81a99e3ff43274e6786de527a726c6371ff2176c1ec427ba18a09ea129c5c70c1a0dc43258253128d38fe31290b9220938f6414819706260cf2718c02f0066056a717c091001d389e293915b069a4c12711d0bf05c535de6bb88fd09aa295a5f1c625168e194414182e2978f2f1c5f184d7180d02ee05d93f69c33020481e427b83e609ec12c4e0784f634e2277c4ef0a312f3e24d8bce890743142414e05810629726fec08100dd2d865898495162d00260048b6109222d526bfcd7f0206383a6a1c625211238b46a14dfb8c4a298a6f9c499093e2fca6f0d0f50775375624f849917e9373e26484d117fd2f1e26884d3178d372626d8bc49b8f004c0384dc389ae30126e0c9df00e23dca6d8c31502b5366e37994f69b3309642b8825c964b132c2688b2492a713344a94d97893e12645294d79a292479a6bbc4d91fc1223e355888f012d351688284392279350e155910505c613cc8a480ef061600948a744eb89b2132c4b343d58116132c59343d389d6130477787f707a60f5493f4d21a2920b8a68bc1ed2869) (ReplayFast.packedGroup 6 0x3420d497392e64d122edc5dd0bb6025a5efc9d309a6271a43ac4d310e919b63c081950fee3ef42268ad503ca19542ee829a853f00bc14f45a98c2a0aa433643bf877e16a24d9c28d1365253e5ef896b099a253a5efc4db099e2f7a7ebc9db09b223c27d8c63720de162469d943295a316245684c09872230222d4d0fd0b524e526fad289256e4e526d7c293066e1aac28d4bc9a0520832567c2ef1791186630c8acf0c2e2ba230cc6190c3630b25a8cdf501fa36ba418c8312082127c5a8924a9f3f16548ef48d5841a23545584b65851a285254fc09101262a7a499cb6512653e4e407840a8893112467e4f399c1e1552784d07109da08242ff900102e2130a77fd3c714b9211e3248f9f0aaa01344234ed58866193a75bc5bb0b6a17748534ea38c4a0b747c38652906b39341a78ff88f7b1ef441a851a9ceb3b0c3284e4988be0872710c017002a17742ed821d07b216ea70ac12902f2194a66fc4f728391dae3b588350106337a6a9d0ab1aa5383e1a991ba9c17184c3088c269bd74b8426584d717b5376628f855e9baf0d8421d845691c3238426c89a096c3376426c84cf13a1122e2458406969317648fa4b2385f6375c7554693840a339224dcb610922126c591420b9e122d220afc15f0162044c349820a9bb3239c26588e89b9f13445954c3195ea13445784b1789ae2c5a603cdcf1862132c6034dd7840a04346724dd1899627226e5c035005a34a23aac755012d370e325850b07ee13026dac3ad0a35368e34581990a352046408840a92bf132c26c895e9a970234038807f025534fe090846b07ae131a520cc1714822c7a1afc60706bd1c7629a871d183d28cea468258940f28cc4aecc03099e25722d2c5a5140d2b0e2e09011158616d2694c4470b82103a5ebc4d517ad337e1ce83b2983f0f3c8084c09872614bc84f4c058b2e2f22600d4ab1b892f262568bc888a3146c28b80a3085611425f2cda3020603f469f41359d0e37ac73a8ea31b2604d46944bdd9c2a03f46eb4bc9a4163a7a5b8cd3b19be18da5a8c2070ae92d363d28596961f39640808db295c308344088ff895a33b842b4906e95870a0410e4ab1a2de39241008e20953700d47ee4297953607fc14b4a9b9aca03e46da4a999d1a37441618e5a8adb15b460e423d847a4c5253fcf930335296e2158516949f028c6ec435f8c0a0d7a526cffb215e4a82520c20713b528ce26c9096944f09f42f14721806a3b5467e46f98e421be2510d2b70c59259626984cd09b6259250cc8e709b6271a509c68b1fcd28464d184cb134128365068901099623f2506c4d9099e2952503c92d099e2d4a275c4eb17fa133c4ab413d9eda0a2c0e4813c9297133c266894a92232ac448884cd122d237ea2988de9407283479c4995931e13444ca49199232133c56849f19e8e2a32212c4252381269e98d92fa93332f74600498b9792135c2688be4930b013c025825e8b4b13642d2497792ee2d242698b5492ef134426b8b4c92db405c9cc93b884e341349a7904904e24d1a4a9c31b1e9524ce61784cf12d924be3ca897e923718a42ca490d89a2135c4e5490592fe13444c2490389a62c2238dd39d14ed1c4650c84d1143d174652088f88b4b132c49745839f621022245cca90765119e9788b50830317148c0925481f7060431480fb21590f9e30a880687bb1d7c78c897085933b7c4e340fb83020f746cb86150c5a1da4372875d0d8a1d7c78c82a32536209407d8105059207ec19743dda5fa06060c083dd0fde2b0c0678c1f15b90f7630a862b0ebe3c640c083dd0fde3d5c41243dd87ba1854315875f1e3206043f7897120ad0f760c087ef062e434c30a862b0ebe3c6492e8181181e0cb60e6929a83030cb40c083dd07ce18c43b2866912ee4d7438a85cd23ea284a1f3c6310eca19a41f382910fca17a418e899887cf18c43b486e51eda0724081858287bb280c4c581c90b06033c54a432d87ba18c43b486e5065a060438d86310eca19a414887e50bd20c7448d43dd865a0604486432d9d5e0cb21a0c43b26ed0cb61a0818107ba284431887650cd20cb414887e50bd20c7457043dd8c621d7c39c87270a420cb49809107141207041b084d712a50d060c083411d5e2a6a1adca9909a22a521a0ca03065b14840e69300863b17348fa4181863a060430a862b0ed21b943b286690e6a1d7c78c8291272a1ba42f485cd23ea241c5af8824863b060430a862b0ebe3c6418e888520bd0c76496925d11ed06060c086150c561d9433487350ebe1b3478c862905de0cb418e829905224e5467985e91cfa17341ad86290682261c8d18a2125fe3ada1add25d12e247d44eb432d8302185431587650e6a18a4177831d05320cb49ca862912f228cc1468e7d1cfe0d062c484aa865b1854315875f1e320a8c983925d13550c767578180838b1f5400d878e830306040e286150c561da4372875f1e3227c488c8291104a1ba448241c58302071430a862b0ebe1c9c3c981cd220e1d94334862905de0a442f485cd0c5240cc8fa8590838b1854315875f0e4e1e4c0c081cd20e5061e1d88596830306040c386150c561da437287650cd21cd43af8f1905224e542f485cd038a0c748fa8a7e863b49744b8893513a907160c081870c2a18ac3b486e5038a0ca418d8b0e838b061c30a862b03021da43728311065e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212a105c6310ebe1d9439c866913162f1c160820b0e2a21f2184c98b178e0a343f2411d86761894418837506da08a4371860d292214a440486090612126c41a811d26b6392208ed4910239126e23d884b09363ee45e38b7128290c26418852900720a648ef83af04520c244e5483184522e0a3e3ceed000d14c63088f7884531b8c2988eaf067637ec30686290f8e08a441847c78dc63abc298833b1bf600e430686310ebe1d9439c866904521f1c98b89991bd61844160871512fa267c04589c68f8f424c19d45f38556348418245498b8e0ebc1788e3903fa396413dc5f304f505d625581748a631b8c01c833b0c52477c2ca8625041a52448ef83af075a0db41ba82f121261ed440482db04fe20d2256ca5b0a3508a631282ab227a2f8c6bc800e82eb16541788e9e8177152494740398676223c01c86e302ea149c78485890db24ff4114854306da189c29383150c1a1df4426880901763be49b28d4b0ffa41240f682e284533c241b686d90a4e0c5430681950f022f04426417582ea223c19d8229052612b2114c1750b8e1b8c18a860d04c2407c19e4175911e0cec29886e3062a223c19d862903ca44146a2833d02ea128427c8ecf0c623e1c3af876517c63c6439c866905423ee44c58bc7260e0adc43a82288e0744146a2901709f11b8e947833b0a93424c3cc40398c523acc01c41bd9a8a18949498119108621b201cc1bd007218a45c181950a91155e18a8d430a850d766e38072844b12ac28d421b832a0c546e041bd8072223c19d81bd0a4e086c2e38313052a0a4c1c7903d04be013c9a18225227a441442982ab1c95086e947860d067606f42938dfb0072189c31490c71072035c255800f1a9906f601c888f067618a410d85c706260a4c1ae859504be532c9fe81bd0c0a17f49498e8b05c5152625584508a63189489e827d233512b63128b468437223c01c833b1f3a289c89e4039911e0cec30680390a4e086c18a84ad0b8e0964130838f00ca0d46313934306f60d441a68531242a464c2c244ad8072086c19d8629227a44146a28ae303ca1c7c7aa84ad0316001c3e480971a1a21cc3e34469895a272a10dc33b0072149c447860d0436171c189825904c20e3c018934306f638641a8853084374a3c19d80d70c1a223c01c85490c5206ec2558fe7043506fe15681be8377189c71682211d8606ec04a84688a93189c155911b252638b47459466807300e45c1435d8b2a49b4018943685b34fac7c382d88073079401c4073832a3f844a240398c520cec1ae854901ae00e42e3888f0c1a165483f86030bfa06ec2558d931fce3434a6940398c92171ca53833d00e6165483f85fd00721b8c381454986ba246c2ab435d83ca18a41ae85491b390d763cc888f1dee1834314864b061a1654a1b855120f2005c1ae421b9a1a534c6b882011ab9047610d811c911f223c403c315100d223e447928e91cb44f46a28dfb1c7a176a447c5bf0c1a3bac106949123be0cec403830d227a35146fd909315c217741d7888e900f16fc9e547738c4a1e22336c3af1b690cee3b983850ee6280c19d8b4101f60c5431490d30cd904761ba836d023908a63f28575058208a23b9c7731d5e0cea3b9c943257e250c19d8a4f01f6239430a88070c2a1dcc2468f070876457c14281e48ee72f7c75a877297bf3b7c6e8494391ca18544038943121b24345ef49438c520cec52780fb0cdb0c544a184ed0cd9293e3148a4f067538866e889c6949f16fc3068ec51c4127d64ec84d113e9239619d8b4101f6293c2e388e4949f3ee45a080fb06760c54527866d09da4b22527c33b0c524b244a1c195288e293c4a14b41968218a419d85bf0c1a3b24710cf9f23bd2d062df833b11cb183476247739c42271a19dcfa3067623ec30a82a30c5a1d7c78c88e50ee6136c98390d5138d1dce472833b0c2a18b43af8f190c1a1dcc83948e58c2a18b43af8f1911f60a8c19d88c30c1a135c983877311c911c666e85d90c464034238913e9433286426c8b409e1316249a04a6994d21afa710c61521b225c25b8cf1b253d272e71c82011cf908a611489ca867703ec8ef8629041a38845b88371067616523abc30f042a1d5a061c3d10ea20b4c109802b10de131c83580c311993b5e27980969c4303ec1069057208a16fc76b848d1c4215fc3cc8c210c5a1da43728f09093600244a984949daf03ec3148ed71c41411682280310e013b5e8ef820d075e3b5a710c0fb16923882839c8fd11ce25c4489505781f6477c3148f9f85d22dc48394ed785d22dc4a024e218c523e7c07d4ae18b7e083429493431dee415c2ee8e21043a2b822f9d0c503d617ca70cced71c320892840c6ef07621fda743d0c5060536762558eb31b3a3a1a83fc5950aa541ce14c9168a0bf136c49150578c6e41bc10e8095227d412600791491f0e024c1ed84c491ab0ed40714309a3be16fc14c8bc711aa18448628977061216da044c08500f6021c04491111c494106220840ea06701ec043829d296d088e7248222a05300840118538a02f18940488b469cc3203c7c987c90a35142e285865286bb0d74730812501260f6a7f3c07323b6146a215c42d085619527d8c24103c92d0647384d711c926ce14889b2867714a42df86230bb23ec419d479396821e4a10cc219012d3f761b7818088373bf404b400d8696) (ReplayFast.packedGroup 6 0x11861d783b122c911261e885c100c236c487f8449081511761e893de88a718a443094532659107e1e8811b09890dee05a938286bb01dc3148f588693065418a87f705f32b1c56a407d8112070403e82f90d764cb217cc6310ebe3c6404481c105f21c9c67342f99f7201f603b853b015e0224314807c837b079414981bc805300a4919407d832a0c54176942f049a01f2138c5db1769086e12a942e843305e417c418584360d740954133835e1ca2057c1d7011101de1bd807701f602bc09981850692185431694530fd20704138888f0eca19a43af87270b821fe41e88219201a0d848bf84d513e50d2630a862d28a61fa43af876503821c9c3348271111e17041e88219201a0d848bf88ee830b04cc03b80fb015e0dec0c2834929260d8e3ec831b0b5203dc830434980ee16920c2c6150c5a1d7c36687f912622c8c4934133815e185403b862d06f603ec0998185141a1d94334875f0e4e17043fc83d1201a08641b0917f09aa29e210cc3d10b82115c87f943d087602742f385cd0fae195c2dc84f50431061609980af0c2a01dc31687690dca1d94334837b01f623dc50685c10ff20f44483900d11ba06147568dd7221d04ce03b80af01f60dec1a486150c5a1d7c3668363099e2874516831b02660bea1b1c6150c5a1d7c36687f909aa287c5918a2e84e30c3c10a870100d2071e29a882e815f2b6403b837b01f61fe47974077922e02bc22984730cb201dc2908fb30c2a3eda03bc22705e614841bd83e31e5e1854151862d1d7e428c3af81c706c61ce43a9904d08ba118432f82710d521bfc1e08077083e3dc42d0447388a6245c23986599aee114e057830d06f605749938659015e057442584528cb31d043298a9109e613c44184453815e057450640af922e114c9d080af1e5d114e6bb80afa8a202bc1bd874120e228321a4c9170a42114a057c917015e0d24239c47328a6135426c89d288e7237c151932b11d6134447343499aee02be48b852106f60f8c29d88f528a6210c3188ac90ebe071c47087270d9a355c8c48c2323fe441c1a48473015e196247ac9170a42166429d88430c6228343af84ed0e722b1c54f83eb077a41642cf4453a65e23d447988fd11fe0aa42294917a8a21fbc6bb891706f524661868faf0bea17ec2e0920521864c44329865102f240b42d8880f032e3e4c20391c50679245e3fc8a0c920f0f4436048fb923213542648916911f212c506487d804e049a43ac79513d121ce155888890cb37ec2ed913c830b241c4c3818514f1214e3ca89829097514c5b04843a56237cca298d96907325944a441bf8a6606fa3dcc52f0f711b8e264894a8a6b14d460f455786261e221ffc6230f110cee03d8e3c85ff183417f425f97224a4a0dec78107fd054e156886481130cec0448039094a054c12f8295227a09f431481bd062a44142ab86e309424b5a371cd450f0237ec402455789ee1df4429425fa27a176413e91050c520a6c2e58f950aae026c439913d0bb2424c76286e3095212842b58cd482a70cec89e808904fa351401c84a5062a18a42c88a271086170c0a9883903161f24027825e82a744f413e8d45220a054c42888e502f612a42508ddf01fa386a421c33b011244f413e84a5220a0a6c7ca809b1086212c439c0731dd9212e312831505564a4c7438eee90870cec01c8089227a09f414d80a3220a18a4849859109523bfc0714089867612946a283150e3e3d540c5808915c61df404b40898072129419d8f55227a1c7c0c58d450c521644044809705063892371cecf1d8a17ec71f433b8c521294421834d05261b8c19d884b1eb24afa425c31510962b1c2ef84f70efa2142425c5e3233610cc21c9068867718a4252834d10860a4c425833b257d212e32885ff0caa13dc27a943b10a10cee3c0833a8dc7210c31484a5069a0a5418a86e310960b1c2ed818b1b6d212e2e1884a908700e425288430b963b14a4285f5062a18a417687889087129442186290bba0c541a6829b032236da425c31524621942421c629007212941a686510caa188c2c891eb05da391c71d945f132d20d6948864e906338f404b433b8626195427884f310520cea3aac2151eb647e2252c4a511f5114e24884528dc74724380804b08d10f4e3c083d30ea9129601c9451129911c67d8911a88d3085436094a1176a10cc58143ef8bde1d1c78c930686cf0fbc1b3438f851a08ea1bdd45111f50d466bd81cb039a36ea1a6c31506770bb419c42b597c251447dc411d856a44ca05dc01503e900e608e852704f60e3c01c85c70afe0cec306862908d20d441a6831701750d462e3857f0a4e0e3c77b8471201a0d3c54e84a505e2482c6bf8f7f090d0d369a18627030600c41a8837b146609641a6805f053a3eac0f785848a932bec2488afc89372c2426c892088d30474293827b071e171c2bf8ef7067611a415586270a4e183479c446988f602ea13dc11d0936343c314803905e2047414c833b04f618a4234449b8b1200e4314829905e20c2671d82011cfd0b062668bbe84f718c4313896f262e1e54114cedf1c41082e1889088823b0474314822909410476371811d062e171c01c833b0c521894105838f04f6181417882da841718a401c82290dc6047418b883106761524178900e823b00e4114811d041a082a08ec03904520474105c20b0612)) (q (ReplayFast.packedGroup 6 0x1b9411b92c11eda0fcc21247978e922e7c84e8afd0e922e7c2bd8ba11e162e942ca929f23be1d7c0e0879696ff0c4449c48c385563a1c2f947498a76038a2bdc57b01c516ce2d986be8af747d42e6857b147a230c2c38ba507de26e45cd87470e921ce43b0862d0bda17645d185a1040a2dfc57e830f21112dfe4618587174a2e6c3a487610c6247d42e6860d147a0fbc4dc85c716fe1b7423b8b8c973747d42e685e923ea173451e88c30b0e2e941f789b90522435459d4b7f8d7e19a42f4829119f90fbe5b283ef26d5230e4618b7e97172e8c57e8935851a33b2461c57b0c4e149c306885f1cce527c1bb9305109a2e340f6886f1735222e31385271cce527c1bb930511162e2a2bdc8c3137233c449a8ba519fe2cec51e81c9154625c435f86b5267a081430f863b051a149c8fa85df0bb22e8c6768afd218615ec981903f0d92154a67fc61f064a4fc249ac8c3137247d42e6893499e3230c4dc91f50b9a161c5d289359d0a2d92461caa319e2161c5d292890ebe3c6446181c1253628f2461caa319e2161c5d292890ed21b943af8f190b8e183401c8a3d171a230c49c893519fb3bac59d4cf18b8e2a8c29391f527fa153c91a81c1147a1fa45d2861f2692389a5cdc4cb17351bee0e6933d0d661af437d93070be214fa5bfcb7f09ae2e32589cb13007133b60e48ce7a8563f2ca0a49b185220a344d84ce399ba37ec57180969847074c0e8802a941f283c2688a08983f026494645738506414c2b9856b059615ea602c3f116c719d437586f3068a096c1b485591b2928c65b18a31039226c25efc58727f92f5e4ea81c914b12f062a18220977f01f407d4b91809601442054b77987e079c56b4b718a865092234c30f08d21d524a5c45d07a24b544a54adf95be13445624b678b8a489a0e3c30f0a52085490e81c696830c544524397883e0e5a588c569215d104e20983e5087d2c0e9ad8ee28903120470f820103fe3692570c1071d062b560808d30959f34046a6455b851a26aa1abc3571d01120670f84810ab52b261d98513086a4e121acc35915612a769068f0b09e6176a53ec4050a35296e0cf80911ec1293e69d91eb04ad28ce9f79244943f3d143294a1d91723c2a34cd46f0d310b7e3ac80d310120b7a4e9cffb215e193a16cc62505b244124e6ce530842396a46dc04f23ae236a31ec5870c79272e8a48f7d26f5271e0d4826d19fd091e15681d100c6091c04b81eb2639267ea048f0a9333135c60a49878c1a14a490e80c292fb12548b24965995245b47918406929b29445888beb139a2fb41528fa092971714294820d07a23ada4a4c3150ee525162e689438a521d422d9c66926d5120e0d6848283e707cc9ad85b292430dbc1bb880892371644719491786c243fa47ecc1709a23132478c9db01a223c22c0c5d90b0123de21d932291eb0c4c3b948eb96b213445b947418e82274c26c88ea91df072c0e6890491c307340e5898291bf0004855822f1ad1237601282ad1d45223e465906b205605e4a6082dc90c7003c78180ee878b0aac1e2929287bf44cc1ef486189ee4412425c4cb187d210e1b9806721fd0c2638e83150b820f4400a8067158643fc205860306123b44835483994fa134452f483196ba13445bb47d7855621cc1879311168d1b8e31285a288af259437141b787a2115c87f8ac3002a06da3a0c4d119e11b8e41c86e317ad1ca65b387288e632d6c2688b748cbf172412784a48b0b189428545358bf652ba25fc06906e6251a1e7cc7b01fa31b2011c01100460dfca1e43cb809e401a184c37f19fa4eb2046c07d01f6170403b86290a76023418483170796111c2cb94c90c950f2e05b8317206617048b281a3097e0f2c1e791e90a6e01ac18b85c1258a50bc0c687c1285214d225fc0672449125603583171c6e197c0ab43098c5201f4177829901f614ec0eb8309169216421b1c1dd035e3f521a8c5c1081616d48088061000d084e69f871c84230f3c015408d80fa03ec03b86290a760d4405b81c106c6023499687e90929023603582eb011a0f4487f84410345023605b91e900d60c5ca178f5d02b2023408c819f097d02de03583170b8207143c787d51c6e055c1088213203602dc14e840b2262103a220c3ab075a3a7a1b1c597159d0d461a8807d01f6170422083d1201a01f431486310ebe1b3429d81d705d203ec03b85911c7635ec268845d06c616144bf4729a4c22d4a2c2c7690dca1d943348a292582295a22ec5c106224a5c22e4363a8a601f44d7853b0b0a1344a6183631349161603e80fb13422c8c82a44419d4a514c53643ff8b0a0ea42be435d89ea513a0c1c5771da901f603b807d062a18a429d835d07fe17247e190cd246217ec22981830882195e2e490cd062a48c47e185fb08a601ac71b8f73016e195c19e4453862a4f34988865319da19420c1c3150b9248c4866813310ce060a099d0fb02661f520c1c3150b9201ac71b8f73016e060a1ffc0770a760d74229862905da0c543be84a91d3e0ffc2c846a989ea177c88543518a76125499683510fd1197e05b93f68cb3514c0e588628caf48c4329865102f209f43988ce3025516e62c88cc288830c543be818b05da301429a8293105211041e581a28a6b172403590fb0faa084c10881db06e64102239c02910d511a623484be830750bc06c80150305) (ReplayFast.packedGroup 6 0x49242938377124218244408ef11d9501a66bb80690522044a034c1370e820c840e081cd176e4b1c312865309ee13d489e85cd251e0c3c7c8861912b243242f489870e8e256c5a38a270e7243f4140828304ae0ef40348247101200ac22d80bd05c50c8609b8741061e249c7a386bf0cd247ca09bc61912b204dc08941b583920c8209bc1c9036a2edc09b83218e8e1d3c11bcf190dca0af40818f6c836b0a2c8f69451276a08fa09bd28f258e1c549ae894512b5044e498830d124e0c4c3a085570c32256408982e5047e12840e48530822724c489e85cd0c4a0c3449383130e82155c30c8959251e0f8c96384af0226256c1e8888f0c0648fc16981b51585044e31282a5057e166410385251cea39bc1f985a10da204dc055873f02ce044c35b86951e561b5433b832104d2016411b46198c3224c4189830d0aae1d04493944b126a256a0dbc927054a1d0494792c7039e3d1c35f872b21d2150499583610a3a06dc4ad46198c924b1c94786190d06256a30cc6cf0c924b1c30c87411aee0c3c49382a5251e3e4431386471fa22edc92485270c7a35b42c3921d260a0b2c0e890c911011b3e6bb8627251e08fca288bb72492482c31887650cd20a44360d4550bd11a0e1e8900c8c33089c30c81d70d0635dc0e4828b044e0c9406b80cf05323552341cd770c322edc341895519d21b7c3a392c08d0735dc0e48227064a075c06b819d295118661138627251e49244458587241608fc3ca86308aaf0c546bb44c99452134451744c78c3e18ea231d047126e032c51d400d8092003222dc4c722a221ba1e7c0070ca10caea7c8fd284e31834a57424d83461e7c260415581f62dec575831b166901ce3068fc280e325d43678155147a01c4599824d0d0601ca0aac07116660c444cc8beb1d7630549ec884a80e301c45bc8a8302aa09c4574831b065625d21c7c1c10dca2422195ca3d06530ca406486dd0d723c6479d86df0fa23fd2194c06b062e38dc0ac817f06550556541807116f227fc0aa8c4f27a60a3c7f5832882ab28f40388b7913fe0a3c0aa831b06532ba4138cc1509a2132c6259093187d0556541807116f20ca436f86cd1fea08141038c51182a14a4169884a80e301c44ba41198d823d6c852407182aa046414981e5189601c4599820f06260e3c183411980e22ccc0aa8271012604648a594a10c0208542f1865084e301c4599815511b221440418271168e17d44018da7187e13345f5438f82421322038c15521aa01c2039c073187d01c60aa838f0b860c4c03888d924620bb42ab438f989e01c46288c1515060e3c30c85210f8a1c9491e438f88b630b20ecc4632751056e4b881c90d7e1ad41c7415592ea2a0c36789ff147a0f3c35c8f3b02aa07640ad41558d9e27fc628824d02aa2cca1e7c3cf189e01c494e8ae8947b305426b8bea8d9f28f4625407389963052038c9750d9e35143128a3d1896424c6fd81e500e201cc7868eee947b134460a46cf8d9e25d64ba84d918291b3e42f911b0dae17d436794711d8a079461f8241099a09345f546cf989613544ba94710993132461f43cf95060c543068faf18a24bfc59982a502aa1b3c35e930682ab5194086815483b3065432b8315114a313c7d7819527a62eec2238dcb0fee3e2406c802503b20f3a0adca8303ca0a140ca831502b638dc02989ff114a305462793d304761acc35e946b0579093697f82b1189d01c60f28071150505560f28071832a0c540aa80c902ae026c02989df050a09344ff8071114a313c0e78a69057909360f28195062a055c12682511d5e313c2c881cd19223b1210dc21b03ad27f688c808d1fc926e6924924e92932e3c51f80d1127512062408ab087db0d1c1f68a71217a016249cc4a32456111c77f48df91be354a47ac54310bf512c31286d6881738c40ea40038006028c20547978f2e2a040e6898890bb3e549174797950227f23b8c6291fba00e23b7c307060a16aca5d463d8c3e18f23abc5c70a524f8c10a820d0eae0b4c82247498546079c3b789708ccf149c2c3861f260a1abc04a8283072a48ea2bdc2e5129104ee51e813b1676199c55186250af61d2436b8afc8e9315ec5d0813b1676199c551874905ca2e94308808b17191d2609d8b3b0cce2a8c89e85cd10be23d44dc85b38b66505236bc30d1185199e36b866713711b5e09d8b3b0e9243545cf468983820222333c57b1742175614681e71ea625c21f9c207223e1b7209ec28b19d904ee2ea83f3174615ec5d0813b13720a3c3f28ba50c3a173c292944d0bd22a8c3a3874f05561ac43728b47027a2dfc98845d5827626e41f98b8a884b03ec881857482771d245cf85c707e62e8c2bd8ba10b9e183414887e50bd22e943a3874f0baa3c64372893922ea04ec83186dd15f90fce3a48b9f0af62e841f98425174a1844316875f0eca3c64334935d137216548ef81c10fd23d1c551887315f910961488425040a0fcc33389b903924d743a3874f0d623c6437289711e8e04f45518afd041624e2333c5d51272199c36b8afc8ccf1d245cf85bf0ba71834831442587e60a4434484251372175414885d28bab1d243b88b9e8ba71ba449c442587e6072475386b70e9e4d721f9c749173e15ec5d0885d0b9a18dc10285d50ba61e5c4dc83f31e162e921f9c28f0c2218b4333915f0ebe1d943b486b10cd2))) (q (q (ReplayFast.packedGroup 6 0x4a7456e41c580d2000c0e78ddb1da643942bd929b15b9060654484d1151d04de09b8069062a06047ef81de83034afc03481c5168225b209bd2bf000601a42e085c503c6484c4b682d102670a340e5939e800704dc09981df000606041968073038a25b2099c133065a0604001806928e20d747e1913d05f617e417f806b0b920c5414a8293066e2ea4a17811b049a0f24a4e435d80d2000c0c08459065904ce0c0832d00d2000c1ae813308b3172432b8fc3219a06440c585f70bb61d421aec00303020cb4039813703be01f44b6413383020cb42e4800300d23f0c86685f90bf617d41ae8cdf08a620a409943f39b9e2c62196c069030204dc1f98003120a51445a08f0e85f70c543be8772858b164c3214137858a0604001860b00d20c547e78f0f1b7204dc3bc89f5120a0a9447788a2858b01a4573818180062434162838500d20c540c090d317c2227422d898a858b01a418a818121a62f8444e898b078a10347ed8fb883032f9c15a875f1e3206042068fb90d123d1a0c0d2bf00d251c403e838517c200e40afc1c10fd23ee2001c06900064afc0af847b000610341968003056a06043af42b597ce18b4318861317862f3c2698bf082b30564102926483033c645f38fb91e8e070401c82b482bf000c95f84af12ee0cb45f3818100d204b407d83850b321854316875f0eba1b3436283cd081a0c6c2d48eab05f60b140af9060879b04843864003865a060403483170a06000c268845903be20c423b8ac5107213d458f845d024241ec1e68c1688ef0cb422c800309a2060441c8677047e0a9441881df0a0601a40e68291114614c460b445980060cb40c0850300d201ac22c847703821aec99686311d7a1aba23bc50309a211dca288a2888ef01a43ea82850a011166034872914da0c8635d83210a01000e19681810a06000c046806910622b7c30c8adf1062077c2818069062e1174090907b107231341e6cba9019234ac0bf882503823c643ea86df24b5000e19681810a06000c1e68c4d03be01a423d823f1fb620e21e6cc0b03be140c034806b08ba43fc11f8361079a1c943d58839184a01c41528774879b077c8bf87ab00e1000e1968181079a000c57a872916aa140c034806b145e11645ba847708f211d46ee4477a442441c23b8f0488b343fc3d58361221e2dca1e6c50300d211ec0e2d45114d9000e19681810a06000ca28871080070cb40c0850300d201ac18b800314da1aec0e0869480070cb40c0862500d2140c22c848f0006070495a8a790f564cb444f400386ba337c2e483170f1e1f5410282790fd602dc0e2901b00063c7c3f78ba9079a0d846198df72699123e1c786bb03821e3c3ea868304f2123c05b950a88b30cb40c0850328a21164034806b265a295c318875f0eca1da439386690dca1abc0e0893d0cd62302357c545122e227a281c06904e237248e585030d5e1b3c59586c114ed1b3e034827108f625b2360c06904e239041c7c2a50c623774921838f0ed11abe281806904e2472c6e4896d01f612cc22e8b2b09ea29da281c06904e2472c6e4896d09a2140c07d84b308ba2c6427a8a588a0713440348271239637244b685030d5e18c43b486e508f6230458c80c91bba2962357ce412395140e034827109a21abc52c45018a0614142808f6a8a0747742818fa88d5f07040348271239625b423d8b19054a390492146958f1e1a0c10280c91182056493386de8d071b7435c8f3b054a0c5c3c787d5040a0a1417e902f021a05fc5d4467783be11ec0344619847e20e427ac31b065108fe58f84d116610606486832d135e13d478785c507e624140348ea50a7e04dc0c0837121d608fc308862d0ebe3c647a381c10c3106061968ea5121a01a429f83f3135e13d47878905026e0a944e292430382060430cc23f07e624345e482910fca27d20c0c60d0c461eac29380fb219206040dd8377124206fc44044f587e6514448243f393b613444fb432d89ea01a41f9890d0a7e04dc4d782910c32265418d8f131e9608fc36f8f19120a0cb494d8f0f038217146b6461989ea26bc1f989050c3207044778f0f121a19dc2c689bd09a226da33bd17119b6129a30cc621052201a4486853f026e3d1c35f86690d81155e08f846d119514fe22e854289eb01a457384f48a6301ac05b83d121fe07040d1836111ed13d603483170c16069c869898b17c214844bb8291276a14fc7dc445ba7423ee2206c40d162e2c32206c4d112050fce03492bf15ce3a92190c1c111510bfe3ea8a7b21f50b465929030847f27cc26889d6826f268426889a480d335dc0348f2f251e4b1c1518137176e385c9d089590f56256a09bc0691e5e4b1c947860d0b8a192c09b893106260c343a089270baa24d44ac895b0bb2250a09bc60d258e4a3c2e280691e5e192c1488137047e18741688927061e1d040ad85d500a625642068d6d0b0e2b8c29392490d5e4c12168d28f0b8a01a47978feb1e2607046b68958848f0b4417f836f130e0c6209bc291064a185407d8945142901a609b823f00d24a3c6bb9451114a2eda0dbc1d7053238ca09bc137176e182c034928f036e0b947d78d771262256c91e8291276906de1238137176e0c841e281b71aed0c863a0828d026e2edc0e5829903ae38aa123c60b00d23ae494741378c1601a47e7928e82271714310860b235e) (ReplayFast.packedGroup 6 0xc11381130a8602b4388800300120a8c98380090006003403482270226150c0568c31057e03ec11f86bf0cd23c2c2e6935c815b044c056811f0006002418d86e0823f057c004811300060a3c5c291628227002408f8003044e01a4089853f038a04dc09e8710826f000c08f81130302250c0e285cd026d071608f811300061eac00482070baa057a0c0c11f02261eac004800d00060604154813d040e372468c815e8303047c08987ab0006089c034853f00120afc0e283f3011a08fc10987108227002400680030e520604168831b0225060600482bf023e01a40c081df011a4bfc4b641818c1636e209ec28f06361b2c59140098012283c0048069023e000c1138fef0a7e0604152824d027a07249838add0d7e0f4435a87ab267a08dc1028d191ff212ca126c009001a0d6a11bc0091582134456d4207801a23aa0f1c6c9208611ba09bc28b036a17a2089c6e114d902b605682fb02bd02b600687308013047c001822700d2002409b860d015a20e46dc8a6d02be1c4486481131f9a23443f785291296155c16989211d82064631290b9241902b609b860d023e00340018069032236e40f18c3105a206d4864811326d607142e685cf128602b20f1c003282a1afc33482070005044e2c381128323000c0e481df05fe00344188237000504de001819103c604dc0ef91cb05fe073c70641378c1601a408f8db904260fcc09b8003001a372411bcf470d7e19a48f8935c8427182c034811f1b72003400181cf210a1cb43618f4728b230c20f1c83903221c6c0af8003026e5164842419183223f3441c871b023e000c11380690c161424536815f11de1c443d590c10fdd064608f800300d206440e78213180e01c430581c5054a3d1c67086bf06c21ad411b932b03c508de7d790ff00a6052434991f6838b01a408f8003044e301c29f81c48427000c08f822700d2084c11b85430a7e176478581de846f047c0068003186208fc16887ab015a5164a2b42138006073c7a386bf0d6a0a949958ce9023e003410987ab0f721ca410293a684271d1c00188fd040f4dc49b54191823e0034001822700d237244b6824d0a7e1eac1f9813d054d002631280090322057c3ca800283234cb4318415f801a1322004c11f07c60034001822700d204b40e4815f0e5214fc6188f470d861da4004863082bf072414581330c5a4a7c2f793070d7e1a8c35a9417046608ec34c912e826707243af82370ed1047e001813317ce3ee40e4815f023e0e12099c003026607247dc41339f72000c95f806902be0e1423d840d1e8e1afc78586690265057e001800d12ee0a2c95f806912e23fac35f840d0d6a0c4409093c5060d047e95f8003044e01a43149453056a2f843af827b1e3207047a3847b0819003608f800d0006089c0c8807d070a2f840af827a8323047c001800d0c52089c03488f5056a10343af8f19282a3ee209bc003044e23bc6bd84d117ad04ce2e6936a823f04cc03481370006089c29f800d1682084c57186a9023e0b1c03e83f309660a9c30a82a9040e49043548ae30d9a2b1c17e84f7021a106a08fc31510c244f4882877d012e064477e80611eaa047c25e8db102224fdc204424d9886134460642139682084c2e083d1049a0e5c77d8ec70b6a16ec9fa8006826704cc03481370006089c29f800d00060cb41ae84b325121d7c78c82c50e350d7689e85cd1c162d92196c00328a2072c95a8fcc858b000ca28941507e504ce5a08068801b003441c800d1f7201a418a8fdf0b8a1de4162800d00061fbc19684d1026629da196c13314b10c2614681cb17250b16006813700d2000c1138fb90a7e1c42006c13700d20c540018227001a183416282ff1fbe3f3c2df854308190bfe001822700d22f9c29f823e858b04dc0068003058a2f9c17d88fd128617342d942fb926a000a162c0690c1a0c540018fdf1f9e16fc49a898a801b00348e5806917c21de415381370006089c29f893507e50a9e9b38c44801b01a418a8137001a3f7c001822717ce14fc11f82a7156a23f2153c069026e000c1138315001a3f7c5f3853f04260f4412682c506c601a418a8003039e0a9c648864a858b210c18442a780d204dc18a8fdf17ce155c162804f054e1d441fa88430a6d0b162ab82d319ca180c30285f70bfa0fd402688430cf10a9e0348137062a3f7c5f3804f0bb613dc20f424d832211220f1cc4909a2304a0e2cb1b09a22cb2006c003039e04dc1138069001a2f9c29f85c1047e3e9447e400d826e01a418a800d038a04843b741c580d21de400181cf081a0a946748d9f0d421d1c5e3828d26d6187c29782030b9a07849148b82801b000c0e7822700d2150c006898b1f4a1032006c0690006089c2a1800d038a078c00181cf27420a349cf818083c7000c0e780ad15ba078c2688c490c3e25c414686bf19c21cac351866906c21504101936b0bd62ecc28e81e10b9a10ec2c583ff0775078e0568003039e01a40968971051a056c35f8ce10e5619a42a085eb0a460d9a0e2c0691e2e2284872857a815b01a400182270a862c742688b2e801b0f8c0348003044e150c0e78137095e156484287250e5a1cbc36181d7038a078c16282fb049a3c5c45082b7057a0ea405682a71c6a003487e42fb92e2000a126c00311da06020f1c003039e0b947a3929d0301071600181c505ca)) (q (ReplayFast.packedGroup 6 0x4dec2b283ed07b23952034c17f026d015e0bf914919e900760bf81091cb204f472d81031ac633d405a8c990c0e1804302807b1a22039415f82ab055a393c9fb8e51003a394c4e68e2f04f6396c0b1813107da39547278e5b0172015c721826f00d1015e021821d0246089c72f805704ee3cca00ec0b5193203bc8a480851bc604c41f68e5506aa32a4770886b07fe3874091801d1c8503960bf81031ac61c3c67a40b9823e393c021800520061bc437986730d02015c13482270536391203dc17f0206358c1708cf480d30bdc02284e30229001603d807f000a180405c8df901ca344407a812d020601a46b1802d05bd03d607281131a2103960728e5b017237e40e28e5709fe03d205cc0b91ac6001407c815f1b6502e603f808101061f24688809f000a180430381c51cae01ec64c80b902ca05a40d8886b0686500c0ed81d50a76152c1138e5107e2408c376836882d3027c8b44165813e00cc8b4415f817e3dfa09cc3f1235a3fca089c1c51cae039472d8417013602647228df90226393c193826903120a9c34b4113813233d2072c181000a1814300807f19320394728800f161e143425484a7075e376a072c1131bc601fc04080830f92344403d87cd1c8a001430286010c0e32640078db3161e03e40b2850d1ac63bb405c8e4f04d20394113822f0456387472181b110d63bd410e8d3f16e103960e28e570bca397c002860100fe181464c800f1b6603948028e531caa32a42b49400822701fc04080830f9234440e28e5707e201ec3e68e45000a04e402d867102261b9c2868eed0a2a12bc0af41139cb2044c5874139800a1814300860701023264113822b0271057e8e68e5482730c047214113820e42346b182ab204900160028e5900fe2c3c0838112800b057c68881391ca60014041808100f605a46fc87cd034a39748b4819d036639420cec1c100f6020c0408df90f9a39140e28e57068a067433a86f30dd6077e796825b06d2179430b8dd9210642120cec07b010602043e68e450a1a016c02c8227045604b4721819d19de429a0d9c3af0a96038a0d2c00500f6020c04081691bf21f3472283e302be34440e28e57000a0fa472a84311932179472f9123119905a60bf813c82bf001404c813d827a37e209cc0050106326472e83a90ada3fea002c1c51cae020c64c8e5b000a13f472c81391ca639741d48b1107362fdc7734139838a395c72d843d0272395403f80810106071472b84ff1bf21f24688809f1c8a057c113822f045638747218def0349057e03f80810106071472b84ff1bf21f24688809f1c8a13f472c841700b619d4379940122d20a2433784e11e5a0e2c72885590a960ebc2c94139838a395c27f8df9013e391403f808101061f24688841706960fa41468d850cea19c437986e70fe2137c1e04005838a395c72d80051a2203d609c8df9013e391407a8e55046e0a1c6ba40f5813e391407a81c51cae105c0af843f0e0e45a4339805b044e08ac0ef415f813e391402181c51cae105c041807f07c60fc40af8e511c860d3c13283db0b3206cc79a86ad1e4e44d40b48db329e6378a0d9c34f211e3874813940082bf0f8c1f88275069e394209cc17f02bd047e9fb8e5081eb397c09c81c50bca395a002c11f1ca6396c0e28e570136391400280f5034b179472f40f59caa0d2c04c8df9013639140e28e571cb617340d280f51ca1069620983e50e121c1c0d282010dd61bf413283690f263cda07ace55069602646fc8163013639140e28e57082e020c04080f51c86099485086650de615641c385e31cba11f47fc8e59075e038a07ac031013602048b48243209e473c2a59036800b02646fc8163013639140e28e57082e32640d9843f0bca0f8c72e8e5f040e390c13290a1000a1bcc07a420784ea47642b39132800b02646fc809b1c8a020c00283451e4e04247288f351cb200c41d7820681eb071472b809b1c8a179472f8417087e0f8c89180991bf2058c041807f19320e1c39e84890ab236cc8ec8e431ea21c5c27384af283e0f6430480270c4a03d20d9c099038a395c20b87050366026c72282691c9d047e72d8213023e395411f81399c8a027c0c0411f838a395c20b807f049a1c2438386eb0dfa19cc1548e450136027c6888df907d204e408f42a984d6099414294031cbe071472b82d51ca20f941a38f3706d208043c9424d838a395c21f83e907ca3444728809b1c8a09ac1264213838a395c72d82131a22026c04c8e450552179411f8e5f1cba395416a84131ca10aa60e28e57082e1c140d9c1b304f633d211fc1c51cae179472f90b51cb9084e0e28e571cb6105c0418043042636cc0b6867d0d0e1c1436d843f07c60fc41f48e511caa3b3425784e508fe40fc72c4213838a395c72d84170106020403d82131bf23ed4722823f054f06cc13dd1491bc5093672f82d51cb908fe0e28e570e0a10fc2f2940107e2397c16a8e50846f010c0e28e57082e0fa421f8705022e393a109c043038a395c72d84172032071472b80830e0a10fc1f88e51207e042472c4207869e09d41ed837d1c8616642a5908f1c39077e6f78e42838b02840c0cdf902bf01fc09b413d99ea040c7c48d62826f33d40818112823f33d4089c76d1ac502b66f191491b6501a66fc8cf502061a746b1400d98d2192a004c19500d612544a3400380d2) (q (ReplayFast.packedGroup 6 0x4c120d0cf0b0bb2149c66e8ae30c3a20846ed863b1bf6182c5ef85c7235e40fc7138573241a52d483c94dd04aa3e4a0cfc61d05562f8c89e919b22920a04969419d8c3a12aa0cdc021002243440ea418985c60bb20c0c2cd01e105ce2318d6682d303ec3f781551e7a2cd20b3d4270aa105965b08a0d07ce2b620b1c52b0aa9057e0fb90c525a505663648f7523c105363cb8e3a827b192c2fd8302826f065c0c78ae319ba025a098c5bf2219048e06680cb1411015e0ab89df013a015a08fc64f030a17fc1e941178c522f2401c4115a01200e2089c52905ea07440e98e0307ae00aa07ac5c50c1a3b1423d80fa81cb112c78f40e183ce001206ec31700d605643c740d58c2228842af40bd8b8e46bc6b68a73006e3e3a058ca350d8e468a056c5cf05223bca055c0e70e9100768468e47003902a614c81d7016202ac14680a8815702c405580ad03ae0a6435d8979052202a2058ca31052202c2059c4fb000502c605880ab039a02f2058c0ad0532035405880ad0156184c8af8a15083218b43af829905e239fc2c883af0752156473b8e790a7a0d141c486f1039a072c0e187a90cb603842328dbd0ea645240598de681630a642cb80b081ab0bc424c8e7c817b072c4c040ab853226c405580bd05e2380408081071b7a3df46b740bd821202ae4d8829901561644058c2f11cfd02ae4d880ad0c621da437280ab14620cbc14c855905e239fc73e8597075e0ea41d88e771cf239ec25c8d1b020603f46b782e11b7902ae4d881d7015502b64d981d70f2e02ae14c80a985e238aa042d3e1053501ee6d580fd1be101ce0b394f680b3213489d400b8096013c863800b0fa5015e20283a320f900ee31e80e2805b12bc1f0401da6e6130a00dc4291e99001600e8df900f6006c72b803b003a37e4002801b1cae144401690cf033500b600e8df90036395c288802d1a2200140968057146611542278095082210a4213842d07c6394c72a8059069619c437383c31cba16648798bc100e62d3202bc01b1cae00ee1d88e5c805b006c72b803b07f23954202801d1bf200b40a18de30296358c055812d193203e40838db31cb23c5402b80852042396c7278e45083a12d4134875a807700ec00d8e57089e00746fc802d0296358c0838e590036395c1d880a9053e531a054c01b1cae00746fc802d0296358c0838e590762500a01dc01d1bf200b40a58d630036395c28881071cb100b600d8e57003a37e4002803b0336144472c8b0f020e00b46b1403b803a37e40b9803b1b65006e00280a9003a37e4056801b033102b600e80ad1bf1006e05880a9003600746fc818f017a1d2c95d8d63002603e40778db2817b3264002801d1bf2006c05480b1031e09547c5825122d102c600e8df9000a02a40cd80ad82e636cc00d803b81f200ea054c01b003a37e40a58d6301f236cc0b982d901e5021616c8e4680af059c727402d805a068201dcfbf1ac5006e00e8df9007605c46f180bd1b6603e46b180b11c9e02b4042805701ae04b40c58f290036390a01dc0bd00762c3a034c6f3084500ee0348e51015a02f46d98d11003a37e40028c9901f2358c01a8e4f01aa06640cf803b025a05342868de30c96396c058841701523ca472a8e43069e16ac13c82411002088206ac0691ca202f46d980f91ac600d406a840101b90356056801d1bf202f46d98c99000a01a472880f91ac6393c0b58d11033604b40a08ec51bc602c406a8e5b082e02a47948e551c8616ac13c824117810356021800523f6394c20a8f291c8609e400385771cbe395413b8f33213502f60348e51003a37e464c8f7d1ac6041c05e8e591cba12ac0b980ef004e004c07986331db6151c1bf40bd803a37e47be8d6300d239440838e59075e3972056c01d1bf202b403d40b9a19611ca056d169015a01a47288e45017239541a79401006e0ebc2a581d706fa482487d40b9815a04b468880691ca2391484d86750bca500c3798e5f075e152c16a85931ca615647cc40ad80d2394472e80ad075e02e46d980f91ac61c842a5916881730ebc7bd84631ac502b672c8b0f020e358c05a80d480f7396458781071efa358a034cd1107e20d8421d801d1bf201a4056808700f63d82056c01d1bf2015c1f880b9044e408c33d870b087e13ec52d801d1bf20cd411390230ce2393c02b8c99015a09bc120864a815b393c021867d02d6059c05640b9803a37e472780570086001405c812d1fe619c4373829b1f2a098c13c827d0cfa045c7218e5f02d6059c72d859b1b66378c72a80bd085e423205cc01d1bf2393c02b83f10086001405c87070e0a1bf414d826304f209f433e81171c86397c0b581671cb6166c6d98de30fc2395205cc43f09f629fa03dce4f009a013c02894a51bc6390c20482f7103d01a66888e4500f61bac7228d1100d201ee1f886750dfe016c8d885e5044e08ac70e8e5f1c8606bc6f78281043e39542cc950680d339141f8801d1bf21bcca009169040201a46b1807b1ca63df458783a90bca2c4472f407b868a077a034c01d1bf2326408380f91cb236cc0348e530752057c7bf802701823b9c1cc4069868a0da429d91e91efd015e20c84171cbe204c72d401d803a05fc0848e59027a040c6b18cf500ae01a406b812d0126378c72d80b502fe4fdc72880f1247e0b6ca0e862124c6363425484ab1a22) (ReplayFast.packedGroup 6 0x75c0428e24833302045a3414f888e06e414f93c3245606643248b91003a053c0c98a9d078d066614f81dd03724f0c19982e7088e1924251922b09e2191c5c88a63003a06645e6809903e639841e38f0b05c616b4007429f888e06e432383570c922e4453184fb0b220b4c16a82df06c20b846c88d891b06105417891bf066644f48828d731b0e353c14f82eb014a176a175c3e307fa363c024832a85c33f945af910f22310b7e22388d485a7191c32483171d8a02a214fc4f10b22111c0dc864714c6218c16f8a5c8373298c0dc829f05a63ebc2c888630ca60b7e28680f717c60bb207bcdd31c2603dc6c142d585da27f46c142d385a613c432942d3888e19145c881b9053e298c16986450b22003466182f1032e040c64142d3812e164466182f105da441489e850d15410a7e223851309e2164452e41b9888e182c41084a327863f7c1ab8faf0d16172443182d30c1240a41d9835306e60a7c0dc81d705a10b4e7ef85c903ae182c22384a30d163ebc43193c3003a52d49ad899f05a3219c162cae115610aee2d785e2856b46a46b042b384fa3c2a154c28d26dd0a9e0ff8004853f182c2c68fdf0c120e042e0853883e3187c9e741a7862e069a0aec5270b0e2b8c69680bd0aa6057442d81f0851347b4878936a850f1af43b09101056d09ee05e8d6c82bf1884188910508be4b7c0c88eb102bd09e686a80e284eb149c0ae426f803a000a069c0350eb2034c972854727e509a6040886517c5099e251937e84c7163413142658bfa3cc2089d491022503d622e80f484c74f4449c4181a3c6293a05fc0bf030109562998d16849b192477c424385664072104d43d208107e603f833a83bb128c769417d8b0e068205ec5870cce399c05e86c882e318743eb416d9f2a03ca0aec61f0b0e389c2a941558bb618da0a3c62d0ebe1d9435881458cd20506753838d26b904e61b690ea826f07ec06a40c39f22030a092d2ed0be5047e75894888227044c3ab401d92de13b490690930039007e2a880a8803b007445c8138803b007ca238209003a0ec42ca401d823e0bac09c801f288e04dc092820909da050404884ab0756178c00e8ee902fa046c0b48d82828304e400f94470f0a044408f82eb280504e62768654826f13b4213842d0575049606b801f0412511c27690710bfe17d430e84c1118e109c0a38dc32462049493183da824b047c2df81a70151007e00f81250282231c2ff9070824b035c00fd093003d01e65c48af9136a24d451c401f803e047c3c284ed241a194c32a85ff0b9a130446383bd211a05c40a285db0b3a01e4092843b01f601c409b859128bd04de48e8d411055049690682e880f313b432985ff098232a427686550ca617fc2608433026e098c08f88c702e21e142ed80fb0b3a42341de85cd241a13ec2578199024a0bac096812100f2349474d8e951d1a2a6420a815515ca04e41c1407989f605746e68d031b8a105c021816f00f1057627d815d1d2638446918417027224741c18ae482bb05b4210848911564eda0a2c4ed0ca617fc32a84c1086632a4906801f028a047c04080a10bc60bac3fc83d701c616440ae41699fca01dc88c415d83ee0ed4a409168828b027c27686530caa17fc13e84c1086604da00fc11f09da007c04f81450caa09f47578b07026d05168058654803f13b446984ed003e1952092c1431435007e3c284ed0866476409287c10bc6169c09b80a10132483400e84ed0ff216642e6811f09f612bc175801f184200e40fc8005028a0574113855d1cca300420b816f09ce271c36d8d1304ce39a20a2cd371b0205b40a2415d96ca534a0a2c0011afa35ac6b78d81082e08ac4e3401f823e0bac00f8fe5136635ba00fc52904ae120c0028fe5003d04de276888320ba231a092c11f010202440928eaf03310496219808120e217fc46384ed241a1774141809123b217341de812507b64c340138017028a04dc8fc4145821a047c07d807102fe2534175916901f607040b485250b3e1cec39f86bd0dca051451b8f4715ed05167b684d713b504de3648846824b047c45281450331047e3c284ed02ba4414092811f048606540c78137032e0fac04b920d0ca619541de85dd04fa0a042ff88c7204a206c0128013004e01b41ed824d0a2612ac7a1848d03ba27f446f8fd700fa27ec82589f8849b047c2768243032a05740c783eb0f0a19540cb80970bba194c2ff88c71036009c1ed85f504fa16749068511088e0fdc8ce8eb3233d090e276865509da4834121833f220a0bb2121d447024a09f469c411f824a13b40ae80950106024c1219447084e110c216811f07d5090e04984ed02ba065412183ea824b13b482e84c1024a090e2198654824b13b41218255062604943ee81a684871e1427687f7049a046c12142558f5e3f0a092c4ed02ba093482e84c106260f6c013812510360be4277424d862613b446384c5106a17e42358ebb08664c3c1ed424383ca10ac414423f826e3ef428d4237839a30ea110c625061e235a10ec85f05e21b8a109c1d126fd064696f82ab237203040c842078b0e131a0efc0e510c9074e16c88dd281107462518002838b4f4400141c390be01f20d9c447091506c60bf9174834b3f1c19e41a199ba18744108ddb0c16149c78581a1111606949a08e271dee0b2c70741a5a0861b2423783950ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x120471280cd2a12144a000ced31e2e023c9e8860b000201b403780cd073a1114289406f9da600a40d2406d83ee02543fa4001832e065476983371e2e005404793d100620004946806f01761202000d3d11da63c5c0008181066e00540478481006200a4a4083b300af143c9064001832a3b4c19b8f17002a023c9e880311fce075c000816d1ab6534c0918b5f0c3602aa000c1d70002356c09180e7020e36b2000c99701ce03cc000806d1a6a124c117897e8063053c78b8ed30006023c5678333114a053c76980571e2e0054001808f159e0cdc3d280f100624f4402e4031820a00c4502414f829e035a018c0e7006236a20a7cf170006023c3d280f100ae0c540d98195092e2294082ca4312f503cea6981cb2231015e3058fc31e2e3b4c00a8003011e182c078810500ae053c9e8922b2786111c19981971f5e05b40798ca91ffa005c1b5889481e7035c0798d5a829f053c02b8105000603c478b8015011e035c0b684631ab505b60e682d709b22f5a0a7c05700063b840a785130a3610d47fb81971fc6160a0a7ced300ae000c0788f17011e45b47f6861f0eb218ec7d381a480af000c08281b3032a1bbc78383150c16053c30f84ad0f023b1402b81792892203a0a7c59322e1041678b8003020a023e7e3808e820b3b4c00180f10b8a098c00a820712ca3c5c3059015143a1202078c60b03ae410c2e28ec51da63e3478b80f1114a0ccc56740ff9a7647ac12c40f3a232048c9d08f5681cb182c30e8356819b10d47fe858b0e99023e723851680db075c69e8d5d01ce265a018c28d12f5005600a861f0c76162c09d40159e2e3b4c0cc806d002a47a407891e30e8600c45678337052d00c60188f17033201b400a81c1011e079c8f480f123c61d0c56a8d64811f282c1688cf9159500c6018829e802b066406b8f171da6066400a8031011e0cdc19980e511fe292407980cd14a503ce47f800100aa0ad44c040e59e2e3b4c0cc8015006201b47af808f01ca0ccc079896115962f44065888500021afc02a8735058e2782079c0f3270e2452079c51f019633da072c96314ce2b345e98c27019607340008d2f1ab2015416189e303023542047cf17033201b47af808f12c6299c61380cb039a0b52047c031011e053c524408f9e2e066400a806d1ebe023c16880cb270e2582047c2d501ca07340c08acb03ce35246b280ff1a6101b69bf813a806304ec018858d04ca18ea018c0310f4a075a018c7a51e2e0054018806d02da0b7a036cf17002a00c4036870f1f8e0412036cf17002a0b7c018cea903ea478c8f58181004a03c404789e3037a260200ac13b03323c5c07980311d5207d48f181f723d60054040806f1f9201b2079c58d0c76100c2fe8f311bc2171c9fe8f3f1c0a4a32018c1991e2e00c43a181d723d203c43d28c1f159d00c60cc803101e60b7e0cc8ed301ae06961758ace81e73c5c07880f3002601fc3d2806c8063066478b803101e20694009831300e900c60cc82df1c5200c4a45835885bf3b4c09d819905be0b84175c33705890b8616f8ace834b03c40d2801329150b7e3ac876a856b0ad475481f503ee06047e280151bf90a5e08382968247048c48980cf11e50416082871885ab351c6ae80ff1a5d0b4650580cb12290b1e44e90d3272a30a2082cab1020a0ad2160cf951f3506ce0ca93c2833306640d982c103e2299a160c1b303320b048b8858b15ce0a7a160c1991e2e0b0431d861f159a278c14689710d7e19a42f5843b1e0e000a160c1b303323c5c2c6858b184e039456689e3054625c499586bf18561cac3bc854517a60d945fa429f97a6135c5fa41b3a2e206cc00140e5839a03920d9c3151fbe06cc0ca8f07095a1bbc3c083150b8a015c2c9817915c6203a0d9c003032a114438f4199827606cc78b819922e216340de85d515961bec70b820505420a948618a8a837b26449c389e083734c9c16341b3a2e204ec2c68a651e2e282c1848981033306f4001414f89ae294a07bd1e91eb903960e489e081331894187918f211244140bc87c70ca1021e001801d0e8a026492584cd0996021c07b8bc50072039430681c10c26291c3f4862d155e1d7c78c87391e8e0adc58485f10622197432540f78132000c24686291be63acc2e28371249206ca04cd24b0006026423a84cb1e42428a04cc09928a24b22072c2c117dd026604c80e50c2618b43af872728ae4ac2072ca5328a6273a04ccbbf0c4a000c6fd8087295e02641b090a30c26294ca3a9220813314d403585c922ca039432983cf29da143c893408784de12644af895080bb017430e859100ba187431285f505da0b5420094af01510176329814f088e13c407b851b14ba16440ee8087010202640cb82e7055a0abc5a385c11a5201744084087829e111c27880f70a3629742c881dd23ca298c2fd8605001e00741e78199010e10242038fc107661f240eb8ffd002e4aeca2488150589021e0a78605088e13c4531801d079e03dc28d8a5d033240442c881dd23ca0dac1b981b90b92021c0eb85fb0c0a003c16841b98bf6192c5c8833310120b9a0cccca90aee0ecc1fd906d0d0903de531814f0bf6181400784a30a1a164407b82f105da3f0c36b81990e3a43742e08bbd10c906660a784a30bf6298c302800f0b2203dc0cc81b8810f021c5a341b98bf60bc417682cb1f86) (ReplayFast.packedGroup 6 0x16dc021840f212a00d40ce8f43075e473c00f404382a201840a483fd012e031c10b80508083011409180410ebe18b43088b4910f5010636680450092010c02088710256208c4838047038e2232023c041009221c406180428083012402180450246132c02080f504de011c45840f589961b3402288770fc647fc26c881d079a1e32061c0450246011e08f88730119010626580430d9a0114020860d0a52030c138921d008d030e29d80450fc621dc8ff8112808f071c061811e808704f407a81c1008607dc0a740438d62041402180470f7e0a2c118413d8d620414021813d02da43dc3df416d827a1ac4082804321ee053e3dd87a909961f0c366804523fe13643d8845d0eed03d63668123007207dc07a413d8d620414021804720b61f2a024c4d703ce000a022c045009221fc26b8892809304f40248122808b04f409180450093053c82640458246041419280fb008a01240b688c9003a07d445d875f0e26229c0d9910482db048c09e87ef28a61f3c0b684d50f4505b6091813d064204120a7c73b0ec206f209ec13d10f607d43af86cd0246011c0b68575029d05b60b6860d027a21ec0fa875f0d62048c0828043008e416c2ba87cf0ff6418a0b6c13d10f6048c0238575119d050e155820b06163ac456340958a4e183431280950bc207bc55e92510b12307209ec1f50ebe1ac40828043008e416c0b68143027a1f3a0b6c13d0fdd050e3668123020a0c9407d91ff027a224c41984cb09b2453445d81210f4504f639c831d20c9041609181050c5a048c308887b020a04f4318944b010d04f609186150c26202a095d1ff0fcd047e36681b9025647fc08f412b8d9a208c8ff81b8823f132c41341058ebe1b340958123020a01f408f814321aa089c3fd8313119e1fcc8ff882d042a04f20a1c739008e4cc4832831d10f5047e091807d0ebe1b3410787cb0f5a047c01c80f58f521efc8ff84d909961ec43bb80f50f85047e3af8f1903824a6c3d441058ebe1ce4095811f209a04140b6885f28e2050a0b6c75f02da1b348ff882300061b348ff84cb033105b63f384cb04de1fb2082c12b023e0414a288122829f1fbc8ff8832823f1d7c0b686b10086011c0a7811f0422419c3d442118ebe053c99087ee823f1d7c0b686cd23fe047a107c75f03ef1ac4021804720cd047e3b28669023e44f42e6936b21aa1ec208fc60d00820c34155911b2526217c89e8625220a4c442e6919b26d6149c3e78453023d053e39c814e82db1ce436687f323fe20b442f88cf029f47c4832412b829e083c3af86cd03ee04ac23d816d1091083e091862d0c2621120fbc7db0ffe048c3ec80cf107d07d609181bd810e18c20dcc7ed09961f9a0d9c4dd096d048e13781230366133c26c888683671e6c2658790822720740898878829f1e1c26c883e8247048c001814f003a22f20a7c14f0247048c00141a58c42230a0b6c4cb107d050e44984cb117504ae40c91ff0fb5048e0228049008e048c18b8fdf025609240d28de5028637fc0b681091ce506966d0860b295e0632095c60b1b4252bc09586d3031b007499a412b8086012409583171fbe0914685824104023472095c3171b423f7c1228241008a010c0958d0902ae34140c6921503f6341a0c6c193031a083c2bb8857034904ae6d0860b295e04ac090936d26d206960b685128257368400e812a82db128c108412ba49a49a4095412382da048a0a5c14b14f906060e4903a824706041888123034a1f9a091c123099600743f64123819e132c0918199803a209a0c0cfdf046a06040d284d7019e048c3d8881d114a06620d2c045008e1efc41181c91e2106660218047019e08e4091882c83033f7c3058043008e06040bf819909ae06cc4528509109e06943e541b38086011c41d87bb034b416c9388f6c83333f7c11a81f50f7d060611a81990f7e060443884cd110e04840de9383111a16fc767419985e6135c2658199114a14240d9416d800605b43058015094606e40fb82110f7e1ea406784cb02461ec426b87bb0a120692108c60b295e216426b885483ef000c0b681f70372098c3d284d70421098e26c8776842313643c641f7800605b40dc87bf0f22136c3d288708373010c02381b90fce07dc3c880cb0472048c4468823061a229426d887083ef06e43f383151fbe07d60c0887103cf133400e8886837b01140218047039e08e478880c90cfe208a0c0c5c1114a224c0c0888c8373182c26c81b9046a3b143bd41b989b2010c02380cf0472033c265812309ae06943c187a10f1a0c3445241a5862a06540d2882d03673f6445841a5832a0c544528199903a3f6443b41818086011c826907723ed05b6001801d117a053e2658896824741d48ff41058ef613643f340678c5202a2028c5c1080e103c033805081e714ec05440f194be124c53540cd905e21f418340bb9f060982028c051042102ae1af8808811f062c38f406f98ca192a036cc05204500c60d68570802b0054001401b819a3fda00ac001002a065418a803108a20cf200ac031063e00060008267002a075c1899273049e0cf200ac01b002a3c5c769808f27a245c431a806f09020cc40dc806c80df3c5c50e406d8002146c22685171da613cc6d780848037000428d844d0062006c8b8400184ce00040ca8ed3066e3c5c00a808f27a21d6460c874303ea)) (q (ReplayFast.packedGroup 6 0x25f40d187c10326060a000c0030002007c13c83130012170c86a805121ae2392028cf2100fa0f54028400981164354790800925862c9a004cf21054a18b4a28875f1e320adc0e08089001213aa045d0d528a230e2000c0010116001c7ac807d09d60c4c45287988117528c022808b0c4a01f431190d5186e2b4c6fa8c388117022c4df8f9a81771a9c252408ba94601143298651087217341428829173a4a9c50a406b807e01ac0008baf00064efc0048a06808b011408c406b80022ebc01f80b3019a170c45f808b23d200a40018a07277e0b4c25f844700d6076c29b80bb12fa1d8c7b040cd940e02dc9df40b3800200fc00f8c41011630ec0598b6f052247449d0923d0b9e1cb437286a50d8645d47a58161023d02ce000801f046e022e2e3860d1d92281a01fc01f000200fc04580b3175e2dbc068813f019a04f462089ef00e2173c0a48205024503360a385890c6e01c4862821d0199051e2948f31277d04fe4f78b6f051e173409e81470d1e3c6435881c925360af411d8ad7027e082c4b5412380e23104091852502a21ce42cf83bd1bda253c10580cc82a31a3c4f74149a6621cfc35b934a828f000c8ec8ded277d04f692493be824730d42a192ee81a3000405440b3807e02cc00f800101a207241f787e90b9a44f455240d1815204f406880390d92048c79085630a024baa091c039038218b450a875f0b9a1ac411982051c9a44f407d40d1839249243f485d7142a03442e6913d152d03ce10292d881a304cc31640b3807e007c4dd89ad016627a409e80d1249227ac94f87e50ebe1da44f68f190dca04548ba81c102060af2068c9c90072134c0e085630fd228548f88992816700fc00080f28117000400f808b015202cc0918039022a04f492480d113da1f944f540d1839203440a44123816627bc5948b6f051e07246738c410a522d9c9df40b3838202cc4f78b2916de3d1c14786bf19ce1ad43348141188102ce0e0812313463d1c3618769135a04f4059862c824707040918af30292051c3098b2082932bcc14780fb0c4a14042b189dc8247070414680d19e8e1afc33486b519ce08ec02985eb087627940688b6d169616fc45a40d19e8e3c6436f86c30ed23db428280d0811726ec0458afe816714042b1408b803e00045d78b8f01162eac18e83ee81171844045403f803e000401f8baf01662bfc091893b09b22e3a091c2a501c62d045c0803903820adc36184d30ed203462b1862c8167038c3068001175e0c3432585c50b7e00e43b3814b0a8500fe0598123029200fc0a88159168203420acc08903821fa44d341519e4218b40b2875f16823c6404481c11e8e1fa4546403f82460524186803f114a02240e0814b0fd224420a5c30d100e07940ca823d26a2102a01fc123029203445a08543069a02242df8529050a3e547ce90df02b217340b383ef13ce272424e803e81a303440e487e911f503464c988e90fb203444e841498c1a04ac89e85cd024605241f789a2829335140018f210c5a1d7c78c8f47038200e408a80c324ae37b2091c60d13de048c89e85cd025616cc594412b800e23d412f412393de0a340668071169231046768b2905da2cfa059c0b313de30ec14686fb040a33a4350941703c2048c56b8b77274231042ec8c091079048e37d820522362ca415289351c2e3104a258070816702cc47086ba816727a40e483ef0fd2173489e8ad2803f000400f8a3e80bf2d2407d401fa59202cc53a805f145a158c31687690dca06c402f800314ea048c48084470ac618b4516897d0152260c2e2801f0f29048e516829109aa158c31687690dca1ba202fca752592000c790862d0ebe2984393849900be240426c8a5480bf2d040048a6f0dea260c03e8bfb28961fba000c0e10002017c0a48a2c80bf084c1488a5500be162c09584d714962b9c506405f8c3a048a000c0e10c3a0004192814b02a2017c5fe858d27e105460a58291064a187430584d1042630bc4108c1b092613ac5e294af0532075c0c089e882970a44192853b039a01449da85450006135c26c923d25060d849e884a303ba2f6c45b8969187a0b9c02e8d290296077a0a4c1d100290006070800327a2128c000826716d62d4c5b480cf155903860a4832502a20b9c0704151971e13445d380e302fa052451f8b8f1e16173414880e302a22bfc0afc1a5033e14a40af4151854a22bc8f7414981c62cf40ae8bab0292053e89e82e503a5052659e80e3154a28fc2ea90d51375038655280e30c7a2eac50e80e0827b0a3414889ac82574ed437a41239042000a08fc2031e8e06ac13983230d3607a2089c113045a08bc6554113990e08ac6444105a706035a07ac59116ce1652066cad70baa27ba063c1c1022d030e5b3803880bf000c31088210b1a2954028cbfd00a22c5415281cd1e8e000c35f86c30e561da42a085ed0c5a300c02f8b8e80a32ff40289451180501465fe81cd171e014455d82a30006017e9e88d9f17fd01460e683c516a6000c9e88bff210a33e4081880d0e59001e6fd913d220a3514312830d2236217c1559311000e07e46a1404998ce040462d40478252049c00980cc808b0c542348043842a47e45da805f060e05e42ed40358fde29444858a75144634544c4401f8c4a17d476280fb0c3a0bbca5792310bfa14644cd851b172219342788e4706a2) (ReplayFast.packedGroup 6 0x2dc2f8852516b601d43af8f19145202545ab8559250a045a061c09516ae03060018267167102de06a8a150ab6029c03a875f1e3228a40fd8f4715e221cc187842516b5025628f8a29012a2d743088fb6812b4dc40538559051202540b889aa814f02dc59c405f952a28a415180b700be2d6431480a680bf030402f8b5c818303045ab8b4916b628a49d08a948183161c30f93f0816f03045ae80b70b1a4eaa060c0b701f604540e08a950fd228a205bc0b716ba2d5c54a86150c5a1d74001801d1452119c15186630a3e017c5ac40b7816e07145ac40b796ae2a549c38a28814f385c5ab855916ba165494f875f1e320adc0e08b1323be14745ad85cf026e1f9204aca2921322bc2045c4eb0cb22d82015c6270056002c113860d0a4e0aac3048095028609bc985944b043d002e03980a70016222c313802b01ba18a4178808a814f01cc0158a1908f608a2045c123027901ce045802b8016029c03a875f1e32030401580870a92201c7a381c1007202dc0e48d328057029c03a875f1e3201cc7a381c90182030c138800b168200ac7f883410f6500ae06185c50a4e029c03a875f1e3201cc7a381c10aaa2484060800b04e2000c1bb877111161834313802b15a21602015c6270c1206ec0df8881005603145638ce30d3e3c02039c0c3018209c40018073003a2842039c0730392029a039c0a70182030c138807500e6032c4d0407380ea1d7c78c8072819704cc5a08af08187030c05380750ebe3c6401c81c11e8e01cc58440c3814e01d43af8f19007207047a3800b09ae2bea060c0a700ea1d7c78c80c1007207047a3849b09ae417a060c0a70182033c2e2860d00ea1d9433480c3019607244738eeb125a0a4418e85e8819701d43af8f1901961b72067c4d90996000c067801d0f39033e26c8003019e132c074801d19ba22946fd8ae319c60c64407806328961a32074c5c50a4e03040e085551242029c1bb800b0ee2183403a875f0d9a213486a893b0c4e220423681ed037e08140dd905107a2043485c84c4819f132c26c826f1249030e1379492818309bc05380750ebe3c647a394928017002c06085270186162492480a70c4e033c155909101ba1b24821846f01d20c14090892a81d3029c00585270186189c92485890182033c06e831112550376155885f061a0492067c0750ebe3c640e08f4701ba127c06740dd9e8e2bc426b8aee819f01d43af8f190382410c15b8f5d0bde49e40e08f47057a3e140018923062a06544b9914917c9002e005862921aa0bc2060c00b064a205a053c00300ea1d94334801d169247d488285cd0bce10ec05385c517220f1c67180611419029e00e92c880eb01d43188b49010d01d631686310c223752039c0cf0579016694d80dd09962a22026c1c107de0a1c2e686b301e50106155951525da0b3c188913d17c6441475885790ae500d609392bd008d006602086908017162492485270c1a189c039805904aa50d405380190c7a3c242bf86d927fa0db43248e2d00161ff4404884d018a4fcc126846d060a360c03a83df006a508c47840198b1201640398019009a0eac2208641018222b424988988183162402c801900e601341ba836d0a4e095430686270ffa03a4426404d8a4e50d46df854f1c0e19246ed8e7f03361dcc4d940198b1201640538e9704aa00641dc804d0769029e09c8059803215e416c401980e6162492485270c4e15f48e9801903de016493e80a7074a0e7c32093411b7e381c9548e2d21da475c50040598722149c2c4857d249218342df949120de059c02c886f1d99029e2c48e9d0722149c2be924924fa03041d080a68183162474c92490a4e36fc7488e2d07ca475c31e8bec814f149c2c4857d0c1a19041dd837511b601643fe80c127e6121a039c13f028e173429380c30b12095474b80a71d3e04e402683b5087646d2026c5890756153474e804d1d3210cc4dc404d882a16242ac8e8906961bc437986fd0ce6052415581531f2e01347388e8f00e637a20a4c5890a4e1834313909101d21ff4707804b095e349c1e08d8500aa426a09cc5890a4e50d40f782550c1a189c2df94911dd2059c09c80590ffa03a606093f31ba603e46c140a78b12149ca1a81ef1d2e0954924860d0c4e0afc2468087076e0ee42df949106da0dd40a980590ffa220405380c1018a2acc6e98de901d23a620a3c589027e17343138579000a051c04385bf2922054c16d41478c621d943348f24827f149c2c492490a76189c750857d23a600641c98391027e3a7420c81471d3e0e846df8ee91d2238b41ed91d7299a3a620a3c60d091a021c1dd85bf292241bc1ba815311023b3209fc3a5073e3a7c7748086827b189c2d141238ad644f2079c0f30c6d03fe8f180fe823f00547314119937e0b02066d2811f3501ae06b805c807f3abc0a54001807e01ac00080cd0005037694d89f0819b007c790808b019a3abc068825303823c84316875f1e323d1c49284db161503463068115018600e430285fd0a5637b492f9516819b2bfc152862d1e3a1d7c0648f190d9a0adc0e0803901ba2522045c5c70ba5002611080fa800300fc0358001003e038c001945100110146040808310090026004805117b2135c5fe4051964e2da45fe8c1b09b212441c78966801322cc1878bc50b92192c22385fb0bea2ff498884d912ce))) (q (q (ReplayFast.packedGroup 6 0x2742004c01d0f3200242e180771bf60074003862900b2437443280810896018c2078f93069e008c30680730a522f240f98c2305e23b6a011c00921ba01dc43286291692008c225851b00d612aa011c01d00ee002486e88650896018c02c85c3081e37ec0408f93069e194432985b10b5a2d2404187cd04ba02ec3238037001e20247114009810e001c00e80770c520024039879902ea007412980d0801300743cc800900ee172401180a700d5002600480770b92008c0538dfb000e18a402c80b70182020c05740c18b9200742f180971b16193a05bc6290012001c04080af8956368a004c0770b92008c0538009003a016470a8dfb0c521614223844b0ca6163c1e794072925008e01184471721029e66e8ae30b9237ec00e8ce3101e018c81c8f928013001c314800880ef029c03b801d09d5029e00e8ad9010a2d2408b81c1003a1fa45064095978a135c26581cf1391023e045800280b3000c02c808b803a132c0004085800e03ea02cc61d0c4a188c045805900e2297c56285d513b501660018085003a18942fa800701f616fc047805922721e6202cc085011e00e40e08625000e03ec045800300be0074307862d0ebe1d943588f190cd20162047c08b000e000c042862500be03ec00e86230c1e17d4316875f0eca1ac478c8669012a33ac0638059811e3d1c02c409580060214003861d0c1e022c312805f01f6007404a81c101a218b43b486e50eca19a45b08f6d1d5a05fc21d8224812b18b43af87650d6219a404787e915b1023e0a0897e8117000c042801d0c4a188c30e8eaf0116001c07d805f022e0ba43cc88a504a6092c2ca8cf28117000c0428eaf003a18744ae40858006007430e86250c46021403892cd14be2b143c58c10810b022c04280030c4a001c07d80770bea069c00e860f000218b43af8f19099a4b249c58a0281170214001801d17890216312808d1be61894003808d01f6296455f805f0c1e18bc7b291890ebe1da436686e501162c640428bd6811704bc18d883712ae0ca44ea40858c02222201fc0150c3a21b431c93b0805748340158014805f075c0a6402b8a1a000a003c00721aa09bc003802b168200bc01f8165012a2c4a01fc08504de001c0158b41007e00bc314852d0a4e023c6a2913d0116289ca0480d10b2a05ca047c00704de00ac5a08164811700fc0454085800e00ac5a080d6805f1b2401f800700561714047860d04de2c0c0ea8377005e49da01fc00700562d041378629169200fc03a913d0ebe17745e48f190382410c85f8e3f05420adc506403f807e00ac003949116822464047826f0232224201fc007007e2d2408b403f800e14a4053402b811e001c306826f007200fc01580850b7e14a475b877f023a3b8c1118e4c810b000c137803f010a020c04981850f31029e047860d04de029a042c007000600fc0158039011e18341378651015e149c053402b800e000c1378d45227a00ac04280af944e07943cc4085807e09bc04780070c1a00e458182230109029e8218b0303c6438a01fc08f000e00e401f80a70a86117c31486530c1a04ac137834d1dda0a6a053c007011e1944329860d061a09bc053403f811e194432980070c1a0c34137803f014f090c0988e6c811f02bc04780a6815f02bc003808f0072000c311860d04de0c54403864b007e38c454f912521160792057c003011e0654053c26f0f3102660cb818f101e3e4c2bb8512811f001c5a0826f0c4a0592042c6c91c9900d632984390ca1001e0018629006a001c7ac407d9f2a023a003c035062a09bc3128d45220a44f40018781032a07940038dfb154220a405783151f2a02143d380611ede141a01ac0350182038c03e8003289601aa03ec0c1006a44f42ee8d4504de129422b80c303ad00d601a80a7006a01f4045c26f0e0500d603e803501c609bc3148a9f025203043128d45220a44f45a38a27010e1644035828101021294057928d0e860c4c09a8f69154101f6563807d09e6000a03ec6230ca201f418980990116314a04cd0d12196197c4c2408b8c4619442ef8ac704de07e427c407d84de021c04540478672431c3c4403584de0c3403e80470c462b8c56386510bb239b40bc8034808f01f418680e304de026473680af016e011c093889b004a087c02e8f40816f01f404c8e6d061a217204cc07d0386529413780af123224ca03ec26f018a188c05b88910ca2026406685cd00fa28ac54240c5861a1d54043830d0eaa09bc00080c50c02183c31290c300fa18ac102875f0e72132c6069331181d03165488b46814f09bc05340c3862637ec0fc809721a2197c86640c184de01f427540b799ba2b8c56394a503f23b5a053c07d12650256314802b01e9010605380b716ba010404a8b59018201cc5ab40c1945202dca288b5c816f02545ac81c51671010605b804116ae26ac04a8b59051a072c0db858b167102de0208b5713562d74a298a28808302545ac80a7008200ac5ae4041935602545ac80a7051a161c293860d19f6376c5148b5b19da2bc40208190812b02545ab80b701822d7205bc0c3135602dc51485cd012a2d5c2e78b5b0c6e14a42df80a70c4a1834420804d007208344a189210c12169489c935b0445030e05b8a290b9e2d6c04a8b570ab2029c4398af101862d7403a875f1e32031c7a340b781862d7430880c316ba) (ReplayFast.packedGroup 6 0x128200fc0110c1a182c6568cc30b2e0ec466082a70c8e1914011810700dd004600f80110c163acc2558cd4803f51dc008c01f0022013c010804b0e6e431a011c0331e9d007e2fa8867003e00d4015802318f600ec02640238c16001c011803d007e073407840238046007c305860d000e1e5c01c860b007e07349aa403f8c1a182c5f484d7182100f6305848d21c2128201cc4611c6e320401e80fd18ed00d6323947b285d00ae01a8038804b001c7f2401f804a035c323860b0c8a007c62e806f01fa0bb41678c5a803f1834305816901f2040c00f8c7e804b035c305802b004a12a42508c810206319a015c5f50bf6182c0c49094804b008c06b803f0a360ea428c866d0c1a182c322817b1f0e00e40128013206a0bc4023827d08723eb4414809b0aca02247f2802a808f18342fb85f50c16483a01fc0230c1a17dc2fa860b0762145c567817b02223b9201ec64722920dea01acc7f0c8e191401a810302ee01bc05a8104807331fc3238645006a040c3b6806e8047001c2fa85fb007202440498f67007a0cdc7da818b05ba008a01dcc7b0c160bb432381030076317c0bb80eb020900f601c860b0c8e19146418cc301fa0bb463c817701d64e0c06b8fe5001900e6305803d0072025c6618d4505d900f6305860d010201fc041809f013600fc14a803d008e1e5c63d804d8076040c3b68c5e808f191404482090c8e1914641810301fa00347bd8c78807f182c1788cc2807b1834865882903ad00ee306810301fa316c07b8c6c806b00d463940238c1a191c305864501ae008a01cc5f527c100d607e8c7e80571e5c62f402382d201ba00fc2cf18d5002e00f800b172a007c01c8002801700ac011800b04f6038a015c003003e00ac01a8b95007300742658baa806b00ec005402b80160b94001803d003e00ac4348b4301c600740af8bab160a2a9c4a08eaf13820a6449a8bb9099a21945c3844b00c2064c052402b81c6002c0018587003a068200fc5590046002c01580e321aa3f7c18a94bf003e17540a78038805700ac13780e31d5e16f2015c03504de00aa01ac035007b09bc5be401f91f21744267801d003d00d601a80e30016182c011864b007e011c5769105062224a426a84cf007a0382023c023126a50545a286bf0a521ad433492d91a3e4daa01fc00b0c4206d4a2a936a805700ac00040358046002c3058035131a281454980e30392192c01c8311150e24d4a0a8aab0d7e1ad40a24039921e007459b40358046002c305861d01c6192c15480350baa1edc4d480ad1e26270c085831f048e238a01ac00b0c16008c32580e30c3a1f7c51280ad1e261fbc50b8311063e23e412384cf000100ae26589b68047038c2e280390056002c32480e30b8a434c2df80230c520c7c01a801d01661ccc5d640359762150c49a8b008057038c2e2864921a626d47b184d3003a26f2011c02b0046170c2e48b8909ae2e5a011c02b006a008c07185bf1556270c2ea82a312e22ee435c86c5001604ec05e80e70c36404c13a40238056008c3f7402b80560bcc2cc80350016038c86a85c500f200fc5028003003a057400083bf148900fe00580e3007e24d44c6804702ba2702023c5250df20efc4de8043803a000201fd371001500ae2cc80350c92002c30580e321a617140158043008e4e447cd8f0b144e3d2401f4047950e285c4ce8af9123e01540ad40438b8a192486985990086150c5804043801618742cc944902ba2d1a01cca3909ae28ea01ac0350b8e038a01ac64900160b943108046804716fc071400b800e2e6400184cb003a2eba004c3110096010a003c0030012002c18b877d009a017c00386450bf60c5c3be80231bf63abc02c8651006a2d1c5f18281144e49ec07740078016002418b877d009a017c0118dfb1d5e016443180350016002418b877d003a01346fd803900a2001c3148097227a0a0c9ed405f9bf600745718cdd00722012026c009001602140d3800716923abc31482ef0b7100e600386290441008e4398dfb003a0144432400b80120074003805900160134790862d0ebe3c6402f802300c600e403389e92536023404a4067800e0074790862d28a61e545b44063803a01da011c007003a01340058f21004618b202fc01d152e1e544c94039803a021401c80071e4218b43b486e507ba268c4a989ac809b018c03384cb0016001c02f80590c5a1da43ca804d0dca254c4c740678016184c30a84cb1571018e0058085001200e4265800b000e016402f80670c26018c4ee89d480c7002c00e808d0c5a018c3af4067939e294ca298bf2807318342df91388017016432885cd00ea1d94334801d000e17a40058291015d002e039800900160c4403a801d000e0164a29879500824c5c26588a5010d002e00e8001000e01d403380730072013405382a50996276405b800b13ad02de03a875f0e72461425890fc815f4f5c02040a78ebe3c64a0a404d803a016450887950082132c579403980e6019c03a875f1e32002400e8629014e00e40e0804d1e8e2842053d49110ca020422580610f6a3d0c255408780ea001c43a8b6880e701d400e800700b201cc265807790a628b2039c059125e0102033c00700cd018e9648bc519d20b22004c059000e002432885cd00ea1d94334801d0116010403184cf26ba2742031d35d11cd008e02c805f0f2a)) (q (ReplayFast.packedGroup 6 0x5400e861d179a006c2b5804a80373b4c00f8f0b240e004400d861d05c6181401e82c4803f3c2c7699171002237ec00d861d002e481c0c9801f05c62ac415793f715c1007e78593910ad6007a00bd171002219b40054011a2e21874014801100be274a008c0290022005414c8ed305ce006c30e81f101ca3a0415782cb017e005c06c82c48053004400a82991da60b9c6fd801b0c3a013400581f1089a111400f8a1f06b1007e4cf81eb2221006e008801b03ad0046008801b84ce002a008c01f23d200a400e861d00223b640244011803e016c00d84f323d203bc0088ace8037004402d85168023015c01b805b003e45c40288029003600449504051840e099c526403780b6013400f803700b645c42a581db003a1874028404d8766002a00fc05b003e0134051809f0a35013600f82b300b6005414e401f809a187412b801f0ca6013e27983ce803f01341e5806522e23b4c00a808300fe020412b801d05ce013c0b88805003e11340329171009a095c040807f01063b4c00a82e7009e164c050861d1e16466c15d820d001e0154567404f809e187478585610ad6003ca33404f803a0ab42748b49229d007e03283cb01021ed4026801f1da6005417382570c3a018c862800b0766013c74082cd24c60b12032c61d0e46013430e850b0149018e9e8800a80bf15a4785404d809a016e251800a809b0f2c00a8ed3241a13cc278806b0102013467182e6809b0f2c90684f109e601ac04080630c3a0f3c3c7805f00b606340328eaf22e23b4c00a859300ce0e9c026806905cd019e0318eaf241a13cc30e805f22e2164c02d8ed3002a146c027804d05ce3efc16582c480bf018c18b83cb0c3a483427984f100d602041e78ed3002a017c84482e680bf018c0328eaf0796187490684f309e201ac04083cf0f1e019c30e93d119c6017a033c0630796187490684f309e201ac02d8eaf22e2164c3368fbf009a019c785406b8f92025c04e851a80c70f2c0314069815609a2031d20d09e613c400a8063013a025c30e91711da6002c2c682e703e2111c432913d0f7a0134033c2830589018e509851a803f047c6fd8015200245c400581f10b1a007c0318fbb1f0d018e12b90c501ae0b1202ac0db00aa203c28d400d801a44e202fc00d1189016e00681a680ab00340694053801a086a028c00d1605013e0068ac8809b0034431404b801a07ca024c00d0171011e0068fae807b003454d403b801a3b12007c00d001d00e60068cea806b00346d34033801a407a018c00d1ffd00ae0069062804700347754021801a192a00fd3d100d5006600694ae802310dc7f4400d8046008400c800d003e004430691e90ab2182c0ff8ca1194e32542cb80f718c2041c07c8ca318de0ebc1d48f87193a327c64d8ca5082a096c0b78d9a8023008c008860d0032007c010800d0c1632dc6558c97195a32ec2cb803119620ebc01540318ab2004430580311966096c37b866105da0afc897403180220ea4015ccb90022183408380f718c5008e00680110c1a182c01181d7035e3ddc1139035006e00cc0158cb718ae32c4631902307e232ec5b1800b1966041c1d48cb88057008c0d79035006600dc30681d7044e3ddc0108019001a182c0ff8ca118aa32746308ca720460fc42cb8b63193e041c2f285690752335a011c019003d008600c80110c1a182c2c8803480330044306860b003216448628cbb0042004430686470c8a06b401c401980460064015800d0c1a075c018856b004100c630681d70075008e015800d0ade15e466885e519b10066015800d0032332c666856b0bca333a00cc02b001a00642b5800b076a008c0104019844e00ac2ac800d0c1a00f400c80471992096c37886732046080462c80311925011e2f2802a8033182c6698cc704d6006465f82ed059e33140b58c74807b008c01dc03b0402323201dc5e50402324a015c559001a00443238645197632dc2b7856b196632f401d803d18ae011c12c8d3b195a0b3c6578c7104ee05ac00c8665005632c2023c011001a32ec2b78cb3196e00ec644860d0c1600fe0038796807b004465d8cb700763224005860d0c8e182c322805304c202a43cb808907c62e4420783af197200f4089827f0006026419e403d80b619d424c806880770044306860b004600c40eb8cb118ae089c036402b988e32d2011c0371e9d007e008801f0076322200fc011040207f464b400d803e00440068023076200aa011c01f28ee330c00886470c163e04305810e801b007c006860d0c16061c648401f801a007c0118c8e807707fc64240238022322430581ff190a040464582ed059e31b200fc0230022007c1008cb2803f002c008801f075a00aa00fc01f0046002c01d8011076e00f41008cb0807b15640088201195e07f46568c970ad632f40848c7d04ee004400c816b020e31c463180b501d900ee00882011971008e00680230c1a182c1d385968057080465d40238022008465d401f8022007c65d800d00430804648401f8c1a182c2c8400d803e00443238645004232ec015800d01f231e401180110c1a191c32281ad059e34ec01ccd9903ad00d60118cba8057004465d860d25ea008e0ff8ca68043002c30683b123d200847ae80df01f20122010c60b0c1a007c2c891e92196002c1d880110c8e0bc40108f7f067900863058c77047e) (q (ReplayFast.packedGroup 5 0x3c00140018002023c025400180060004045805a8003000c00280430036132c00c805d000e00045a0801f032a0c541a480530015000602184cb000a006c00c80010152010402c8653000a0064003805d00b213cc00484ab127e02042798047051e00f402e8059009e05540148061016239ac024827d2279002627984f10b8a0064021844706e237b478f8009009e025c01685dd0c6d002e015805e800f00e40184001800a12342508eb30926438400d817f088e065400c8041008e3db436f8f190016001c00081cf1e8e00f2005c5c500663d0a002c003002a010a000c00300020c44002800d002602a45a4800a800b00ec002400d8002170401840098d92009a002c0a900030c44010803500120c448c780010c4a0aac0118017000e0014290865d0ca21ce42e68747099a4d7c0264009806a00bc0048205002e001c0028521003a17342d0873b001a0004266805503b20142006c017000e00142908009040a17342d0873b0d7a007418883050542008412482b880130c441838001002e001c002801d001a172426693a100a9001600b8227062204b401485c3090a00444398215001203fc2c890cb008a0ba40028e711a4e09b40d48edc802f0c448694015899a132c02b400b802e00940038063007e16440eb8cf9006e0a3448d8015001500be02c8650802b00547ca8025007e00bc6af83370eda2d4200bc0170035017e02c84f11552025a012c05f001e009202fc0c9032a4cfc02f809b0e3d017e0ca8315002e0cf414d803b00b25122000c1210001014e00b807c804752c4229401d861e008c02984cd04de000200dc003003a017a003c007003500be003802e80c7001c0384061800e290202fc007140d0176003889880b7001c5fc4057800e2f2a02ac007156d014e0038a5080a3001c5ea404d800e2d3a025c00714bd01260038ac4808f001c4ed403d800e2c7a01bc007131100c600382b125fe006a015c01d0042449403085ca8053000c003801d27a9009e2e2836f02c5008e2e48020803f0c540234017a1aa079401382950526065418a802304a2055c014933f1fc2093c00a8019139600c4015801727ee141c8408bdd003e2d42018d33f1fc206549fb807b003e3822015c027002a0bb2014c78102360f4c35584bb0fed00562518014804f0c540ca833d004e094401d4027801e006418a819500a602241bc878102ae08647f085970c7e03bc5ee401f8382022400d81cd290d006e13780010996304200bc4710055004e2e5802080230024380400f80b6047c7699171002237ec30e8f0b002e1db4077800f017e004c01385470ac200c402e8380802f005c00f8f0b22e2) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31521 : (runProg 6 (evenMask 217) (s31521,get4 s31521 0) p31521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h4 h12 h20 h28 h30 h46 h52 h56 h64 h68 h76 h84 h90 h95 h106 h107 h120 h127 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31521 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4322 u36 36),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 (R u4 Z982 4) 20),Z5308,(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨Z1962,(R Z5764 u106 106),Z1962,Z1962⟩,⟨(R u121 Z2957 121),(R Z7434 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4546,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5406 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,Z6334,Z2198,Z2198⟩,⟨Z3385,(R Z7716 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4944 u90 90),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1490,(R Z5525 u36 36),Z1490,Z1490⟩,⟨(R u46 Z2465 46),Z6906,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3668⟩,⟨⟨(R u12 Z770 12),(R (R Z5199 u90 90) u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1763 u106 106),(R Z5655 u36 36),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,(R Z7134 u28 28),Z2663,Z2663⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4382 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1073,(R Z5335 u90 90),Z1073,Z1073⟩,⟨(R u7 Z1995 7),(R Z5794 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),Z7497,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4598 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R (R Z5444 u36 36) u106 106),Z1235,Z1235⟩,⟨(R u12 Z2261 12),Z6430,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3509,(R (R Z7768 u28 28) u52 52),Z3509,Z3509⟩⟩,⟨⟨Z635,Z4968,Z635,Z635⟩,⟨(R Z1578 u63 63),(R Z5551 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2512 57),(R Z6990 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨(R Z810 u76 76),(R Z5225 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1846,(R (R Z5675 u36 36) u107 107),Z1846,Z1846⟩,⟨(R (R Z2741 u54 54) u61 61),Z7198,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4099⟩⟩,⟨⟨⟨Z194,(R Z4432 u106 106),Z194,Z194⟩,⟨Z1106,(R (R Z5356 u36 36) u90 90),Z1106,Z1106⟩,⟨Z2057,Z5833,Z2057,Z2057⟩,⟨Z3121,(R Z7562 u52 52),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z428 65),Z4650,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,(R Z5468 u106 106),Z1353,Z1353⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6554 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3569⟩,⟨⟨Z679,(R Z4997 u36 36),Z679,Z679⟩,⟨(R Z1658 u128 128),(R Z5592 u36 36),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7052,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨Z864,(R Z5253 u36 36),Z864,Z864⟩,⟨Z1893,(R Z5709 u106 106),Z1893,Z1893⟩,⟨(R u126 Z2806 126),Z7244,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4222⟩⟩,⟨⟨⟨Z288,(R Z4486 u36 36),Z288,Z288⟩,⟨Z1128,(R (R Z5382 u90 90) u107 107),Z1128,Z1128⟩,⟨(R u57 Z2093 57),Z6118,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3326,(R (R Z7603 u52 52) u95 95),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z497 12),Z4923,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1392 u95 95),Z5494,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2408,Z6887,Z2408,Z2408⟩,Z3616⟩,⟨⟨(R u7 Z713 7),(R Z5023 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,(R Z5618 u107 107),Z1712,Z1712⟩,⟨Z2640,Z7096,Z2640,Z2640⟩,Z3860⟩,⟨⟨Z917,(R Z5279 u107 107),Z917,Z917⟩,⟨Z1923,Z5732,Z1923,Z1923⟩,⟨(R u127 Z2869 127),Z7289,(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4270 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4334 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,(R (R Z5317 u90 90) u106 106),Z1044,Z1044⟩,⟨(R Z1972 u110 110),(R Z5770 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7445 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4562 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5421 u106 106),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2207,Z6358,Z2207,Z2207⟩,⟨Z3425,(R Z7732 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z4948 u90 90),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R Z1498 u125 125),(R Z5532 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2479 u64 64),Z6921,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3691⟩,⟨⟨(R Z782 u8 8),(R Z5206 u90 90),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R (R Z1788 u3 3) u36 36),(R Z5659 u36 36),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2695,(R Z7156 u52 52),Z2695,Z2695⟩,(R Z4074 u36 36)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4394,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5342 u90 90) u106 106),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z5803 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,(R Z7510 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z389 1),(R Z4614 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5448 u36 36),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6446,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3521⟩,⟨⟨Z649,(R Z4979 u36 36),Z649,Z649⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5564,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z7032 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3778⟩,⟨⟨(R u1 Z823 1),(R Z5235 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1852,(R Z5681 u36 36),Z1852,Z1852⟩,⟨Z2749,Z7204,Z2749,Z2749⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4439,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1112,(R (R Z5364 u90 90) u107 107),Z1112,Z1112⟩,⟨Z2069,Z5843,Z2069,Z2069⟩,⟨(R u126 Z3208 126),Z7584,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z440,Z4659,Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z5474 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6626,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3579⟩,⟨⟨Z686,Z5004,Z686,Z686⟩,⟨(R u1 Z1668 1),(R Z5598 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2598,Z7069,Z2598,Z2598⟩,Z3828⟩,⟨⟨(R u20 Z875 20),Z5260,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1899,(R Z5713 u106 106),Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R Z7250 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4230⟩⟩,⟨⟨⟨Z292,(R Z4496 u36 36),Z292,Z292⟩,⟨(R u7 Z1137 7),(R (R Z5386 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R Z6162 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3335,(R Z7633 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z519 u3 3),Z4929,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5501,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2426 u63 63),(R Z6891 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3632⟩,⟨⟨(R u7 Z720 7),Z5031,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1735 u2 2) u36 36),Z5626,(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,⟨Z2645,Z7107,Z2645,Z2645⟩,Z3864⟩,⟨⟨(R Z943 u3 3),Z5286,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1928,Z5741,Z1928,Z1928⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z7360 u28 28) u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4276 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4346,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,(R Z5321 u90 90),Z1053,Z1053⟩,⟨Z1977,(R Z5777 u106 106),Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7450 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4571 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z5427,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2245,(R Z6394 u52 52),Z2245,Z2245⟩,⟨Z3443,(R (R Z7746 u28 28) u52 52),Z3443,Z3443⟩⟩,⟨⟨Z620,Z4955,Z620,Z620⟩,⟨(R u126 Z1536 126),Z5540,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2498,(R Z6961 u28 28),Z2498,Z2498⟩,Z3716⟩,⟨⟨Z798,(R Z5213 u107 107),Z798,Z798⟩,⟨Z1794,(R (R Z5665 u36 36) u106 106),Z1794,Z1794⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7165 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z4083 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4406,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1097 u30 30),(R Z5346 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2018 71),Z5818,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7519,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4627,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5456,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2300 46),Z6502,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3528⟩,⟨⟨Z654,Z4984,Z654,Z654⟩,⟨Z1643,Z5570,Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z7040,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3786⟩,⟨⟨(R u65 Z845 65),Z5241,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1861,(R Z5687 u36 36),Z1861,Z1861⟩,⟨Z2761,Z7216,Z2761,Z2761⟩,Z4199⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4450,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5371 u90 90),Z1118,Z1118⟩,⟨(R Z2079 u120 120),Z5864,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R Z7589 u28 28),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z459,Z4686,Z459,Z459⟩,⟨Z1376,Z5481,Z1376,Z1376⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6682 u52 52),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3594⟩,⟨⟨Z695,(R (R Z5012 u106 106) u107 107),Z695,Z695⟩,⟨(R u65 Z1694 65),(R (R Z5608 u106 106) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,Z7082,Z2608,Z2608⟩,Z3833⟩,⟨⟨Z897,(R Z5269 u106 106),Z897,Z897⟩,⟨Z1905,(R Z5719 u107 107),Z1905,Z1905⟩,⟨(R u56 Z2829 56),(R Z7254 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z4246⟩⟩,⟨⟨⟨Z296,(R Z4515 u106 106),Z296,Z296⟩,⟨(R u7 Z1145 7),(R Z5392 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2141 46),Z6190,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3372,(R (R Z7650 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4935,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5511 u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2435 127),Z6895,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3644⟩,⟨⟨(R u71 Z733 71),Z5038,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1750,Z5632,Z1750,Z1750⟩,⟨Z2651,Z7124,Z2651,Z2651⟩,Z3881⟩,⟨⟨(R Z964 u84 84),Z5292,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,(R (R Z5754 u106 106) u107 107),Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z7401 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4371,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,(R (R Z5330 u90 90) u106 106),Z1064,Z1064⟩,⟨(R u7 Z1987 7),(R Z5789 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R Z7481 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4584 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5436,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u12 Z2252 12),(R Z6410 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3500,(R (R Z7757 u28 28) u52 52),Z3500,Z3500⟩⟩,⟨⟨Z628,Z4959,Z628,Z628⟩,⟨(R Z1547 u90 90),(R Z5545 u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6980 u52 52),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3756⟩,⟨⟨(R Z805 u76 76),Z5217,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1815 u107 107),(R (R Z5670 u36 36) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2719,Z7189,Z2719,Z2719⟩,Z4090⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4426,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5352 u36 36) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2023 71),Z5824,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3117,(R Z7527 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z421 65),Z4634,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5464 u106 106) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6518,Z2332,Z2332⟩,Z3563⟩,⟨⟨Z663,(R (R Z4993 u36 36) u107 107),Z663,Z663⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z5588 u36 36) u106 106),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2556,Z7047,Z2556,Z2556⟩,Z3803⟩,⟨⟨(R u65 Z853 65),(R (R Z5249 u36 36) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u68 68),(R Z5698 u36 36),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2769 u125 125),Z7227,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4210⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u8 8),(R (R Z4475 u36 36) u106 106),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,⟨Z1124,(R (R Z5376 u90 90) u106 106),Z1124,Z1124⟩,⟨Z2083,Z6098,Z2083,Z2083⟩,⟨Z3317,(R Z7593 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4704,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1388 u95 95),Z5488,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6710 u52 52),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3611⟩,⟨⟨(R Z703 u110 110),(R Z5016 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),(R Z5612 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z7086 u95 95),Z2613,Z2613⟩,Z3841⟩,⟨⟨(R Z913 u84 84),(R Z5273 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1919,Z5726,Z1919,Z1919⟩,⟨(R u127 Z2862 127),Z7279,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),Z4531,(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,⟨(R u71 Z1158 71),(R Z5398 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2154 46),(R Z6226 u52 52),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3378,(R Z7690 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R (R Z4940 u36 36) u90 90),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5521 u36 36),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2449 u107 107),(R Z6899 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3651⟩,⟨⟨(R u71 Z746 71),(R Z5195 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1759 u106 106),Z5645,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2658,(R Z7130 u28 28),Z2658,Z2658⟩,(R Z4058 u90 90)⟩,⟨⟨Z969,Z5298,Z969,Z969⟩,⟨Z1954,(R (R Z5759 u106 106) u107 107),Z1954,Z1954⟩,⟨(R u121 Z2952 121),(R Z7413 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4326,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5314 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1963,(R Z5766 u106 106),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7437,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4554 u106 106) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5410 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R Z6342 u52 52),Z2200,Z2200⟩,⟨Z3386,Z7723,Z3386,Z3386⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z4945 u90 90),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5526 u36 36),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u46 Z2467 46),(R Z6907 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3670⟩,⟨⟨(R u12 Z771 12),(R Z5200 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1764 u106 106),(R Z5656 u36 36),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2664,(R (R Z7135 u28 28) u52 52),Z2664,Z2664⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4383 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,(R Z5338 u90 90),Z1074,Z1074⟩,⟨(R u7 Z1996 7),(R Z5798 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7498,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4602 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R (R Z5445 u36 36) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2285,Z6434,Z2285,Z2285⟩,⟨Z3512,(R (R Z7792 u52 52) u95 95),Z3512,Z3512⟩⟩,⟨⟨Z644,(R Z4969 u106 106),Z644,Z644⟩,⟨(R Z1579 u63 63),(R Z5552 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2515 57),(R Z6994 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3764⟩,⟨⟨Z811,Z5227,Z811,Z811⟩,⟨Z1847,(R (R Z5676 u36 36) u107 107),Z1847,Z1847⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7200 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4107⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5357 u36 36) u90 90),Z1108,Z1108⟩,⟨Z2058,Z5838,Z2058,Z2058⟩,⟨(R Z3123 u128 128),(R Z7568 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4654,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5469 u106 106),Z1358,Z1358⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6562 u28 28) u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3570⟩,⟨⟨Z680,(R Z4998 u36 36),Z680,Z680⟩,⟨Z1659,(R Z5593 u36 36),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),Z7055,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u20 Z868 20),(R Z5254 u36 36),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1894,(R Z5710 u106 106),Z1894,Z1894⟩,⟨(R u126 Z2807 126),(R Z7246 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4223⟩⟩,⟨⟨⟨Z289,(R Z4488 u36 36),Z289,Z289⟩,⟨Z1129,(R (R Z5383 u90 90) u107 107),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3327,Z7623,Z3327,Z3327⟩⟩,⟨⟨(R u12 Z499 12),(R Z4925 u36 36),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1393 u95 95),Z5495,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2412,Z6888,Z2412,Z2412⟩,Z3617⟩,⟨⟨(R u7 Z714 7),(R Z5024 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R Z5619 u107 107),Z1720,Z1720⟩,⟨Z2642,(R Z7097 u28 28),Z2642,Z2642⟩,Z3861⟩,⟨⟨(R u20 Z921 20),(R Z5280 u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1924,Z5733,Z1924,Z1924⟩,⟨(R Z2874 u120 120),(R Z7322 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4335 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R (R Z5318 u90 90) u107 107),Z1046,Z1046⟩,⟨(R Z1974 u110 110),(R Z5772 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7446 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4566 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1193 20),(R Z5422 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2212,(R Z6362 u28 28),Z2212,Z2212⟩,⟨Z3427,(R (R Z7734 u28 28) u95 95),Z3427,Z3427⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4950 u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5534,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2485,Z6953,Z2485,Z2485⟩,Z3696⟩,⟨⟨Z787,Z5209,Z787,Z787⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5661 u36 36),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2700,Z7158,Z2700,Z2700⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4398,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5343 u90 90) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5807 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7512 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4615 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5450 u36 36),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6450,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3522⟩,⟨⟨Z651,Z4980,Z651,Z651⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5566,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z7037,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨(R u1 Z825 1),(R Z5237 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1855,(R Z5682 u36 36),Z1855,Z1855⟩,⟨Z2755,(R Z7205 u28 28),Z2755,Z2755⟩,Z4194⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4442,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R Z5365 u90 90),Z1113,Z1113⟩,⟨Z2071,Z5845,Z2071,Z2071⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7586 u52 52),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),Z4666,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1369,(R Z5475 u107 107),Z1369,Z1369⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6634,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3589⟩,⟨⟨Z689,Z5005,Z689,Z689⟩,⟨(R u1 Z1672 1),Z5600,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,(R Z7072 u28 28),Z2602,Z2602⟩,Z3829⟩,⟨⟨(R u20 Z877 20),Z5261,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1900,(R Z5715 u106 106),Z1900,Z1900⟩,⟨(R Z2821 u120 120),(R Z7251 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4231⟩⟩,⟨⟨⟨Z293,(R Z4498 u36 36),Z293,Z293⟩,⟨(R u7 Z1139 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z6174,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,Z7639,Z3337,Z3337⟩⟩,⟨⟨Z531,Z4930,Z531,Z531⟩,⟨(R (R Z1443 u76 76) u90 90),Z5504,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2429,(R Z6892 u95 95),Z2429,Z2429⟩,Z3635⟩,⟨⟨(R u7 Z722 7),Z5034,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1739,Z5627,Z1739,Z1739⟩,⟨Z2646,(R Z7108 u28 28),Z2646,Z2646⟩,Z3866⟩,⟨⟨Z954,Z5287,Z954,Z954⟩,⟨(R u46 Z1929 46),Z5745,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7393 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1056,(R Z5322 u90 90),Z1056,Z1056⟩,⟨(R u7 Z1981 7),(R Z5779 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4575 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1210,(R Z5431 u36 36),Z1210,Z1210⟩,⟨(R u12 Z2246 12),Z6398,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3446,(R Z7749 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z621,(R Z4956 u106 106),Z621,Z621⟩,⟨(R u126 Z1541 126),(R (R Z5542 u106 106) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6972 u28 28),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3735⟩,⟨⟨Z799,Z5214,Z799,Z799⟩,⟨Z1797,(R (R Z5666 u36 36) u106 106),Z1797,Z1797⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7168 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4407,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5347 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5819,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3105,(R Z7520 u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z404 1),Z4628,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),Z5457,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2304 46),Z6506,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3530⟩,⟨⟨(R u46 Z656 46),Z4985,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1644,Z5579,Z1644,Z1644⟩,⟨(R u121 Z2548 121),Z7041,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3787⟩,⟨⟨(R u65 Z847 65),Z5245,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u68 68),(R Z5689 u36 36),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2764,(R Z7217 u28 28),Z2764,Z2764⟩,Z4204⟩⟩,⟨⟨⟨Z247,Z4462,Z247,Z247⟩,⟨Z1119,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1119,Z1119⟩,⟨(R Z2080 u120 120),Z6030,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R Z7590 u28 28),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4695,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1377,Z5482,Z1377,Z1377⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6686,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3608⟩,⟨⟨(R Z700 u110 110),(R Z5013 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),(R Z5609 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,Z7083,Z2610,Z2610⟩,Z3835⟩,⟨⟨Z909,(R Z5270 u106 106),Z909,Z909⟩,⟨Z1908,(R Z5720 u107 107),Z1908,Z1908⟩,⟨(R u56 Z2831 56),(R (R Z7255 u28 28) u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z4248⟩⟩,⟨⟨⟨Z297,(R Z4516 u106 106),Z297,Z297⟩,⟨(R u7 Z1146 7),(R Z5393 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2143 46),(R Z6194 u28 28),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3373,Z7674,Z3373,Z3373⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4937 u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1447,Z5513,Z1447,Z1447⟩,⟨(R u127 Z2437 127),Z6896,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3645⟩,⟨⟨(R u71 Z736 71),Z5040,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1751,Z5633,Z1751,Z1751⟩,⟨Z2652,(R Z7126 u52 52),Z2652,Z2652⟩,Z3915⟩,⟨⟨(R Z966 u84 84),Z5293,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u46 Z1939 46),(R (R Z5755 u106 106) u107 107),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7407,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1067,(R (R Z5331 u90 90) u107 107),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z5790 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),(R Z7484 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4590 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5437,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2254,(R Z6414 u95 95),Z2254,Z2254⟩,⟨Z3501,(R Z7760 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z629,Z4961,Z629,Z629⟩,⟨Z1554,(R Z5546 u106 106),Z1554,Z1554⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6982 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3757⟩,⟨⟨(R Z806 u76 76),Z5218,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1816 u107 107),(R (R Z5672 u36 36) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2735,Z7191,Z2735,Z2735⟩,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4427,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5353 u36 36) u90 90) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2030,Z5826,Z2030,Z2030⟩,⟨(R Z3118 u128 128),(R (R Z7529 u28 28) u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4635,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5465 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,(R Z6526 u52 52),Z2334,Z2334⟩,Z3564⟩,⟨⟨(R u46 Z665 46),(R Z4994 u36 36),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z5589 u36 36) u107 107),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,⟨Z2560,Z7048,Z2560,Z2560⟩,Z3805⟩,⟨⟨(R u65 Z854 65),(R Z5250 u36 36),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u68 68),(R Z5700 u36 36),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R Z2770 u125 125),Z7234,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4211⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R Z4478 u36 36) u107 107),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,⟨Z1125,(R (R Z5377 u90 90) u106 106),Z1125,Z1125⟩,⟨(R u57 Z2086 57),Z6102,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z7594 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4716,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1389 u95 95),Z5489,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6884,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3613⟩,⟨⟨(R Z704 u110 110),(R Z5017 u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1703 65),(R Z5613 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,Z7088,Z2625,Z2625⟩,Z3854⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5275 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1920,Z5727,Z1920,Z1920⟩,⟨(R u127 Z2865 127),Z7283,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4535,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z5399 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2160 u58 58),Z6294,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3380,(R Z7692 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z550 12),(R Z4941 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5522 u36 36) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2454,Z6900,Z2454,Z2454⟩,Z3661⟩,⟨⟨(R u71 Z749 71),(R (R Z5196 u36 36) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u106 106),Z5648,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,(R Z7131 u28 28),Z2660,Z2660⟩,(R Z4059 u90 90)⟩,⟨⟨(R u20 Z971 20),Z5299,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1956,(R Z5761 u106 106),Z1956,Z1956⟩,⟨(R u121 Z2953 121),Z7419,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4330 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,(R (R Z5315 u36 36) u90 90),Z1023,Z1023⟩,⟨Z1966,(R Z5768 u106 106),Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z7440,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4556 u106 106) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R Z5413 u90 90),Z1182,Z1182⟩,⟨Z2204,Z6350,Z2204,Z2204⟩,⟨Z3388,(R Z7725 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z559 12),(R Z4946 u90 90),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5527 u36 36),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u46 Z2469 46),Z6918,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3689⟩,⟨⟨Z774,(R Z5201 u90 90),Z774,Z774⟩,⟨Z1779,(R Z5657 u36 36),Z1779,Z1779⟩,⟨Z2665,(R Z7136 u28 28),Z2665,Z2665⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4384 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1075,(R (R Z5340 u36 36) u90 90),Z1075,Z1075⟩,⟨(R u7 Z1997 7),(R Z5800 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7499 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4603 u107 107),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1242 57),(R Z5446 u36 36),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6438,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3515⟩,⟨⟨Z646,Z4971,Z646,Z646⟩,⟨Z1606,Z5559,Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z6998 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨(R u1 Z814 1),Z5228,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1849,(R (R Z5678 u36 36) u107 107),Z1849,Z1849⟩,⟨(R (R Z2744 u54 54) u61 61),Z7202,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4435 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R Z5358 u36 36) u90 90),Z1109,Z1109⟩,⟨Z2061,Z5839,Z2061,Z2061⟩,⟨(R u126 Z3204 126),(R Z7578 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4655,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5471 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6582 u95 95),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3572⟩,⟨⟨Z681,(R Z5000 u36 36),Z681,Z681⟩,⟨(R u1 Z1663 1),(R Z5594 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7058 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3826⟩,⟨⟨Z871,(R Z5256 u36 36),Z871,Z871⟩,⟨Z1897,(R Z5711 u106 106),Z1897,Z1897⟩,⟨(R u126 Z2815 126),(R (R Z7248 u28 28) u95 95),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4226⟩⟩,⟨⟨⟨Z290,(R Z4490 u36 36),Z290,Z290⟩,⟨(R u7 Z1132 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z6130 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,(R Z7625 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z500 12),Z4926,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1427,Z5497,Z1427,Z1427⟩,⟨Z2423,Z6889,Z2423,Z2423⟩,Z3619⟩,⟨⟨(R u7 Z716 7),Z5029,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5623 u107 107),Z1729,Z1729⟩,⟨Z2643,Z7103,Z2643,Z2643⟩,Z3862⟩,⟨⟨(R u20 Z924 20),(R Z5283 u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1925,Z5734,Z1925,Z1925⟩,⟨(R u56 Z2888 56),Z7337,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4274 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z4338,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1049,(R Z5319 u90 90),Z1049,Z1049⟩,⟨(R Z1975 u110 110),(R Z5774 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7448 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4567 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5423,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2242,Z6382,Z2242,Z2242⟩,⟨Z3430,(R (R Z7738 u28 28) u95 95),Z3430,Z3430⟩⟩,⟨⟨Z599,Z4953,Z599,Z599⟩,⟨(R u126 Z1530 126),Z5535,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2487,Z6955,Z2487,Z2487⟩,Z3708⟩,⟨⟨Z788,(R Z5210 u36 36),Z788,Z788⟩,⟨(R Z1791 u3 3),(R (R (R Z5663 u36 36) u106 106) u107 107),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2706,Z7159,Z2706,Z2706⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4399,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R Z5344 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z5809 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7515,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4616 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R Z5452 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6494 u28 28),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3524⟩,⟨⟨Z652,(R Z4981 u106 106),Z652,Z652⟩,⟨(R (R Z1631 u28 28) u64 64),Z5567,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),Z7038,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3783⟩,⟨⟨(R u65 Z840 65),Z5239,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1856,(R Z5683 u36 36),Z1856,Z1856⟩,⟨Z2757,Z7211,Z2757,Z2757⟩,Z4195⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4446,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5366 u90 90),Z1114,Z1114⟩,⟨Z2074,Z5848,Z2074,Z2074⟩,⟨(R u127 Z3254 127),Z7587,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 Z453 12),Z4678,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1370,(R Z5476 u107 107),Z1370,Z1370⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6646 u52 52),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3591⟩,⟨⟨Z690,Z5006,Z690,Z690⟩,⟨(R u65 Z1689 65),Z5601,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,Z7078,Z2605,Z2605⟩,Z3830⟩,⟨⟨(R u20 Z879 20),Z5266,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1902,(R Z5717 u107 107),Z1902,Z1902⟩,⟨Z2825,(R Z7252 u28 28),Z2825,Z2825⟩,Z4234⟩⟩,⟨⟨⟨Z294,(R Z4506 u36 36),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5390 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z6178,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,(R Z7641 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z540 u76 76),Z4931,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5509 u36 36),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u127 Z2430 127),Z6893,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3641⟩,⟨⟨(R u7 Z723 7),Z5036,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,Z5628,Z1741,Z1741⟩,⟨Z2647,Z7114,Z2647,Z2647⟩,Z3868⟩,⟨⟨Z958,Z5288,Z958,Z958⟩,⟨Z1931,Z5748,Z1931,Z1931⟩,⟨(R u57 Z2939 57),Z7398,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4362,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1058,(R Z5323 u90 90),Z1058,Z1058⟩,⟨(R u7 Z1984 7),(R Z5781 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R Z7466 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4582 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z5433 u106 106),Z1222,Z1222⟩,⟨Z2248,Z6402,Z2248,Z2248⟩,⟨Z3447,(R Z7751 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z623,(R Z4957 u107 107),Z623,Z623⟩,⟨(R u126 Z1542 126),(R Z5543 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2502 u110 110),Z6976,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3753⟩,⟨⟨Z800,Z5215,Z800,Z800⟩,⟨(R Z1813 u107 107),(R (R Z5667 u36 36) u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7169,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4408,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1099 u54 54),(R Z5348 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2021 71),Z5821,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3106,(R Z7524 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z415 65),Z4631,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1282 u90 90),Z5460,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2310,Z6510,Z2310,Z2310⟩,Z3531⟩,⟨⟨Z657,(R Z4991 u36 36),Z657,Z657⟩,⟨Z1646,Z5582,Z1646,Z1646⟩,⟨(R u121 Z2550 121),Z7042,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3789⟩,⟨⟨(R u65 Z849 65),(R Z5247 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u68 68),(R Z5691 u36 36),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2766 u125 125),Z7223,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4206 u36 36)⟩⟩,⟨⟨⟨Z267,(R Z4471 u36 36),Z267,Z267⟩,⟨Z1121,(R (R Z5374 u90 90) u106 106),Z1121,Z1121⟩,⟨(R Z2081 u120 120),Z6050,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R Z7591 u28 28),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4702,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1381,Z5484,Z1381,Z1381⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6694 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3609⟩,⟨⟨(R Z701 u110 110),(R Z5014 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1698 65),(R Z5610 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z7084,Z2611,Z2611⟩,Z3837⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5271 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1911,(R Z5723 u107 107),Z1911,Z1911⟩,⟨(R u56 Z2832 56),(R Z7258 u95 95),(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨Z298,Z4522,Z298,Z298⟩,⟨(R u7 Z1148 7),(R Z5395 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2147 46),Z6214,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3375,(R Z7683 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R Z545 u107 107),(R Z4938 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1458,Z5514,Z1458,Z1458⟩,⟨(R u127 Z2441 127),Z6897,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3647⟩,⟨⟨(R u71 Z740 71),Z5049,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,Z5634,Z1754,Z1754⟩,⟨Z2656,(R (R Z7128 u28 28) u95 95),Z2656,Z2656⟩,Z4054⟩,⟨⟨(R Z967 u84 84),Z5294,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1951,(R (R Z5756 u106 106) u107 107),Z1951,Z1951⟩,⟨(R u121 Z2949 121),(R Z7409 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4298 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4379,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R Z5332 u90 90),Z1070,Z1070⟩,⟨(R u7 Z1992 7),(R Z5791 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7491 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4592 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5439,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u12 Z2255 12),Z6418,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3503,(R (R Z7761 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨Z631,Z4962,Z631,Z631⟩,⟨Z1559,(R Z5547 u106 106),Z1559,Z1559⟩,⟨Z2507,Z6986,Z2507,Z2507⟩,Z3759⟩,⟨⟨(R Z807 u76 76),(R Z5223 u36 36),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1817 u107 107),(R (R Z5673 u36 36) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2738,(R Z7192 u28 28),Z2738,Z2738⟩,Z4092⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4430 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R (R Z5354 u36 36) u90 90) u107 107),Z1103,Z1103⟩,⟨(R u56 Z2044 56),Z5828,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3119 u128 128),(R Z7550 u52 52),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4643,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5466 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z6530,Z2336,Z2336⟩,Z3566⟩,⟨⟨(R u46 Z667 46),(R Z4995 u36 36),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z5590 u36 36),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,⟨Z2570,Z7049,Z2570,Z2570⟩,Z3806⟩,⟨⟨(R u65 Z856 65),(R Z5251 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5703 u36 36),Z1871,Z1871⟩,⟨(R Z2771 u125 125),(R Z7238 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨Z286,(R (R Z4479 u36 36) u107 107),Z286,Z286⟩,⟨Z1126,(R (R Z5378 u90 90) u106 106),Z1126,Z1126⟩,⟨(R u57 Z2089 57),Z6110,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,(R (R Z7595 u28 28) u52 52),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4921 u90 90),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1390 u95 95),Z5490,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2401,Z6885,Z2401,Z2401⟩,Z3614⟩,⟨⟨Z705,(R Z5019 u106 106),Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5615 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z7091,Z2632,Z2632⟩,Z3858⟩,⟨⟨(R Z915 u90 90),(R Z5277 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1921,Z5728,Z1921,Z1921⟩,⟨(R u127 Z2866 127),(R Z7285 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R (R Z4266 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4538,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5401 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2194,Z6306,Z2194,Z2194⟩,⟨Z3382,(R Z7693 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R Z4942 u90 90) u106 106),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5523 u36 36) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2459,Z6903,Z2459,Z2459⟩,Z3663⟩,⟨⟨(R Z754 u95 95),(R Z5197 u90 90),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1761,(R (R Z5653 u36 36) u106 106),Z1761,Z1761⟩,⟨Z2661,(R Z7132 u28 28),Z2661,Z2661⟩,(R Z4060 u90 90)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),Z5301,(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1957,(R Z5762 u106 106),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z7421 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4332 u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z5316 u90 90),Z1032,Z1032⟩,⟨(R Z1971 u110 110),(R Z5769 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2963 121),(R Z7442 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4559 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1183 20),(R Z5419 u36 36),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2206,Z6354,Z2206,Z2206⟩,⟨Z3390,(R Z7728 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4947 u90 90),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5530 u36 36),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2472,Z6919,Z2472,Z2472⟩,Z3690⟩,⟨⟨(R u12 Z777 12),(R Z5203 u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1787 u3 3) u36 36),(R Z5658 u36 36),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2694,(R (R Z7143 u52 52) u95 95),Z2694,Z2694⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4391,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5341 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z5802 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3059 121),Z7508,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R Z4607 u107 107),Z387,Z387⟩,⟨(R u57 Z1244 57),(R Z5447 u36 36),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6442 u52 52),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3519⟩,⟨⟨Z647,Z4972,Z647,Z647⟩,⟨Z1614,Z5560,Z1614,Z1614⟩,⟨(R u121 Z2535 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3776⟩,⟨⟨(R u1 Z817 1),Z5229,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,(R Z5680 u36 36),Z1850,Z1850⟩,⟨Z2748,Z7203,Z2748,Z2748⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4438,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,(R (R Z5363 u90 90) u106 106),Z1110,Z1110⟩,⟨Z2067,Z5841,Z2067,Z2067⟩,⟨(R u126 Z3206 126),Z7581,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,Z4658,Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5473 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6610,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3574⟩,⟨⟨Z684,(R Z5002 u106 106),Z684,Z684⟩,⟨(R u1 Z1666 1),(R Z5596 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2589,Z7068,Z2589,Z2589⟩,Z3827⟩,⟨⟨Z873,(R Z5258 u106 106),Z873,Z873⟩,⟨Z1898,(R Z5712 u106 106),Z1898,Z1898⟩,⟨(R u126 Z2816 126),(R Z7249 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4228⟩⟩,⟨⟨⟨Z291,(R Z4494 u36 36),Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2100 57),Z6154,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,(R Z7632 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z503 12),(R Z4927 u106 106),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5499,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2425 u63 63),Z6890,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3620⟩,⟨⟨(R u7 Z719 7),Z5030,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1734 u2 2) u36 36),Z5625,(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,⟨Z2644,(R Z7105 u52 52),Z2644,Z2644⟩,Z3863⟩,⟨⟨(R u20 Z926 20),Z5285,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u46 Z1926 46),Z5736,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7343 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4342,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1051,(R Z5320 u90 90),Z1051,Z1051⟩,⟨(R Z1976 u110 110),(R Z5775 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3018,(R Z7449 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4570 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1197 56),Z5424,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2243,Z6386,Z2243,Z2243⟩,⟨Z3437,(R (R (R Z7739 u28 28) u52 52) u95 95),Z3437,Z3437⟩⟩,⟨⟨Z615,(R Z4954 u36 36),Z615,Z615⟩,⟨(R u126 Z1535 126),Z5536,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2489,(R Z6957 u52 52),Z2489,Z2489⟩,Z3713⟩,⟨⟨Z794,(R Z5212 u106 106),Z794,Z794⟩,⟨Z1792,(R (R Z5664 u36 36) u106 106),Z1792,Z1792⟩,⟨(R Z2713 u120 120),(R Z7161 u52 52),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4402,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z5345 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z5817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7518,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4626,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R Z5454 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z6498 u95 95),Z2295,Z2295⟩,Z3527⟩,⟨⟨Z653,Z4983,Z653,Z653⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5568,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z7039,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3784⟩,⟨⟨(R u65 Z843 65),Z5240,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1858,(R Z5685 u36 36),Z1858,Z1858⟩,⟨Z2758,(R Z7213 u52 52),Z2758,Z2758⟩,Z4198⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4447,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R Z5368 u90 90),Z1115,Z1115⟩,⟨(R Z2077 u120 120),Z5855,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7588 u28 28) u95 95),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z456 12),Z4679,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1375,(R Z5479 u107 107),Z1375,Z1375⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6650,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3593⟩,⟨⟨Z692,Z5010,Z692,Z692⟩,⟨(R u65 Z1692 65),Z5606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z7080 u52 52),Z2607,Z2607⟩,Z3832⟩,⟨⟨Z882,(R (R Z5268 u106 106) u107 107),Z882,Z882⟩,⟨Z1903,(R Z5718 u107 107),Z1903,Z1903⟩,⟨(R u56 Z2826 56),(R Z7253 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4239⟩⟩,⟨⟨⟨Z295,(R Z4514 u106 106),Z295,Z295⟩,⟨(R u7 Z1143 7),(R Z5391 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6182,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3341,(R (R Z7643 u28 28) u95 95),Z3341,Z3341⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4932,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5510,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2431,Z6894,Z2431,Z2431⟩,Z3642⟩,⟨⟨(R u7 Z725 7),Z5037,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z5630,Z1744,Z1744⟩,⟨Z2649,(R Z7118 u28 28),Z2649,Z2649⟩,Z3875⟩,⟨⟨Z961,Z5290,Z961,Z961⟩,⟨(R u46 Z1935 46),(R (R Z5753 u106 106) u107 107),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z2941 57),Z7400,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4286 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4370,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1062,(R (R Z5328 u36 36) u90 90),Z1062,Z1062⟩,⟨(R u7 Z1986 7),(R Z5784 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z7479,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4583 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1229 u84 84),Z5435,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2249 12),Z6406,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3469,(R (R Z7752 u28 28) u52 52),Z3469,Z3469⟩⟩,⟨⟨Z625,Z4958,Z625,Z625⟩,⟨(R u126 Z1546 126),(R Z5544 u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6978,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3754⟩,⟨⟨Z804,Z5216,Z804,Z804⟩,⟨Z1814,(R (R Z5668 u36 36) u106 106),Z1814,Z1814⟩,⟨(R (R Z2718 u84 84) u120 120),Z7188,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4422 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5350 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z5823,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3107,(R Z7526 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z418 65),Z4632,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5462,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z6514,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3534⟩,⟨⟨(R u46 Z659 46),(R (R Z4992 u36 36) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1649,(R Z5587 u36 36),Z1649,Z1649⟩,⟨(R u121 Z2551 121),(R Z7043 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3801⟩,⟨⟨(R u65 Z851 65),(R (R Z5248 u36 36) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u68 68),(R Z5696 u36 36),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2767 u125 125),(R Z7225 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4208 u36 36)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R Z4474 u36 36) u106 106),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,⟨Z1123,(R (R Z5375 u90 90) u106 106),Z1123,Z1123⟩,⟨(R Z2082 u120 120),Z6058,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R Z7592 u28 28),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4703,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1387,Z5486,Z1387,Z1387⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6698,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3610⟩,⟨⟨(R Z702 u110 110),(R Z5015 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1700 65),(R Z5611 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2612,(R Z7085 u28 28),Z2612,Z2612⟩,Z3839⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5272 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1914,Z5725,Z1914,Z1914⟩,⟨(R Z2851 u63 63),(R Z7270 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4523,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5397 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2149 46),Z6218,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3376,(R Z7689 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z547 12),(R Z4939 u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1461,Z5519,Z1461,Z1461⟩,⟨(R u127 Z2443 127),Z6898,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3649⟩,⟨⟨(R u71 Z742 71),(R Z5193 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,Z5636,Z1757,Z1757⟩,⟨Z2657,(R Z7129 u28 28),Z2657,Z2657⟩,Z4055⟩,⟨⟨(R Z968 u84 84),Z5296,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1953,(R (R Z5757 u106 106) u107 107),Z1953,Z1953⟩,⟨(R u121 Z2951 121),Z7412,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4299 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4380,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1072,(R Z5333 u90 90),Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5792 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3046 121),Z7494,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4594 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5443 u36 36),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2258 12),Z6422,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3505,(R (R Z7764 u28 28) u52 52),Z3505,Z3505⟩⟩,⟨⟨Z632,(R Z4967 u36 36),Z632,Z632⟩,⟨Z1574,(R Z5549 u106 106),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R Z809 u76 76),Z5224,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1845,(R (R Z5674 u36 36) u107 107),Z1845,Z1845⟩,⟨(R (R Z2740 u54 54) u61 61),Z7197,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4431 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R Z5355 u36 36) u90 90),Z1105,Z1105⟩,⟨(R (R Z2052 u8 8) u36 36),Z5830,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R Z3120 u128 128),(R Z7559 u52 52),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4644,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5467 u106 106),Z1341,Z1341⟩,⟨Z2339,(R Z6550 u28 28),Z2339,Z2339⟩,Z3568⟩,⟨⟨(R u46 Z670 46),(R Z4996 u36 36),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z5591 u36 36),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7051 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3809⟩,⟨⟨Z859,(R Z5252 u36 36),Z859,Z859⟩,⟨Z1879,(R (R Z5708 u106 106) u107 107),Z1879,Z1879⟩,⟨(R u126 Z2803 126),Z7241,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨Z287,(R (R Z4480 u36 36) u107 107),Z287,Z287⟩,⟨Z1127,(R (R Z5380 u90 90) u106 106),Z1127,Z1127⟩,⟨(R u57 Z2091 57),Z6114,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,(R Z7596 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z493,Z4922,Z493,Z493⟩,⟨Z1391,Z5492,Z1391,Z1391⟩,⟨Z2402,Z6886,Z2402,Z2402⟩,Z3615⟩,⟨⟨(R u7 Z707 7),(R Z5021 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5617 u107 107),Z1706,Z1706⟩,⟨(R Z2635 u52 52),(R Z7093 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3859⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5278 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1922,Z5730,Z1922,Z1922⟩,⟨(R u127 Z2868 127),(R Z7288 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R (R Z4268 u36 36) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4539,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5403 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2196,(R Z6310 u28 28),Z2196,Z2196⟩,⟨Z3384,(R (R Z7695 u28 28) u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4943 u90 90) u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1478,(R Z5524 u36 36),Z1478,Z1478⟩,⟨Z2463,Z6905,Z2463,Z2463⟩,Z3665⟩,⟨⟨Z758,(R (R Z5198 u90 90) u106 106),Z758,Z758⟩,⟨(R Z1762 u106 106),(R (R Z5654 u36 36) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2662,(R Z7133 u28 28),Z2662,Z2662⟩,Z4062⟩,⟨⟨(R u20 (R u4 Z976 4) 20),Z5305,(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1960,(R Z5763 u106 106),Z1960,Z1960⟩,⟨(R u121 Z2956 121),Z7428,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31521 ok31521)
